module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenqian Zhang, "Some lemmas on spectral
   radius of graphs: including an application", arXiv:2601.00621 (v3),
   https://arxiv.org/abs/2601.00621. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2601_00621.Defs

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Planarity of $K_2$-Linear-Forest Joins and Linear-Forest Decomposition

This module establishes the straight-line topological planarity of complete joins $K_2 \vee P_m$,
$K_2 \vee \bigcup_{i=1}^t P_{n_i}$, $K_2 \vee t P_m$, and $K_{2,m}$, together with the structural
decomposition of finite acyclic graphs of maximum degree at most `2` into disjoint path unions, for
Section 4 of Wenqian Zhang's *Some lemmas on spectral radius of graphs: including an application*
(`arXiv:2601.00621v3`).

## Main declarations

- `Papers.«arxiv-2601.00621».joinK2_adj_inl`, `Papers.«arxiv-2601.00621».joinK2_adj_inr`,
  `Papers.«arxiv-2601.00621».joinK2_adj_inl_inr`, `Papers.«arxiv-2601.00621».joinK2_adj_inr_inl`:
  adjacency characterization for `joinK2`.
- `Papers.«arxiv-2601.00621».isTopologicallyPlanar_joinK2_pathGraph`,
  `Papers.«arxiv-2601.00621».isTopologicallyPlanar_joinK2_disjointPaths`,
  `Papers.«arxiv-2601.00621».isTopologicallyPlanar_joinK2_copyPath`,
  `Papers.«arxiv-2601.00621».isTopologicallyPlanar_completeBipartiteGraph_fin2`: straight-line
  topological planarity of $K_2 \vee P_m$, $K_2 \vee \bigcup_i P_{n_i}$, $K_2 \vee t P_m$, and
  $K_{2,m}$.
- `Papers.«arxiv-2601.00621».exists_iso_disjointPaths_of_isAcyclic_degree_le_two`,
  `Papers.«arxiv-2601.00621».copyJoinK2InduceCompl`,
  `Papers.«arxiv-2601.00621».isoJoinK2InduceCompl`,
  `Papers.«arxiv-2601.00621».isTopologicallyPlanar_of_le_joinK2_acyclic`: linear-forest
  decomposition and planarity criterion via complement degree/acyclicity.

## Source correspondence

Corresponds to Section 4 of `Lemmas_on_spectral_radius.tex`
(`arXiv:2601.00621v3`):
- Lines 475, 574, 605, 628–652 (`\label{spanning}`, `\label{cycle-planar}`): planarity of
  $K_{2,n-2}$ and linear-forest decompositions of $G - \{u', u''\}$ and $G[R]$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_00621

open SimpleGraph Finset

/-! ### 1. Straight-Line Planarity of $K_2 \vee P_m$ and Disjoint Path Unions -/

section PlanarJoinPath

/-- Adjacency between left vertices `Sum.inl a` and `Sum.inl b` in `joinK2 H`. -/
@[simp]
theorem joinK2_adj_inl {V : Type*} {H : SimpleGraph V} {a b : Fin 2} :
    (joinK2 H).Adj (Sum.inl a) (Sum.inl b) ↔ a ≠ b := by
  rw [joinK2_def, join_adj_inl, completeGraph_eq_top, top_adj]

/-- Adjacency between right vertices `Sum.inr u` and `Sum.inr v` in `joinK2 H`. -/
@[simp]
theorem joinK2_adj_inr {V : Type*} {H : SimpleGraph V} {u v : V} :
    (joinK2 H).Adj (Sum.inr u) (Sum.inr v) ↔ H.Adj u v := by
  rw [joinK2_def, join_adj_inr]

/-- Every left vertex `Sum.inl a` is adjacent to every right vertex `Sum.inr v` in `joinK2 H`. -/
@[simp]
theorem joinK2_adj_inl_inr {V : Type*} (H : SimpleGraph V) (a : Fin 2) (v : V) :
    (joinK2 H).Adj (Sum.inl a) (Sum.inr v) := by
  rw [joinK2_def]; exact join_adj_inl_inr a v

/-- Every right vertex `Sum.inr v` is adjacent to every left vertex `Sum.inl a` in `joinK2 H`. -/
@[simp]
theorem joinK2_adj_inr_inl {V : Type*} (H : SimpleGraph V) (v : V) (a : Fin 2) :
    (joinK2 H).Adj (Sum.inr v) (Sum.inl a) := by
  rw [joinK2_def]; exact join_adj_inr_inl v a

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨val, hlt⟩
  rcases (by omega : val = 0 ∨ val = 1) with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]

private noncomputable def joinK2PathVertex (m : ℕ) : Fin 2 ⊕ Fin m → ℂ
  | Sum.inl 0 => ⟨0, 1⟩
  | Sum.inl 1 => ⟨0, -1⟩
  | Sum.inr k => ⟨(k.val : ℝ) + 1, 0⟩

private lemma joinK2PathVertex_injective (m : ℕ) : Function.Injective (joinK2PathVertex m) := by
  intro x y hxy
  have him := congrArg Complex.im hxy; have hre := congrArg Complex.re hxy
  rcases x with a | k₁ <;> rcases y with b | k₂
  · rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · rfl
    · dsimp [joinK2PathVertex] at him; norm_num at him
    · dsimp [joinK2PathVertex] at him; norm_num at him
    · rfl
  · rcases fin2_cases a with rfl | rfl <;> dsimp [joinK2PathVertex] at him <;> norm_num at him
  · rcases fin2_cases b with rfl | rfl <;> dsimp [joinK2PathVertex] at him <;> norm_num at him
  · dsimp [joinK2PathVertex] at hre
    exact congrArg Sum.inr (Fin.ext (Nat.cast_injective (add_right_cancel hre)))

private lemma seg_mem_symm {x y z : ℂ}
    (hz : z ∈ _root_.Path.segment x y '' Set.Ioo (0 : unitInterval) 1) :
    z ∈ _root_.Path.segment y x '' Set.Ioo (0 : unitInterval) 1 := by
  rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  refine ⟨⟨1 - (t : ℝ), sub_nonneg.mpr t.2.2, by linarith [t.2.1]⟩,
    ⟨by change (0 : ℝ) < 1 - (t : ℝ); linarith [(show (t : ℝ) < 1 from ht1)],
     by change (1 - (t : ℝ) : ℝ) < 1; linarith [(show (0 : ℝ) < t from ht0)]⟩, ?_⟩
  simp only [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, sub_sub_cancel]
  exact add_comm _ _

private lemma seg_re_im {x y z : ℂ}
    (hz : z ∈ _root_.Path.segment x y '' Set.Ioo (0 : unitInterval) 1) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      z.re = (1 - t) * x.re + t * y.re ∧ z.im = (1 - t) * x.im + t * y.im := by
  rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  refine ⟨t, ht0, ht1, ?_, ?_⟩ <;>
    simp [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, Complex.real_smul]

private lemma joinK2_pathGraph_edge_profile {m : ℕ} {u v : Fin 2 ⊕ Fin m}
    (h : (joinK2 (pathGraph m)).Adj u v) {z : ℂ}
    (hz : z ∈ _root_.Path.segment (joinK2PathVertex m u) (joinK2PathVertex m v) ''
      Set.Ioo (0 : unitInterval) 1) :
    (s(u, v) = s(Sum.inl 0, Sum.inl 1) ∧ z.re = 0 ∧ -1 < z.im ∧ z.im < 1) ∨
      (∃ k : Fin m, s(u, v) = s(Sum.inl 0, Sum.inr k) ∧
        0 < z.re ∧ 0 < z.im ∧ z.im < 1 ∧ z.re = (1 - z.im) * ((k.val : ℝ) + 1)) ∨
      (∃ k : Fin m, s(u, v) = s(Sum.inl 1, Sum.inr k) ∧
        0 < z.re ∧ -1 < z.im ∧ z.im < 0 ∧ z.re = (1 + z.im) * ((k.val : ℝ) + 1)) ∨
      (∃ a : ℕ, (∃ k₁ k₂ : Fin m, k₁.val = a ∧ k₂.val = a + 1 ∧
          s(u, v) = s(Sum.inr k₁, Sum.inr k₂)) ∧
        0 < z.re ∧ z.im = 0 ∧ (a : ℝ) + 1 < z.re ∧ z.re < (a : ℝ) + 2) := by
  have h01 : ∀ {z' : ℂ},
      z' ∈ _root_.Path.segment (joinK2PathVertex m (Sum.inl 0))
          (joinK2PathVertex m (Sum.inl 1)) '' Set.Ioo (0 : unitInterval) 1 →
        z'.re = 0 ∧ -1 < z'.im ∧ z'.im < 1 := fun hz' ↦ by
    obtain ⟨t, ht0, ht1, hre, him⟩ := seg_re_im hz'
    dsimp [joinK2PathVertex] at hre him
    exact ⟨by linarith, by linarith, by linarith⟩
  have hlr : ∀ (a : Fin 2) (k : Fin m) {z' : ℂ},
      z' ∈ _root_.Path.segment (joinK2PathVertex m (Sum.inl a))
          (joinK2PathVertex m (Sum.inr k)) '' Set.Ioo (0 : unitInterval) 1 →
        (a = 0 ∧ 0 < z'.re ∧ 0 < z'.im ∧ z'.im < 1 ∧
          z'.re = (1 - z'.im) * ((k.val : ℝ) + 1)) ∨
        (a = 1 ∧ 0 < z'.re ∧ -1 < z'.im ∧ z'.im < 0 ∧
          z'.re = (1 + z'.im) * ((k.val : ℝ) + 1)) := fun a k {z'} hz' ↦ by
    obtain ⟨t, ht0, ht1, hre, him⟩ := seg_re_im hz'
    have hkpos : (0 : ℝ) < (k.val : ℝ) + 1 := by positivity
    rcases fin2_cases a with rfl | rfl <;> dsimp [joinK2PathVertex] at hre him
    · exact Or.inl ⟨rfl, by nlinarith, by linarith, by linarith, by nlinarith⟩
    · exact Or.inr ⟨rfl, by nlinarith, by linarith, by linarith, by nlinarith⟩
  rcases u with a | k₁ <;> rcases v with b | k₂
  · rw [joinK2_adj_inl] at h
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · exact absurd rfl h
    · exact Or.inl ⟨rfl, h01 hz⟩
    · exact Or.inl ⟨Sym2.eq_swap, h01 (seg_mem_symm hz)⟩
    · exact absurd rfl h
  · rcases hlr a k₂ hz with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
    · exact Or.inr (Or.inl ⟨k₂, rfl, h'⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨k₂, rfl, h'⟩))
  · rcases hlr b k₁ (seg_mem_symm hz) with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
    · exact Or.inr (Or.inl ⟨k₁, Sym2.eq_swap, h'⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨k₁, Sym2.eq_swap, h'⟩))
  · rw [joinK2_adj_inr, pathGraph_adj] at h
    have hstep : ∀ {x y : Fin m} {z' : ℂ}, x.val + 1 = y.val →
        z' ∈ _root_.Path.segment (joinK2PathVertex m (Sum.inr x))
          (joinK2PathVertex m (Sum.inr y)) '' Set.Ioo (0 : unitInterval) 1 →
        0 < z'.re ∧ z'.im = 0 ∧ (x.val : ℝ) + 1 < z'.re ∧ z'.re < (x.val : ℝ) + 2 :=
      fun {x y _} hxy hz' ↦ by
        obtain ⟨t, ht0, ht1, hre, him⟩ := seg_re_im hz'
        dsimp [joinK2PathVertex] at hre him
        have hy : (y.val : ℝ) = (x.val : ℝ) + 1 := by exact_mod_cast hxy.symm
        have hx0 : (0 : ℝ) ≤ (x.val : ℝ) := Nat.cast_nonneg _
        exact ⟨by nlinarith, by linarith, by nlinarith, by nlinarith⟩
    rcases h with h12 | h21
    · exact Or.inr (Or.inr (Or.inr ⟨k₁.val, ⟨k₁, k₂, rfl, h12.symm, rfl⟩, hstep h12 hz⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨k₂.val, ⟨k₂, k₁, rfl, h21.symm, Sym2.eq_swap⟩,
        hstep h21 (seg_mem_symm hz)⟩))

/-- For every `m : ℕ`, the complete join $K_2 \vee P_m$ (`joinK2 (pathGraph m)`) is topologically
planar. -/
theorem isTopologicallyPlanar_joinK2_pathGraph (m : ℕ) :
    (joinK2 (pathGraph m)).IsTopologicallyPlanar := by
  refine IsPlanarDrawing.of_unsymmetrized (joinK2PathVertex_injective m)
    (fun u v _ ↦ _root_.Path.segment (joinK2PathVertex m u) (joinK2PathVertex m v))
    (fun _ _ h ↦ _root_.Path.segment_injective_of_ne ((joinK2PathVertex_injective m).ne h.ne))
    (fun u v h w hz ↦ ?_) (fun u v u' v' h h' hne ↦ Set.disjoint_left.mpr fun z hz hz' ↦ ?_)
  · rcases joinK2_pathGraph_edge_profile h hz with
      ⟨_, hre0, him1, him2⟩ | ⟨_, _, _, him1, him2, _⟩ | ⟨_, _, _, him1, him2, _⟩ |
      ⟨a, _, _, him0, hre1, hre2⟩
    · rcases w with c | kw
      · rcases fin2_cases c with rfl | rfl <;> dsimp [joinK2PathVertex] at him1 him2 <;> linarith
      · dsimp [joinK2PathVertex] at hre0; linarith [show (0 : ℝ) ≤ kw.val from Nat.cast_nonneg _]
    · rcases w with c | kw
      · rcases fin2_cases c with rfl | rfl <;> dsimp [joinK2PathVertex] at him1 him2 <;> linarith
      · dsimp [joinK2PathVertex] at him1; linarith
    · rcases w with c | kw
      · rcases fin2_cases c with rfl | rfl <;> dsimp [joinK2PathVertex] at him1 him2 <;> linarith
      · dsimp [joinK2PathVertex] at him2; linarith
    · rcases w with c | kw
      · rcases fin2_cases c with rfl | rfl <;> dsimp [joinK2PathVertex] at him0 <;> linarith
      · dsimp [joinK2PathVertex] at hre1 hre2
        have h1 : a < kw.val := by exact_mod_cast (by linarith : (a : ℝ) < (kw.val : ℝ))
        have h2 : kw.val < a + 1 := by exact_mod_cast (by linarith : (kw.val : ℝ) < (a : ℝ) + 1)
        omega
  · rcases joinK2_pathGraph_edge_profile h hz with
      ⟨he1, hre1, _, _⟩ | ⟨k, he1, _, _, _, heq1⟩ | ⟨k, he1, _, _, _, heq1⟩ |
      ⟨a, ⟨k₁, k₂, h1, h2, he1⟩, _, _, ha1, ha2⟩ <;>
    rcases joinK2_pathGraph_edge_profile h' hz' with
      ⟨he2, hre2, _, _⟩ | ⟨k', he2, _, _, _, heq2⟩ | ⟨k', he2, _, _, _, heq2⟩ |
      ⟨b, ⟨k₁', k₂', h1', h2', he2⟩, _, _, hb1, hb2⟩ <;>
    try linarith
    · exact hne (he1.trans he2.symm)
    · have hk : k = k' := Fin.ext (Nat.cast_injective (by
        have hmul := mul_left_cancel₀ (by linarith : 1 - z.im ≠ 0) (heq1.symm.trans heq2)
        linarith : (k.val : ℝ) = k'.val))
      exact hne (he1.trans (hk ▸ he2.symm))
    · have hk : k = k' := Fin.ext (Nat.cast_injective (by
        have hmul := mul_left_cancel₀ (by linarith : 1 + z.im ≠ 0) (heq1.symm.trans heq2)
        linarith : (k.val : ℝ) = k'.val))
      exact hne (he1.trans (hk ▸ he2.symm))
    · have hab : a = b := by
        have hlt1 : a < b + 1 := by exact_mod_cast (by linarith : (a : ℝ) < (b : ℝ) + 1)
        have hlt2 : b < a + 1 := by exact_mod_cast (by linarith : (b : ℝ) < (a : ℝ) + 1)
        omega
      subst hab
      have hk1 : k₁ = k₁' := Fin.ext (h1.trans h1'.symm)
      have hk2 : k₂ = k₂' := Fin.ext (h2.trans h2'.symm)
      exact hne (he1.trans (hk1 ▸ hk2 ▸ he2.symm))

/-- Functoriality of `joinK2` with respect to subgraph copies `Copy G H`. -/
def copyJoinK2 {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : Copy G H) :
    Copy (joinK2 G) (joinK2 H) where
  toHom :=
    { toFun := Sum.map id f
      map_rel' := by
        rintro (a | u) (b | v) h
        · rw [joinK2_adj_inl] at h; exact joinK2_adj_inl.mpr h
        · exact joinK2_adj_inl_inr H a (f v)
        · exact joinK2_adj_inr_inl H (f u) b
        · rw [joinK2_adj_inr] at h; exact joinK2_adj_inr.mpr (f.toHom.map_adj h) }
  injective' := Function.Injective.sumMap Function.injective_id f.injective

/-- Functoriality of `Iso` across `joinK2`. -/
def isoJoinK2 {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    joinK2 G ≃g joinK2 H where
  toEquiv := Equiv.sumCongr (Equiv.refl (Fin 2)) e.toEquiv
  map_rel_iff' := by
    rintro (a | u) (b | v) <;> simp [e.map_rel_iff]

@[simp]
theorem isoJoinK2_apply_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (a : Fin 2) : isoJoinK2 e (Sum.inl a) = Sum.inl a := by
  simp [isoJoinK2]

@[simp]
theorem isoJoinK2_apply_inr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V) : isoJoinK2 e (Sum.inr u) = Sum.inr (e u) := by
  simp [isoJoinK2]

/-- If `H` embeds as a subgraph copy into `pathGraph m`, then `joinK2 H` is topologically
planar. -/
theorem isTopologicallyPlanar_joinK2_of_copy_pathGraph {W : Type*} {H : SimpleGraph W} {m : ℕ}
    (h : Nonempty (Copy H (pathGraph m))) : (joinK2 H).IsTopologicallyPlanar :=
  let ⟨f⟩ := h; (copyJoinK2 f).isTopologicallyPlanar (isTopologicallyPlanar_joinK2_pathGraph m)

private lemma prefix_sum_add_lt {t : ℕ} (n : Fin t → ℕ) (i : Fin t) (k : Fin (n i)) :
    (∑ j ∈ Finset.univ.filter (· < i), n j) + k.val < ∑ j : Fin t, n j := by
  have hle : ∑ j ∈ Insert.insert i (Finset.univ.filter (· < i)), n j ≤ ∑ j : Fin t, n j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
  rw [Finset.sum_insert (by simp)] at hle; omega

private lemma prefix_sum_le_of_lt {t : ℕ} (n : Fin t → ℕ) {i₁ i₂ : Fin t} (hlt : i₁ < i₂) :
    (∑ j ∈ Finset.univ.filter (· < i₁), n j) + n i₁ ≤
      ∑ j ∈ Finset.univ.filter (· < i₂), n j := by
  have hsub : Insert.insert i₁ (Finset.univ.filter (· < i₁)) ⊆ Finset.univ.filter (· < i₂) := by
    intro j hj; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.elim (fun h ↦ h ▸ hlt) (fun h ↦ h.trans hlt)
  have hle : ∑ j ∈ Insert.insert i₁ (Finset.univ.filter (· < i₁)), n j ≤
      ∑ j ∈ Finset.univ.filter (· < i₂), n j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
  rw [Finset.sum_insert (by simp)] at hle; omega

/-- Explicit subgraph copy embedding `disjointPaths n` into `pathGraph (∑ i, n i)` by placing the
components consecutively via prefix sums. -/
def copyDisjointPathsPathGraph {t : ℕ} (n : Fin t → ℕ) :
    Copy (disjointPaths n) (pathGraph (∑ i, n i)) where
  toHom :=
    { toFun := fun p ↦
        ⟨(∑ j ∈ Finset.univ.filter (· < p.1), n j) + p.2.val, prefix_sum_add_lt n p.1 p.2⟩
      map_rel' := by
        rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ hadj
        obtain ⟨heq, hpath⟩ := disjointPaths_adj.mp hadj
        dsimp only at heq; subst heq
        rw [pathGraph_adj] at hpath ⊢; dsimp only at hpath ⊢; omega }
  injective' := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ heq
    have hval : (∑ j ∈ Finset.univ.filter (· < i₁), n j) + k₁.val =
        (∑ j ∈ Finset.univ.filter (· < i₂), n j) + k₂.val := Fin.mk.inj heq
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have hle := prefix_sum_le_of_lt n hlt; have := k₁.isLt; omega
    · exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hval)))
    · have hle := prefix_sum_le_of_lt n hgt; have := k₂.isLt; omega

/-- Every finite disjoint union `disjointPaths n` embeds as a `Copy` into
`pathGraph (∑ i, n i)`. -/
theorem nonempty_copy_disjointPaths_pathGraph {t : ℕ} (n : Fin t → ℕ) :
    Nonempty (Copy (disjointPaths n) (pathGraph (∑ i, n i))) :=
  ⟨copyDisjointPathsPathGraph n⟩

/-- The complete join `joinK2 (disjointPaths n)` is topologically planar for any tuple `n`. -/
theorem isTopologicallyPlanar_joinK2_disjointPaths {t : ℕ} (n : Fin t → ℕ) :
    (joinK2 (disjointPaths n)).IsTopologicallyPlanar :=
  isTopologicallyPlanar_joinK2_of_copy_pathGraph (nonempty_copy_disjointPaths_pathGraph n)

/-- The complete join `joinK2 (copyPath t m)` is topologically planar for all `t, m : ℕ`. -/
theorem isTopologicallyPlanar_joinK2_copyPath (t m : ℕ) :
    (joinK2 (copyPath t m)).IsTopologicallyPlanar := by
  rw [copyPath_def]; exact isTopologicallyPlanar_joinK2_disjointPaths (fun _ : Fin t ↦ m)

/-- Disjoint graph sums `H₁ ⊕g H₂` of path-embeddable graphs embed into `pathGraph (m₁ + m₂)`. -/
def copySumPathGraph {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} {m₁ m₂ : ℕ}
    (f₁ : Copy H₁ (pathGraph m₁)) (f₂ : Copy H₂ (pathGraph m₂)) :
    Copy (H₁ ⊕g H₂) (pathGraph (m₁ + m₂)) where
  toHom :=
    { toFun := fun
        | Sum.inl u => ⟨(f₁ u).val, by have := (f₁ u).isLt; omega⟩
        | Sum.inr v => ⟨m₁ + (f₂ v).val, by have := (f₂ v).isLt; omega⟩
      map_rel' := by
        rintro (u₁ | v₁) (u₂ | v₂) h
        · simp only [SimpleGraph.sum_adj] at h
          have h' : (pathGraph m₁).Adj (f₁ u₁) (f₁ u₂) := f₁.toHom.map_adj h
          rw [pathGraph_adj] at h' ⊢; dsimp; omega
        · simp at h
        · simp at h
        · simp only [SimpleGraph.sum_adj] at h
          have h' : (pathGraph m₂).Adj (f₂ v₁) (f₂ v₂) := f₂.toHom.map_adj h
          rw [pathGraph_adj] at h' ⊢; dsimp; omega }
  injective' := by
    rintro (u₁ | v₁) (u₂ | v₂) heq
    · change (⟨(f₁ u₁).val, _⟩ : Fin (m₁ + m₂)) = ⟨(f₁ u₂).val, _⟩ at heq
      exact congrArg Sum.inl (f₁.injective (Fin.ext (Fin.mk.inj heq)))
    · change (⟨(f₁ u₁).val, _⟩ : Fin (m₁ + m₂)) = ⟨m₁ + (f₂ v₂).val, _⟩ at heq
      have hval := Fin.mk.inj heq; have := (f₁ u₁).isLt; omega
    · change (⟨m₁ + (f₂ v₁).val, _⟩ : Fin (m₁ + m₂)) = ⟨(f₁ u₂).val, _⟩ at heq
      have hval := Fin.mk.inj heq; have := (f₁ u₂).isLt; omega
    · change (⟨m₁ + (f₂ v₁).val, _⟩ : Fin (m₁ + m₂)) = ⟨m₁ + (f₂ v₂).val, _⟩ at heq
      have hval := Fin.mk.inj heq
      exact congrArg Sum.inr (f₂.injective (Fin.ext (Nat.add_left_cancel hval)))

/-- The complete bipartite graph $K_{2,m}$ embeds into `joinK2 (pathGraph m)`. -/
def copyCompleteBipartiteFin2JoinK2Path (m : ℕ) :
    Copy (completeBipartiteGraph (Fin 2) (Fin m)) (joinK2 (pathGraph m)) where
  toHom :=
    { toFun := id
      map_rel' := by
        rintro (a | k₁) (b | k₂) h
        · simp at h
        · exact joinK2_adj_inl_inr (pathGraph m) a k₂
        · exact joinK2_adj_inr_inl (pathGraph m) k₁ b
        · simp at h }
  injective' := Function.injective_id

/-- For every `m : ℕ`, $K_{2,m}$ (`completeBipartiteGraph (Fin 2) (Fin m)`) is topologically
planar. -/
theorem isTopologicallyPlanar_completeBipartiteGraph_fin2 (m : ℕ) :
    (completeBipartiteGraph (Fin 2) (Fin m)).IsTopologicallyPlanar :=
  (copyCompleteBipartiteFin2JoinK2Path m).isTopologicallyPlanar
    (isTopologicallyPlanar_joinK2_pathGraph m)

end PlanarJoinPath

/-! ### 2. Characterization of Finite Linear Forests -/

section LinearForestDecomposition

private lemma iso_of_bijective_hom_isAcyclic {U₁ U₂ : Type*} {G₁ : SimpleGraph U₁}
    {G₂ : SimpleGraph U₂} (hconn : G₁.Preconnected) (hacyc : G₂.IsAcyclic)
    (f : G₁ →g G₂) (hbij : Function.Bijective f) :
    Nonempty (G₁ ≃g G₂) := by
  let e := Equiv.ofBijective f hbij
  refine ⟨{ e with map_rel_iff' := fun {a b} ↦ ⟨fun h ↦ ?_, fun h ↦ f.map_adj h⟩ }⟩
  obtain ⟨p, hp⟩ := (hconn a b).exists_isPath
  have heq : (⟨p.map f, hp.map hbij.1⟩ : G₂.Path (e a) (e b)) = SimpleGraph.Path.singleton h :=
    (hacyc.subsingleton_path (e a) (e b)).elim _ _
  have h1 := congrArg (fun q : G₂.Path (e a) (e b) ↦ q.1.length) heq
  change (p.map f).length = (SimpleGraph.Path.singleton h).1.length at h1
  rw [Walk.length_map] at h1
  have hlen : p.length = 1 := h1.trans rfl
  cases p with
  | nil => simp at hlen
  | @cons _ _ _ hadj q => cases q with | nil => exact hadj | cons _ _ => simp at hlen

private lemma exists_iso_pathGraph_of_isTree_degree_le_two {U : Type*} [Fintype U]
    (T : SimpleGraph U) [DecidableRel T.Adj] (hT : T.IsTree) (hdeg : ∀ x : U, T.degree x ≤ 2) :
    Nonempty (T ≃g pathGraph (Fintype.card U)) := by
  classical
  have : Nonempty U := hT.connected.nonempty
  obtain ⟨u, _, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length T
  have hclosed : ∀ {x y : U}, x ∈ p.support → T.Adj x y → y ∈ p.support := by
    intro x y hx hadj
    by_contra hy
    obtain ⟨p₁, p₂, hp₁, hp₂, happ⟩ := hp.mem_support_iff_exists_append.mp hx
    by_cases hn1 : p₁.Nil
    · cases p₁ with
      | nil =>
        have hp' : (Walk.cons hadj.symm p).IsPath := Walk.IsPath.cons hp (by simpa [happ] using hy)
        exact absurd (hmax _ _ _ hp') (by simp)
      | cons _ _ => simp at hn1
    · by_cases hn2 : p₂.Nil
      · cases p₂ with
        | nil => exact absurd (hmax _ _ _ (hp.concat hy hadj)) (by simp)
        | cons _ _ => simp at hn2
      · let w₁ := p₁.penultimate; let w₂ := p₂.snd
        have hnodup : (p₁.support ++ p₂.support.tail).Nodup := by
          rw [← Walk.support_append]; exact happ ▸ hp.support_nodup
        have hw12 : w₁ ≠ w₂ := fun h12 ↦ (List.nodup_append.mp hnodup).2.2
          w₁ (p₁.getVert_mem_support _) w₂ (p₂.snd_mem_tail_support hn2) h12
        have hsub1 : p₁.support ⊆ p.support := happ ▸ Walk.support_subset_support_append_left p₁ p₂
        have hsub2 : p₂.support.tail ⊆ p.support := fun z hz ↦ by
          rw [happ, Walk.support_append]; exact List.mem_append_right _ hz
        have hw1y : w₁ ≠ y := fun h ↦ hy (h ▸ hsub1 (p₁.getVert_mem_support _))
        have hw2y : w₂ ≠ y := fun h ↦ hy (h ▸ hsub2 (p₂.snd_mem_tail_support hn2))
        have hsub : ({w₁, w₂, y} : Finset U) ⊆ T.neighborFinset x := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [T.mem_neighborFinset]
          rcases hz with rfl | rfl | rfl
          · exact (p₁.adj_penultimate hn1).symm
          · exact p₂.adj_snd hn2
          · exact hadj
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hw12, hw1y]), Finset.card_pair hw2y,
          ← SimpleGraph.degree] at hle
        exact absurd (hle.trans (hdeg x)) (by omega)
  have hall : ∀ z : U, z ∈ p.support := by
    intro z
    obtain ⟨q⟩ := hT.connected u z
    have hmem : ∀ {a b : U} (w : T.Walk a b), a ∈ p.support → b ∈ p.support := fun w ha ↦ by
      induction w with
      | nil => exact ha
      | cons hadj _ ih => exact ih (hclosed ha hadj)
    exact hmem q p.start_mem_support
  have hbij : Function.Bijective p.pathGraphHom := by
    refine ⟨hp.pathGraphCopy.injective, fun z ↦ ?_⟩
    obtain ⟨i, hget, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (hall z)
    refine ⟨⟨i, by omega⟩, ?_⟩
    simpa [Walk.pathGraphHom, Walk.pathGraphHomToSubgraph, Walk.support_getElem_eq_getVert]
      using hget
  obtain ⟨e₀⟩ := iso_of_bijective_hom_isAcyclic (preconnected_pathGraph _) hT.isAcyclic
    p.pathGraphHom hbij
  have hcard : p.length + 1 = Fintype.card U := by simpa using Fintype.card_congr e₀.toEquiv
  exact ⟨hcard ▸ e₀.symm⟩

private def isoSigmaSumConnectedComponent {W : Type*} (H : SimpleGraph W) :
    H ≃g SimpleGraph.sigmaSum (fun C : H.ConnectedComponent ↦ C.toSimpleGraph) where
  toFun w := ⟨H.connectedComponentMk w, ⟨w, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv := fun ⟨C, ⟨w, hw⟩⟩ ↦ by cases hw; rfl
  map_rel_iff' := by
    intro u v
    change (SimpleGraph.sigmaSum (fun C : H.ConnectedComponent ↦ C.toSimpleGraph)).Adj
      ⟨H.connectedComponentMk u, ⟨u, rfl⟩⟩ ⟨H.connectedComponentMk v, ⟨v, rfl⟩⟩ ↔ H.Adj u v
    rw [sigmaSum_adj]
    refine ⟨fun ⟨heq, hadj⟩ ↦ ?_, fun h ↦ ⟨ConnectedComponent.sound h.reachable, ?_⟩⟩
    · exact (by rintro _ _ rfl _ _ hadj'; exact hadj' : ∀ {C₁ C₂ : H.ConnectedComponent}
        (hC : C₁ = C₂) (x : C₁) (y : C₂), C₂.toSimpleGraph.Adj (hC ▸ x) y → H.Adj x.1 y.1)
        heq ⟨u, rfl⟩ ⟨v, rfl⟩ hadj
    · exact (by rintro _ _ rfl _ _ hadj'; exact hadj' : ∀ {C₁ C₂ : H.ConnectedComponent}
        (hC : C₁ = C₂) (x : C₁) (y : C₂), H.Adj x.1 y.1 → C₂.toSimpleGraph.Adj (hC ▸ x) y)
        (ConnectedComponent.sound h.reachable) ⟨u, rfl⟩ ⟨v, rfl⟩ h

private def isoSigmaSumReindex {ι₁ ι₂ : Type*} {V : ι₂ → Type*} (e : ι₁ ≃ ι₂)
    (K : ∀ j : ι₂, SimpleGraph (V j)) :
    SimpleGraph.sigmaSum (fun i : ι₁ ↦ K (e i)) ≃g SimpleGraph.sigmaSum K := by
  let eqv : (Σ i : ι₁, V (e i)) ≃ Σ j : ι₂, V j :=
    { toFun := fun p ↦ ⟨e p.1, p.2⟩
      invFun := fun q ↦ ⟨e.symm q.1, cast (congrArg V (e.apply_symm_apply q.1).symm) q.2⟩
      left_inv := fun ⟨i, x⟩ ↦ Sigma.ext (e.symm_apply_apply i) ((cast_heq _ x).trans (by simp))
      right_inv := fun ⟨j, y⟩ ↦ Sigma.ext (e.apply_symm_apply j) ((cast_heq _ y).trans (by simp)) }
  refine { eqv with map_rel_iff' := ?_ }
  rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
  rw [sigmaSum_adj, sigmaSum_adj]
  refine ⟨?_, ?_⟩
  · rintro ⟨he, hadj⟩
    have hii : i₁ = i₂ := e.injective he
    subst hii
    exact ⟨rfl, hadj⟩
  · rintro ⟨he, hadj⟩
    dsimp only [eqv, Equiv.coe_fn_mk] at he hadj ⊢
    subst he
    exact ⟨rfl, hadj⟩

private def isoDisjointPathsOfSigmaSum {t : ℕ} (n : Fin t → ℕ) :
    SimpleGraph.sigmaSum (fun i : Fin t ↦ pathGraph (n i)) ≃g disjointPaths n where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := fun {p q} ↦ by
    rcases p with ⟨i₁, k₁⟩; rcases q with ⟨i₂, k₂⟩
    simp [disjointPaths_adj, sigmaSum_adj]

/-- Every finite acyclic simple graph of maximum degree at most `2` is isomorphic to
`disjointPaths n` for an antitone tuple `n : Fin t → ℕ` of positive path orders summing to
`Fintype.card W`. -/
theorem exists_iso_disjointPaths_of_isAcyclic_degree_le_two {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hacyc : H.IsAcyclic)
    (hdeg : ∀ w : W, H.degree w ≤ 2) :
    ∃ (t : ℕ) (n : Fin t → ℕ) (_ : H ≃g disjointPaths n),
      Antitone n ∧ (∀ i : Fin t, 1 ≤ n i) ∧ ∑ i : Fin t, n i = Fintype.card W := by
  classical
  let t := Fintype.card H.ConnectedComponent
  let ec : Fin t ≃ H.ConnectedComponent := (Fintype.equivFin H.ConnectedComponent).symm
  let m : Fin t → ℕ := fun i ↦ Fintype.card (ec i)
  let σ : Equiv.Perm (Fin t) := Tuple.sortDesc m
  let n : Fin t → ℕ := m ∘ σ
  have hanti : Antitone n := Tuple.antitone_sortDesc m
  have hpos : ∀ i : Fin t, 1 ≤ n i := fun i ↦ by
    have : Nonempty (ec (σ i)) := (ec (σ i)).connected_toSimpleGraph.nonempty
    exact Fintype.card_pos
  have hiso_comp : ∀ i : Fin t, Nonempty ((ec (σ i)).toSimpleGraph ≃g pathGraph (n i)) := fun i ↦ by
    let C := ec (σ i)
    have hdegC : ∀ x : C, C.toSimpleGraph.degree x ≤ 2 := fun x ↦ by
      have hsub : (C.toSimpleGraph.neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
          H.neighborFinset x.1 := by
        intro z hz; rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
        exact (H.mem_neighborFinset x.1 y.1).mpr ((C.toSimpleGraph.mem_neighborFinset x y).mp hy)
      exact ((Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)).trans (hdeg x.1)
    exact exists_iso_pathGraph_of_isTree_degree_le_two C.toSimpleGraph
      (hacyc.isTree_connectedComponent C) hdegC
  let eTotal : H ≃g disjointPaths n :=
    (isoSigmaSumConnectedComponent H).trans <|
      (isoSigmaSumReindex (σ.trans ec) (fun C ↦ C.toSimpleGraph)).symm.trans <|
        (Iso.sigmaSumCongr fun i ↦ (hiso_comp i).some).trans (isoDisjointPathsOfSigmaSum n)
  have hcard : ∑ i : Fin t, n i = Fintype.card W := by
    simpa [Fintype.card_sigma] using Fintype.card_congr eTotal.toEquiv.symm
  exact ⟨t, n, eTotal, hanti, hpos, hcard⟩

private def induceComplVertexMap {V : Type*} [DecidableEq V] (u' u'' v : V) :
    Fin 2 ⊕ ↥({u', u''}ᶜ : Set V) :=
  if hv1 : v = u' then Sum.inl 0
  else if hv2 : v = u'' then Sum.inl 1
  else Sum.inr ⟨v, by simp [hv1, hv2]⟩

private def induceComplEquiv {V : Type*} [DecidableEq V] {u' u'' : V} (hu : u' ≠ u'') :
    V ≃ Fin 2 ⊕ ↥({u', u''}ᶜ : Set V) where
  toFun := induceComplVertexMap u' u''
  invFun := fun | Sum.inl 0 => u' | Sum.inl 1 => u'' | Sum.inr w => w.1
  left_inv v := by
    dsimp [induceComplVertexMap]
    split_ifs with hv1 hv2
    · exact hv1.symm
    · exact hv2.symm
    · rfl
  right_inv := by
    rintro (a | ⟨w, hw⟩)
    · rcases fin2_cases a with rfl | rfl
      · simp [induceComplVertexMap]
      · simp [induceComplVertexMap, hu.symm]
    · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
      simp [induceComplVertexMap, hw.1, hw.2]

private lemma induceComplEquiv_symm_inl_zero {V : Type*} [DecidableEq V] {u' u'' : V}
    (hu : u' ≠ u'') : (induceComplEquiv hu).symm (Sum.inl 0) = u' := rfl

private lemma induceComplEquiv_symm_inl_one {V : Type*} [DecidableEq V] {u' u'' : V}
    (hu : u' ≠ u'') : (induceComplEquiv hu).symm (Sum.inl 1) = u'' := rfl

private lemma induceComplEquiv_symm_inr {V : Type*} [DecidableEq V] {u' u'' : V}
    (hu : u' ≠ u'') (w : ↥({u', u''}ᶜ : Set V)) :
    (induceComplEquiv hu).symm (Sum.inr w) = w.1 := rfl

/-- Canonical subgraph copy embedding any graph `G` with two distinct vertices `u' ≠ u''` into
`joinK2 (G.induce ({u', u''}ᶜ))`. -/
def copyJoinK2InduceCompl {V : Type*} [DecidableEq V] (G : SimpleGraph V) {u' u'' : V}
    (hu : u' ≠ u'') : Copy G (joinK2 (G.induce ({u', u''}ᶜ : Set V))) where
  toHom :=
    { toFun := induceComplEquiv hu
      map_rel' := by
        intro a b hadj
        have hrel := ((induceComplEquiv hu).symm_apply_apply a).symm ▸
          ((induceComplEquiv hu).symm_apply_apply b).symm ▸ hadj
        rcases h1 : induceComplEquiv hu a with x | ⟨va, hva⟩ <;>
          rcases h2 : induceComplEquiv hu b with y | ⟨vb, hvb⟩
        · have hx : x ≠ y := fun hxy ↦ hadj.ne ((induceComplEquiv hu).injective
            (h1.trans (hxy ▸ h2.symm)))
          exact joinK2_adj_inl.mpr hx
        · exact joinK2_adj_inl_inr (G.induce ({u', u''}ᶜ : Set V)) x ⟨vb, hvb⟩
        · exact joinK2_adj_inr_inl (G.induce ({u', u''}ᶜ : Set V)) ⟨va, hva⟩ y
        · rw [h1, h2] at hrel; exact joinK2_adj_inr.mpr hrel }
  injective' := (induceComplEquiv hu).injective

/-- If `u'` and `u''` are adjacent in `G` and dominate every remaining vertex, then `G` is
isomorphic to `joinK2 (G.induce ({u', u''}ᶜ))`. -/
def isoJoinK2InduceCompl {V : Type*} [DecidableEq V] (G : SimpleGraph V) {u' u'' : V}
    (hadj : G.Adj u' u'') (hdom : ∀ v : V, v ≠ u' → v ≠ u'' → G.Adj u' v ∧ G.Adj u'' v) :
    G ≃g joinK2 (G.induce ({u', u''}ᶜ : Set V)) where
  toEquiv := induceComplEquiv hadj.ne
  map_rel_iff' := by
    intro a b
    have hdom' : ∀ w : ↥({u', u''}ᶜ : Set V), G.Adj u' w.1 ∧ G.Adj u'' w.1 := fun ⟨w, hw⟩ ↦ by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
      exact hdom w hw.1 hw.2
    suffices ∀ x y : Fin 2 ⊕ ↥({u', u''}ᶜ : Set V),
        (joinK2 (G.induce ({u', u''}ᶜ : Set V))).Adj x y ↔
          G.Adj ((induceComplEquiv hadj.ne).symm x) ((induceComplEquiv hadj.ne).symm y) by
      simpa using this (induceComplEquiv hadj.ne a) (induceComplEquiv hadj.ne b)
    rintro (x | ⟨wa, hwa⟩) (y | ⟨wb, hwb⟩)
    · rcases fin2_cases x with rfl | rfl <;> rcases fin2_cases y with rfl | rfl <;>
        simp [induceComplEquiv_symm_inl_zero, induceComplEquiv_symm_inl_one, hadj, hadj.symm]
    · rcases fin2_cases x with rfl | rfl <;>
        simp [induceComplEquiv_symm_inl_zero, induceComplEquiv_symm_inl_one,
          induceComplEquiv_symm_inr, (hdom' ⟨wb, hwb⟩).1, (hdom' ⟨wb, hwb⟩).2]
    · rcases fin2_cases y with rfl | rfl <;>
        simp [induceComplEquiv_symm_inl_zero, induceComplEquiv_symm_inl_one,
          induceComplEquiv_symm_inr, (hdom' ⟨wa, hwa⟩).1.symm, (hdom' ⟨wa, hwa⟩).2.symm]
    · simp [induceComplEquiv_symm_inr]

@[simp]
theorem isoJoinK2InduceCompl_apply_left {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {u' u'' : V} (hadj : G.Adj u' u'')
    (hdom : ∀ v : V, v ≠ u' → v ≠ u'' → G.Adj u' v ∧ G.Adj u'' v) :
    isoJoinK2InduceCompl G hadj hdom u' = Sum.inl 0 := by
  simp [isoJoinK2InduceCompl, induceComplEquiv, induceComplVertexMap]

@[simp]
theorem isoJoinK2InduceCompl_apply_right {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {u' u'' : V} (hadj : G.Adj u' u'')
    (hdom : ∀ v : V, v ≠ u' → v ≠ u'' → G.Adj u' v ∧ G.Adj u'' v) :
    isoJoinK2InduceCompl G hadj hdom u'' = Sum.inl 1 := by
  simp [isoJoinK2InduceCompl, induceComplEquiv, induceComplVertexMap, hadj.ne.symm]

/-- Any finite graph `G` possessing two distinct vertices `u' ≠ u''` whose complement induces an
acyclic subgraph of maximum degree at most `2` is topologically planar. -/
theorem isTopologicallyPlanar_of_le_joinK2_acyclic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u' u'' : V} (hu : u' ≠ u'')
    (hacyc : (G.induce ({u', u''}ᶜ : Set V)).IsAcyclic)
    (hdeg : ∀ x : ↥({u', u''}ᶜ : Set V), (G.induce ({u', u''}ᶜ : Set V)).degree x ≤ 2) :
    G.IsTopologicallyPlanar := by
  obtain ⟨_, n, e, _, _, _⟩ :=
    exists_iso_disjointPaths_of_isAcyclic_degree_le_two (G.induce ({u', u''}ᶜ : Set V)) hacyc hdeg
  exact ((copyJoinK2 e.toCopy).comp (copyJoinK2InduceCompl G hu)).isTopologicallyPlanar
    (isTopologicallyPlanar_joinK2_disjointPaths n)

end LinearForestDecomposition

end Papers.arxiv_2601_00621
