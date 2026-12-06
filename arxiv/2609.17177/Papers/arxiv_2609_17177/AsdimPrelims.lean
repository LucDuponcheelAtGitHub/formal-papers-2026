module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijun Wang, "Finite Borel asymptotic
   dimension of bounded-to-one commutative monoid actions", arXiv:2609.17177,
   https://arxiv.org/abs/2609.17177. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17177.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries on Asymptotic Dimension and Quasi-Isometry Invariance

This module formalizes Section 2 (`Preliminaries`) of Ruijun Wang,
*Finite Borel asymptotic dimension of bounded-to-one commutative monoid actions*
(`arXiv:2609.17177`):

1. **Partition definition and colored covers (`lem:colored`)**:
   `HasPartitionAsdimLE`, `HasColoredSComponentsLE`, and `HasColoredSDisjointCoversLE`, their
   three-way equivalence (`lem_colored`), and equivalence with `CoarseSpace.HasAsymptoticDimLE`
   for `CoarseSpace.ofPseudoEMetricSpace` (`hasAsymptoticDimLE_iff_hasPartitionAsdimLE`).
2. **Quasi-isometry invariance (`lem:qi`)**:
   Direct proof of quasi-isometry invariance for pseudo-extended metric spaces with parameters
   $a \ge 1$, $b \ge 0$, $R \ge 0$ (`IsQuasiIsometricEmbedding.hasAsymptoticDimLE_of_le`,
   `IsQuasiIsometric.hasAsymptoticDimLE_iff`, `IsQuasiIsometry.hasAsymptoticDimLE_iff`,
   `IsQuasiIsometric.asymptoticDim_eq`, `lem_qi`, `lem_qi_hasAsymptoticDimLE_iff`).
3. **Finite union theorem (`lem:finite-union`)**:
   Binary union theorem via `(2 * D + 3 * s)`-disjoint enlargement
   (`hasAsymptoticDimLESet_union_of_enat`) and finite indexed union theorem
   (`hasAsymptoticDimLESet_iUnion_finset_of_enat`, `lem_finite_union`).
-/

@[expose] public section

namespace Papers.arxiv_2609_17177

open Function Set
open scoped ENNReal NNReal SetRel

section PartitionsAndColoredCovers

/-- **Partition definition of asymptotic dimension** (Definition 2.1): a pseudo-extended metric
space `X` has `HasPartitionAsdimLE n` if for every integer `s ≥ 1`, there exist a uniform
diameter bound `D : ℕ` and a pairwise disjoint partition `P : Set (Set X)` of `X` whose parts
have diameter at most `D`, such that every closed `s`-ball meets at most `n + 1` parts of `P`. -/
def HasPartitionAsdimLE (n : ℕ) {X : Type*} [PseudoEMetricSpace X] : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∃ (D : ℕ) (P : Set (Set X)),
    Pairwise (Disjoint on (Subtype.val : P → Set X)) ∧
    (⋃ U ∈ P, U) = Set.univ ∧
    (∀ U ∈ P, ∀ x ∈ U, ∀ y ∈ U, edist x y ≤ (D : ℝ≥0∞)) ∧
    ∀ x : X, {U ∈ P | ({y : X | edist x y ≤ (s : ℝ≥0∞)} ∩ U).Nonempty}.encard ≤ n + 1

/-- Two points `x, y ∈ U` are **`s`-chain connected in `U`** (`IsSChainConnected s U x y`) if
there exists a finite sequence of points in `U` from `x` to `y` with successive distances at
most `s`. -/
def IsSChainConnected {X : Type*} [PseudoEMetricSpace X] (s : ℕ) (U : Set X) (x y : X) : Prop :=
  x ∈ U ∧ y ∈ U ∧
    Relation.ReflTransGen (fun a b : X ↦ a ∈ U ∧ b ∈ U ∧ edist a b ≤ (s : ℝ≥0∞)) x y

/-- The **`s`-component** of `x` in `U` (`sComponent s U x`) consists of all points `y ∈ U` that
can be joined to `x` by an `s`-chain inside `U`. -/
def sComponent {X : Type*} [PseudoEMetricSpace X] (s : ℕ) (U : Set X) (x : X) : Set X :=
  {y : X | IsSChainConnected s U x y}

private lemma isSChainConnected_self {X : Type*} [PseudoEMetricSpace X] {s : ℕ} {U : Set X}
    {x : X} (hx : x ∈ U) : IsSChainConnected s U x x :=
  ⟨hx, hx, Relation.ReflTransGen.refl⟩

private lemma isSChainConnected_symm {X : Type*} [PseudoEMetricSpace X] {s : ℕ} {U : Set X}
    {x y : X} (h : IsSChainConnected s U x y) : IsSChainConnected s U y x := by
  rcases h with ⟨hx, hy, hchain⟩
  refine ⟨hy, hx, ?_⟩
  clear hy
  induction hchain with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, edist_comm a b ▸ hstep.2.2⟩ ih

private lemma isSChainConnected_trans {X : Type*} [PseudoEMetricSpace X] {s : ℕ} {U : Set X}
    {x y z : X} (hxy : IsSChainConnected s U x y) (hyz : IsSChainConnected s U y z) :
    IsSChainConnected s U x z :=
  ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩

private lemma isSChainConnected_of_edist_le {X : Type*} [PseudoEMetricSpace X] {s : ℕ}
    {U : Set X} {x y : X} (hx : x ∈ U) (hy : y ∈ U) (hxy : edist x y ≤ (s : ℝ≥0∞)) :
    IsSChainConnected s U x y :=
  ⟨hx, hy, Relation.ReflTransGen.single ⟨hx, hy, hxy⟩⟩

private lemma isSChainConnected_mono_set {X : Type*} [PseudoEMetricSpace X] {s : ℕ}
    {U V : Set X} (hUV : U ⊆ V) {x y : X} (h : IsSChainConnected s U x y) :
    IsSChainConnected s V x y := by
  rcases h with ⟨hx, hy, hchain⟩
  refine ⟨hUV hx, hUV hy, ?_⟩
  clear hy
  induction hchain with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b _ hstep ih =>
    exact Relation.ReflTransGen.tail ih ⟨hUV hstep.1, hUV hstep.2.1, hstep.2.2⟩

private lemma sComponent_eq_of_mem {X : Type*} [PseudoEMetricSpace X] {s : ℕ} {U : Set X}
    {x y : X} (hy : y ∈ sComponent s U x) : sComponent s U x = sComponent s U y := by
  ext z
  exact ⟨fun hz ↦ isSChainConnected_trans (isSChainConnected_symm hy) hz,
    fun hz ↦ isSChainConnected_trans hy hz⟩

/-- **Colored `s`-component condition** (Lemma 2.2 (ii)): for every integer `s ≥ 1`, there exist a
diameter bound `D : ℕ` and `n + 1` covering sets `U : Fin (n + 1) → Set X` whose `s`-chain
components all have diameter at most `D`. -/
def HasColoredSComponentsLE (n : ℕ) {X : Type*} [PseudoEMetricSpace X] : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∃ (D : ℕ) (U : Fin (n + 1) → Set X),
    (⋃ i : Fin (n + 1), U i) = Set.univ ∧
    ∀ (i : Fin (n + 1)) (x : X), x ∈ U i →
      ∀ y ∈ sComponent s (U i) x, ∀ z ∈ sComponent s (U i) x, edist y z ≤ (D : ℝ≥0∞)

/-- **Colored `s`-disjoint cover condition** (Lemma 2.2 (iii)): for every integer `s ≥ 1`, there
exist a diameter bound `D : ℕ` and `n + 1` families `𝒞 : Fin (n + 1) → Set (Set X)` covering `X`
such that all members have diameter at most `D` and distinct members within the same family are at
pairwise distance strictly greater than `s`. -/
def HasColoredSDisjointCoversLE (n : ℕ) {X : Type*} [PseudoEMetricSpace X] : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∃ (D : ℕ) (𝒞 : Fin (n + 1) → Set (Set X)),
    (⋃ (i : Fin (n + 1)) (U ∈ 𝒞 i), U) = Set.univ ∧
    (∀ (i : Fin (n + 1)), ∀ U ∈ 𝒞 i, ∀ x ∈ U, ∀ y ∈ U, edist x y ≤ (D : ℝ≥0∞)) ∧
    (∀ (i : Fin (n + 1)), ∀ U ∈ 𝒞 i, ∀ V ∈ 𝒞 i, U ≠ V →
      ∀ x ∈ U, ∀ y ∈ V, (s : ℝ≥0∞) < edist x y)

private lemma hasColoredSDisjointCoversLE_of_hasColoredSComponentsLE {n : ℕ} {X : Type*}
    [PseudoEMetricSpace X] (h : HasColoredSComponentsLE n (X := X)) :
    HasColoredSDisjointCoversLE n (X := X) := by
  intro s hs
  obtain ⟨D, U, hCov, hDiam⟩ := h s hs
  refine ⟨D, fun i ↦ (sComponent s (U i)) '' U i, ?_, ?_, ?_⟩
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    rcases mem_iUnion.mp (hCov ▸ mem_univ x) with ⟨i, hxi⟩
    exact ⟨i, sComponent s (U i) x, ⟨x, hxi, rfl⟩, isSChainConnected_self hxi⟩
  · rintro i _ ⟨x₀, hx₀, rfl⟩ y hy z hz
    exact hDiam i x₀ hx₀ y hy z hz
  · rintro i _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hne y₁ hy₁ y₂ hy₂
    refine lt_of_not_ge fun hle ↦ hne (sComponent_eq_of_mem ?_)
    exact isSChainConnected_trans
      (isSChainConnected_trans hy₁ (isSChainConnected_of_edist_le hy₁.2.1 hy₂.2.1 hle))
      (isSChainConnected_symm hy₂)

private lemma hasColoredSComponentsLE_of_hasColoredSDisjointCoversLE {n : ℕ} {X : Type*}
    [PseudoEMetricSpace X] (h : HasColoredSDisjointCoversLE n (X := X)) :
    HasColoredSComponentsLE n (X := X) := by
  intro s hs
  obtain ⟨D, 𝒞, hCov, hDiam, hSep⟩ := h s hs
  let U : Fin (n + 1) → Set X := fun i ↦ ⋃ C ∈ 𝒞 i, C
  have hmem : ∀ (i : Fin (n + 1)) {a b : X}, IsSChainConnected s (U i) a b →
      ∃ C ∈ 𝒞 i, a ∈ C ∧ b ∈ C := by
    intro i a b hab
    rcases hab with ⟨ha, -, hchain⟩
    induction hchain with
    | refl =>
      rcases mem_iUnion₂.mp ha with ⟨C, hCi, haC⟩
      exact ⟨C, hCi, haC, haC⟩
    | @tail u v _ hstep ih =>
      rcases ih with ⟨C, hCi, haC, huC⟩
      rcases mem_iUnion₂.mp hstep.2.1 with ⟨C', hC'i, hvC'⟩
      by_cases hCC' : C = C'
      · exact ⟨C, hCi, haC, hCC' ▸ hvC'⟩
      · exact absurd hstep.2.2 (not_le_of_gt (hSep i C hCi C' hC'i hCC' u huC v hvC'))
  refine ⟨D, U, by simpa only [U] using hCov, fun i x _ y hy z hz ↦ ?_⟩
  obtain ⟨C, hCi, hxC, hyC⟩ := hmem i hy
  obtain ⟨C', hC'i, hxC', hzC'⟩ := hmem i hz
  by_cases hCC' : C = C'
  · exact hDiam i C hCi y hyC z (hCC' ▸ hzC')
  · exact absurd (by simp : edist x x ≤ (s : ℝ≥0∞))
      (not_le_of_gt (hSep i C hCi C' hC'i hCC' x hxC x hxC'))

private lemma hasPartitionAsdimLE_of_hasColoredSComponentsLE {n : ℕ} {X : Type*}
    [PseudoEMetricSpace X] (h : HasColoredSComponentsLE n (X := X)) :
    HasPartitionAsdimLE n (X := X) := by
  classical
  intro s hs
  obtain ⟨D, U, hCov, hDiam⟩ := h (2 * s) (by omega)
  let V : Fin (n + 1) → Set X := fun i ↦ U i \ ⋃ (j : Fin (n + 1)) (_ : j < i), U j
  have hV_sub : ∀ i, V i ⊆ U i := fun _ ↦ sdiff_subset
  have hV_disj : Pairwise (Disjoint on V) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2 (mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
    · exact hxi.2 (mem_iUnion₂.mpr ⟨j, hgt, hxj.1⟩)
  have hV_cov : ∀ x : X, ∃ i : Fin (n + 1), x ∈ V i := by
    intro x
    have hex : ∃ k : ℕ, ∃ hk : k < n + 1, x ∈ U ⟨k, hk⟩ := by
      rcases mem_iUnion.mp (hCov ▸ mem_univ x) with ⟨i, hxi⟩
      exact ⟨i.1, i.2, hxi⟩
    let k₀ : ℕ := Nat.find hex
    obtain ⟨hk₀, hx₀⟩ := Nat.find_spec hex
    refine ⟨⟨k₀, hk₀⟩, hx₀, ?_⟩
    simp only [mem_iUnion, exists_prop, not_exists, not_and]
    intro j hj hxj
    exact Nat.find_min hex hj ⟨j.2, hxj⟩
  let comp : (Σ i : Fin (n + 1), V i) → Set X := fun p ↦ sComponent (2 * s) (V p.1) p.2.1
  let partFam : Set (Set X) := Set.range comp
  refine ⟨D, partFam, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, ⟨p₁, rfl⟩⟩ ⟨_, ⟨p₂, rfl⟩⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    apply hne
    apply Subtype.ext
    have hz₁V : z ∈ V p₁.1 := hz₁.2.1
    have hz₂V : z ∈ V p₂.1 := hz₂.2.1
    have hi : p₁.1 = p₂.1 := by
      by_contra hij
      exact Set.disjoint_left.mp (hV_disj hij) hz₁V hz₂V
    rcases p₁ with ⟨i₁, x₁, hx₁⟩
    rcases p₂ with ⟨i₂, x₂, hx₂⟩
    dsimp only at hi
    subst hi
    exact (sComponent_eq_of_mem hz₁).trans (sComponent_eq_of_mem hz₂).symm
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true, partFam]
    obtain ⟨i, hxi⟩ := hV_cov x
    exact ⟨comp ⟨i, x, hxi⟩, ⟨⟨i, x, hxi⟩, rfl⟩, isSChainConnected_self hxi⟩
  · rintro _ ⟨p, rfl⟩ y hy z hz
    exact hDiam p.1 p.2.1 (hV_sub p.1 p.2.2) y
      (isSChainConnected_mono_set (hV_sub p.1) hy) z
      (isSChainConnected_mono_set (hV_sub p.1) hz)
  · intro x
    let S : Set partFam :=
      {P : partFam | ({y : X | edist x y ≤ (s : ℝ≥0∞)} ∩ (P : Set X)).Nonempty}
    let colorOf : partFam → Fin (n + 1) := fun P ↦ (Classical.choose P.2).1
    have hinj : Set.InjOn colorOf S := by
      intro P₁ hP₁ P₂ hP₂ hc
      have hz₁_eq : comp ⟨colorOf P₁, (Classical.choose P₁.2).2⟩ = P₁.1 :=
        Classical.choose_spec P₁.2
      have hz₂_eq : comp ⟨colorOf P₂, (Classical.choose P₂.2).2⟩ = P₂.1 :=
        Classical.choose_spec P₂.2
      rcases hP₁ with ⟨y₁, hy₁_ball, hy₁P⟩
      rcases hP₂ with ⟨y₂, hy₂_ball, hy₂P⟩
      rw [← hz₁_eq] at hy₁P
      rw [← hz₂_eq] at hy₂P
      have hy₂P' : y₂ ∈ sComponent (2 * s) (V (colorOf P₁)) (Classical.choose P₂.2).2 :=
        hc.symm ▸ hy₂P
      have hd12 : edist y₁ y₂ ≤ ((2 * s : ℕ) : ℝ≥0∞) := by
        calc edist y₁ y₂
            ≤ edist y₁ x + edist x y₂ := edist_triangle _ _ _
          _ ≤ (s : ℝ≥0∞) + (s : ℝ≥0∞) :=
              add_le_add (edist_comm y₁ x ▸ hy₁_ball) hy₂_ball
          _ = ((2 * s : ℕ) : ℝ≥0∞) := by push_cast; ring
      have hconn : IsSChainConnected (2 * s) (V (colorOf P₁)) y₁ y₂ :=
        isSChainConnected_of_edist_le hy₁P.2.1 hy₂P'.2.1 hd12
      apply Subtype.ext
      calc (P₁ : Set X)
          = comp ⟨colorOf P₁, (Classical.choose P₁.2).2⟩ := hz₁_eq.symm
        _ = sComponent (2 * s) (V (colorOf P₁)) y₁ := sComponent_eq_of_mem hy₁P
        _ = sComponent (2 * s) (V (colorOf P₁)) y₂ := sComponent_eq_of_mem hconn
        _ = sComponent (2 * s) (V (colorOf P₂)) y₂ := by rw [hc]
        _ = comp ⟨colorOf P₂, (Classical.choose P₂.2).2⟩ := (sComponent_eq_of_mem hy₂P).symm
        _ = (P₂ : Set X) := hz₂_eq
    have himg : (Subtype.val : partFam → Set X) '' S =
        {U ∈ partFam | ({y : X | edist x y ≤ (s : ℝ≥0∞)} ∩ U).Nonempty} := by
      ext U
      simp only [mem_image, S, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨hU, hne⟩ ↦ ⟨hU, hne⟩, fun ⟨hU, hne⟩ ↦ ⟨hU, hne⟩⟩
    calc {U ∈ partFam | ({y : X | edist x y ≤ (s : ℝ≥0∞)} ∩ U).Nonempty}.encard
        = ((Subtype.val : partFam → Set X) '' S).encard := by rw [himg]
      _ = S.encard := Subtype.val_injective.encard_image S
      _ = (colorOf '' S).encard := hinj.encard_image.symm
      _ ≤ (Set.univ : Set (Fin (n + 1))).encard := Set.encard_mono (subset_univ _)
      _ = n + 1 := by
          rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]; rfl

private lemma hasColoredSComponentsLE_of_hasPartitionAsdimLE {n : ℕ} {X : Type*}
    [PseudoEMetricSpace X] (h : HasPartitionAsdimLE n (X := X)) :
    HasColoredSComponentsLE n (X := X) := by
  classical
  intro s hs
  obtain ⟨L, partFam, _, hCov, hDiam, hMult⟩ := h ((n + 1) * s) (Nat.mul_pos (Nat.succ_pos n) hs)
  have hexP : ∀ x : X, ∃ P : partFam, x ∈ (P : Set X) := by
    intro x
    rcases mem_iUnion₂.mp (hCov ▸ mem_univ x) with ⟨U, hUP, hxU⟩
    exact ⟨⟨U, hUP⟩, hxU⟩
  let part : X → partFam := fun x ↦ Classical.choose (hexP x)
  have hpart_mem : ∀ x : X, x ∈ (part x : Set X) := fun x ↦ Classical.choose_spec (hexP x)
  let rep : {P : partFam // (P : Set X).Nonempty} → X := fun P ↦ Classical.choose P.2
  let f : X → X := fun x ↦ rep ⟨part x, ⟨x, hpart_mem x⟩⟩
  have hf_mem : ∀ x : X, f x ∈ (part x : Set X) :=
    fun x ↦ Classical.choose_spec (show (part x : Set X).Nonempty from ⟨x, hpart_mem x⟩)
  have hf_close : ∀ x : X, edist x (f x) ≤ (L : ℝ≥0∞) :=
    fun x ↦ hDiam (part x).1 (part x).2 x (hpart_mem x) (f x) (hf_mem x)
  let imgBall : X → ℕ → Set X := fun x k ↦
    f '' {y : X | edist x y ≤ (((k * s : ℕ) : ℝ≥0∞))}
  have himg_self : ∀ (x : X) (k : ℕ), f x ∈ imgBall x k := fun x k ↦ ⟨x, by simp⟩
  have himg_mono : ∀ (x : X) {k₁ k₂ : ℕ}, k₁ ≤ k₂ → imgBall x k₁ ⊆ imgBall x k₂ := by
    intro x k₁ k₂ hk _ hz
    rcases hz with ⟨y, hy, rfl⟩
    refine ⟨y, ?_, rfl⟩
    exact (mem_ofPred_eq.mp hy).trans (Nat.cast_le.mpr (Nat.mul_le_mul_right s hk))
  have himg_fin : ∀ x : X, (imgBall x (n + 1)).Finite ∧ (imgBall x (n + 1)).ncard ≤ n + 1 := by
    intro x
    rw [← Set.encard_le_coe_iff_finite_ncard_le]
    let act : Set partFam :=
      {P : partFam | ({y : X | edist x y ≤ (((n + 1) * s : ℕ) : ℝ≥0∞)} ∩ (P : Set X)).Nonempty}
    have hsub : imgBall x (n + 1) ⊆
        (fun P : partFam ↦ if hP : (P : Set X).Nonempty then rep ⟨P, hP⟩ else x) '' act := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨part y, ⟨y, hy, hpart_mem y⟩, ?_⟩
      dsimp only
      split_ifs with hP
      · rfl
      · exact (hP ⟨y, hpart_mem y⟩).elim
    have hact_img : (Subtype.val : partFam → Set X) '' act =
        {U ∈ partFam | ({y : X | edist x y ≤ (((n + 1) * s : ℕ) : ℝ≥0∞)} ∩ U).Nonempty} := by
      ext U
      simp only [mem_image, act, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨hU, hne⟩ ↦ ⟨hU, hne⟩, fun ⟨hU, hne⟩ ↦ ⟨hU, hne⟩⟩
    calc (imgBall x (n + 1)).encard
        ≤ ((fun P : partFam ↦
            if hP : (P : Set X).Nonempty then rep ⟨P, hP⟩ else x) '' act).encard :=
          Set.encard_mono hsub
      _ ≤ act.encard := Set.encard_image_le _ _
      _ = ((Subtype.val : partFam → Set X) '' act).encard :=
          (Subtype.val_injective.encard_image act).symm
      _ = {U ∈ partFam |
            ({y : X | edist x y ≤ (((n + 1) * s : ℕ) : ℝ≥0∞)} ∩ U).Nonempty}.encard := by
          rw [hact_img]
      _ ≤ ((n + 1 : ℕ) : ℕ∞) := hMult x
  let U : Fin (n + 1) → Set X := fun i ↦ {x : X | imgBall x i.1 = imgBall x (i.1 + 1)}
  refine ⟨2 * L + n * s, U, ?_, ?_⟩
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true, U, mem_ofPred_eq]
    by_contra hne
    push Not at hne
    obtain ⟨hfin_top, hcard_top⟩ := himg_fin x
    have hgrow : ∀ k ≤ n + 1, k + 1 ≤ (imgBall x k).ncard := by
      intro k
      induction k with
      | zero =>
        intro _
        exact Nat.succ_le_of_lt ((Set.ncard_pos (hfin_top.subset (himg_mono x (Nat.zero_le _)))).mpr
          ⟨f x, himg_self x 0⟩)
      | succ k ih =>
        intro hk
        have hlt : (imgBall x k).ncard < (imgBall x (k + 1)).ncard :=
          Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr
            ⟨himg_mono x (Nat.le_succ k), hne ⟨k, Nat.lt_of_succ_le hk⟩⟩)
            (hfin_top.subset (himg_mono x hk))
        have ih' := ih (Nat.le_of_succ_le hk)
        omega
    have hcontra := hgrow (n + 1) le_rfl
    omega
  · intro i x _ y hy z hz
    have hstep : ∀ {a b : X}, a ∈ U i → b ∈ U i → edist a b ≤ (s : ℝ≥0∞) →
        imgBall a i.1 = imgBall b i.1 := by
      intro a b ha hb hab
      have hba_sub : imgBall b i.1 ⊆ imgBall a i.1 := by
        rw [ha]
        rintro _ ⟨w, hw, rfl⟩
        refine ⟨w, ?_, rfl⟩
        calc edist a w
            ≤ edist a b + edist b w := edist_triangle _ _ _
          _ ≤ (s : ℝ≥0∞) + ((i.1 * s : ℕ) : ℝ≥0∞) := add_le_add hab hw
          _ = (((i.1 + 1) * s : ℕ) : ℝ≥0∞) := by push_cast; ring
      have hab_sub : imgBall a i.1 ⊆ imgBall b i.1 := by
        rw [hb]
        rintro _ ⟨w, hw, rfl⟩
        refine ⟨w, ?_, rfl⟩
        calc edist b w
            ≤ edist b a + edist a w := edist_triangle _ _ _
          _ ≤ (s : ℝ≥0∞) + ((i.1 * s : ℕ) : ℝ≥0∞) :=
              add_le_add (edist_comm b a ▸ hab) hw
          _ = (((i.1 + 1) * s : ℕ) : ℝ≥0∞) := by push_cast; ring
      exact Subset.antisymm hab_sub hba_sub
    have hprop : ∀ {a b : X}, IsSChainConnected s (U i) a b →
        imgBall a i.1 = imgBall b i.1 := by
      intro a b hab
      rcases hab with ⟨-, -, hchain⟩
      induction hchain with
      | refl => rfl
      | tail hrest hlast ih => exact ih.trans (hstep hlast.1 hlast.2.1 hlast.2.2)
    have heq_img : imgBall y i.1 = imgBall z i.1 :=
      hprop (isSChainConnected_trans (isSChainConnected_symm hy) hz)
    rcases (heq_img ▸ himg_self y i.1) with ⟨w, hw_ball, hfw⟩
    have his : i.1 * s ≤ n * s := Nat.mul_le_mul_right s (Nat.le_of_lt_succ i.2)
    calc edist y z
        ≤ edist y (f y) + edist (f y) z := edist_triangle _ _ _
      _ = edist y (f y) + edist (f w) z := by rw [hfw]
      _ ≤ edist y (f y) + (edist (f w) w + edist w z) :=
          add_le_add le_rfl (edist_triangle _ _ _)
      _ ≤ (L : ℝ≥0∞) + ((L : ℝ≥0∞) + ((i.1 * s : ℕ) : ℝ≥0∞)) :=
          add_le_add (hf_close y)
            (add_le_add (edist_comm (f w) w ▸ hf_close w) (edist_comm w z ▸ hw_ball))
      _ = ((2 * L + i.1 * s : ℕ) : ℝ≥0∞) := by push_cast; ring
      _ ≤ ((2 * L + n * s : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr (Nat.add_le_add_left his _)

/-- **Equivalence of partition and colored-cover characterizations** (Lemma 2.2):
`HasPartitionAsdimLE n`, `HasColoredSComponentsLE n`, and `HasColoredSDisjointCoversLE n` are
pairwise equivalent on every pseudo-extended metric space. -/
theorem lem_colored (n : ℕ) {X : Type*} [PseudoEMetricSpace X] :
    (HasPartitionAsdimLE n (X := X) ↔ HasColoredSComponentsLE n (X := X)) ∧
      (HasColoredSComponentsLE n (X := X) ↔ HasColoredSDisjointCoversLE n (X := X)) :=
  ⟨⟨hasColoredSComponentsLE_of_hasPartitionAsdimLE,
      hasPartitionAsdimLE_of_hasColoredSComponentsLE⟩,
    ⟨hasColoredSDisjointCoversLE_of_hasColoredSComponentsLE,
      hasColoredSComponentsLE_of_hasColoredSDisjointCoversLE⟩⟩

/-- Equivalence between `CoarseSpace.HasAsymptoticDimLE n` for `CoarseSpace.ofPseudoEMetricSpace X`
and the partition definition `HasPartitionAsdimLE n` (Definition 2.1). -/
theorem hasAsymptoticDimLE_iff_hasPartitionAsdimLE (n : ℕ) {X : Type*} [PseudoEMetricSpace X] :
    @CoarseSpace.HasAsymptoticDimLE n X (CoarseSpace.ofPseudoEMetricSpace X) ↔
      HasPartitionAsdimLE n (X := X) := by
  classical
  constructor
  · intro h s hs
    let E : SetRel X X := {p : X × X | edist p.1 p.2 ≤ (s : ℝ≥0∞)}
    have hE : @CoarseSpace.IsControlled X (CoarseSpace.ofPseudoEMetricSpace X) E :=
      CoarseSpace.isControlled_ofPseudoEMetricSpace_iff.mpr
        ⟨(s : ℝ≥0), fun _ (hp : edist _ _ ≤ (s : ℝ≥0∞)) ↦ by
          simpa only [ENNReal.coe_natCast] using hp⟩
    obtain ⟨𝒞, hBdd, hMult, hCov⟩ := h E hE
    rw [@CoarseSpace.isUniformlyBoundedFamily_iff X 𝒞 (CoarseSpace.ofPseudoEMetricSpace X),
      CoarseSpace.isControlled_ofPseudoEMetricSpace_iff] at hBdd
    obtain ⟨R, hR⟩ := hBdd
    let D : ℕ := ⌊(R : ℝ)⌋₊ + 1
    have hRD : (R : ℝ≥0∞) ≤ (D : ℝ≥0∞) := by
      have h1 : (R : ℝ) ≤ (D : ℝ) := by
        simpa only [D, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (R : ℝ)).le
      simpa only [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast] using
        ENNReal.ofReal_le_ofReal h1
    let r : 𝒞 → 𝒞 → Prop := WellOrderingRel
    have hWO : IsWellOrder 𝒞 r := WellOrderingRel.isWellOrder
    let part : 𝒞 → Set X := fun C ↦ (C : Set X) \ ⋃ (C' : 𝒞) (_ : r C' C), (C' : Set X)
    have hpart_sub : ∀ C : 𝒞, part C ⊆ (C : Set X) := fun _ ↦ sdiff_subset
    let partFam : Set (Set X) := Set.range part
    refine ⟨D, partFam, ?_, ?_, ?_, ?_⟩
    · rintro ⟨_, ⟨C₁, rfl⟩⟩ ⟨_, ⟨C₂, rfl⟩⟩ hne
      have hC : C₁ ≠ C₂ := fun hEq ↦ hne (Subtype.ext (congrArg part hEq))
      rw [Function.onFun, Set.disjoint_left]
      intro x hx₁ hx₂
      rcases trichotomous_of r C₁ C₂ with h12 | rfl | h21
      · exact hx₂.2 (mem_iUnion₂.mpr ⟨C₁, h12, hx₁.1⟩)
      · exact hC rfl
      · exact hx₁.2 (mem_iUnion₂.mpr ⟨C₂, h21, hx₂.1⟩)
    · ext x
      simp only [mem_iUnion, mem_univ, iff_true, partFam]
      have hex : {C : 𝒞 | x ∈ (C : Set X)}.Nonempty := by
        rcases mem_iUnion.mp (hCov (mem_univ x)) with ⟨C, hxC⟩
        exact ⟨C, hxC⟩
      let C₀ : 𝒞 := WellFounded.min hWO.wf _ hex
      refine ⟨part C₀, ⟨C₀, rfl⟩, WellFounded.min_mem hWO.wf _ hex, ?_⟩
      simp only [mem_iUnion, exists_prop, not_exists, not_and]
      intro C' hlt hxC'
      exact WellFounded.not_lt_min hWO.wf _ hxC' hlt
    · rintro _ ⟨C, rfl⟩ x hx y hy
      exact (hR (x, y) (mem_iUnion.mpr ⟨C, hpart_sub C hx, hpart_sub C hy⟩)).trans hRD
    · intro x
      let act : Set 𝒞 := {C : 𝒞 | (E.image {x} ∩ (C : Set X)).Nonempty}
      let S : Set partFam :=
        {P : partFam | ({y : X | edist x y ≤ (s : ℝ≥0∞)} ∩ (P : Set X)).Nonempty}
      have himg_S : (Subtype.val : partFam → Set X) '' S =
          {U ∈ partFam | ({y : X | edist x y ≤ (s : ℝ≥0∞)} ∩ U).Nonempty} := by
        ext U
        simp only [mem_image, S, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨hU, hne⟩ ↦ ⟨hU, hne⟩, fun ⟨hU, hne⟩ ↦ ⟨hU, hne⟩⟩
      have hS_sub : (Subtype.val : partFam → Set X) '' S ⊆ part '' act := by
        rintro _ ⟨⟨_, ⟨C, rfl⟩⟩, ⟨y, hy_ball, hy_part⟩, rfl⟩
        refine ⟨C, ⟨y, ?_, hpart_sub C hy_part⟩, rfl⟩
        simpa [E, SetRel.mem_image] using hy_ball
      calc {U ∈ partFam | ({y : X | edist x y ≤ (s : ℝ≥0∞)} ∩ U).Nonempty}.encard
          = ((Subtype.val : partFam → Set X) '' S).encard := by rw [himg_S]
        _ ≤ (part '' act).encard := Set.encard_mono hS_sub
        _ ≤ act.encard := Set.encard_image_le part act
        _ ≤ ((n + 1 : ℕ) : ℕ∞) := hMult x
  · intro h E hE
    rw [CoarseSpace.isControlled_ofPseudoEMetricSpace_iff] at hE
    obtain ⟨R, hR⟩ := hE
    let s : ℕ := ⌊(R : ℝ)⌋₊ + 1
    have hs : 1 ≤ s := Nat.succ_pos _
    have hRs : (R : ℝ≥0∞) ≤ (s : ℝ≥0∞) := by
      have h1 : (R : ℝ) ≤ (s : ℝ) := by
        simpa only [s, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (R : ℝ)).le
      simpa only [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast] using
        ENNReal.ofReal_le_ofReal h1
    obtain ⟨D, partFam, _, hCov, hDiam, hMult⟩ := h s hs
    refine ⟨partFam, ?_, ?_, fun x _ ↦ ?_⟩
    · rw [@CoarseSpace.isUniformlyBoundedFamily_iff X partFam
          (CoarseSpace.ofPseudoEMetricSpace X),
        CoarseSpace.isControlled_ofPseudoEMetricSpace_iff]
      refine ⟨(D : ℝ≥0), ?_⟩
      rintro p hp
      rcases mem_iUnion.mp hp with ⟨P, hxP, hyP⟩
      simpa only [ENNReal.coe_natCast] using hDiam P.1 P.2 p.1 hxP p.2 hyP
    · intro x
      let S : Set partFam := {P : partFam | (E.image {x} ∩ (P : Set X)).Nonempty}
      have himg_sub : (Subtype.val : partFam → Set X) '' S ⊆
          {U ∈ partFam | ({y : X | edist x y ≤ (s : ℝ≥0∞)} ∩ U).Nonempty} := by
        rintro _ ⟨P, ⟨y, hyE, hyP⟩, rfl⟩
        refine ⟨P.2, y, ?_, hyP⟩
        have hxyE : (x, y) ∈ E := by simpa [SetRel.mem_image] using hyE
        exact (hR (x, y) hxyE).trans hRs
      calc S.encard
          = ((Subtype.val : partFam → Set X) '' S).encard :=
              (Subtype.val_injective.encard_image S).symm
        _ ≤ {U ∈ partFam | ({y : X | edist x y ≤ (s : ℝ≥0∞)} ∩ U).Nonempty}.encard :=
            Set.encard_mono himg_sub
        _ ≤ ((n + 1 : ℕ) : ℕ∞) := hMult x
    · rcases mem_iUnion₂.mp (hCov ▸ mem_univ x) with ⟨U, hUP, hxU⟩
      exact mem_iUnion.mpr ⟨⟨U, hUP⟩, hxU⟩

end PartitionsAndColoredCovers

section QuasiIsometryInvariance

private lemma hasPartitionAsdimLE_of_isQuasiIsometricEmbedding {X Y : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {a b : ℝ≥0} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding a b f) {n : ℕ}
    (hY : HasPartitionAsdimLE n (X := Y)) :
    HasPartitionAsdimLE n (X := X) := by
  classical
  rcases hf with ⟨_, hdist⟩
  intro s _
  let s' : ℕ := ⌊(a : ℝ) * (s : ℝ) + (b : ℝ)⌋₊ + 1
  have hs' : 1 ≤ s' := Nat.succ_pos _
  have hle_s' : (a : ℝ≥0∞) * (s : ℝ≥0∞) + (b : ℝ≥0∞) ≤ (s' : ℝ≥0∞) := by
    have hreal : (a : ℝ) * (s : ℝ) + (b : ℝ) ≤ (s' : ℝ) := by
      simpa only [s', Nat.cast_add, Nat.cast_one] using
        (Nat.lt_floor_add_one ((a : ℝ) * (s : ℝ) + (b : ℝ))).le
    have hnn : (a : ℝ≥0) * (s : ℝ≥0) + b ≤ (s' : ℝ≥0) :=
      NNReal.coe_le_coe.mp (by push_cast; exact hreal)
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast] using
      ENNReal.coe_le_coe.mpr hnn
  obtain ⟨D', P', hPart', hCov', hDiam', hMult'⟩ := hY s' hs'
  let D : ℕ := ⌊(a : ℝ) * (D' : ℝ) + (b : ℝ)⌋₊ + 1
  have hle_D : (a : ℝ≥0∞) * (D' : ℝ≥0∞) + (b : ℝ≥0∞) ≤ (D : ℝ≥0∞) := by
    have hreal : (a : ℝ) * (D' : ℝ) + (b : ℝ) ≤ (D : ℝ) := by
      simpa only [D, Nat.cast_add, Nat.cast_one] using
        (Nat.lt_floor_add_one ((a : ℝ) * (D' : ℝ) + (b : ℝ))).le
    have hnn : (a : ℝ≥0) * (D' : ℝ≥0) + b ≤ (D : ℝ≥0) :=
      NNReal.coe_le_coe.mp (by push_cast; exact hreal)
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast] using
      ENNReal.coe_le_coe.mpr hnn
  let P : Set (Set X) := (fun V : Set Y ↦ f ⁻¹' V) '' P'
  refine ⟨D, P, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, ⟨V₁, hV₁, rfl⟩⟩ ⟨_, ⟨V₂, hV₂, rfl⟩⟩ hne
    have hVne : (⟨V₁, hV₁⟩ : P') ≠ ⟨V₂, hV₂⟩ := fun hEq ↦
      hne (Subtype.ext (congrArg (fun V : Set Y ↦ f ⁻¹' V) (congrArg Subtype.val hEq)))
    exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ Set.disjoint_left.mp (hPart' hVne) hx₁ hx₂
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true, P]
    rcases mem_iUnion₂.mp (hCov' ▸ mem_univ (f x)) with ⟨V, hVP', hfxV⟩
    exact ⟨f ⁻¹' V, ⟨V, hVP', rfl⟩, hfxV⟩
  · rintro _ ⟨V, hVP', rfl⟩ x hx y hy
    calc edist x y
        ≤ (a : ℝ≥0∞) * edist (f x) (f y) + (b : ℝ≥0∞) := (hdist x y).2
      _ ≤ (a : ℝ≥0∞) * (D' : ℝ≥0∞) + (b : ℝ≥0∞) :=
          add_le_add (mul_le_mul_of_nonneg_left (hDiam' V hVP' (f x) hx (f y) hy) zero_le) le_rfl
      _ ≤ (D : ℝ≥0∞) := hle_D
  · intro x
    have hsub :
        {U ∈ P | ({y : X | edist x y ≤ (s : ℝ≥0∞)} ∩ U).Nonempty} ⊆
          (fun V : Set Y ↦ f ⁻¹' V) ''
            {V ∈ P' | ({w : Y | edist (f x) w ≤ (s' : ℝ≥0∞)} ∩ V).Nonempty} := by
      rintro _ ⟨⟨V, hVP', rfl⟩, y, hy_ball, hyV⟩
      refine ⟨V, ⟨hVP', f y, ?_, hyV⟩, rfl⟩
      calc edist (f x) (f y)
          ≤ (a : ℝ≥0∞) * edist x y + (b : ℝ≥0∞) := (hdist x y).1
        _ ≤ (a : ℝ≥0∞) * (s : ℝ≥0∞) + (b : ℝ≥0∞) :=
            add_le_add (mul_le_mul_of_nonneg_left hy_ball zero_le) le_rfl
        _ ≤ (s' : ℝ≥0∞) := hle_s'
    calc {U ∈ P | ({y : X | edist x y ≤ (s : ℝ≥0∞)} ∩ U).Nonempty}.encard
        ≤ ((fun V : Set Y ↦ f ⁻¹' V) ''
            {V ∈ P' | ({w : Y | edist (f x) w ≤ (s' : ℝ≥0∞)} ∩ V).Nonempty}).encard :=
          Set.encard_mono hsub
      _ ≤ {V ∈ P' | ({w : Y | edist (f x) w ≤ (s' : ℝ≥0∞)} ∩ V).Nonempty}.encard :=
          Set.encard_image_le _ _
      _ ≤ n + 1 := hMult' (f x)

/-- Pullback of bounded asymptotic dimension along a quasi-isometric embedding. -/
theorem IsQuasiIsometricEmbedding.hasAsymptoticDimLE_of_le {X Y : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {a b : ℝ≥0} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding a b f) {n : ℕ}
    (hY : @CoarseSpace.HasAsymptoticDimLE n Y (CoarseSpace.ofPseudoEMetricSpace Y)) :
    @CoarseSpace.HasAsymptoticDimLE n X (CoarseSpace.ofPseudoEMetricSpace X) :=
  (hasAsymptoticDimLE_iff_hasPartitionAsdimLE n).mpr
    (hasPartitionAsdimLE_of_isQuasiIsometricEmbedding hf
      ((hasAsymptoticDimLE_iff_hasPartitionAsdimLE n).mp hY))

/-- Bounded-dimension form of quasi-isometry invariance for `IsQuasiIsometric`. -/
theorem IsQuasiIsometric.hasAsymptoticDimLE_iff {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] (h : IsQuasiIsometric X Y) {n : ℕ} :
    @CoarseSpace.HasAsymptoticDimLE n X (CoarseSpace.ofPseudoEMetricSpace X) ↔
      @CoarseSpace.HasAsymptoticDimLE n Y (CoarseSpace.ofPseudoEMetricSpace Y) := by
  constructor
  · intro hX
    rcases h.symm with ⟨_, _, _, g, hg, _⟩
    exact hg.hasAsymptoticDimLE_of_le hX
  · intro hY
    rcases h with ⟨_, _, _, f, hf, _⟩
    exact hf.hasAsymptoticDimLE_of_le hY

/-- Bounded-dimension form of quasi-isometry invariance for a witnessed quasi-isometry. -/
theorem IsQuasiIsometry.hasAsymptoticDimLE_iff {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {a b R : ℝ≥0} {f : X → Y} (h : IsQuasiIsometry a b R f) {n : ℕ} :
    @CoarseSpace.HasAsymptoticDimLE n X (CoarseSpace.ofPseudoEMetricSpace X) ↔
      @CoarseSpace.HasAsymptoticDimLE n Y (CoarseSpace.ofPseudoEMetricSpace Y) :=
  IsQuasiIsometric.hasAsymptoticDimLE_iff ⟨a, b, R, f, h⟩

private lemma comap_subtype_ofPseudoEMetricSpace_eq {X : Type*} [PseudoEMetricSpace X]
    (A : Set X) :
    CoarseSpace.comap (Subtype.val : A → X) (CoarseSpace.ofPseudoEMetricSpace X) =
      CoarseSpace.ofPseudoEMetricSpace A := by
  ext E
  rw [CoarseSpace.isControlled_comap_iff, CoarseSpace.isControlled_ofPseudoEMetricSpace_iff,
    CoarseSpace.isControlled_ofPseudoEMetricSpace_iff]
  refine ⟨fun ⟨R, hR⟩ ↦ ⟨R, fun q hq ↦ hR (q.1.1, q.2.1) ⟨q, hq, rfl⟩⟩,
    fun ⟨R, hR⟩ ↦ ⟨R, ?_⟩⟩
  rintro _ ⟨q, hq, rfl⟩
  exact hR q hq

private lemma hasAsymptoticDimLE_subtype_univ_iff {X : Type*} [PseudoEMetricSpace X] (n : ℕ) :
    @CoarseSpace.HasAsymptoticDimLE n (Set.univ : Set X)
        (@Subtype.instCoarseSpace X (CoarseSpace.ofPseudoEMetricSpace X)
          (fun x ↦ x ∈ Set.univ)) ↔
      @CoarseSpace.HasAsymptoticDimLE n X (CoarseSpace.ofPseudoEMetricSpace X) := by
  have heq : (@Subtype.instCoarseSpace X (CoarseSpace.ofPseudoEMetricSpace X)
      fun x ↦ x ∈ (Set.univ : Set X)) = CoarseSpace.ofPseudoEMetricSpace (Set.univ : Set X) :=
    comap_subtype_ofPseudoEMetricSpace_eq Set.univ
  rw [heq]
  have hqi : IsQuasiIsometric (Set.univ : Set X) X :=
    ⟨1, 0, 0, Subtype.val,
      ⟨le_rfl, fun a b ↦ by
        change edist a.1 b.1 ≤ ((1 : ℝ≥0) : ℝ≥0∞) * edist a.1 b.1 + ((0 : ℝ≥0) : ℝ≥0∞) ∧
          edist a.1 b.1 ≤ ((1 : ℝ≥0) : ℝ≥0∞) * edist a.1 b.1 + ((0 : ℝ≥0) : ℝ≥0∞)
        simp⟩,
      fun x ↦ ⟨⟨x, trivial⟩, by simp⟩⟩
  exact hqi.hasAsymptoticDimLE_iff

/-- Equality of asymptotic dimension for quasi-isometric pseudo-extended metric spaces. -/
theorem IsQuasiIsometric.asymptoticDim_eq {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] (h : IsQuasiIsometric X Y) :
    @CoarseSpace.asymptoticDim X (CoarseSpace.ofPseudoEMetricSpace X) =
      @CoarseSpace.asymptoticDim Y (CoarseSpace.ofPseudoEMetricSpace Y) := by
  have hiff_sub : ∀ n : ℕ,
      @CoarseSpace.HasAsymptoticDimLE n (Set.univ : Set X)
          (@Subtype.instCoarseSpace X (CoarseSpace.ofPseudoEMetricSpace X)
            (fun x ↦ x ∈ Set.univ)) ↔
        @CoarseSpace.HasAsymptoticDimLE n (Set.univ : Set Y)
          (@Subtype.instCoarseSpace Y (CoarseSpace.ofPseudoEMetricSpace Y)
            (fun y ↦ y ∈ Set.univ)) :=
    fun n ↦ (hasAsymptoticDimLE_subtype_univ_iff n).trans
      (h.hasAsymptoticDimLE_iff.trans (hasAsymptoticDimLE_subtype_univ_iff n).symm)
  have hiff_set : ∀ n : ℕ,
      @CoarseSpace.HasAsymptoticDimLESet X (CoarseSpace.ofPseudoEMetricSpace X) n Set.univ ↔
        @CoarseSpace.HasAsymptoticDimLESet Y (CoarseSpace.ofPseudoEMetricSpace Y) n Set.univ := by
    intro n
    rw [@CoarseSpace.hasAsymptoticDimLESet_iff_subtype X (CoarseSpace.ofPseudoEMetricSpace X) n
        Set.univ,
      @CoarseSpace.hasAsymptoticDimLESet_iff_subtype Y (CoarseSpace.ofPseudoEMetricSpace Y) n
        Set.univ]
    exact hiff_sub n
  simp only [CoarseSpace.asymptoticDim, CoarseSpace.asymptoticDimSet, hiff_set]

/-- **Quasi-isometry invariance of asymptotic dimension** (`lem:qi`): if two pseudo-extended metric
spaces `X` and `Y` are quasi-isometric (with real parameters `a ≥ 1`, `b ≥ 0`, `R ≥ 0`), then they
have equal asymptotic dimension. -/
theorem lem_qi {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (h : IsQuasiIsometric X Y) :
    @CoarseSpace.asymptoticDim X (CoarseSpace.ofPseudoEMetricSpace X) =
      @CoarseSpace.asymptoticDim Y (CoarseSpace.ofPseudoEMetricSpace Y) :=
  h.asymptoticDim_eq

/-- Bounded-dimension form of quasi-isometry invariance (`lem:qi`): quasi-isometric
pseudo-extended metric spaces satisfy `HasAsymptoticDimLE n` simultaneously for every `n : ℕ`. -/
theorem lem_qi_hasAsymptoticDimLE_iff {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (h : IsQuasiIsometric X Y) {n : ℕ} :
    @CoarseSpace.HasAsymptoticDimLE n X (CoarseSpace.ofPseudoEMetricSpace X) ↔
      @CoarseSpace.HasAsymptoticDimLE n Y (CoarseSpace.ofPseudoEMetricSpace Y) :=
  h.hasAsymptoticDimLE_iff

end QuasiIsometryInvariance

section FiniteUnions

private lemma exists_colored_sDisjoint_cover_of_hasAsymptoticDimLESet {n s : ℕ} {X : Type*}
    [PseudoEMetricSpace X] {A : Set X}
    (hA : @CoarseSpace.HasAsymptoticDimLESet X (CoarseSpace.ofPseudoEMetricSpace X) n A)
    (hs : 1 ≤ s) :
    ∃ (D : ℕ) (𝒰 : Fin (n + 1) → Set (Set X)),
      A ⊆ (⋃ (i : Fin (n + 1)) (U ∈ 𝒰 i), U) ∧
      (∀ (i : Fin (n + 1)), ∀ U ∈ 𝒰 i, U ⊆ A) ∧
      (∀ (i : Fin (n + 1)), ∀ U ∈ 𝒰 i, ∀ x ∈ U, ∀ y ∈ U, edist x y ≤ (D : ℝ≥0∞)) ∧
      (∀ (i : Fin (n + 1)), ∀ U ∈ 𝒰 i, ∀ V ∈ 𝒰 i, U ≠ V →
        ∀ x ∈ U, ∀ y ∈ V, (s : ℝ≥0∞) < edist x y) := by
  have hSub : @CoarseSpace.HasAsymptoticDimLE n A
      (@Subtype.instCoarseSpace X (CoarseSpace.ofPseudoEMetricSpace X) (fun x ↦ x ∈ A)) :=
    (@CoarseSpace.hasAsymptoticDimLESet_iff_subtype X (CoarseSpace.ofPseudoEMetricSpace X) n A).mp
      hA
  have hSub' : @CoarseSpace.HasAsymptoticDimLE n A (CoarseSpace.ofPseudoEMetricSpace A) := by
    have heq : (@Subtype.instCoarseSpace X (CoarseSpace.ofPseudoEMetricSpace X) fun x ↦ x ∈ A) =
        CoarseSpace.ofPseudoEMetricSpace A :=
      comap_subtype_ofPseudoEMetricSpace_eq A
    rwa [heq] at hSub
  have hCol : HasColoredSDisjointCoversLE n (X := A) :=
    (lem_colored n).2.mp ((lem_colored n).1.mp ((hasAsymptoticDimLE_iff_hasPartitionAsdimLE n).mp
      hSub'))
  obtain ⟨D, 𝒞, hCov, hDiam, hSep⟩ := hCol s hs
  refine ⟨D, fun i ↦ (fun S : Set A ↦ (Subtype.val : A → X) '' S) '' 𝒞 i, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_iUnion.mp (hCov ▸ mem_univ (⟨x, hx⟩ : A)) with ⟨i, hxi⟩
    rcases mem_iUnion₂.mp hxi with ⟨S, hSi, hxS⟩
    exact mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr
      ⟨(Subtype.val : A → X) '' S, ⟨S, hSi, rfl⟩, ⟨⟨x, hx⟩, hxS, rfl⟩⟩⟩
  · rintro i _ ⟨S, _, rfl⟩ _ ⟨a, _, rfl⟩
    exact a.2
  · rintro i _ ⟨S, hSi, rfl⟩ _ ⟨⟨x, hxA⟩, hxS, rfl⟩ _ ⟨⟨y, hyA⟩, hyS, rfl⟩
    exact hDiam i S hSi ⟨x, hxA⟩ hxS ⟨y, hyA⟩ hyS
  · rintro i _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩ hne _ ⟨⟨x, hxA⟩, hxS₁, rfl⟩ _
      ⟨⟨y, hyA⟩, hyS₂, rfl⟩
    have hS : S₁ ≠ S₂ := fun hEq ↦ hne (congrArg (Set.image (Subtype.val : A → X)) hEq)
    exact hSep i S₁ hS₁ S₂ hS₂ hS ⟨x, hxA⟩ hxS₁ ⟨y, hyA⟩ hyS₂

/-- **Binary union theorem for asymptotic dimension** (Lemma 2.3): if `A, B : Set X` both have
asymptotic dimension at most `n` in `CoarseSpace.ofPseudoEMetricSpace X`, then so does `A ∪ B`,
proved via `(2 * D + 3 * s)`-disjoint enlargement of colored covers. -/
theorem hasAsymptoticDimLESet_union_of_enat {n : ℕ} {X : Type*} [PseudoEMetricSpace X]
    {A B : Set X}
    (hA : @CoarseSpace.HasAsymptoticDimLESet X (CoarseSpace.ofPseudoEMetricSpace X) n A)
    (hB : @CoarseSpace.HasAsymptoticDimLESet X (CoarseSpace.ofPseudoEMetricSpace X) n B) :
    @CoarseSpace.HasAsymptoticDimLESet X (CoarseSpace.ofPseudoEMetricSpace X) n (A ∪ B) := by
  classical
  refine @CoarseSpace.hasAsymptoticDimLESet_of_forall_hasScaleColoring X
    (CoarseSpace.ofPseudoEMetricSpace X) n (A ∪ B) fun E hE ↦ ?_
  rw [CoarseSpace.isControlled_ofPseudoEMetricSpace_iff] at hE
  obtain ⟨R, hR⟩ := hE
  let s : ℕ := ⌊(R : ℝ)⌋₊ + 1
  have hs : 1 ≤ s := Nat.succ_pos _
  have hRs : (R : ℝ≥0∞) ≤ (s : ℝ≥0∞) := by
    have h1 : (R : ℝ) ≤ (s : ℝ) := by
      simpa only [s, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (R : ℝ)).le
    simpa only [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal h1
  obtain ⟨D, 𝒰, hCovA, _, hDiamA, hSepA⟩ :=
    exists_colored_sDisjoint_cover_of_hasAsymptoticDimLESet hA hs
  obtain ⟨E_bound, 𝒱, hCovB, _, hDiamB, hSepB⟩ :=
    exists_colored_sDisjoint_cover_of_hasAsymptoticDimLESet hB (s := 2 * D + 3 * s) (by omega)
  let close : Fin (n + 1) → Set X → Set X → Prop := fun _ U V ↦
    ∃ u ∈ U, ∃ v ∈ V, edist u v ≤ (s : ℝ≥0∞)
  let enlarge : Fin (n + 1) → Set X → Set X := fun i V ↦
    V ∪ ⋃ (U ∈ 𝒰 i) (_ : close i U V), U
  let unattached : Fin (n + 1) → Set (Set X) := fun i ↦
    {U ∈ 𝒰 i | ¬ ∃ V ∈ 𝒱 i, close i U V}
  let 𝒲 : Fin (n + 1) → Set (Set X) := fun i ↦
    (enlarge i '' 𝒱 i) ∪ unattached i
  have henlarge_near : ∀ (i : Fin (n + 1)) {V : Set X} (_ : V ∈ 𝒱 i) {z : X},
      z ∈ enlarge i V → ∃ v ∈ V, edist z v ≤ ((D + s : ℕ) : ℝ≥0∞) := by
    intro i V _ z hz
    rcases hz with hzV | hzU
    · exact ⟨z, hzV, by simp⟩
    · rcases mem_iUnion₂.mp hzU with ⟨U, hUi, hrest⟩
      rcases mem_iUnion.mp hrest with ⟨⟨u, huU, v, hvV, huv⟩, hzU'⟩
      refine ⟨v, hvV, ?_⟩
      calc edist z v
          ≤ edist z u + edist u v := edist_triangle _ _ _
        _ ≤ (D : ℝ≥0∞) + (s : ℝ≥0∞) := add_le_add (hDiamA i U hUi z hzU' u huU) huv
        _ = ((D + s : ℕ) : ℝ≥0∞) := by push_cast; ring
  refine ⟨𝒲, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · rw [@CoarseSpace.isUniformlyBoundedFamily_iff X (𝒲 i) (CoarseSpace.ofPseudoEMetricSpace X),
      CoarseSpace.isControlled_ofPseudoEMetricSpace_iff]
    refine ⟨((E_bound + 2 * D + 2 * s : ℕ) : ℝ≥0), ?_⟩
    rintro p hp
    rcases mem_iUnion.mp hp with ⟨W, hz₁W, hz₂W⟩
    simp only [ENNReal.coe_natCast]
    rcases W.2 with ⟨V, hVi, hVW⟩ | ⟨hUi, _⟩
    · rw [← hVW] at hz₁W hz₂W
      obtain ⟨v₁, hv₁V, hd₁⟩ := henlarge_near i hVi hz₁W
      obtain ⟨v₂, hv₂V, hd₂⟩ := henlarge_near i hVi hz₂W
      calc edist p.1 p.2
          ≤ edist p.1 v₁ + edist v₁ p.2 := edist_triangle _ _ _
        _ ≤ edist p.1 v₁ + (edist v₁ v₂ + edist v₂ p.2) :=
            add_le_add le_rfl (edist_triangle _ _ _)
        _ ≤ ((D + s : ℕ) : ℝ≥0∞) + ((E_bound : ℝ≥0∞) + ((D + s : ℕ) : ℝ≥0∞)) :=
            add_le_add hd₁ (add_le_add (hDiamB i V hVi v₁ hv₁V v₂ hv₂V) (edist_comm v₂ p.2 ▸ hd₂))
        _ = ((E_bound + 2 * D + 2 * s : ℕ) : ℝ≥0∞) := by push_cast; ring
    · exact (hDiamA i W.1 hUi p.1 hz₁W p.2 hz₂W).trans (Nat.cast_le.mpr (by omega))
  · rw [CoarseSpace.isScaleDisjoint_iff]
    rintro W₁ W₂ x y hne hx hy hxyE
    have hxy_s : edist x y ≤ (s : ℝ≥0∞) := (hR (x, y) hxyE).trans hRs
    have hgt_s : (s : ℝ≥0∞) < edist x y := by
      have hWne : (W₁ : Set X) ≠ (W₂ : Set X) := fun hEq ↦ hne (Subtype.ext hEq)
      rcases W₁.2 with ⟨V₁, hV₁, hW₁⟩ | ⟨hU₁, hnot₁⟩ <;>
        rcases W₂.2 with ⟨V₂, hV₂, hW₂⟩ | ⟨hU₂, hnot₂⟩
      · rw [← hW₁] at hx hWne
        rw [← hW₂] at hy hWne
        have hVne : V₁ ≠ V₂ := fun hEq ↦ hWne (congrArg (enlarge i) hEq)
        obtain ⟨v₁, hv₁V₁, hd₁⟩ := henlarge_near i hV₁ hx
        obtain ⟨v₂, hv₂V₂, hd₂⟩ := henlarge_near i hV₂ hy
        refine lt_of_not_ge fun hle ↦ ?_
        have hvv : edist v₁ v₂ ≤ ((2 * D + 3 * s : ℕ) : ℝ≥0∞) := by
          calc edist v₁ v₂
              ≤ edist v₁ x + edist x v₂ := edist_triangle _ _ _
            _ ≤ edist v₁ x + (edist x y + edist y v₂) :=
                add_le_add le_rfl (edist_triangle _ _ _)
            _ ≤ ((D + s : ℕ) : ℝ≥0∞) + ((s : ℝ≥0∞) + ((D + s : ℕ) : ℝ≥0∞)) :=
                add_le_add (edist_comm v₁ x ▸ hd₁) (add_le_add hle hd₂)
            _ = ((2 * D + 3 * s : ℕ) : ℝ≥0∞) := by push_cast; ring
        exact absurd hvv (not_le_of_gt (hSepB i V₁ hV₁ V₂ hV₂ hVne v₁ hv₁V₁ v₂ hv₂V₂))
      · rw [← hW₁] at hx
        rcases hx with hxV₁ | hxU'
        · refine lt_of_not_ge fun hle ↦ hnot₂ ⟨V₁, hV₁, y, hy, x, hxV₁, edist_comm y x ▸ hle⟩
        · rcases mem_iUnion₂.mp hxU' with ⟨U', hU'i, hrest⟩
          rcases mem_iUnion.mp hrest with ⟨hclose', hxU'mem⟩
          have hUU' : U' ≠ W₂.1 := fun hEq ↦ hnot₂ ⟨V₁, hV₁, hEq ▸ hclose'⟩
          exact hSepA i U' hU'i W₂.1 hU₂ hUU' x hxU'mem y hy
      · rw [← hW₂] at hy
        rcases hy with hyV₂ | hyU'
        · refine lt_of_not_ge fun hle ↦ hnot₁ ⟨V₂, hV₂, x, hx, y, hyV₂, hle⟩
        · rcases mem_iUnion₂.mp hyU' with ⟨U', hU'i, hrest⟩
          rcases mem_iUnion.mp hrest with ⟨hclose', hyU'mem⟩
          have hUU' : W₁.1 ≠ U' := fun hEq ↦ hnot₁ ⟨V₂, hV₂, hEq ▸ hclose'⟩
          exact hSepA i W₁.1 hU₁ U' hU'i hUU' x hx y hyU'mem
      · exact hSepA i W₁.1 hU₁ W₂.1 hU₂ hWne x hx y hy
    exact not_le_of_gt hgt_s hxy_s
  · rintro z (hzA | hzB)
    · rcases mem_iUnion.mp (hCovA hzA) with ⟨i, hzi⟩
      rcases mem_iUnion₂.mp hzi with ⟨U, hUi, hzU⟩
      by_cases hattach : ∃ V ∈ 𝒱 i, close i U V
      · obtain ⟨V, hVi, hclose⟩ := hattach
        refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨⟨enlarge i V, Or.inl ⟨V, hVi, rfl⟩⟩, ?_⟩⟩
        exact Or.inr (mem_iUnion₂.mpr ⟨U, hUi, mem_iUnion.mpr ⟨hclose, hzU⟩⟩)
      · exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨⟨U, Or.inr ⟨hUi, hattach⟩⟩, hzU⟩⟩
    · rcases mem_iUnion.mp (hCovB hzB) with ⟨i, hzi⟩
      rcases mem_iUnion₂.mp hzi with ⟨V, hVi, hzV⟩
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨⟨enlarge i V, Or.inl ⟨V, hVi, rfl⟩⟩, Or.inl hzV⟩⟩

private lemma hasAsymptoticDimLESet_empty_of_pseudoEMetric {n : ℕ} {X : Type*}
    [PseudoEMetricSpace X] :
    @CoarseSpace.HasAsymptoticDimLESet X (CoarseSpace.ofPseudoEMetricSpace X) n ∅ := by
  refine @CoarseSpace.hasAsymptoticDimLESet_of_forall_hasScaleColoring X
    (CoarseSpace.ofPseudoEMetricSpace X) n ∅ fun _ _ ↦ ?_
  refine ⟨fun _ ↦ ∅, fun _ ↦ ?_, fun _ ↦ ?_, Set.empty_subset _⟩
  · rw [@CoarseSpace.isUniformlyBoundedFamily_iff X (∅ : Set (Set X))
        (CoarseSpace.ofPseudoEMetricSpace X),
      CoarseSpace.isControlled_ofPseudoEMetricSpace_iff]
    refine ⟨0, fun _ hp ↦ ?_⟩
    rcases mem_iUnion.mp hp with ⟨W, _⟩
    exact False.elim W.2
  · rw [CoarseSpace.isScaleDisjoint_iff]
    rintro W₁ _ _ _ _
    exact False.elim W₁.2

/-- **Finite indexed union theorem for asymptotic dimension** (`lem:finite-union`): for any finite
index set `I : Finset ι` and family `A : ι → Set X` in a pseudo-extended metric space `X`, if every
`A i` (`i ∈ I`) satisfies `CoarseSpace.HasAsymptoticDimLESet n (A i)`, then so does
`⋃ i ∈ I, A i`. -/
theorem hasAsymptoticDimLESet_iUnion_finset_of_enat {ι X : Type*} [PseudoEMetricSpace X] {n : ℕ}
    (I : Finset ι) (A : ι → Set X)
    (hA : ∀ i ∈ I, @CoarseSpace.HasAsymptoticDimLESet X
      (CoarseSpace.ofPseudoEMetricSpace X) n (A i)) :
    @CoarseSpace.HasAsymptoticDimLESet X (CoarseSpace.ofPseudoEMetricSpace X) n
      (⋃ i ∈ I, A i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa using hasAsymptoticDimLESet_empty_of_pseudoEMetric (n := n) (X := X)
  | @insert i I' _ ih =>
    rw [Finset.set_biUnion_insert]
    exact hasAsymptoticDimLESet_union_of_enat
      (hA i (Finset.mem_insert_self i I'))
      (ih fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))

/-- **Finite union theorem for asymptotic dimension** (`lem:finite-union`): for any finite index
set `I : Finset ι` and family `A : ι → Set X` in a pseudo-extended metric space `X`, if every
`A i` (`i ∈ I`) satisfies `CoarseSpace.HasAsymptoticDimLESet n (A i)`, then so does
`⋃ i ∈ I, A i`. -/
theorem lem_finite_union {ι X : Type*} [PseudoEMetricSpace X] {n : ℕ}
    (I : Finset ι) (A : ι → Set X)
    (hA : ∀ i ∈ I, @CoarseSpace.HasAsymptoticDimLESet X
      (CoarseSpace.ofPseudoEMetricSpace X) n (A i)) :
    @CoarseSpace.HasAsymptoticDimLESet X (CoarseSpace.ofPseudoEMetricSpace X) n
      (⋃ i ∈ I, A i) :=
  hasAsymptoticDimLESet_iUnion_finset_of_enat I A hA

end FiniteUnions

end Papers.arxiv_2609_17177
