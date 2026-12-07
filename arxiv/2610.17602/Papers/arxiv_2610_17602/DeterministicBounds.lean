module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Colby Sherwood, Brian Wilmarth,
   "Clean handshake sequences", arXiv:2610.17602 (v2), https://arxiv.org/abs/2610.17602.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2610_17602.RegularExtremal

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `moc`-Stability and Explicit Glove Bounds for `K_{n,n}` and `K_n`

This module proves the exact `moc` formulas, `moc`-stability, and constructive glove-number upper
bounds for balanced complete bipartite graphs `K_{n,n}` and complete graphs `K_n` (together with
`gl(K_4) = 3`) from Byrne, Sherwood, and Wilmarth (*Clean handshake sequences*,
`arXiv:2610.17602v2`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.17602».moc_completeBipartiteGraph`,
  `Papers.«arxiv-2610.17602».isMocStable_completeBipartiteGraph`,
  `Papers.«arxiv-2610.17602».gloveNumber_completeBipartiteGraph_le`: `moc(K_{n,n}) = ⌈3n/2⌉`,
  `moc`-stability of `K_{n,n}`, and `gl(K_{n,n}) ≤ ⌊3n/2⌋`.
- `Papers.«arxiv-2610.17602».moc_completeGraph_eq_ite`,
  `Papers.«arxiv-2610.17602».moc_completeGraph`,
  `Papers.«arxiv-2610.17602».isMocStable_completeGraph`,
  `Papers.«arxiv-2610.17602».gloveNumber_completeGraph_le`,
  `Papers.«arxiv-2610.17602».gloveNumber_completeGraph_four`: `moc(K_n)`, `moc`-stability of
  `K_n`, `gl(K_n) ≤ n - 1`, and `gl(K_4) = 3`.

## Source correspondence and formalization notes

- `revised.tex` (`arXiv:2610.17602v2`, lines 252–264, 405–474): `\label{o2 of knn}`,
  `\label{Knn is o2 stable}`, `\label{o2 of Kn}`, `\label{Kn is o2 stable}`, and upper bounds.
- For the `n = 1` boundary case `moc(K_1) = 0`, see `GloveOptimal.lean` and
  `Papers/arxiv-2610.17602/README.md`.
-/

public section

namespace Papers.arxiv_2610_17602

open SimpleGraph

private lemma isCleanFrom_and_subset_of_own {V G : Type*}
    (own : GloveSide G → Set V) {t : ContamState V G} (ht : ∀ c, t c ⊆ own c)
    {l : List (Handshake V G)}
    (hl : ∀ h ∈ l,
      (∃ x a y, h = .single x a y ∧ own a = {x} ∧ own a.flip = {y}) ∨
      (∃ x a b hab y, h = .double x a b hab y ∧
        own a = {x} ∧ own b = {y} ∧ own a.flip = own b.flip)) :
    IsCleanFrom t l ∧ ∀ c, contamAfter t l c ⊆ own c := by
  induction l generalizing t with
  | nil => exact ⟨trivial, ht⟩
  | cons h hs ih =>
    rcases hl h List.mem_cons_self with
      ⟨x, a, y, rfl, ha, haf⟩ | ⟨x, a, b, hab, y, rfl, ha, hb, hflip⟩
    · have h1 := (ht a).trans ha.le; have h2 := (ht a.flip).trans haf.le
      have ht' : ∀ c, stepContam t (.single x a y) c ⊆ own c := fun c ↦ by
        by_cases hca : c = a
        · subst hca; rw [stepContam_single_left, ha]; exact Set.union_subset h1 .rfl
        · by_cases hcaf : c = a.flip
          · subst hcaf; rw [stepContam_single_right, haf]; exact Set.union_subset h2 .rfl
          · rw [stepContam_single_other _ _ _ _ hca hcaf]; exact ht c
      have hrec := ih ht' (fun h' hh' ↦ hl h' (List.mem_cons_of_mem _ hh'))
      exact ⟨⟨(stepIsClean_single t x a y).mpr ⟨h1, h2⟩, hrec.1⟩, hrec.2⟩
    · have h1 := (ht a).trans ha.le; have h2 := (ht b).trans hb.le
      have ht' : ∀ c, stepContam t (.double x a b hab y) c ⊆ own c := fun c ↦ by
        by_cases hca : c = a
        · subst hca; rw [stepContam_double_left, ha]; exact Set.union_subset h1 .rfl
        · by_cases hcb : c = b
          · subst hcb; rw [stepContam_double_right, hb]; exact Set.union_subset h2 .rfl
          · by_cases hcaf : c = a.flip
            · subst hcaf; rw [stepContam_double_mid_left]
              exact Set.union_subset (ht a.flip) ((ht b.flip).trans hflip.symm.le)
            · by_cases hcbf : c = b.flip
              · subst hcbf; rw [stepContam_double_mid_right]
                exact Set.union_subset ((ht a.flip).trans hflip.le) (ht b.flip)
              · rw [stepContam_double_other _ _ _ _ _ _ hca hcb hcaf hcbf]; exact ht c
      have hrec := ih ht' (fun h' hh' ↦ hl h' (List.mem_cons_of_mem _ hh'))
      exact ⟨⟨(stepIsClean_double t x a b hab y).mpr ⟨h1, h2⟩, hrec.1⟩, hrec.2⟩

private lemma ncard_eq_isolated_add_nonIsolated {W : Type*} [Finite W] (H : SimpleGraph W) :
    Nat.card W = {x : W | H.IsIsolated x}.ncard + nonIsolatedVerts H := by
  have hdisj : Disjoint {x : W | H.IsIsolated x} (nonIsolatedSet H) :=
    Set.disjoint_left.mpr fun _ hx hnx ↦ hnx hx
  have huniv : {x : W | H.IsIsolated x} ∪ nonIsolatedSet H = Set.univ := by
    ext x; simp [nonIsolatedSet_def, em (H.IsIsolated x)]
  have hunion := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  rwa [huniv, Set.ncard_univ, ← nonIsolatedVerts_def] at hunion

private lemma card_le_two_mul_card_of_maps_to {α β : Type*} [DecidableEq β]
    {P : Finset α} {E : Finset β} (f : α → β) (hf : ∀ x ∈ P, f x ∈ E)
    (hfib : ∀ e ∈ E, (P.filter (fun x ↦ f x = e)).card ≤ 2) : P.card ≤ 2 * E.card := by
  classical
  have hsum : P.card = ∑ e ∈ E, (P.filter (fun x ↦ f x = e)).card := by
    rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2))]
    congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hx ↦ ⟨f x, hf x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
  exact hsum.trans_le ((Finset.sum_le_sum hfib).trans_eq (by simp [mul_comm]))

/-! ### Balanced complete bipartite graph `K_{n,n}` -/

private lemma nonIsolatedSet_completeBipartiteGraph {n : ℕ} (hn : 0 < n) :
    nonIsolatedSet (completeBipartiteGraph (Fin n) (Fin n)) = Set.univ := by
  ext (i | j) <;> simp only [mem_nonIsolatedSet, Set.mem_univ, iff_true]
  · exact ⟨.inr ⟨0, hn⟩, by simp [completeBipartiteGraph]⟩
  · exact ⟨.inl ⟨0, hn⟩, by simp [completeBipartiteGraph]⟩

private lemma ncard_disjoint_subset_range_le {n t : ℕ} {A B : Set (Fin n ⊕ Fin n)}
    {f : Fin n → Fin n ⊕ Fin n} (hf : Function.Injective f)
    (hdisj : Disjoint A B) (hAc : A.ncard = t) (hBc : B.ncard = t)
    (hA : A ⊆ Set.range f) (hB : B ⊆ Set.range f) : t ≤ n / 2 := by
  have hunion := Set.ncard_union_eq hdisj (Set.toFinite A) (Set.toFinite B)
  have hrange : (Set.range f).ncard = n := by rw [Set.ncard_range_of_injective hf, Nat.card_fin]
  have hle := Set.ncard_le_ncard (Set.union_subset hA hB) (Set.toFinite _)
  omega

private lemma maxComplBipartite_completeBipartiteGraph {n : ℕ} (hn : 0 < n) :
    maxComplBipartite (completeBipartiteGraph (Fin n) (Fin n)) = n / 2 := by
  refine le_antisymm (maxComplBipartite_le fun t ht ↦ ?_) ?_
  · rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · exact Nat.zero_le _
    · obtain ⟨A, B, _, _, hdisj, hAc, hBc, hno⟩ := ht
      obtain ⟨a₀ | a₀, ha₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : A.ncard ≠ 0) <;>
        obtain ⟨b₀, hb₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : B.ncard ≠ 0)
      · have hB : B ⊆ Set.range Sum.inl := fun
          | .inl i, _ => ⟨i, rfl⟩
          | .inr j, hx => (hno _ ha₀ _ hx (by simp [completeBipartiteGraph])).elim
        obtain ⟨i₁, hi₁⟩ := hB hb₀
        have hA : A ⊆ Set.range Sum.inl := fun
          | .inl i, _ => ⟨i, rfl⟩
          | .inr j, hx => (hno _ hx _ hb₀ (by rw [← hi₁]; simp [completeBipartiteGraph])).elim
        exact ncard_disjoint_subset_range_le Sum.inl_injective hdisj hAc hBc hA hB
      · have hB : B ⊆ Set.range Sum.inr := fun
          | .inl i, hx => (hno _ ha₀ _ hx (by simp [completeBipartiteGraph])).elim
          | .inr j, _ => ⟨j, rfl⟩
        obtain ⟨j₁, hj₁⟩ := hB hb₀
        have hA : A ⊆ Set.range Sum.inr := fun
          | .inl i, hx => (hno _ hx _ hb₀ (by rw [← hj₁]; simp [completeBipartiteGraph])).elim
          | .inr j, _ => ⟨j, rfl⟩
        exact ncard_disjoint_subset_range_le Sum.inr_injective hdisj hAc hBc hA hB
  · let t := n / 2
    let fA : Fin t → Fin n ⊕ Fin n := fun k ↦ .inl ⟨k.1, by omega⟩
    let fB : Fin t → Fin n ⊕ Fin n := fun k ↦ .inl ⟨t + k.1, by omega⟩
    have hinjA : Function.Injective fA := fun _ _ h ↦ Fin.ext (Fin.mk.inj (Sum.inl.inj h))
    have hinjB : Function.Injective fB := fun _ _ h ↦
      Fin.ext (by have := Fin.mk.inj (Sum.inl.inj h); omega)
    refine le_maxComplBipartite ⟨Set.range fA, Set.range fB,
      by rw [nonIsolatedSet_completeBipartiteGraph hn]; exact Set.subset_univ _,
      by rw [nonIsolatedSet_completeBipartiteGraph hn]; exact Set.subset_univ _, ?_,
      by rw [Set.ncard_range_of_injective hinjA, Nat.card_fin],
      by rw [Set.ncard_range_of_injective hinjB, Nat.card_fin],
      by rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩; simp [fA, fB, completeBipartiteGraph]⟩
    rw [Set.disjoint_left]; rintro _ ⟨k₁, rfl⟩ ⟨k₂, hk₂⟩
    have := Fin.mk.inj (Sum.inl.inj hk₂); omega

/-- Exact minimum order of covering by two cliques for the balanced complete bipartite graph:
`moc(K_{n,n}) = ⌈3n / 2⌉ = (3 * n + 1) / 2`. -/
theorem moc_completeBipartiteGraph (n : ℕ) :
    moc (completeBipartiteGraph (Fin n) (Fin n)) = (3 * n + 1) / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show completeBipartiteGraph (Fin 0) (Fin 0) = ⊥ by ext (i | i) <;> exact i.elim0, moc_bot]
  · rw [moc_eq_sub_maxComplBipartite, nonIsolatedVerts_def,
      nonIsolatedSet_completeBipartiteGraph hn, Set.ncard_univ,
      maxComplBipartite_completeBipartiteGraph hn, show Nat.card (Fin n ⊕ Fin n) = n + n by simp]
    omega

private lemma bipartite_cross_bound {n K_nat ℓ a₁ a₂ b₁ b₂ : ℕ}
    (hn : 0 < n) (ha : a₁ + a₂ = ℓ) (hb : b₁ + b₂ = ℓ) (hab₁ : a₁ + b₁ ≤ n)
    (hp₁ : a₁ * b₂ ≤ 2 * K_nat * n) (hp₂ : a₂ * b₁ ≤ 2 * K_nat * n) (ha₁ : ℓ ≤ 2 * a₁) :
    2 * ℓ ≤ n + 32 * K_nat := by
  by_contra hgt
  have hb₂ : b₂ ≤ 8 * K_nat := Nat.le_of_mul_le_mul_right (by
    have := Nat.mul_le_mul_left b₂ (by omega : n ≤ 4 * a₁); nlinarith) hn
  have ha₂ : a₂ ≤ 8 * K_nat := Nat.le_of_mul_le_mul_right (by
    have := Nat.mul_le_mul_left a₂ (by omega : n ≤ 4 * b₁); nlinarith) hn
  omega

private lemma bipartite_cross_product_le_deleted {n : ℕ} {S : Set (Fin n ⊕ Fin n)}
    {H : SimpleGraph S} {L R : Set (Fin n)}
    (hLS : ∀ i ∈ L, Sum.inl i ∈ S) (hRS : ∀ j ∈ R, Sum.inr j ∈ S)
    (hno : ∀ (i : Fin n) (hi : i ∈ L) (j : Fin n) (hj : j ∈ R),
      ¬ H.Adj ⟨Sum.inl i, hLS i hi⟩ ⟨Sum.inr j, hRS j hj⟩) :
    L.ncard * R.ncard ≤
      (((completeBipartiteGraph (Fin n) (Fin n)).induce S).edgeSet \ H.edgeSet).ncard := by
  let E_del := ((completeBipartiteGraph (Fin n) (Fin n)).induce S).edgeSet \ H.edgeSet
  let φ : L × R → E_del := fun p ↦
    ⟨s(⟨Sum.inl p.1.1, hLS p.1.1 p.1.2⟩, ⟨Sum.inr p.2.1, hRS p.2.1 p.2.2⟩),
      ⟨by rw [mem_edgeSet]; simp [completeBipartiteGraph],
       by rw [mem_edgeSet]; exact hno p.1.1 p.1.2 p.2.1 p.2.2⟩⟩
  have hinj : Function.Injective φ := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ heq ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Subtype.ext (Sum.inl.inj (Subtype.mk.inj h1)))
        (Subtype.ext (Sum.inr.inj (Subtype.mk.inj h2)))
    · cases Subtype.mk.inj h1
  rw [← Nat.card_coe_set_eq L, ← Nat.card_coe_set_eq R, ← Nat.card_prod,
    ← Nat.card_coe_set_eq E_del]
  exact Nat.card_le_card_of_injective φ hinj

private lemma preimage_ncard_ge_of_compl {n : ℕ} {S : Set (Fin n ⊕ Fin n)}
    {f : Fin n → Fin n ⊕ Fin n} (hf : Function.Injective f) (h4Sc : 4 * Sᶜ.ncard ≤ n) :
    n ≤ 2 * (f ⁻¹' S).ncard := by
  have hcompl : (f ⁻¹' S)ᶜ.ncard ≤ Sᶜ.ncard := by
    rw [← Set.ncard_image_of_injective _ hf]
    exact Set.ncard_le_ncard (by rintro _ ⟨_, hi, rfl⟩; exact hi) (Set.toFinite _)
  have hunion := Set.ncard_union_eq disjoint_compl_right
    (Set.toFinite (f ⁻¹' S)) (Set.toFinite (f ⁻¹' S)ᶜ)
  rw [Set.union_compl_self, Set.ncard_univ, Nat.card_fin] at hunion; omega

private lemma sum_preimage_ncard_eq {n : ℕ} (X : Set (Fin n ⊕ Fin n)) :
    (Sum.inl ⁻¹' X).ncard + (Sum.inr ⁻¹' X).ncard = X.ncard := by
  have hdecomp : X = (Sum.inl '' (Sum.inl ⁻¹' X)) ∪ (Sum.inr '' (Sum.inr ⁻¹' X)) := by
    ext (i | j) <;> simp
  have hd : Disjoint (Sum.inl '' (Sum.inl ⁻¹' X)) (Sum.inr '' (Sum.inr ⁻¹' X)) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
  conv_rhs => rw [hdecomp]
  rw [Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

/-- The sequence of balanced complete bipartite graphs `n ↦ K_{n,n}` is `moc`-stable. -/
theorem isMocStable_completeBipartiteGraph :
    IsMocStable (fun n : ℕ ↦ completeBipartiteGraph (Fin n) (Fin n)) := by
  rw [isMocStable_iff]; intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 8)
  refine ⟨δ, by positivity, fun K _ ↦ ?_⟩
  obtain ⟨K_nat, hK_lt⟩ := exists_nat_gt (max 1 K)
  have hK_le : K ≤ (K_nat : ℝ) := (le_max_right 1 K).trans hK_lt.le
  let M : ℝ := (24 * K_nat + 6 : ℕ)
  refine ⟨M, fun n S H hSc _ hEdel ↦ ?_⟩
  have hVcard : Nat.card (Fin n ⊕ Fin n) = 2 * n := by simp [two_mul]
  by_cases hn4 : n < 4
  · have hmoc_le : (moc (completeBipartiteGraph (Fin n) (Fin n)) : ℝ) ≤ 5 := by
      exact_mod_cast (by rw [moc_completeBipartiteGraph]; omega :
        moc (completeBipartiteGraph (Fin n) (Fin n)) ≤ 5)
    have hM_ge : (6 : ℝ) ≤ M := by dsimp only [M]; norm_cast; omega
    have hεV : 0 ≤ ε * (Nat.card (Fin n ⊕ Fin n) : ℝ) := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) (moc H)]
  · push Not at hn4
    have hn_pos : 0 < n := by omega
    let E_del := (((completeBipartiteGraph (Fin n) (Fin n)).induce S).edgeSet \ H.edgeSet).ncard
    have hE_le : E_del ≤ 2 * K_nat * n := by
      refine Nat.cast_le (α := ℝ).mp (hEdel.trans ?_)
      rw [hVcard]; push_cast; nlinarith [hK_le]
    have h4Sc : 4 * Sᶜ.ncard ≤ n := by
      have h1 := hSc.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
      rw [hVcard] at h1; push_cast at h1
      exact_mod_cast (by linarith : 4 * (Sᶜ.ncard : ℝ) ≤ (n : ℝ))
    let S_L : Set (Fin n) := Sum.inl ⁻¹' S; let S_R : Set (Fin n) := Sum.inr ⁻¹' S
    have hSL_ge : n ≤ 2 * S_L.ncard := preimage_ncard_ge_of_compl Sum.inl_injective h4Sc
    have hSR_ge : n ≤ 2 * S_R.ncard := preimage_ncard_ge_of_compl Sum.inr_injective h4Sc
    let I_L : Set (Fin n) := {i : Fin n | ∃ hi : Sum.inl i ∈ S, H.IsIsolated ⟨Sum.inl i, hi⟩}
    let I_R : Set (Fin n) := {j : Fin n | ∃ hj : Sum.inr j ∈ S, H.IsIsolated ⟨Sum.inr j, hj⟩}
    have hIL_le : I_L.ncard ≤ 4 * K_nat := by
      have hprod := (bipartite_cross_product_le_deleted (L := I_L) (R := S_R) (fun _ hi ↦ hi.1)
        (fun _ hj ↦ hj) (fun _ hi j hj hadj ↦ hi.2 ⟨Sum.inr j, hj⟩ hadj)).trans hE_le
      exact Nat.le_of_mul_le_mul_right
        (by have := Nat.mul_le_mul_left I_L.ncard hSR_ge; nlinarith) hn_pos
    have hIR_le : I_R.ncard ≤ 4 * K_nat := by
      have hprod := (bipartite_cross_product_le_deleted (L := S_L) (R := I_R) (fun _ hi ↦ hi)
        (fun _ hj ↦ hj.1) (fun i hi _ hj hadj ↦ hj.2 ⟨Sum.inl i, hi⟩ hadj.symm)).trans hE_le
      exact Nat.le_of_mul_le_mul_right
        (by have := Nat.mul_le_mul_left I_R.ncard hSL_ge; nlinarith) hn_pos
    have hiso_le : {x : S | H.IsIsolated x}.ncard ≤ 8 * K_nat := by
      have himg : Subtype.val '' {x : S | H.IsIsolated x} ⊆
          (Sum.inl '' I_L) ∪ (Sum.inr '' I_R) := by
        rintro _ ⟨⟨i | j, hs⟩, hiso, rfl⟩
        · exact Or.inl ⟨i, ⟨hs, hiso⟩, rfl⟩
        · exact Or.inr ⟨j, ⟨hs, hiso⟩, rfl⟩
      have hle := (Set.ncard_le_ncard himg (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      rw [Set.ncard_image_of_injective _ Subtype.coe_injective,
        Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective] at hle
      omega
    have hmax_le : maxComplBipartite H ≤ n / 2 + 16 * K_nat := by
      refine maxComplBipartite_le fun ℓ ⟨A, B, _, _, hdisj, hAc, hBc, hno⟩ ↦ ?_
      let A' := Subtype.val '' A; let B' := Subtype.val '' B
      have hA'S : A' ⊆ S := by rintro _ ⟨x, _, rfl⟩; exact x.2
      have hB'S : B' ⊆ S := by rintro _ ⟨y, _, rfl⟩; exact y.2
      have hdisj' : Disjoint A' B' := by
        rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
        exact Set.disjoint_left.mp hdisj hx (Subtype.ext hxy ▸ hy)
      let A_L := Sum.inl ⁻¹' A'; let A_R := Sum.inr ⁻¹' A'
      let B_L := Sum.inl ⁻¹' B'; let B_R := Sum.inr ⁻¹' B'
      have hA_split : A_L.ncard + A_R.ncard = ℓ :=
        (sum_preimage_ncard_eq A').trans
          ((Set.ncard_image_of_injective _ Subtype.coe_injective).trans hAc)
      have hB_split : B_L.ncard + B_R.ncard = ℓ :=
        (sum_preimage_ncard_eq B').trans
          ((Set.ncard_image_of_injective _ Subtype.coe_injective).trans hBc)
      have hdL : Disjoint A_L B_L :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp hdisj' h1 h2
      have hdR : Disjoint A_R B_R :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp hdisj' h1 h2
      have hab₁ : A_L.ncard + B_L.ncard ≤ n := by
        rw [← Set.ncard_union_eq hdL (Set.toFinite _) (Set.toFinite _)]
        exact (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq (by simp)
      have hab₂ : A_R.ncard + B_R.ncard ≤ n := by
        rw [← Set.ncard_union_eq hdR (Set.toFinite _) (Set.toFinite _)]
        exact (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq (by simp)
      have hp₁ : A_L.ncard * B_R.ncard ≤ 2 * K_nat * n :=
        (bipartite_cross_product_le_deleted (L := A_L) (R := B_R)
          (fun _ hi ↦ hA'S hi) (fun _ hj ↦ hB'S hj) fun i ⟨x, hxA, hx⟩ j ⟨y, hyB, hy⟩ ↦
            (Subtype.ext hx : x = ⟨.inl i, _⟩) ▸ (Subtype.ext hy : y = ⟨.inr j, _⟩) ▸
              hno x hxA y hyB).trans hE_le
      have hp₂ : A_R.ncard * B_L.ncard ≤ 2 * K_nat * n := by
        rw [mul_comm]
        exact (bipartite_cross_product_le_deleted (L := B_L) (R := A_R)
          (fun _ hi ↦ hB'S hi) (fun _ hj ↦ hA'S hj) fun i ⟨y, hyB, hy⟩ j ⟨x, hxA, hx⟩ hadj ↦
            ((Subtype.ext hx : x = (⟨.inr j, _⟩ : S)) ▸ (Subtype.ext hy : y = (⟨.inl i, _⟩ : S)) ▸
              hno x hxA y hyB) hadj.symm).trans hE_le
      have h2ℓ : 2 * ℓ ≤ n + 32 * K_nat := by
        by_cases hhalf : ℓ ≤ 2 * A_L.ncard
        · exact bipartite_cross_bound hn_pos hA_split hB_split hab₁ hp₁ hp₂ hhalf
        · exact bipartite_cross_bound hn_pos ((add_comm _ _).trans hA_split)
            ((add_comm _ _).trans hB_split) hab₂ hp₂ hp₁ (by omega)
      omega
    have hS_decomp : S.ncard + Sᶜ.ncard = 2 * n := by
      have hunion := Set.ncard_union_eq disjoint_compl_right (Set.toFinite S) (Set.toFinite Sᶜ)
      rwa [Set.union_compl_self, Set.ncard_univ, hVcard, eq_comm] at hunion
    have hS_iso : S.ncard = {x : S | H.IsIsolated x}.ncard + nonIsolatedVerts H := by
      rw [← Nat.card_coe_set_eq S]; exact ncard_eq_isolated_add_nonIsolated H
    have hmoc_real : (moc (completeBipartiteGraph (Fin n) (Fin n)) : ℝ) ≤
        (moc H : ℝ) + (Sᶜ.ncard : ℝ) + 24 * (K_nat : ℝ) := by
      exact_mod_cast (by rw [moc_completeBipartiteGraph, moc_eq_sub_maxComplBipartite H]; omega :
        moc (completeBipartiteGraph (Fin n) (Fin n)) ≤ moc H + Sᶜ.ncard + 24 * K_nat)
    have hSc_le_ε : (Sᶜ.ncard : ℝ) ≤ ε * (Nat.card (Fin n ⊕ Fin n) : ℝ) :=
      hSc.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by linarith))
        (Nat.cast_nonneg _))
    have hM_ge : 24 * (K_nat : ℝ) ≤ M := by dsimp only [M]; push_cast; linarith
    linarith

private lemma gloveNumber_completeBipartiteGraph_odd_le (m : ℕ) :
    gloveNumber (completeBipartiteGraph (Fin (2 * m + 1)) (Fin (2 * m + 1))) ≤ 3 * m + 1 := by
  let V := Fin (2 * m + 1) ⊕ Fin (2 * m + 1); let G := Fin m ⊕ Fin (2 * m + 1)
  let l1 : List (Handshake V G) :=
    (Finset.univ : Finset (Fin m × Fin (2 * m + 1))).toList.map fun p ↦
      .double (.inl ⟨p.1.1, by omega⟩) (.pos (.inl p.1)) (.pos (.inr p.2))
        (by rw [GloveSide.pos_glove, GloveSide.pos_glove]; exact Sum.inl_ne_inr) (.inr p.2)
  let l2 : List (Handshake V G) := (Finset.univ : Finset (Fin (2 * m + 1))).toList.map fun j ↦
    .single (.inl ⟨2 * m, by omega⟩) (.neg (.inr j)) (.inr j)
  let l3 : List (Handshake V G) :=
    (Finset.univ : Finset (Fin m × Fin (2 * m + 1))).toList.map fun p ↦
      .double (.inl ⟨m + p.1.1, by omega⟩) (.neg (.inl p.1)) (.pos (.inr p.2))
        (by rw [GloveSide.neg_glove, GloveSide.pos_glove]; exact Sum.inl_ne_inr) (.inr p.2)
  let l12 := l1 ++ l2; let l := l12 ++ l3
  let own1 : GloveSide G → Set V
    | ⟨.inl i, .pos⟩ => {.inl ⟨i.1, by omega⟩} | ⟨.inl _, .neg⟩ => ∅
    | ⟨.inr j, .pos⟩ => {.inr j} | ⟨.inr _, .neg⟩ => ∅
  let own2 : GloveSide G → Set V
    | ⟨.inl i, .pos⟩ => {.inl ⟨i.1, by omega⟩} | ⟨.inl _, .neg⟩ => ∅
    | ⟨.inr j, .pos⟩ => {.inr j} | ⟨.inr _, .neg⟩ => {.inl ⟨2 * m, by omega⟩}
  let own3 : GloveSide G → Set V
    | ⟨.inl _, .pos⟩ => Set.range Sum.inl | ⟨.inl i, .neg⟩ => {.inl ⟨m + i.1, by omega⟩}
    | ⟨.inr j, .pos⟩ => {.inr j} | ⟨.inr _, .neg⟩ => Set.range Sum.inl
  have h1 : IsCleanFrom (fun _ ↦ (∅ : Set V)) l1 ∧
      ∀ c, contamAfter (fun _ ↦ (∅ : Set V)) l1 c ⊆ own1 c := by
    refine isCleanFrom_and_subset_of_own own1 (fun _ ↦ Set.empty_subset _) fun h hh ↦ ?_
    simp only [l1, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hh
    obtain ⟨p, rfl⟩ := hh
    exact Or.inr ⟨_, _, _, _, _, rfl, rfl, rfl, rfl⟩
  have h2 : IsCleanFrom (contamAfter (fun _ ↦ (∅ : Set V)) l1) l2 ∧
      ∀ c, contamAfter (contamAfter (fun _ ↦ (∅ : Set V)) l1) l2 c ⊆ own2 c := by
    have ht : ∀ c, contamAfter (fun _ ↦ (∅ : Set V)) l1 c ⊆ own2 c := fun c ↦
      (h1.2 c).trans (by rcases c with ⟨_ | _, _ | _⟩ <;> simp [own1, own2])
    refine isCleanFrom_and_subset_of_own own2 ht fun h hh ↦ ?_
    simp only [l2, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hh
    obtain ⟨j, rfl⟩ := hh; exact Or.inl ⟨_, _, _, rfl, rfl, rfl⟩
  have h3 : IsCleanFrom (contamAfter (fun _ ↦ (∅ : Set V)) l12) l3 := by
    have ht : ∀ c, contamAfter (fun _ ↦ (∅ : Set V)) l12 c ⊆ own3 c := fun c ↦ by
      rw [show l12 = l1 ++ l2 from rfl, contamAfter_append]
      exact (h2.2 c).trans (by rcases c with ⟨_ | _, _ | _⟩ <;> simp [own2, own3])
    refine (isCleanFrom_and_subset_of_own own3 ht fun h hh ↦ ?_).1
    simp only [l3, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hh
    obtain ⟨p, rfl⟩ := hh; exact Or.inr ⟨_, _, _, _, _, rfl, rfl, rfl, rfl⟩
  have hclean : IsClean l := isClean_def l ▸
    (isCleanFrom_append _ l12 l3).mpr ⟨(isCleanFrom_append _ l1 l2).mpr ⟨h1.1, h2.1⟩, h3⟩
  have hcov_lr : ∀ (u j : Fin (2 * m + 1)), ∃ h ∈ l, h.edge = s(.inl u, .inr j) := fun u j ↦ by
    by_cases hu1 : u.1 < m
    · refine ⟨.double (.inl ⟨u.1, by omega⟩) (.pos (.inl ⟨u.1, hu1⟩)) (.pos (.inr j))
        (by rw [GloveSide.pos_glove, GloveSide.pos_glove]; exact Sum.inl_ne_inr)
        (.inr j), ?_, rfl⟩
      simp only [l, l12, l1, List.mem_append, List.mem_map, Finset.mem_toList,
        Finset.mem_univ, true_and]
      exact Or.inl (Or.inl ⟨(⟨u.1, hu1⟩, j), rfl⟩)
    · by_cases hu2 : u.1 < 2 * m
      · have hequ : (⟨m + (u.1 - m), by omega⟩ : Fin (2 * m + 1)) = u := Fin.ext (by dsimp; omega)
        refine ⟨.double (.inl ⟨m + (u.1 - m), by omega⟩) (.neg (.inl ⟨u.1 - m, by omega⟩))
          (.pos (.inr j)) (by rw [GloveSide.neg_glove, GloveSide.pos_glove]; exact Sum.inl_ne_inr)
          (.inr j), ?_, by rw [Handshake.edge_double, hequ]⟩
        simp only [l, l3, List.mem_append, List.mem_map, Finset.mem_toList,
          Finset.mem_univ, true_and]
        exact Or.inr ⟨(⟨u.1 - m, by omega⟩, j), rfl⟩
      · have hequ : (⟨2 * m, by omega⟩ : Fin (2 * m + 1)) = u := Fin.ext (by dsimp; omega)
        refine ⟨.single (.inl ⟨2 * m, by omega⟩) (.neg (.inr j)) (.inr j), ?_,
          by rw [Handshake.edge_single, hequ]⟩
        simp only [l, l12, l2, List.mem_append, List.mem_map, Finset.mem_toList,
          Finset.mem_univ, true_and]
        exact Or.inl (Or.inr ⟨j, rfl⟩)
  have hs : IsHandshakeSeq (completeBipartiteGraph (Fin (2 * m + 1)) (Fin (2 * m + 1))) l := by
    refine ⟨?_, fun e he ↦ ?_⟩
    · rw [card_edgeSet_completeBipartiteGraph]
      simp only [l, l12, l1, l2, l3, List.length_append, List.length_map, Finset.length_toList,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
    · induction e using Sym2.ind with | _ x y =>
      rw [mem_edgeSet] at he
      rcases x with u | j <;> rcases y with u' | j'
      · simp [completeBipartiteGraph] at he
      · exact hcov_lr u j'
      · obtain ⟨h, hh, hhe⟩ := hcov_lr u' j; exact ⟨h, hh, hhe.trans Sym2.eq_swap⟩
      · simp [completeBipartiteGraph] at he
  exact (gloveNumber_le_cost hs hclean).trans (cost_le_fintype_card.trans_eq (by simp [G]; omega))

/-- Constructive upper bound `gl(K_{n,n}) ≤ ⌊3n / 2⌋ = 3 * n / 2` for every `n : ℕ`. -/
theorem gloveNumber_completeBipartiteGraph_le (n : ℕ) :
    gloveNumber (completeBipartiteGraph (Fin n) (Fin n)) ≤ 3 * n / 2 := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact (gloveNumber_le_moc _).trans_eq ((moc_completeBipartiteGraph (m + m)).trans (by omega))
  · exact (gloveNumber_completeBipartiteGraph_odd_le m).trans_eq (by omega)

/-! ### Complete graph `K_n` -/

/-- Exact minimum order of covering by two cliques for `K_n`: `moc(K_1) = 0` and
`moc(K_n) = n` for all `n ≠ 1`. -/
theorem moc_completeGraph_eq_ite (n : ℕ) :
    moc (completeGraph (Fin n)) = if n = 1 then 0 else n := by
  rcases n with _ | _ | k
  · simp [completeGraph_eq_bot_of_subsingleton]
  · simp
  · simp only [show k + 2 ≠ 1 by omega, ↓reduceIte]
    have hiso : nonIsolatedSet (completeGraph (Fin (k + 2))) = Set.univ := by
      ext i; simp only [mem_nonIsolatedSet, Set.mem_univ, iff_true, completeGraph_eq_top, top_adj]
      by_cases hi : i.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by have : i.1 = 1 := congrArg Fin.val h; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ by have : i.1 = 0 := congrArg Fin.val h; omega⟩
    have hmax : maxComplBipartite (completeGraph (Fin (k + 2))) = 0 :=
      Nat.eq_zero_of_le_zero (maxComplBipartite_le fun t ⟨A, B, _, _, hdisj, hAc, hBc, hno⟩ ↦ by
        by_contra ht_pos
        obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (by omega : A.ncard ≠ 0)
        obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero (by omega : B.ncard ≠ 0)
        have hab : a ≠ b := fun heq ↦ Set.disjoint_left.mp hdisj ha (heq ▸ hb)
        exact hno a ha b hb (by simpa [completeGraph_eq_top] using hab))
    rw [moc_eq_sub_maxComplBipartite, nonIsolatedVerts_def, hiso, Set.ncard_univ,
      Nat.card_fin, hmax, Nat.sub_zero]

/-- For every `n ≠ 1`, `moc(K_n) = n`. -/
theorem moc_completeGraph {n : ℕ} (hn : n ≠ 1) :
    moc (completeGraph (Fin n)) = n := by
  rw [moc_completeGraph_eq_ite, ite_eq_right_iff.mpr (fun h ↦ (hn h).elim)]

/-- The sequence of complete graphs `n ↦ K_n` is `moc`-stable. -/
theorem isMocStable_completeGraph :
    IsMocStable (fun n : ℕ ↦ completeGraph (Fin n)) := by
  rw [isMocStable_iff]; intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 4)
  refine ⟨δ, by positivity, fun K _ ↦ ?_⟩
  obtain ⟨K_nat, hK_lt⟩ := exists_nat_gt (max 1 K)
  have hK_le : K ≤ (K_nat : ℝ) := (le_max_right 1 K).trans hK_lt.le
  let C₁ : ℝ := (K_nat : ℝ) / ε
  have hC₁_nonneg : 0 ≤ C₁ := by positivity
  let M : ℝ := 4 * (K_nat : ℝ) + C₁ + 4
  refine ⟨M, fun n S H hSc _ hEdel ↦ ?_⟩
  rw [Nat.card_fin] at hSc hEdel ⊢
  by_cases hn4 : n < 4
  · have hmoc_real : (moc (completeGraph (Fin n)) : ℝ) ≤ 3 := by
      exact_mod_cast (moc_le_card (completeGraph (Fin n))).trans (by rw [Nat.card_fin]; omega)
    have hM_ge : (4 : ℝ) ≤ M := by dsimp only [M]; linarith [Nat.cast_nonneg (α := ℝ) K_nat]
    have hεn : 0 ≤ ε * (n : ℝ) := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) (moc H)]
  · push Not at hn4
    have hn_pos : 0 < n := by omega
    classical
    have : Fintype S := Fintype.ofFinite S
    let E_del_set : Set (Sym2 S) := ((completeGraph (Fin n)).induce S).edgeSet \ H.edgeSet
    let Ef : Finset (Sym2 S) := (Set.toFinite E_del_set).toFinset
    have hEf_card : Ef.card ≤ K_nat * n := by
      refine Nat.cast_le (α := ℝ).mp ?_
      rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite E_del_set)]
      exact hEdel.trans (by push_cast; nlinarith [hK_le])
    have h4Sc : 4 * Sᶜ.ncard ≤ n := by
      have h1 := hSc.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
      exact_mod_cast (by linarith : 4 * (Sᶜ.ncard : ℝ) ≤ (n : ℝ))
    have hS_decomp : S.ncard + Sᶜ.ncard = n := by
      have hunion := Set.ncard_union_eq disjoint_compl_right (Set.toFinite S) (Set.toFinite Sᶜ)
      rwa [Set.union_compl_self, Set.ncard_univ, Nat.card_fin, eq_comm] at hunion
    have hS_fintype : Fintype.card S = S.ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hdeg_ge : n ≤ 2 * (Fintype.card S - 1) := by omega
    let If : Finset S := (Set.toFinite {x : S | H.IsIsolated x}).toFinset
    let fiber (x : S) : Finset (S × S) :=
      (Finset.univ.erase x).map ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    let Pf : Finset (S × S) := If.biUnion fiber
    have hPf_card : Pf.card = If.card * (Fintype.card S - 1) := by
      rw [Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hp₁
        obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hp₂
        exact hne (Prod.mk.inj heq).1.symm)]
      rw [Finset.sum_congr rfl (fun x _ ↦ by simp [fiber] :
        ∀ x ∈ If, (fiber x).card = Fintype.card S - 1), Finset.sum_const, smul_eq_mul]
    have hPf_le : Pf.card ≤ 2 * Ef.card := by
      refine card_le_two_mul_card_of_maps_to (fun p : S × S ↦ s(p.1, p.2)) ?_ ?_
      · intro p hp
        obtain ⟨x, hxIf, hy⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨y, hy_ne, rfl⟩ := Finset.mem_map.mp hy
        rw [Set.Finite.mem_toFinset]
        refine ⟨?_, by rw [mem_edgeSet]; exact ((Set.Finite.mem_toFinset _).mp hxIf) y⟩
        rw [mem_edgeSet]; change (completeGraph (Fin n)).Adj x.1 y.1
        simpa [completeGraph_eq_top] using
          Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hy_ne).1.symm
      · intro e _; induction e using Sym2.ind with | _ u v =>
        have hsub : Pf.filter (fun p : S × S ↦ s(p.1, p.2) = s(u, v)) ⊆ {(u, v), (v, u)} := by
          intro ⟨_, _⟩ hp
          rcases Sym2.eq_iff.mp (Finset.mem_filter.mp hp).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
    have hiso_le : {x : S | H.IsIsolated x}.ncard ≤ 4 * K_nat := by
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      exact Nat.le_of_mul_le_mul_right
        (by have := Nat.mul_le_mul_left If.card hdeg_ge; nlinarith) hn_pos
    let t := maxComplBipartite H
    have ht_sq : t * t ≤ K_nat * n := by
      obtain ⟨A, B, _, _, hdisj, hAc, hBc, hno⟩ :=
        exists_hasComplBipartite_eq_maxComplBipartite H
      let ψ : A × B → E_del_set := fun p ↦ ⟨s(p.1.1, p.2.1), by
        have hab : p.1.1 ≠ p.2.1 := fun heq ↦ Set.disjoint_left.mp hdisj p.1.2 (heq ▸ p.2.2)
        refine ⟨?_, by rw [mem_edgeSet]; exact hno p.1.1 p.1.2 p.2.1 p.2.2⟩
        rw [mem_edgeSet]; change (completeGraph (Fin n)).Adj p.1.1.1 p.2.1.1
        simpa [completeGraph_eq_top] using Subtype.coe_ne_coe.mpr hab⟩
      have hinj : Function.Injective ψ := by
        rintro ⟨⟨a₁, ha₁⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨b₂, hb₂⟩⟩ heq
        rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (Set.disjoint_left.mp hdisj ha₁ hb₂).elim
      have hcard_le : A.ncard * B.ncard ≤ Ef.card := by
        rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), ← Nat.card_coe_set_eq A,
          ← Nat.card_coe_set_eq B, ← Nat.card_prod, ← Nat.card_coe_set_eq]
        exact Nat.card_le_card_of_injective ψ hinj
      rw [hAc, hBc] at hcard_le; exact hcard_le.trans hEf_card
    have ht_real : (t : ℝ) ≤ (ε / 2) * (n : ℝ) + C₁ := by
      have hεC : ε * C₁ = (K_nat : ℝ) := mul_div_cancel₀ _ (ne_of_gt hε)
      have ht_sq_r : (t : ℝ) * (t : ℝ) ≤ (K_nat : ℝ) * (n : ℝ) := by exact_mod_cast ht_sq
      let B_bound : ℝ := (ε / 2) * (n : ℝ) + C₁
      refine (mul_self_le_mul_self_iff (Nat.cast_nonneg t) (by positivity)).mpr ?_
      have hid : B_bound * B_bound =
          ((ε / 2) * (n : ℝ)) ^ 2 + (ε * C₁) * (n : ℝ) + C₁ ^ 2 := by dsimp [B_bound]; ring
      rw [hid, hεC]; nlinarith [sq_nonneg ((ε / 2) * (n : ℝ)), sq_nonneg C₁]
    have ht_le_v : t ≤ nonIsolatedVerts H := by
      have := (exists_hasComplBipartite_eq_maxComplBipartite H).two_mul_le; omega
    have hS_iso : S.ncard = {x : S | H.IsIsolated x}.ncard + nonIsolatedVerts H := by
      rw [← Nat.card_coe_set_eq S]; exact ncard_eq_isolated_add_nonIsolated H
    have hn_le_v : (n : ℝ) ≤ (nonIsolatedVerts H : ℝ) + 4 * (K_nat : ℝ) + (Sᶜ.ncard : ℝ) := by
      exact_mod_cast (by omega : n ≤ nonIsolatedVerts H + 4 * K_nat + Sᶜ.ncard)
    have hSc_le_half : (Sᶜ.ncard : ℝ) ≤ (ε / 2) * (n : ℝ) :=
      hSc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
    rw [moc_completeGraph (by omega), moc_eq_sub_maxComplBipartite H, Nat.cast_sub ht_le_v]
    dsimp only [M]; linarith

/-- Constructive upper bound `gl(K_n) ≤ n - 1` for every `n : ℕ`. -/
theorem gloveNumber_completeGraph_le (n : ℕ) :
    gloveNumber (completeGraph (Fin n)) ≤ n - 1 := by
  rcases n with _ | m
  · simp
  · classical
    let V := Fin (m + 1); let G := Fin m
    let l1 : List (Handshake V G) :=
      (Finset.univ : Finset {q : Fin m × Fin m // q.1 < q.2}).toList.map fun q ↦
        .double (Fin.castSucc q.1.1) (.pos q.1.1) (.pos q.1.2)
          (by rw [GloveSide.pos_glove, GloveSide.pos_glove]; exact q.2.ne) (Fin.castSucc q.1.2)
    let l2 : List (Handshake V G) := (Finset.univ : Finset (Fin m)).toList.map fun i ↦
      .single (Fin.last m) (.neg i) (Fin.castSucc i)
    let l := l1 ++ l2
    let own1 : GloveSide G → Set V | ⟨i, .pos⟩ => {Fin.castSucc i} | ⟨_, .neg⟩ => ∅
    let own2 : GloveSide G → Set V | ⟨i, .pos⟩ => {Fin.castSucc i} | ⟨_, .neg⟩ => {Fin.last m}
    have h1 : IsCleanFrom (fun _ ↦ (∅ : Set V)) l1 ∧
        ∀ c, contamAfter (fun _ ↦ (∅ : Set V)) l1 c ⊆ own1 c := by
      refine isCleanFrom_and_subset_of_own own1 (fun _ ↦ Set.empty_subset _) fun h hh ↦ ?_
      simp only [l1, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hh
      obtain ⟨q, rfl⟩ := hh; exact Or.inr ⟨_, _, _, _, _, rfl, rfl, rfl, rfl⟩
    have h2 : IsCleanFrom (contamAfter (fun _ ↦ (∅ : Set V)) l1) l2 := by
      have ht : ∀ c, contamAfter (fun _ ↦ (∅ : Set V)) l1 c ⊆ own2 c := fun c ↦
        (h1.2 c).trans (by rcases c with ⟨_, _ | _⟩ <;> simp [own1, own2])
      refine (isCleanFrom_and_subset_of_own own2 ht fun h hh ↦ ?_).1
      simp only [l2, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hh
      obtain ⟨i, rfl⟩ := hh; exact Or.inl ⟨_, _, _, rfl, rfl, rfl⟩
    have hclean : IsClean l := isClean_def l ▸ (isCleanFrom_append _ l1 l2).mpr ⟨h1.1, h2⟩
    have hnd1 : (l1.map Handshake.edge).Nodup := by
      dsimp only [l1]; rw [List.map_map]; refine (Finset.nodup_toList _).map fun q₁ q₂ heq ↦ ?_
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Subtype.ext (Prod.ext (Fin.castSucc_injective m ha) (Fin.castSucc_injective m hb))
      · have := q₁.2; have := q₂.2
        have := Fin.castSucc_injective m ha; have := Fin.castSucc_injective m hb; omega
    have hnd2 : (l2.map Handshake.edge).Nodup := by
      dsimp only [l2]; rw [List.map_map]; refine (Finset.nodup_toList _).map fun i j heq ↦ ?_
      rcases Sym2.eq_iff.mp heq with ⟨_, hb⟩ | ⟨ha, _⟩
      · exact Fin.castSucc_injective m hb
      · exact (Fin.castSucc_ne_last j ha.symm).elim
    have hnodup : (l.map Handshake.edge).Nodup := by
      rw [show l = l1 ++ l2 from rfl, List.map_append, List.nodup_append]
      refine ⟨hnd1, hnd2, fun e₁ hm1 e₂ hm2 heq ↦ ?_⟩
      rw [List.mem_map] at hm1 hm2; rcases hm1 with ⟨_, hh1, rfl⟩; rcases hm2 with ⟨_, hh2, rfl⟩
      rw [List.mem_map] at hh1 hh2; rcases hh1 with ⟨q, _, rfl⟩; rcases hh2 with ⟨_, _, rfl⟩
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact Fin.castSucc_ne_last q.1.1 ha
      · exact Fin.castSucc_ne_last q.1.2 hb
    have hcov_lt : ∀ {i j : Fin m}, i < j → ∃ h ∈ l, h.edge = s(Fin.castSucc i, Fin.castSucc j) :=
      fun {i j} hlt ↦ ⟨.double (Fin.castSucc i) (.pos i) (.pos j)
        (by rw [GloveSide.pos_glove, GloveSide.pos_glove]; exact hlt.ne) (Fin.castSucc j),
        by simp only [l, l1, List.mem_append, List.mem_map, Finset.mem_toList,
             Finset.mem_univ, true_and]; exact Or.inl ⟨⟨(i, j), hlt⟩, rfl⟩, rfl⟩
    have hcov_last : ∀ i : Fin m, ∃ h ∈ l, h.edge = s(Fin.last m, Fin.castSucc i) :=
      fun i ↦ ⟨.single (Fin.last m) (.neg i) (Fin.castSucc i),
        by simp only [l, l2, List.mem_append, List.mem_map, Finset.mem_toList,
             Finset.mem_univ, true_and]; exact Or.inr ⟨i, rfl⟩, rfl⟩
    have hcov : ∀ e ∈ (completeGraph (Fin (m + 1))).edgeSet, ∃ h ∈ l, h.edge = e := fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
      have huv :=
        (completeGraph (Fin (m + 1))).ne_of_adj ((completeGraph (Fin (m + 1))).mem_edgeSet.mp he)
      rcases Fin.eq_castSucc_or_eq_last u with ⟨i, rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last v with ⟨j, rfl⟩ | rfl
      · rcases lt_or_gt_of_ne (fun h ↦ huv (congrArg Fin.castSucc h)) with hlt | hgt
        · exact hcov_lt hlt
        · obtain ⟨h, hh, hhe⟩ := hcov_lt hgt; exact ⟨h, hh, hhe.trans Sym2.eq_swap⟩
      · obtain ⟨h, hh, hhe⟩ := hcov_last i; exact ⟨h, hh, hhe.trans Sym2.eq_swap⟩
      · exact hcov_last j
      · exact (huv rfl).elim
    have hset : (l.map Handshake.edge).toFinset =
        (completeGraph (Fin (m + 1))).edgeSet.toFinite.toFinset := by
      ext e; simp only [List.mem_toFinset, List.mem_map, Set.Finite.mem_toFinset]
      refine ⟨fun ⟨h, hh, heq⟩ ↦ heq ▸ ?_, hcov e⟩
      simp only [l, l1, l2, List.mem_append, List.mem_map, Finset.mem_toList,
        Finset.mem_univ, true_and] at hh
      rcases hh with ⟨q, rfl⟩ | ⟨i, rfl⟩
      · rw [Handshake.edge_double, mem_edgeSet]
        simpa [completeGraph_eq_top] using (Fin.castSucc_injective m).ne q.2.ne
      · rw [Handshake.edge_single, mem_edgeSet]
        simpa [completeGraph_eq_top] using (Fin.castSucc_ne_last i).symm
    have hlen : l.length = (completeGraph (Fin (m + 1))).edgeSet.ncard := by
      rw [← List.length_map Handshake.edge, ← List.toFinset_card_of_nodup hnodup, hset,
        ← Set.ncard_eq_toFinset_card]
    exact (gloveNumber_le_cost ⟨hlen, hcov⟩ hclean).trans
      (cost_le_fintype_card.trans_eq (Fintype.card_fin m))

/-! ### Exact value `gl(K_4) = 3` -/

private def gloveSideFinTwoEquiv : GloveSide (Fin 2) ≃ Fin 4 where
  toFun | ⟨0, .neg⟩ => 0 | ⟨0, .pos⟩ => 1 | ⟨1, .neg⟩ => 2 | ⟨1, .pos⟩ => 3
  invFun | 0 => ⟨0, .neg⟩ | 1 => ⟨0, .pos⟩ | 2 => ⟨1, .neg⟩ | 3 => ⟨1, .pos⟩
  left_inv := by rintro ⟨g, o⟩; fin_cases g <;> cases o <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def stateAt {V G : Type*} (l : List (Handshake V G)) (k : ℕ) : ContamState V G :=
  contamAfter (fun _ ↦ ∅) (l.take k)

private lemma stateAt_succ_of_lt {V G : Type*} (l : List (Handshake V G)) {k : ℕ}
    (hk : k < l.length) : stateAt l (k + 1) = stepContam (stateAt l k) l[k] := by
  dsimp only [stateAt]
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    contamAfter_append, contamAfter_cons, contamAfter_nil]

private lemma stepIsClean_stateAt {V G : Type*} {l : List (Handshake V G)}
    (hc : IsClean l) {k : ℕ} (hk : k < l.length) : stepIsClean (stateAt l k) l[k] := by
  have hsplit : l.take k ++ l[k] :: l.drop (k + 1) = l := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  rw [isClean_def, ← hsplit, isCleanFrom_append, isCleanFrom_cons] at hc; exact hc.2.1

private lemma stateAt_mono {V G : Type*} (l : List (Handshake V G)) {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (s : GloveSide G) : stateAt l k₁ s ⊆ stateAt l k₂ s := by
  induction hle with
  | refl => exact Set.Subset.rfl
  | @step m _ ih =>
    by_cases hm : m < l.length
    · rw [stateAt_succ_of_lt l hm]; exact ih.trans (subset_stepContam _ _ _)
    · have htake : l.take (m + 1) = l.take m :=
        (List.take_of_length_le (by omega)).trans (List.take_of_length_le (by omega)).symm
      dsimp only [stateAt]; rwa [htake]

private lemma orientation_eq_flip_of_ne {o₁ o₂ : Orientation} (hne : o₁ ≠ o₂) :
    o₁ = o₂.flip := by
  cases o₁ <;> cases o₂ <;> first | exact (hne rfl).elim | rfl

private lemma glove_ne_of_mem_singleton {g₁ g₂ : Fin 2} {o₁ o₂ : Orientation}
    {S : Set (GloveSide (Fin 2))} (hS : S ⊆ {⟨g₂, o₂⟩}) (hm : ⟨g₁, o₁⟩ ∈ S) (hne : g₁ ≠ g₂) :
    False :=
  hne (congrArg GloveSide.glove (Set.mem_singleton_iff.mp (hS hm)))

private lemma self_touch_single_at {l : List (Handshake (GloveSide (Fin 2)) (Fin 2))}
    (hc : IsClean l)
    (hform : ∀ h ∈ l, (∃ a, h = .single a a a.flip) ∨ (∃ a b hab, h = .double a a b hab b))
    {k : ℕ} (hk : k < l.length) {g : Fin 2} (he : l[k].edge = s(.pos g, .neg g)) :
    (∀ o : Orientation, stateAt l k ⟨g, o⟩ ⊆ {⟨g, o⟩}) ∧
    (∀ o : Orientation, ⟨g, o⟩ ∈ stateAt l (k + 1) ⟨g, o⟩) := by
  rcases hform l[k] (List.getElem_mem hk) with ⟨a, ha⟩ | ⟨a, b, hab, hdbl⟩
  · have hga : a.glove = g := by
      rw [ha, Handshake.edge_single] at he
      rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact congrArg GloveSide.glove h1
    have hclean := stepIsClean_stateAt hc hk; rw [ha, stepIsClean_single] at hclean
    have hsucc := stateAt_succ_of_lt l hk; rw [ha] at hsucc
    have h1 : ⟨g, a.side⟩ = a := GloveSide.ext hga.symm rfl
    have h2 : ⟨g, a.side.flip⟩ = a.flip := GloveSide.ext hga.symm rfl
    refine ⟨fun o ↦ ?_, fun o ↦ ?_⟩
    · by_cases ho : o = a.side
      · subst ho; simpa [h1] using hclean.1
      · rw [orientation_eq_flip_of_ne ho]; simpa [h2] using hclean.2
    · rw [hsucc]; by_cases ho : o = a.side
      · subst ho; rw [h1, stepContam_single_left]; exact Set.mem_union_right _ rfl
      · rw [orientation_eq_flip_of_ne ho, h2, stepContam_single_right]
        exact Set.mem_union_right _ rfl
  · rw [hdbl, Handshake.edge_double] at he
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact (hab rfl).elim

private lemma self_touch_cross_at {l : List (Handshake (GloveSide (Fin 2)) (Fin 2))}
    (hc : IsClean l)
    (hform : ∀ h ∈ l, (∃ a, h = .single a a a.flip) ∨ (∃ a b hab, h = .double a a b hab b))
    {k : ℕ} (hk : k < l.length) {o₀ o₁ : Orientation} (he : l[k].edge = s(⟨0, o₀⟩, ⟨1, o₁⟩)) :
    (stateAt l k ⟨0, o₀⟩ ⊆ {⟨0, o₀⟩} ∧ stateAt l k ⟨1, o₁⟩ ⊆ {⟨1, o₁⟩}) ∧
    (⟨0, o₀⟩ ∈ stateAt l (k + 1) ⟨0, o₀⟩ ∧ ⟨1, o₁⟩ ∈ stateAt l (k + 1) ⟨1, o₁⟩) ∧
    (stateAt l (k + 1) ⟨0, o₀.flip⟩ = stateAt l k ⟨0, o₀.flip⟩ ∪ stateAt l k ⟨1, o₁.flip⟩ ∧
     stateAt l (k + 1) ⟨1, o₁.flip⟩ = stateAt l k ⟨0, o₀.flip⟩ ∪ stateAt l k ⟨1, o₁.flip⟩) := by
  have hab01 : (⟨0, o₀⟩ : GloveSide (Fin 2)).glove ≠ (⟨1, o₁⟩ : GloveSide (Fin 2)).glove := by
    simp
  let hd : Handshake (GloveSide (Fin 2)) (Fin 2) := .double ⟨0, o₀⟩ ⟨0, o₀⟩ ⟨1, o₁⟩ hab01 ⟨1, o₁⟩
  have hlk : l[k] = hd ∨ l[k] = hd.flip := by
    rcases hform l[k] (List.getElem_mem hk) with ⟨a, ha⟩ | ⟨a, b, hab, hdbl⟩
    · rw [ha, Handshake.edge_single] at he
      rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (have := congrArg GloveSide.glove h1; have := congrArg GloveSide.glove h2
         simp at *; omega)
    · rw [hdbl]; rw [hdbl, Handshake.edge_double] at he
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hclean : stepIsClean (stateAt l k) hd := by
    have hck := stepIsClean_stateAt hc hk
    rcases hlk with h1 | h2; · rwa [h1] at hck
    · rwa [h2, stepIsClean_flip] at hck
  have hsucc : stateAt l (k + 1) = stepContam (stateAt l k) hd := by
    rw [stateAt_succ_of_lt l hk]; rcases hlk with h1 | h2; · rw [h1]
    · rw [h2, stepContam_flip]
  rw [stepIsClean_double] at hclean; rw [hsucc]
  exact ⟨hclean,
    ⟨by dsimp only [hd]; rw [stepContam_double_left]; exact Set.mem_union_right _ rfl,
     by dsimp only [hd]; rw [stepContam_double_right]; exact Set.mem_union_right _ rfl⟩,
    ⟨stepContam_double_mid_left _ _ _ _ _ _, stepContam_double_mid_right _ _ _ _ _ _⟩⟩

/-- The complete graph `K_4` has glove number `gl(K_4) = 3`. -/
theorem gloveNumber_completeGraph_four : gloveNumber (completeGraph (Fin 4)) = 3 := by
  refine le_antisymm (gloveNumber_completeGraph_le 4) ?_
  by_contra hlt
  have hiso : ∀ v : Fin 4, ¬ (completeGraph (Fin 4)).IsIsolated v := fun v ↦ by
    rw [← SimpleGraph.exists_adj_iff_not_isIsolated]
    fin_cases v; · exact ⟨1, by decide⟩
    all_goals exact ⟨0, by decide⟩
  have hge : 2 ≤ gloveNumber (completeGraph (Fin 4)) := by
    simpa using ceil_half_card_le_gloveNumber hiso
  classical
  obtain ⟨l₀, hs₀, hc₀, hcost₀⟩ :=
    exists_clean_handshakeSeq_cost_eq_gloveNumber (completeGraph (Fin 4))
  obtain ⟨g₀, g₁, hg₀₁, hused⟩ := Set.ncard_eq_two.mp (by rw [← cost_def l₀]; omega)
  let fg : ℕ → Fin 2 := fun g ↦ if g = g₀ then 0 else 1
  have hinj_fg : Set.InjOn fg (usedGloves l₀) := fun a ha b hb heq ↦ by
    rw [hused] at ha hb
    by_cases h1 : a = g₀ <;> by_cases h2 : b = g₀ <;> simp [fg, h1, h2] at heq ha hb <;> omega
  have hex_side : ∀ v : Fin 4, ∃ s : GloveSide ℕ, ∃ h ∈ l₀, h.TouchesSide v s := fun v ↦ by
    obtain ⟨w, hvw⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr (hiso v)
    obtain ⟨h, hh, hhe⟩ := hs₀.2 s(v, w) ((completeGraph (Fin 4)).mem_edgeSet.mpr hvw)
    obtain ⟨_, s, _, hts⟩ :=
      Handshake.exists_touchesGlove_of_mem_edge (hhe ▸ Sym2.mem_mk_left v w)
    exact ⟨s, h, hh, hts⟩
  let rawSide : Fin 4 → GloveSide ℕ := fun v ↦ (hex_side v).choose
  have hraw_spec : ∀ v : Fin 4, ∃ h ∈ l₀, h.TouchesSide v (rawSide v) :=
    fun v ↦ (hex_side v).choose_spec
  have hraw_used : ∀ {h : Handshake (Fin 4) ℕ} {v : Fin 4} {s : GloveSide ℕ},
      h ∈ l₀ → h.TouchesSide v s → s.glove ∈ usedGloves l₀ := fun hh hts ↦
    mem_usedGloves.mpr ⟨_, hh, Handshake.touchesGlove_mem_usedGloves ⟨_, rfl, hts⟩⟩
  let sideOf : Fin 4 → GloveSide (Fin 2) := fun v ↦ (rawSide v).map fg
  have hsideOf_inj : Function.Injective sideOf := fun v₁ v₂ heq ↦ by
    obtain ⟨h₁, hh₁, ht₁⟩ := hraw_spec v₁; obtain ⟨h₂, hh₂, ht₂⟩ := hraw_spec v₂
    have hg := hinj_fg (hraw_used hh₁ ht₁) (hraw_used hh₂ ht₂) (congrArg GloveSide.glove heq)
    have hs := GloveSide.ext hg (by simpa [sideOf] using congrArg GloveSide.side heq)
    exact hc₀.touchesSide_unique hh₁ hh₂ (hs ▸ ht₁) ht₂
  have hbij_comp :=
    Finite.injective_iff_bijective.mp (gloveSideFinTwoEquiv.injective.comp hsideOf_inj)
  let eV : Fin 4 ≃ GloveSide (Fin 2) := Equiv.ofBijective sideOf ⟨hsideOf_inj, fun s ↦ by
    obtain ⟨v, hv⟩ := hbij_comp.2 (gloveSideFinTwoEquiv s)
    exact ⟨v, gloveSideFinTwoEquiv.injective hv⟩⟩
  have heV_touch : ∀ {h : Handshake (Fin 4) ℕ} {v : Fin 4} {s : GloveSide ℕ},
      h ∈ l₀ → h.TouchesSide v s → eV v = s.map fg := fun {h v s} hh hts ↦ by
    obtain ⟨w, hw⟩ := eV.surjective (s.map fg); obtain ⟨h', hh', ht'⟩ := hraw_spec w
    change (rawSide w).map fg = s.map fg at hw
    have hg := hinj_fg (hraw_used hh' ht') (hraw_used hh hts) (congrArg GloveSide.glove hw)
    have hs := GloveSide.ext hg (by simpa using congrArg GloveSide.side hw)
    exact (hc₀.touchesSide_unique hh hh' hts (hs ▸ ht')) ▸ hw
  let l : List (Handshake (GloveSide (Fin 2)) (Fin 2)) := mapHandshakeList eV fg l₀ hinj_fg
  have hc : IsClean l :=
    isCleanFrom_mapHandshakeList eV fg hinj_fg Set.Subset.rfl (fun _ _ ↦ by simp) hc₀
  have hform : ∀ h ∈ l, (∃ a, h = .single a a a.flip) ∨
      (∃ a b hab, h = .double a a b hab b) := fun h hh ↦ by
    obtain ⟨h', hh', rfl⟩ := mem_mapHandshakeList_iff.mp hh
    cases h' with
    | single x a y =>
      have hx := heV_touch hh' (Or.inl ⟨rfl, rfl⟩)
      have hy : eV y = (a.map fg).flip := by
        simpa using heV_touch hh'
          (Or.inr ⟨rfl, rfl⟩ : (Handshake.single x a y).TouchesSide y a.flip)
      exact Or.inl ⟨a.map fg, by
        change Handshake.single (eV x) (a.map fg) (eV y) = _; rw [hx, hy]⟩
    | double x a b hab y =>
      have hx := heV_touch hh' (Or.inl ⟨rfl, rfl⟩); have hy := heV_touch hh' (Or.inr ⟨rfl, rfl⟩)
      exact Or.inr ⟨a.map fg, b.map fg, _, by
        change Handshake.double (eV x) (a.map fg) (b.map fg) _ (eV y) = _; rw [hx, hy]⟩
  have hcov : ∀ u v : GloveSide (Fin 2), u ≠ v → ∃ k : ℕ, ∃ hk : k < l.length,
      l[k].edge = s(u, v) := fun u v huv ↦ by
    have hed : s(eV.symm u, eV.symm v) ∈ (completeGraph (Fin 4)).edgeSet := by
      rw [mem_edgeSet]; simpa [completeGraph_eq_top] using eV.symm.injective.ne huv
    obtain ⟨h', hh', hhe'⟩ := hs₀.2 _ hed
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (mem_mapHandshakeList_iff.mpr ⟨h', hh', rfl⟩)
    exact ⟨k, hk, by rw [hget, Handshake.mapOn_edge, hhe']; simp⟩
  obtain ⟨i₀, hi₀, he_i₀⟩ := hcov (.pos 0) (.neg 0) (by decide)
  obtain ⟨i₁, hi₁, he_i₁⟩ := hcov (.pos 1) (.neg 1) (by decide)
  have hs_i₀ := self_touch_single_at hc hform hi₀ he_i₀
  have hs_i₁ := self_touch_single_at hc hform hi₁ he_i₁
  have hside_or : ∀ {c : ℕ} (hc_lt : c < l.length) {o₀ o₁ : Orientation},
      l[c].edge = s(⟨0, o₀⟩, ⟨1, o₁⟩) → (c < i₀ ∧ c < i₁) ∨ (i₀ < c ∧ i₁ < c) := by
    intro c hc_lt o₀ o₁ he_c
    have hcr := self_touch_cross_at hc hform hc_lt he_c
    have hci₀ : c ≠ i₀ := fun heq ↦ by
      subst heq; rw [he_c] at he_i₀
      rcases Sym2.eq_iff.mp he_i₀ with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        exact absurd (congrArg GloveSide.glove h2) (by simp)
    have hci₁ : c ≠ i₁ := fun heq ↦ by
      subst heq; rw [he_c] at he_i₁
      rcases Sym2.eq_iff.mp he_i₁ with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact absurd (congrArg GloveSide.glove h1) (by simp)
    have hnb₀₁ : ¬ (i₀ < c ∧ c < i₁) := fun ⟨h1, h2⟩ ↦
      glove_ne_of_mem_singleton (hs_i₁.1 o₁.flip) (stateAt_mono l h2 ⟨1, o₁.flip⟩
        (by rw [hcr.2.2.2]; exact Or.inl (stateAt_mono l h1 _ (hs_i₀.2 o₀.flip)))) (by decide)
    have hnb₁₀ : ¬ (i₁ < c ∧ c < i₀) := fun ⟨h1, h2⟩ ↦
      glove_ne_of_mem_singleton (hs_i₀.1 o₀.flip) (stateAt_mono l h2 ⟨0, o₀.flip⟩
        (by rw [hcr.2.2.1]; exact Or.inr (stateAt_mono l h1 _ (hs_i₁.2 o₁.flip)))) (by decide)
    omega
  have hearly_ord : ∀ {c c' : ℕ} (hc_lt : c < l.length) (hc'_lt : c' < l.length)
      {o₀ o₁ p₀ p₁ : Orientation}, (o₀, o₁) ≠ (p₀, p₁) →
      l[c].edge = s(⟨0, o₀⟩, ⟨1, o₁⟩) → l[c'].edge = s(⟨0, p₀⟩, ⟨1, p₁⟩) →
      ¬ (c < c' ∧ c' < i₀ ∧ c' < i₁) := by
    intro c c' hc_lt hc'_lt o₀ o₁ p₀ p₁ hne_op he_c he_c' ⟨hcc', hc'0, hc'1⟩
    have hcr := self_touch_cross_at hc hform hc_lt he_c
    have hcr' := self_touch_cross_at hc hform hc'_lt he_c'
    by_cases ho : o₀ = p₀
    · have hp : o₁ = p₁.flip := orientation_eq_flip_of_ne fun h ↦ hne_op (Prod.ext ho h)
      have hm1 : ⟨1, o₁⟩ ∈ stateAt l c' ⟨1, p₁.flip⟩ := hp ▸ stateAt_mono l hcc' _ hcr.2.1.2
      exact glove_ne_of_mem_singleton (hs_i₀.1 p₀.flip)
        (stateAt_mono l hc'0 ⟨0, p₀.flip⟩ (by rw [hcr'.2.2.1]; exact Or.inr hm1)) (by decide)
    · have ho' : o₀ = p₀.flip := orientation_eq_flip_of_ne ho
      have hm1 : ⟨0, o₀⟩ ∈ stateAt l c' ⟨0, p₀.flip⟩ := ho' ▸ stateAt_mono l hcc' _ hcr.2.1.1
      exact glove_ne_of_mem_singleton (hs_i₁.1 p₁.flip)
        (stateAt_mono l hc'1 ⟨1, p₁.flip⟩ (by rw [hcr'.2.2.2]; exact Or.inl hm1)) (by decide)
  have hlate_ord : ∀ {c c' : ℕ} (hc_lt : c < l.length) (hc'_lt : c' < l.length)
      {o₀ o₁ p₀ p₁ : Orientation}, (o₀, o₁) ≠ (p₀, p₁) →
      l[c].edge = s(⟨0, o₀⟩, ⟨1, o₁⟩) → l[c'].edge = s(⟨0, p₀⟩, ⟨1, p₁⟩) →
      ¬ (i₀ < c ∧ i₁ < c ∧ c < c') := by
    intro c c' hc_lt hc'_lt o₀ o₁ p₀ p₁ hne_op he_c he_c' ⟨h0c, h1c, hcc'⟩
    have hcr := self_touch_cross_at hc hform hc_lt he_c
    have hcr' := self_touch_cross_at hc hform hc'_lt he_c'
    by_cases ho : p₀ = o₀
    · have hp : p₁ = o₁.flip := orientation_eq_flip_of_ne fun h ↦ hne_op (Prod.ext ho.symm h.symm)
      have hm : ⟨0, o₀.flip⟩ ∈ stateAt l (c + 1) ⟨1, p₁⟩ := by
        rw [hp, hcr.2.2.2]; exact Or.inl (stateAt_mono l h0c _ (hs_i₀.2 o₀.flip))
      exact glove_ne_of_mem_singleton hcr'.1.2 (stateAt_mono l hcc' _ hm) (by decide)
    · have ho' : p₀ = o₀.flip := orientation_eq_flip_of_ne ho
      have hm : ⟨1, o₁.flip⟩ ∈ stateAt l (c + 1) ⟨0, p₀⟩ := by
        rw [ho', hcr.2.2.1]; exact Or.inr (stateAt_mono l h1c _ (hs_i₁.2 o₁.flip))
      exact glove_ne_of_mem_singleton hcr'.1.1 (stateAt_mono l hcc' _ hm) (by decide)
  let tag : Fin 3 → Orientation × Orientation := fun a ↦
    if a = 0 then (.pos, .pos) else if a = 1 then (.pos, .neg) else (.neg, .pos)
  have htag_ne : ∀ {a b : Fin 3}, a ≠ b → tag a ≠ tag b := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have hex_c : ∀ a : Fin 3, ∃ k : ℕ, ∃ hk : k < l.length,
      l[k].edge = s(⟨0, (tag a).1⟩, ⟨1, (tag a).2⟩) := fun a ↦
    hcov ⟨0, (tag a).1⟩ ⟨1, (tag a).2⟩ (by simp)
  let cIdx : Fin 3 → ℕ := fun a ↦ (hex_c a).choose
  have hc_lt : ∀ a : Fin 3, cIdx a < l.length := fun a ↦ (hex_c a).choose_spec.1
  have hc_edge : ∀ a : Fin 3, (l[cIdx a]'(hc_lt a)).edge = s(⟨0, (tag a).1⟩, ⟨1, (tag a).2⟩) :=
    fun a ↦ (hex_c a).choose_spec.2
  have hc_ne : ∀ {a b : Fin 3}, a ≠ b → cIdx a ≠ cIdx b := fun {a b} hab heq ↦ by
    have hed : ∀ k (hk : k < l.length), k = cIdx b →
        (l[k]'hk).edge = s(⟨0, (tag b).1⟩, ⟨1, (tag b).2⟩) := by rintro _ _ rfl; exact hc_edge b
    rcases Sym2.eq_iff.mp ((hc_edge a).symm.trans (hed _ (hc_lt a) heq)) with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact htag_ne hab (Prod.ext (congrArg GloveSide.side h1) (congrArg GloveSide.side h2))
    · exact absurd (congrArg GloveSide.glove h1) (by simp)
  have hno_pair : ∀ {a b : Fin 3}, a ≠ b →
      ¬ ((cIdx a < i₀ ∧ cIdx a < i₁) ∧ (cIdx b < i₀ ∧ cIdx b < i₁)) ∧
      ¬ ((i₀ < cIdx a ∧ i₁ < cIdx a) ∧ (i₀ < cIdx b ∧ i₁ < cIdx b)) := fun {a b} hab ↦
    ⟨fun ⟨ha, hb⟩ ↦ (lt_or_gt_of_ne (hc_ne hab)).elim
      (fun h ↦ hearly_ord (hc_lt a) (hc_lt b) (htag_ne hab) (hc_edge a) (hc_edge b)
        ⟨h, hb.1, hb.2⟩)
      (fun h ↦ hearly_ord (hc_lt b) (hc_lt a) (htag_ne hab.symm) (hc_edge b) (hc_edge a)
        ⟨h, ha.1, ha.2⟩),
     fun ⟨ha, hb⟩ ↦ (lt_or_gt_of_ne (hc_ne hab)).elim
      (fun h ↦ hlate_ord (hc_lt a) (hc_lt b) (htag_ne hab) (hc_edge a) (hc_edge b)
        ⟨ha.1, ha.2, h⟩)
      (fun h ↦ hlate_ord (hc_lt b) (hc_lt a) (htag_ne hab.symm) (hc_edge b) (hc_edge a)
        ⟨hb.1, hb.2, h⟩)⟩
  rcases hside_or (hc_lt 0) (hc_edge 0) with h0 | h0 <;>
    rcases hside_or (hc_lt 1) (hc_edge 1) with h1 | h1
  · exact (hno_pair (by decide : (0 : Fin 3) ≠ 1)).1 ⟨h0, h1⟩
  · rcases hside_or (hc_lt 2) (hc_edge 2) with h2 | h2
    · exact (hno_pair (by decide : (0 : Fin 3) ≠ 2)).1 ⟨h0, h2⟩
    · exact (hno_pair (by decide : (1 : Fin 3) ≠ 2)).2 ⟨h1, h2⟩
  · rcases hside_or (hc_lt 2) (hc_edge 2) with h2 | h2
    · exact (hno_pair (by decide : (1 : Fin 3) ≠ 2)).1 ⟨h1, h2⟩
    · exact (hno_pair (by decide : (0 : Fin 3) ≠ 2)).2 ⟨h0, h2⟩
  · exact (hno_pair (by decide : (0 : Fin 3) ≠ 1)).2 ⟨h0, h1⟩

end Papers.arxiv_2610_17602
