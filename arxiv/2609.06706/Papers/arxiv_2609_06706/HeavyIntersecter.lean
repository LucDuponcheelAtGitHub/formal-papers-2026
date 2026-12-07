module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Wilson, "Rainbow paths in directed
   graphs", arXiv:2609.06706, https://arxiv.org/abs/2609.06706v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06706.Cover

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heavy Intersector and Avoiding Extension Lemmas

This module formalizes the middle steps of Section 4 of Chase Wilson's "Rainbow paths in directed
graphs" (`arXiv:2609.06706`):

- Double-counting lower bound and the heavy intersector lemma (`claim_heavy_intersecter_sum`,
  `lemma_heavy_intersecter`), extracting a linear-size vertex set `B` hit `≥ ε₄ d` times by every
  cover suffix `P' - P`.
- The avoiding-extension lemma (`lemma_avoiding_extension`), producing a valid extension `P'` of
  `P` whose length-`T` extensions avoid `C` and hit `B` at least `ε₄ T / 2` times.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2609_06706

open Finset

public section

section HeavyIntersecter

variable {V α : Type*}

/-- Double-counting claim for the heavy intersector lemma: for each `P' ∈ C`, the sum of
in-degrees from `U_tot = ⋃_{Q ∈ C} U Q` into vertices of `pathSuffix P P'` is at least
`ε₂ * ε₃ * d ^ 2`. -/
theorem claim_heavy_intersecter_sum [Fintype V] [DecidableEq V] {G : Digraph V} {c : V → V → α}
    {v₀ : V} {ε₁ K ε₂ ε₃ : ℝ} {d : ℕ} {P : List V} {C : Finset (List V)}
    {U : List V → Finset V} (hε₂ : 0 ≤ ε₂)
    (htrip : IsShortEndsTriple G c v₀ ε₁ K ε₂ ε₃ d P C U)
    {P' : List V} (hP' : P' ∈ C) :
    ε₂ * ε₃ * (d : ℝ) ^ 2 ≤
      ∑ v ∈ (pathSuffix P P').toFinset,
        ((G.inNeighborSet v ∩ ((C.biUnion U : Finset V) : Set V)).ncard : ℝ) := by
  set U_tot : Finset V := C.biUnion U
  set Q : Finset V := (pathSuffix P P').toFinset
  have hQ_coe : (Q : Set V) = {x : V | x ∈ pathSuffix P P'} := by
    ext x; simp [Q]
  have hsum_eq :
      ∑ v ∈ Q, ((G.inNeighborSet v ∩ (U_tot : Set V)).ncard : ℝ) =
        (G.arcCountBetween U_tot Q : ℝ) := by
    rw [G.arcCountBetween_eq_sum_inNeighbor, Nat.cast_sum]
  have hmono : (G.arcCountBetween (U P') Q : ℝ) ≤ (G.arcCountBetween U_tot Q : ℝ) := by
    have hsub : U P' ⊆ U_tot := Finset.subset_biUnion_of_mem U hP'
    exact Nat.cast_le.mpr (G.arcCountBetween_mono_left hsub Q)
  have hout :
      (#(U P') : ℝ) * (ε₂ * (d : ℝ)) ≤ (G.arcCountBetween (U P') Q : ℝ) := by
    rw [G.arcCountBetween_eq_sum_outNeighbor, Nat.cast_sum]
    calc (#(U P') : ℝ) * (ε₂ * (d : ℝ)) = ∑ _u ∈ U P', (ε₂ * (d : ℝ)) := by simp
      _ ≤ ∑ u ∈ U P', ((G.outNeighborSet u ∩ (Q : Set V)).ncard : ℝ) := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        rw [hQ_coe]
        exact htrip.d3 P' hP' u hu
  have hD2 : ε₃ * (d : ℝ) ≤ (#(U P') : ℝ) := htrip.d2 P' hP'
  have hmul : (ε₃ * (d : ℝ)) * (ε₂ * (d : ℝ)) ≤ (#(U P') : ℝ) * (ε₂ * (d : ℝ)) :=
    mul_le_mul_of_nonneg_right hD2 (mul_nonneg hε₂ (Nat.cast_nonneg d))
  have hring : ε₂ * ε₃ * (d : ℝ) ^ 2 = (ε₃ * (d : ℝ)) * (ε₂ * (d : ℝ)) := by ring
  linarith

/-- Heavy intersector lemma: given a short-ends triple `(P, C, U)`, there exists a vertex set
`B` of size at most `heavyK2 K ε₂ ε₃ * d` such that every suffix `pathSuffix P P'` (`P' ∈ C`)
intersects `B` in at least `heavyEps4 ε₂ ε₃ * d` vertices. -/
theorem lemma_heavy_intersecter [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε ε₁ K ε₂ ε₃ : ℝ} {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hε : 0 < ε) (hK : 0 < K) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃)
    (hd : (1 : ℝ) ≤ ε * (d : ℝ))
    (hno : ∀ Q : List V, IsRainbowPath G c Q → (pathLength Q : ℝ) < (1 - ε) * (d : ℝ))
    {P : List V} {C : Finset (List V)} {U : List V → Finset V}
    (htrip : IsShortEndsTriple G c v₀ ε₁ K ε₂ ε₃ d P C U) :
    ∃ B : Finset V,
      (#B : ℝ) ≤ heavyK2 K ε₂ ε₃ * (d : ℝ) ∧
      ∀ P' ∈ C, heavyEps4 ε₂ ε₃ * (d : ℝ) ≤
        (({x : V | x ∈ pathSuffix P P'} ∩ (B : Set V)).ncard : ℝ) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by nlinarith
  set U_tot : Finset V := C.biUnion U
  have hUtot_eq : (U_tot : Set V) = {u : V | ∃ P' ∈ C, u ∈ U P'} := by
    ext u; simp [U_tot]
  have hUtot_card : (#U_tot : ℝ) ≤ K * (d : ℝ) := by
    rw [← Set.ncard_coe_finset, hUtot_eq]; exact htrip.d1
  set B : Finset V := Finset.univ.filter fun v : V ↦
    ε₂ * ε₃ * (d : ℝ) / 2 ≤ ((G.inNeighborSet v ∩ (U_tot : Set V)).ncard : ℝ)
  refine ⟨B, ?_, ?_⟩
  · have hlow : (#B : ℝ) * (ε₂ * ε₃ * (d : ℝ) / 2) ≤ (G.arcCountBetween U_tot B : ℝ) := by
      rw [G.arcCountBetween_eq_sum_inNeighbor, Nat.cast_sum]
      calc (#B : ℝ) * (ε₂ * ε₃ * (d : ℝ) / 2) =
            ∑ _v ∈ B, (ε₂ * ε₃ * (d : ℝ) / 2) := by simp
        _ ≤ ∑ v ∈ B, ((G.inNeighborSet v ∩ (U_tot : Set V)).ncard : ℝ) :=
            Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
    have hhigh : (G.arcCountBetween U_tot B : ℝ) ≤ (#U_tot : ℝ) * (d : ℝ) := by
      have h1 := G.arcCountBetween_mono_right U_tot (Finset.subset_univ B)
      rw [G.arcCountBetween_univ_right] at h1
      have h2 : ∑ u ∈ U_tot, G.outDegree u = #U_tot * d := by simp [hreg.outDegree_eq]
      rw [h2] at h1
      exact_mod_cast h1
    have hhigh2 : (#B : ℝ) * (ε₂ * ε₃ * (d : ℝ) / 2) ≤ K * (d : ℝ) * (d : ℝ) := by
      have hmul : (#U_tot : ℝ) * (d : ℝ) ≤ K * (d : ℝ) * (d : ℝ) :=
        mul_le_mul_of_nonneg_right hUtot_card (le_of_lt hd_pos)
      linarith
    have hpos_div : 0 < ε₂ * ε₃ * (d : ℝ) / 2 := by positivity
    rw [heavyK2_def]
    have hdiv : (#B : ℝ) ≤ K * (d : ℝ) * (d : ℝ) / (ε₂ * ε₃ * (d : ℝ) / 2) :=
      (le_div_iff₀ hpos_div).mpr hhigh2
    have hsimp : K * (d : ℝ) * (d : ℝ) / (ε₂ * ε₃ * (d : ℝ) / 2) =
        2 * K / (ε₂ * ε₃) * (d : ℝ) := by
      field_simp
    rwa [hsimp] at hdiv
  · intro P' hP'
    set Q : Finset V := (pathSuffix P P').toFinset
    have hsum := claim_heavy_intersecter_sum (le_of_lt hε₂) htrip hP'
    have hQcard : #Q ≤ d := by
      have hP'valid := (htrip.isPathCover.valid_and_prefix hP').1
      have hlt : (pathLength P' : ℝ) < (1 - ε) * (d : ℝ) := hno P' hP'valid.isRainbowPath
      have hlen_lt : (pathLength P' : ℝ) + 1 < (d : ℝ) := by linarith
      have hlen_le : pathLength P' + 1 ≤ d := Nat.le_of_lt (by exact_mod_cast hlen_lt)
      have hP'len : P'.length = pathLength P' + 1 := by
        have := hP'valid.isRainbowPath.isDirectedPath.length_pos
        simp only [pathLength_def]; omega
      exact le_trans (List.toFinset_card_le _) (le_trans (length_pathSuffix_le P P') (by omega))
    have hsplit :
        ∑ v ∈ Q, ((G.inNeighborSet v ∩ (U_tot : Set V)).ncard : ℝ) =
          (∑ v ∈ Q ∩ B, ((G.inNeighborSet v ∩ (U_tot : Set V)).ncard : ℝ)) +
            (∑ v ∈ Q \ B, ((G.inNeighborSet v ∩ (U_tot : Set V)).ncard : ℝ)) := by
      have hunion : Q ∩ B ∪ Q \ B = Q := by
        ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun v h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2), hunion]
    have hinB :
        ∑ v ∈ Q ∩ B, ((G.inNeighborSet v ∩ (U_tot : Set V)).ncard : ℝ) ≤
          (#(Q ∩ B) : ℝ) * (d : ℝ) := by
      calc ∑ v ∈ Q ∩ B, ((G.inNeighborSet v ∩ (U_tot : Set V)).ncard : ℝ)
          ≤ ∑ _v ∈ Q ∩ B, (d : ℝ) := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            have hle : (G.inNeighborSet v ∩ (U_tot : Set V)).ncard ≤ G.inDegree v := by
              rw [Digraph.inDegree_eq_ncard]
              exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
            rw [hreg.inDegree_eq v] at hle
            exact Nat.cast_le.mpr hle
        _ = (#(Q ∩ B) : ℝ) * (d : ℝ) := by simp
    have hnotB :
        ∑ v ∈ Q \ B, ((G.inNeighborSet v ∩ (U_tot : Set V)).ncard : ℝ) ≤
          (d : ℝ) * (ε₂ * ε₃ * (d : ℝ) / 2) := by
      have h1 :
          ∑ v ∈ Q \ B, ((G.inNeighborSet v ∩ (U_tot : Set V)).ncard : ℝ) ≤
            ∑ _v ∈ Q \ B, (ε₂ * ε₃ * (d : ℝ) / 2) := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hvB : v ∉ B := (Finset.mem_sdiff.mp hv).2
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hvB
        exact le_of_lt hvB
      have h2 : (#(Q \ B) : ℝ) ≤ (d : ℝ) :=
        Nat.cast_le.mpr (le_trans (Finset.card_le_card Finset.sdiff_subset) hQcard)
      have h3 : ∑ _v ∈ Q \ B, (ε₂ * ε₃ * (d : ℝ) / 2) =
          (#(Q \ B) : ℝ) * (ε₂ * ε₃ * (d : ℝ) / 2) := by simp
      rw [h3] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
    have hQB_eq : ({x : V | x ∈ pathSuffix P P'} ∩ (B : Set V)).ncard = #(Q ∩ B) := by
      rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [Q]
    rw [hQB_eq, heavyEps4_def]
    have hcomb : ε₂ * ε₃ * (d : ℝ) ^ 2 ≤
        (#(Q ∩ B) : ℝ) * (d : ℝ) + (d : ℝ) * (ε₂ * ε₃ * (d : ℝ) / 2) := by linarith
    have hgoal : (ε₂ * ε₃ / 2 * (d : ℝ)) * (d : ℝ) ≤ (#(Q ∩ B) : ℝ) * (d : ℝ) := by linarith
    exact le_of_mul_le_mul_right hgoal hd_pos

end HeavyIntersecter

section AvoidingExtension

variable {V α : Type*}

/-- Every vertex in `pathSuffix P R` (for a nodup path `R` extending nonempty `P` ending at `w`)
is either `w` or lies in `R \ P`. -/
private lemma mem_pathSuffix_eq_or_notMem {P R : List V} {w : V}
    (hlast : P.getLast? = some w) (hpre : P <+: R) (hnd : R.Nodup) {x : V}
    (hx : x ∈ pathSuffix P R) : x = w ∨ (x ∈ R ∧ x ∉ P) := by
  have hPne : P ≠ [] := fun h ↦ by simp [h] at hlast
  have hPeq : P = P.dropLast ++ [w] := by
    have h2 : P.getLast hPne = w :=
      Option.some.inj ((List.getLast?_eq_some_getLast hPne).symm.trans hlast)
    rw [← h2]; exact (List.dropLast_append_getLast hPne).symm
  rcases hpre with ⟨t, rfl⟩
  have hsuf : pathSuffix P (P ++ t) = w :: t := by
    rw [pathSuffix_def, ← List.length_dropLast]
    have hrew : P ++ t = P.dropLast ++ (w :: t) := by
      conv_lhs => rw [hPeq]
      simp [List.append_assoc]
    rw [hrew, List.drop_left]
  rw [hsuf, List.mem_cons] at hx
  rcases hx with rfl | hxt
  · exact Or.inl rfl
  · right
    refine ⟨List.mem_append_right P hxt, fun hxP ↦ ?_⟩
    exact (List.nodup_append.mp hnd).2.2 x hxP x hxt rfl

/-- Avoiding extension lemma: given a valid path `P`, a cover `C` of `P`, a set `B` intersecting
every suffix `pathSuffix P Q` (`Q ∈ C`) in at least `ε₄ * d` vertices, and a step length `T ≥ 1`
with `T + 1 < ε₄ * d / 2`, there exists a valid extension `P'` of `P` such that:
1. no path in `C` is a prefix of `P'` or of any valid extension `P''` of `P'` of length `≤ T`,
2. every valid extension `P''` of `P'` of exact extension length `T` has at least `ε₄ * T / 2`
   vertices of `B` in `V(P'') \ V(P')`. -/
theorem lemma_avoiding_extension [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε ε₁ ε₄ : ℝ} {d T : ℕ} (hε : 0 < ε) (hε₄ : 0 < ε₄) (hT : 1 ≤ T)
    (hTd : (T : ℝ) + 1 < ε₄ * (d : ℝ) / 2)
    (hno : ∀ Q : List V, IsRainbowPath G c Q → (pathLength Q : ℝ) < (1 - ε) * (d : ℝ))
    {P : List V} {C : Finset (List V)} {B : Finset V}
    (hP : IsValidPath G c v₀ ε₁ d P) (hcov : IsPathCover G c v₀ ε₁ d P C)
    (hB : ∀ Q ∈ C, ε₄ * (d : ℝ) ≤ (({x : V | x ∈ pathSuffix P Q} ∩ (B : Set V)).ncard : ℝ)) :
    ∃ P' : List V,
      IsValidPath G c v₀ ε₁ d P' ∧
      P <+: P' ∧
      (∀ R ∈ C, ¬ (R <+: P')) ∧
      (∀ P'' : List V, IsValidPath G c v₀ ε₁ d P'' → P' <+: P'' →
        pathLength P'' - pathLength P' ≤ T → ∀ R ∈ C, ¬ (R <+: P'')) ∧
      (∀ P'' : List V, IsValidPath G c v₀ ε₁ d P'' → P' <+: P'' →
        pathLength P'' - pathLength P' = T →
        ε₄ * (T : ℝ) / 2 ≤ (({x : V | x ∈ P'' ∧ x ∉ P'} ∩ (B : Set V)).ncard : ℝ)) := by
  classical
  have hPne : P ≠ [] := hP.isRainbowPath.isDirectedPath.ne_nil
  obtain ⟨w, hw⟩ : ∃ w, P.getLast? = some w :=
    ⟨P.getLast hPne, List.getLast?_eq_some_getLast hPne⟩
  by_contra hnone
  have hiter : ∀ k : ℕ, ∃ Pk : List V,
      IsValidPath G c v₀ ε₁ d Pk ∧
      P <+: Pk ∧
      (∀ R ∈ C, ¬ (R <+: Pk)) ∧
      pathLength Pk = pathLength P + k * T ∧
      (({x : V | x ∈ Pk ∧ x ∉ P} ∩ (B : Set V)).ncard : ℝ) ≤
        (k : ℝ) * (ε₄ * (T : ℝ) / 2) := by
    intro k
    induction k with
    | zero =>
      refine ⟨P, hP, List.prefix_refl P, ?_, by simp, ?_⟩
      · intro R hRC hRP
        have hPR : P <+: R := (hcov.valid_and_prefix hRC).2
        have hEq : R = P := List.IsPrefix.eq_of_length hRP
          (le_antisymm hRP.length_le hPR.length_le)
        subst hEq
        have hsuf : pathSuffix R R = [w] := pathSuffix_self hw
        have hle1 : (({x : V | x ∈ pathSuffix R R} ∩ (B : Set V)).ncard : ℝ) ≤ 1 := by
          rw [hsuf]
          have hsub : {x : V | x ∈ ([w] : List V)} ∩ (B : Set V) ⊆ {w} := fun x hx ↦ by
            simpa using hx.1
          have hcard := Set.ncard_le_ncard hsub (Set.finite_singleton w)
          rw [Set.ncard_singleton] at hcard
          exact_mod_cast hcard
        have hBR := hB R hRC
        have hTR : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
        linarith
      · simp
    | succ k ih =>
      obtain ⟨Pk, hPk, hPPk, hPkNoC, hPkLen, hPkB⟩ := ih
      by_cases hcond1 : ∀ P'' : List V, IsValidPath G c v₀ ε₁ d P'' → Pk <+: P'' →
          pathLength P'' - pathLength Pk ≤ T → ∀ R ∈ C, ¬ (R <+: P'')
      · have hnot2 : ¬ (∀ P'' : List V, IsValidPath G c v₀ ε₁ d P'' → Pk <+: P'' →
            pathLength P'' - pathLength Pk = T →
            ε₄ * (T : ℝ) / 2 ≤ (({x : V | x ∈ P'' ∧ x ∉ Pk} ∩ (B : Set V)).ncard : ℝ)) :=
          fun h2 ↦ hnone ⟨Pk, hPk, hPPk, hPkNoC, hcond1, h2⟩
        push Not at hnot2
        obtain ⟨Pnext, hPnext, hPkNext, hNextLen, hNextB⟩ := hnot2
        have hlen_le : pathLength Pk ≤ pathLength Pnext := by
          have := hPkNext.length_le; simp only [pathLength_def]; omega
        have hlen_eq : pathLength Pnext = pathLength P + (k + 1) * T := by
          have : (k + 1) * T = k * T + T := by ring
          omega
        have hB_next : (({x : V | x ∈ Pnext ∧ x ∉ P} ∩ (B : Set V)).ncard : ℝ) ≤
            ((k + 1 : ℕ) : ℝ) * (ε₄ * (T : ℝ) / 2) := by
          have hsub : {x : V | x ∈ Pnext ∧ x ∉ P} ∩ (B : Set V) ⊆
              ({x : V | x ∈ Pk ∧ x ∉ P} ∩ (B : Set V)) ∪
                ({x : V | x ∈ Pnext ∧ x ∉ Pk} ∩ (B : Set V)) := fun x hx ↦ by
            by_cases hxPk : x ∈ Pk
            · exact Or.inl ⟨⟨hxPk, hx.1.2⟩, hx.2⟩
            · exact Or.inr ⟨⟨hx.1.1, hxPk⟩, hx.2⟩
          have hcard : (({x : V | x ∈ Pnext ∧ x ∉ P} ∩ (B : Set V)).ncard : ℝ) ≤
              (({x : V | x ∈ Pk ∧ x ∉ P} ∩ (B : Set V)).ncard : ℝ) +
                (({x : V | x ∈ Pnext ∧ x ∉ Pk} ∩ (B : Set V)).ncard : ℝ) := by
            exact_mod_cast le_trans (Set.ncard_le_ncard hsub (Set.toFinite _))
              (Set.ncard_union_le _ _)
          rw [Nat.cast_add, Nat.cast_one]
          linarith
        exact ⟨Pnext, hPnext, hPPk.trans hPkNext,
          hcond1 Pnext hPnext hPkNext (le_of_eq hNextLen), hlen_eq, hB_next⟩
      · exfalso
        push Not at hcond1
        obtain ⟨P'', _, hPkP'', hLenDiff, R, hRC, hRP''⟩ := hcond1
        have hPkR : Pk <+: R :=
          (prefix_or_prefix_of_prefix hPkP'' hRP'').elim id fun hRPk ↦
            absurd hRPk (hPkNoC R hRC)
        have hRvalid := (hcov.valid_and_prefix hRC).1
        have hPR : P <+: R := (hcov.valid_and_prefix hRC).2
        have hRlen_le : pathLength R ≤ pathLength P'' := by
          have := hRP''.length_le; simp only [pathLength_def]; omega
        have hRk_diff : pathLength R - pathLength Pk ≤ T := by omega
        have hRlt : (pathLength R : ℝ) < (d : ℝ) := by nlinarith [hno R hRvalid.isRainbowPath]
        have hkT_le : (k : ℝ) * (T : ℝ) ≤ (d : ℝ) := by
          have h1 : k * T ≤ pathLength R := by
            have := hPkR.length_le; simp only [pathLength_def] at hPkLen ⊢; omega
          exact le_trans (by exact_mod_cast h1) (le_of_lt hRlt)
        have hdiff_card : (({x : V | x ∈ R ∧ x ∉ Pk} ∩ (B : Set V)).ncard : ℝ) ≤ (T : ℝ) := by
          have hsub : {x : V | x ∈ R ∧ x ∉ Pk} ∩ (B : Set V) ⊆
              ((R.toFinset \ Pk.toFinset : Finset V) : Set V) := fun x hx ↦ by
            simp [hx.1.1, hx.1.2]
          have hle1 : ({x : V | x ∈ R ∧ x ∉ Pk} ∩ (B : Set V)).ncard ≤
              #(R.toFinset \ Pk.toFinset) := by
            rw [← Set.ncard_coe_finset]
            exact Set.ncard_le_ncard hsub (Set.toFinite _)
          have hsub2 : Pk.toFinset ⊆ R.toFinset := fun x hx ↦
            List.mem_toFinset.mpr (hPkR.subset (List.mem_toFinset.mp hx))
          rw [Finset.card_sdiff_of_subset hsub2,
            List.toFinset_card_of_nodup hRvalid.isRainbowPath.isDirectedPath.nodup,
            List.toFinset_card_of_nodup hPk.isRainbowPath.isDirectedPath.nodup] at hle1
          have h1 := hPk.isRainbowPath.isDirectedPath.length_pos
          have h2 := hPkR.length_le
          have h3 : R.length - Pk.length = pathLength R - pathLength Pk := by
            simp only [pathLength_def]; omega
          exact_mod_cast le_trans hle1 (by omega : R.length - Pk.length ≤ T)
        have hsuf_sub : {x : V | x ∈ pathSuffix P R} ∩ (B : Set V) ⊆
            ({w} : Set V) ∪
              (({x : V | x ∈ Pk ∧ x ∉ P} ∩ (B : Set V)) ∪
                ({x : V | x ∈ R ∧ x ∉ Pk} ∩ (B : Set V))) := by
          intro x ⟨hxSuf, hxB⟩
          rcases mem_pathSuffix_eq_or_notMem hw hPR
              hRvalid.isRainbowPath.isDirectedPath.nodup hxSuf with
            rfl | ⟨hxR, hxnotP⟩
          · exact Or.inl rfl
          · right
            by_cases hxPk : x ∈ Pk
            · exact Or.inl ⟨⟨hxPk, hxnotP⟩, hxB⟩
            · exact Or.inr ⟨⟨hxR, hxPk⟩, hxB⟩
        have hncard_bound : (({x : V | x ∈ pathSuffix P R} ∩ (B : Set V)).ncard : ℝ) ≤
            1 + (({x : V | x ∈ Pk ∧ x ∉ P} ∩ (B : Set V)).ncard : ℝ) +
              (({x : V | x ∈ R ∧ x ∉ Pk} ∩ (B : Set V)).ncard : ℝ) := by
          have h1 := Set.ncard_le_ncard hsuf_sub (Set.toFinite _)
          have h2 := Set.ncard_union_le ({w} : Set V)
            (({x : V | x ∈ Pk ∧ x ∉ P} ∩ (B : Set V)) ∪
              ({x : V | x ∈ R ∧ x ∉ Pk} ∩ (B : Set V)))
          have h3 := Set.ncard_union_le ({x : V | x ∈ Pk ∧ x ∉ P} ∩ (B : Set V))
            ({x : V | x ∈ R ∧ x ∉ Pk} ∩ (B : Set V))
          rw [Set.ncard_singleton] at h2
          have hcomb : ({x : V | x ∈ pathSuffix P R} ∩ (B : Set V)).ncard ≤
              1 + ({x : V | x ∈ Pk ∧ x ∉ P} ∩ (B : Set V)).ncard +
                ({x : V | x ∈ R ∧ x ∉ Pk} ∩ (B : Set V)).ncard := by omega
          exact_mod_cast hcomb
        have hk_bound : (k : ℝ) * (ε₄ * (T : ℝ) / 2) ≤ ε₄ * (d : ℝ) / 2 := by
          have : (k : ℝ) * (ε₄ * (T : ℝ) / 2) = ((k : ℝ) * (T : ℝ)) * (ε₄ / 2) := by ring
          rw [this]
          have : ε₄ * (d : ℝ) / 2 = (d : ℝ) * (ε₄ / 2) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hkT_le (by positivity)
        linarith [hB R hRC]
  obtain ⟨Pd, hPd, _, _, hPdLen, _⟩ := hiter d
  have hge : d ≤ pathLength Pd := by
    have : d * 1 ≤ d * T := Nat.mul_le_mul_left d hT
    omega
  have hlt : (pathLength Pd : ℝ) < (d : ℝ) := by
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith [hno Pd hPd.isRainbowPath]
  have hgeR : (d : ℝ) ≤ (pathLength Pd : ℝ) := Nat.cast_le.mpr hge
  linarith

end AvoidingExtension

end

end Papers.arxiv_2609_06706
