module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentu Song, Kui Cai, Tony Q. S. Quek, "On
   the Sequence Reconstruction Problem for the Single-Deletion Two-Substitution Channel",
   arXiv:2601.07547 (v2), https://arxiv.org/abs/2601.07547. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07547.Defs

/-!
# Explicit Coordinate Structure of Two-Substitution Ball Intersections

This module formalizes Lemma 2 from Section II.A of Wentu Song, Kui Cai, and
Tony Q. S. Quek, *On the Sequence Reconstruction Problem for the Single-Deletion Two-Substitution
Channel*, `arXiv:2601.07547v2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_07547.hammingDist_deleteAt_add_ite`,
  `Papers.arxiv_2601_07547.hammingDist_deleteAt_eq_card_filter_sdiff`:
  Hamming distance change under deleting a single coordinate.
* `Papers.arxiv_2601_07547.lem_Cap_SE_one`, `Papers.arxiv_2601_07547.lem_Cap_SE_two`,
  `Papers.arxiv_2601_07547.lem_Cap_SE_two_exclusive`,
  `Papers.arxiv_2601_07547.lem_Cap_SE_three`, `Papers.arxiv_2601_07547.lem_Cap_SE_four`:
  structural coordinate characterization of $B^{\mathrm{S}}_2(\bm u, \bm u')$ for
  $d_{\mathrm{H}}(\bm u, \bm u') \in \{1, 2, 3, 4\}$.
* `Papers.arxiv_2601_07547.mem_subBallInter_two_of_diffSupp_pair`,
  `Papers.arxiv_2601_07547.mem_subBallInter_two_of_diffSupp_triple`,
  `Papers.arxiv_2601_07547.mem_subBallInter_two_of_diffSupp_quad`:
  order-independent pairwise-distinct coordinate characterizations of $B^{\mathrm{S}}_2(\bm u,
  \bm u')$ for $d \in \{2, 3, 4\}$.

## Source correspondence

* Section II.A, Lemma 2 (`\label{lem-Cap-SE}`, lines 421–501):
  `lem_Cap_SE_one`, `lem_Cap_SE_two`, `lem_Cap_SE_two_exclusive`, `lem_Cap_SE_three`,
  `lem_Cap_SE_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07547

open Finset

/-! ### Lemma 2: Explicit Structure of $B^{\mathrm{S}}_2(\bm u, \bm u')$ -/

private lemma hammingDist_eq_card_filter_add_card_filter_sdiff {m q : ℕ}
    (w₁ w₂ : Fin m → Fin q) (S : Finset (Fin m)) :
    hammingDist w₁ w₂ =
      (S.filter (fun j ↦ w₁ j ≠ w₂ j)).card +
        ((Finset.univ \ S).filter (fun j ↦ w₁ j ≠ w₂ j)).card := by
  rw [hammingDist, ← Finset.card_union_of_disjoint]
  · congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff]; tauto
  · refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_
    rw [Finset.mem_filter] at hj1 hj2; rw [Finset.mem_sdiff] at hj2
    exact hj2.1.2 hj1.1

private lemma card_filter_insert_of_notMem {α : Type*} [DecidableEq α]
    (a : α) (T : Finset α) (ha : a ∉ T) (P : α → Prop) [DecidablePred P] :
    ((insert a T).filter P).card = (if P a then 1 else 0) + (T.filter P).card := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun hmem ↦ ha (Finset.mem_of_mem_filter a hmem)),
      add_comm]
  · simp

private lemma card_filter_singleton {α : Type*}
    (a : α) (P : α → Prop) [DecidablePred P] :
    (({a} : Finset α).filter P).card = if P a then 1 else 0 := by
  rw [Finset.filter_singleton]; split_ifs <;> simp

private lemma card_filter_sdiff_eq_zero_iff {m q : ℕ}
    (v u : Fin m → Fin q) (S : Finset (Fin m)) :
    ((Finset.univ \ S).filter (fun j ↦ v j ≠ u j)).card = 0 ↔
      ∀ j ∉ S, v j = u j := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_ne_iff]

private lemma card_filter_sdiff_congr {m q : ℕ} {u u' : Fin m → Fin q}
    {S : Finset (Fin m)} (hS : diffSupp u u' = S) (v : Fin m → Fin q) :
    ((Finset.univ \ S).filter (fun j ↦ u j ≠ v j)).card =
      ((Finset.univ \ S).filter (fun j ↦ v j ≠ u j)).card ∧
    ((Finset.univ \ S).filter (fun j ↦ u' j ≠ v j)).card =
      ((Finset.univ \ S).filter (fun j ↦ v j ≠ u j)).card := by
  have heq : ∀ j ∈ Finset.univ \ S, u' j = u j := fun j hj ↦ by
    rw [Finset.mem_sdiff, ← hS, notMem_diffSupp] at hj; exact hj.2.symm
  constructor
  · congr 1; ext j; simp [ne_comm]
  · congr 1; ext j
    by_cases hj : j ∈ Finset.univ \ S
    · simp [hj, heq j hj, ne_comm]
    · simp [hj]

private lemma eq_iff_ite_ne_eq_zero {α : Type*} [DecidableEq α] (a b : α) :
    (b = a) ↔ (if a ≠ b then 1 else 0) = 0 := by
  by_cases h : a = b <;> simp [h, eq_comm]

private lemma ite_ne_bounds {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) (c : α) :
    (if a ≠ c then 1 else 0) ≤ 1 ∧
      (if b ≠ c then 1 else 0) ≤ 1 ∧
      1 ≤ (if a ≠ c then 1 else 0) + (if b ≠ c then 1 else 0) := by
  by_cases h1 : a = c
  · subst h1; simp [hab.symm]
  · by_cases h2 : b = c
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- Deleting index $i_1$ relates Hamming distances via
$d_{\mathrm{H}}(\bm w_1, \bm w_2) =
d_{\mathrm{H}}((\bm w_1)_{[m]\setminus\{i_1\}}, (\bm w_2)_{[m]\setminus\{i_1\}}) +
\mathbf{1}_{(w_1)_{i_1} \neq (w_2)_{i_1}}$. -/
theorem hammingDist_deleteAt_add_ite {m q : ℕ} (w₁ w₂ : Fin m → Fin q) (i₁ : Fin m) :
    hammingDist (TauCeti.deleteAt w₁ i₁) (TauCeti.deleteAt w₂ i₁) +
      (if w₁ i₁ ≠ w₂ i₁ then 1 else 0) = hammingDist w₁ w₂ := by
  rw [hammingDist, hammingDist, Finset.card_filter, Finset.card_filter]
  exact Fin.sum_univ_deleteIdx (fun j : Fin m ↦ if w₁ j ≠ w₂ j then 1 else 0) i₁

theorem hammingDist_deleteAt_eq_card_filter_sdiff {m q : ℕ}
    (w₁ w₂ : Fin m → Fin q) (i₁ : Fin m) :
    hammingDist (TauCeti.deleteAt w₁ i₁) (TauCeti.deleteAt w₂ i₁) =
      ((Finset.univ \ {i₁}).filter (fun j ↦ w₁ j ≠ w₂ j)).card := by
  have h1 := hammingDist_deleteAt_add_ite w₁ w₂ i₁
  have h2 := hammingDist_eq_card_filter_add_card_filter_sdiff w₁ w₂ {i₁}
  have h3 := card_filter_singleton i₁ (fun j ↦ w₁ j ≠ w₂ j)
  omega

/-- If $\mathrm{supp}(\bm u - \bm u') = \{i_1\}$, then
$\bm v \in B^{\mathrm{S}}_2(\bm u, \bm u')$ if and only if
$d_{\mathrm{H}}(\bm v_{[m]\setminus\{i_1\}}, \bm u_{[m]\setminus\{i_1\}}) \le 1$. -/
theorem lem_Cap_SE_one {m q : ℕ} {u u' : Fin m → Fin q} {i₁ : Fin m}
    (hS : diffSupp u u' = {i₁}) (v : Fin m → Fin q) :
    v ∈ subBallInter 2 u u' ↔
      hammingDist (TauCeti.deleteAt v i₁) (TauCeti.deleteAt u i₁) ≤ 1 := by
  have hi₁ : u i₁ ≠ u' i₁ := mem_diffSupp.mp (hS ▸ Finset.mem_singleton_self i₁)
  obtain ⟨hc1, hc2⟩ := card_filter_sdiff_congr hS v
  have hdu := hammingDist_eq_card_filter_add_card_filter_sdiff u v {i₁}
  have hdu' := hammingDist_eq_card_filter_add_card_filter_sdiff u' v {i₁}
  have hf1 := card_filter_singleton i₁ (fun j ↦ u j ≠ v j)
  have hf2 := card_filter_singleton i₁ (fun j ↦ u' j ≠ v j)
  have hb₁ := ite_ne_bounds hi₁ (v i₁)
  rw [mem_subBallInter, hammingDist_deleteAt_eq_card_filter_sdiff, hdu, hdu',
    hf1, hf2, hc1, hc2]
  omega

/-- For any distinct $i_1 \neq i_2$ with $\mathrm{supp}(\bm u - \bm u') = \{i_1, i_2\}$,
$\bm v \in B^{\mathrm{S}}_2(\bm u, \bm u')$ if and only if either
(i) $\bm v$ agrees with $\bm u$ outside $\{i_1, i_2\}$, or
(ii) $\bm v$ differs from $\bm u$ in exactly one coordinate outside $\{i_1, i_2\}$ and
$(v_{i_1}, v_{i_2}) \in \{(u_{i_1}, u'_{i_2}), (u'_{i_1}, u_{i_2})\}$. -/
theorem mem_subBallInter_two_of_diffSupp_pair {m q : ℕ} {u u' : Fin m → Fin q} {i₁ i₂ : Fin m}
    (hne12 : i₁ ≠ i₂) (hS : diffSupp u u' = {i₁, i₂}) (v : Fin m → Fin q) :
    v ∈ subBallInter 2 u u' ↔
      (∀ j ∉ ({i₁, i₂} : Finset (Fin m)), v j = u j) ∨
        (((Finset.univ \ {i₁, i₂}).filter (fun j ↦ v j ≠ u j)).card = 1 ∧
          ((v i₁ = u i₁ ∧ v i₂ = u' i₂) ∨ (v i₁ = u' i₁ ∧ v i₂ = u i₂))) := by
  have hi₁ : u i₁ ≠ u' i₁ := mem_diffSupp.mp (hS ▸ by simp)
  have hi₂ : u i₂ ≠ u' i₂ := mem_diffSupp.mp (hS ▸ by simp)
  obtain ⟨hc1, hc2⟩ := card_filter_sdiff_congr hS v
  have hdu := hammingDist_eq_card_filter_add_card_filter_sdiff u v {i₁, i₂}
  have hdu' := hammingDist_eq_card_filter_add_card_filter_sdiff u' v {i₁, i₂}
  have hf1 : (({i₁, i₂} : Finset (Fin m)).filter (fun j ↦ u j ≠ v j)).card =
      (if u i₁ ≠ v i₁ then 1 else 0) + (if u i₂ ≠ v i₂ then 1 else 0) := by
    rw [card_filter_insert_of_notMem i₁ {i₂} (by simp [hne12]), card_filter_singleton]
  have hf2 : (({i₁, i₂} : Finset (Fin m)).filter (fun j ↦ u' j ≠ v j)).card =
      (if u' i₁ ≠ v i₁ then 1 else 0) + (if u' i₂ ≠ v i₂ then 1 else 0) := by
    rw [card_filter_insert_of_notMem i₁ {i₂} (by simp [hne12]), card_filter_singleton]
  have hb₁ := ite_ne_bounds hi₁ (v i₁)
  have hb₂ := ite_ne_bounds hi₂ (v i₂)
  rw [mem_subBallInter, ← card_filter_sdiff_eq_zero_iff v u {i₁, i₂},
    hdu, hdu', hf1, hf2, hc1, hc2]
  simp only [eq_iff_ite_ne_eq_zero (u _), eq_iff_ite_ne_eq_zero (u' _)]
  omega

/-- If $\mathrm{supp}(\bm u - \bm u') = \{i_1, i_2\}$ with $i_1 < i_2$, then
$\bm v \in B^{\mathrm{S}}_2(\bm u, \bm u')$ if and only if either
(i) $\bm v$ agrees with $\bm u$ outside $\{i_1, i_2\}$, or
(ii) $\bm v$ differs from $\bm u$ in exactly one coordinate outside $\{i_1, i_2\}$ and
$(v_{i_1}, v_{i_2}) \in \{(u_{i_1}, u'_{i_2}), (u'_{i_1}, u_{i_2})\}$. -/
theorem lem_Cap_SE_two {m q : ℕ} {u u' : Fin m → Fin q} {i₁ i₂ : Fin m}
    (h12 : i₁ < i₂) (hS : diffSupp u u' = {i₁, i₂}) (v : Fin m → Fin q) :
    v ∈ subBallInter 2 u u' ↔
      (∀ j ∉ ({i₁, i₂} : Finset (Fin m)), v j = u j) ∨
        (((Finset.univ \ {i₁, i₂}).filter (fun j ↦ v j ≠ u j)).card = 1 ∧
          ((v i₁ = u i₁ ∧ v i₂ = u' i₂) ∨ (v i₁ = u' i₁ ∧ v i₂ = u i₂))) :=
  mem_subBallInter_two_of_diffSupp_pair h12.ne hS v

/-- Exact agreement of $\bm v$ with $\bm u$ outside $\{i_1, i_2\}$ and differing at exactly one
coordinate outside $\{i_1, i_2\}$ are mutually exclusive. -/
theorem lem_Cap_SE_two_exclusive {m q : ℕ} (v u u' : Fin m → Fin q) (i₁ i₂ : Fin m) :
    ¬ ((∀ j ∉ ({i₁, i₂} : Finset (Fin m)), v j = u j) ∧
      (((Finset.univ \ {i₁, i₂}).filter (fun j ↦ v j ≠ u j)).card = 1 ∧
        ((v i₁ = u i₁ ∧ v i₂ = u' i₂) ∨ (v i₁ = u' i₁ ∧ v i₂ = u i₂)))) := by
  rw [← card_filter_sdiff_eq_zero_iff v u {i₁, i₂}]
  rintro ⟨h0, h1, _⟩; omega

/-- For any pairwise distinct $i_1, i_2, i_3$ with $\mathrm{supp}(\bm u - \bm u') = \{i_1, i_2,
i_3\}$, $\bm v \in B^{\mathrm{S}}_2(\bm u, \bm u')$ if and only if $\bm v$ agrees with $\bm u$
outside $\{i_1, i_2, i_3\}$ and $(v_{i_1}, v_{i_2}, v_{i_3}) \in \{(\Sigma_q, u_{i_2}, u'_{i_3}),
(\Sigma_q, u'_{i_2}, u_{i_3}), (u_{i_1}, \Sigma_q, u'_{i_3}), (u'_{i_1}, \Sigma_q, u_{i_3}),
(u_{i_1}, u'_{i_2}, \Sigma_q), (u'_{i_1}, u_{i_2}, \Sigma_q)\}$. -/
theorem mem_subBallInter_two_of_diffSupp_triple {m q : ℕ} {u u' : Fin m → Fin q}
    {i₁ i₂ i₃ : Fin m} (hne12 : i₁ ≠ i₂) (hne13 : i₁ ≠ i₃) (hne23 : i₂ ≠ i₃)
    (hS : diffSupp u u' = {i₁, i₂, i₃}) (v : Fin m → Fin q) :
    v ∈ subBallInter 2 u u' ↔
      (∀ j ∉ ({i₁, i₂, i₃} : Finset (Fin m)), v j = u j) ∧
        ((v i₂ = u i₂ ∧ v i₃ = u' i₃) ∨ (v i₂ = u' i₂ ∧ v i₃ = u i₃) ∨
          (v i₁ = u i₁ ∧ v i₃ = u' i₃) ∨ (v i₁ = u' i₁ ∧ v i₃ = u i₃) ∨
          (v i₁ = u i₁ ∧ v i₂ = u' i₂) ∨ (v i₁ = u' i₁ ∧ v i₂ = u i₂)) := by
  have hi₁ : u i₁ ≠ u' i₁ := mem_diffSupp.mp (hS ▸ by simp)
  have hi₂ : u i₂ ≠ u' i₂ := mem_diffSupp.mp (hS ▸ by simp)
  have hi₃ : u i₃ ≠ u' i₃ := mem_diffSupp.mp (hS ▸ by simp)
  obtain ⟨hc1, hc2⟩ := card_filter_sdiff_congr hS v
  have hdu := hammingDist_eq_card_filter_add_card_filter_sdiff u v {i₁, i₂, i₃}
  have hdu' := hammingDist_eq_card_filter_add_card_filter_sdiff u' v {i₁, i₂, i₃}
  have hf1 : (({i₁, i₂, i₃} : Finset (Fin m)).filter (fun j ↦ u j ≠ v j)).card =
      (if u i₁ ≠ v i₁ then 1 else 0) +
        ((if u i₂ ≠ v i₂ then 1 else 0) + (if u i₃ ≠ v i₃ then 1 else 0)) := by
    rw [card_filter_insert_of_notMem i₁ {i₂, i₃} (by simp [hne12, hne13]),
      card_filter_insert_of_notMem i₂ {i₃} (by simp [hne23]), card_filter_singleton]
  have hf2 : (({i₁, i₂, i₃} : Finset (Fin m)).filter (fun j ↦ u' j ≠ v j)).card =
      (if u' i₁ ≠ v i₁ then 1 else 0) +
        ((if u' i₂ ≠ v i₂ then 1 else 0) + (if u' i₃ ≠ v i₃ then 1 else 0)) := by
    rw [card_filter_insert_of_notMem i₁ {i₂, i₃} (by simp [hne12, hne13]),
      card_filter_insert_of_notMem i₂ {i₃} (by simp [hne23]), card_filter_singleton]
  have hb₁ := ite_ne_bounds hi₁ (v i₁)
  have hb₂ := ite_ne_bounds hi₂ (v i₂)
  have hb₃ := ite_ne_bounds hi₃ (v i₃)
  rw [mem_subBallInter, ← card_filter_sdiff_eq_zero_iff v u {i₁, i₂, i₃},
    hdu, hdu', hf1, hf2, hc1, hc2]
  simp only [eq_iff_ite_ne_eq_zero (u _), eq_iff_ite_ne_eq_zero (u' _)]
  omega

/-- If $\mathrm{supp}(\bm u - \bm u') = \{i_1, i_2, i_3\}$ with $i_1 < i_2 < i_3$, then
$\bm v \in B^{\mathrm{S}}_2(\bm u, \bm u')$ if and only if $\bm v$ agrees with $\bm u$ outside
$\{i_1, i_2, i_3\}$ and $(v_{i_1}, v_{i_2}, v_{i_3}) \in \{(\Sigma_q, u_{i_2}, u'_{i_3}),
(\Sigma_q, u'_{i_2}, u_{i_3}), (u_{i_1}, \Sigma_q, u'_{i_3}), (u'_{i_1}, \Sigma_q, u_{i_3}),
(u_{i_1}, u'_{i_2}, \Sigma_q), (u'_{i_1}, u_{i_2}, \Sigma_q)\}$. -/
theorem lem_Cap_SE_three {m q : ℕ} {u u' : Fin m → Fin q} {i₁ i₂ i₃ : Fin m}
    (h12 : i₁ < i₂) (h23 : i₂ < i₃) (hS : diffSupp u u' = {i₁, i₂, i₃})
    (v : Fin m → Fin q) :
    v ∈ subBallInter 2 u u' ↔
      (∀ j ∉ ({i₁, i₂, i₃} : Finset (Fin m)), v j = u j) ∧
        ((v i₂ = u i₂ ∧ v i₃ = u' i₃) ∨ (v i₂ = u' i₂ ∧ v i₃ = u i₃) ∨
          (v i₁ = u i₁ ∧ v i₃ = u' i₃) ∨ (v i₁ = u' i₁ ∧ v i₃ = u i₃) ∨
          (v i₁ = u i₁ ∧ v i₂ = u' i₂) ∨ (v i₁ = u' i₁ ∧ v i₂ = u i₂)) :=
  mem_subBallInter_two_of_diffSupp_triple h12.ne (h12.trans h23).ne h23.ne hS v

private lemma cap_four_arith {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ k : ℕ}
    (h1 : a₁ ≤ 1 ∧ b₁ ≤ 1 ∧ 1 ≤ a₁ + b₁)
    (h2 : a₂ ≤ 1 ∧ b₂ ≤ 1 ∧ 1 ≤ a₂ + b₂)
    (h3 : a₃ ≤ 1 ∧ b₃ ≤ 1 ∧ 1 ≤ a₃ + b₃)
    (h4 : a₄ ≤ 1 ∧ b₄ ≤ 1 ∧ 1 ≤ a₄ + b₄) :
    (a₁ + (a₂ + (a₃ + a₄)) + k ≤ 2 ∧ b₁ + (b₂ + (b₃ + b₄)) + k ≤ 2) ↔
      k = 0 ∧
        ((a₁ = 0 ∧ a₂ = 0 ∧ b₃ = 0 ∧ b₄ = 0) ∨
          (a₁ = 0 ∧ b₂ = 0 ∧ a₃ = 0 ∧ b₄ = 0) ∨
          (a₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0 ∧ a₄ = 0) ∨
          (b₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ b₄ = 0) ∨
          (b₁ = 0 ∧ a₂ = 0 ∧ b₃ = 0 ∧ a₄ = 0) ∨
          (b₁ = 0 ∧ b₂ = 0 ∧ a₃ = 0 ∧ a₄ = 0)) := by
  omega

/-- For any pairwise distinct $i_1, i_2, i_3, i_4$ with
$\mathrm{supp}(\bm u - \bm u') = \{i_1, i_2, i_3, i_4\}$,
$\bm v \in B^{\mathrm{S}}_2(\bm u, \bm u')$ if and only if $\bm v$ agrees with $\bm u$ outside
$\{i_1, i_2, i_3, i_4\}$ and $(v_{i_1}, v_{i_2}, v_{i_3}, v_{i_4}) \in
\{(u_{i_1}, u_{i_2}, u'_{i_3}, u'_{i_4}), (u_{i_1}, u'_{i_2}, u_{i_3}, u'_{i_4}),
(u_{i_1}, u'_{i_2}, u'_{i_3}, u_{i_4}), (u'_{i_1}, u_{i_2}, u_{i_3}, u'_{i_4}),
(u'_{i_1}, u_{i_2}, u'_{i_3}, u_{i_4}), (u'_{i_1}, u'_{i_2}, u_{i_3}, u_{i_4})\}$. -/
theorem mem_subBallInter_two_of_diffSupp_quad {m q : ℕ} {u u' : Fin m → Fin q}
    {i₁ i₂ i₃ i₄ : Fin m}
    (hne12 : i₁ ≠ i₂) (hne13 : i₁ ≠ i₃) (hne14 : i₁ ≠ i₄)
    (hne23 : i₂ ≠ i₃) (hne24 : i₂ ≠ i₄) (hne34 : i₃ ≠ i₄)
    (hS : diffSupp u u' = {i₁, i₂, i₃, i₄}) (v : Fin m → Fin q) :
    v ∈ subBallInter 2 u u' ↔
      (∀ j ∉ ({i₁, i₂, i₃, i₄} : Finset (Fin m)), v j = u j) ∧
        (v i₁, v i₂, v i₃, v i₄) ∈
          ({(u i₁, u i₂, u' i₃, u' i₄),
            (u i₁, u' i₂, u i₃, u' i₄),
            (u i₁, u' i₂, u' i₃, u i₄),
            (u' i₁, u i₂, u i₃, u' i₄),
            (u' i₁, u i₂, u' i₃, u i₄),
            (u' i₁, u' i₂, u i₃, u i₄)} :
            Finset (Fin q × Fin q × Fin q × Fin q)) := by
  have hi₁ : u i₁ ≠ u' i₁ := mem_diffSupp.mp (hS ▸ by simp)
  have hi₂ : u i₂ ≠ u' i₂ := mem_diffSupp.mp (hS ▸ by simp)
  have hi₃ : u i₃ ≠ u' i₃ := mem_diffSupp.mp (hS ▸ by simp)
  have hi₄ : u i₄ ≠ u' i₄ := mem_diffSupp.mp (hS ▸ by simp)
  obtain ⟨hc1, hc2⟩ := card_filter_sdiff_congr hS v
  have hdu := hammingDist_eq_card_filter_add_card_filter_sdiff u v {i₁, i₂, i₃, i₄}
  have hdu' := hammingDist_eq_card_filter_add_card_filter_sdiff u' v {i₁, i₂, i₃, i₄}
  have hf1 : (({i₁, i₂, i₃, i₄} : Finset (Fin m)).filter (fun j ↦ u j ≠ v j)).card =
      (if u i₁ ≠ v i₁ then 1 else 0) +
        ((if u i₂ ≠ v i₂ then 1 else 0) +
          ((if u i₃ ≠ v i₃ then 1 else 0) + (if u i₄ ≠ v i₄ then 1 else 0))) := by
    rw [card_filter_insert_of_notMem i₁ {i₂, i₃, i₄} (by simp [hne12, hne13, hne14]),
      card_filter_insert_of_notMem i₂ {i₃, i₄} (by simp [hne23, hne24]),
      card_filter_insert_of_notMem i₃ {i₄} (by simp [hne34]), card_filter_singleton]
  have hf2 : (({i₁, i₂, i₃, i₄} : Finset (Fin m)).filter (fun j ↦ u' j ≠ v j)).card =
      (if u' i₁ ≠ v i₁ then 1 else 0) +
        ((if u' i₂ ≠ v i₂ then 1 else 0) +
          ((if u' i₃ ≠ v i₃ then 1 else 0) + (if u' i₄ ≠ v i₄ then 1 else 0))) := by
    rw [card_filter_insert_of_notMem i₁ {i₂, i₃, i₄} (by simp [hne12, hne13, hne14]),
      card_filter_insert_of_notMem i₂ {i₃, i₄} (by simp [hne23, hne24]),
      card_filter_insert_of_notMem i₃ {i₄} (by simp [hne34]), card_filter_singleton]
  rw [mem_subBallInter, ← card_filter_sdiff_eq_zero_iff v u {i₁, i₂, i₃, i₄},
    hdu, hdu', hf1, hf2, hc1, hc2]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    eq_iff_ite_ne_eq_zero (u _), eq_iff_ite_ne_eq_zero (u' _)]
  exact cap_four_arith (ite_ne_bounds hi₁ (v i₁)) (ite_ne_bounds hi₂ (v i₂))
    (ite_ne_bounds hi₃ (v i₃)) (ite_ne_bounds hi₄ (v i₄))

/-- If $\mathrm{supp}(\bm u - \bm u') = \{i_1, i_2, i_3, i_4\}$ with $i_1 < i_2 < i_3 < i_4$, then
$\bm v \in B^{\mathrm{S}}_2(\bm u, \bm u')$ if and only if $\bm v$ agrees with $\bm u$ outside
$\{i_1, i_2, i_3, i_4\}$ and $(v_{i_1}, v_{i_2}, v_{i_3}, v_{i_4}) \in
\{(u_{i_1}, u_{i_2}, u'_{i_3}, u'_{i_4}), (u_{i_1}, u'_{i_2}, u_{i_3}, u'_{i_4}),
(u_{i_1}, u'_{i_2}, u'_{i_3}, u_{i_4}), (u'_{i_1}, u_{i_2}, u_{i_3}, u'_{i_4}),
(u'_{i_1}, u_{i_2}, u'_{i_3}, u_{i_4}), (u'_{i_1}, u'_{i_2}, u_{i_3}, u_{i_4})\}$. -/
theorem lem_Cap_SE_four {m q : ℕ} {u u' : Fin m → Fin q} {i₁ i₂ i₃ i₄ : Fin m}
    (h12 : i₁ < i₂) (h23 : i₂ < i₃) (h34 : i₃ < i₄)
    (hS : diffSupp u u' = {i₁, i₂, i₃, i₄}) (v : Fin m → Fin q) :
    v ∈ subBallInter 2 u u' ↔
      (∀ j ∉ ({i₁, i₂, i₃, i₄} : Finset (Fin m)), v j = u j) ∧
        (v i₁, v i₂, v i₃, v i₄) ∈
          ({(u i₁, u i₂, u' i₃, u' i₄),
            (u i₁, u' i₂, u i₃, u' i₄),
            (u i₁, u' i₂, u' i₃, u i₄),
            (u' i₁, u i₂, u i₃, u' i₄),
            (u' i₁, u i₂, u' i₃, u i₄),
            (u' i₁, u' i₂, u i₃, u i₄)} :
            Finset (Fin q × Fin q × Fin q × Fin q)) :=
  mem_subBallInter_two_of_diffSupp_quad h12.ne (h12.trans h23).ne
    ((h12.trans h23).trans h34).ne h23.ne (h23.trans h34).ne h34.ne hS v

end Papers.arxiv_2601_07547
