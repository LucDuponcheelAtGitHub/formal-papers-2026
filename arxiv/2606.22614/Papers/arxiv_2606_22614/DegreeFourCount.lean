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

public import Papers.arxiv_2606_22614.DegreeFourFamilies
public import Papers.arxiv_2606_22614.LowDegrees

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degree-4 Vertex Count on the $m \times n$ Miura-Ori Flip Graph

Formalization of the remaining four distinct boundary-pair family counts ($CE|EE = 8(m + n - 6)$,
$EE|CE = 8(m + n - 6)$, $CE|CE = 2(m - 2)(m - 3) + 2(n - 2)(n - 3) + 16$, and
$EE|EE = 2(m - 2)(n - 2) + 4(m - 3)(n - 3)$) and the full degree-$4$ vertex count theorem
(Theorem 3.9) on both `Combinatorics.Grid.heightFlipGraph` and
`OrigamiFlatFold.miuraOrigamiFlipGraph` for $m, n \ge 3$.

## Main declarations

- **Remaining $(2, 2)$ family counts**:
  `Papers.«arxiv-2606.22614».card_twoMinTwoMaxFamily_ce_ee`,
  `Papers.«arxiv-2606.22614».card_twoMinTwoMaxFamily_ee_ce`,
  `Papers.«arxiv-2606.22614».card_twoMinTwoMaxFamily_ce_ce`,
  `Papers.«arxiv-2606.22614».card_twoMinTwoMaxFamily_ee_ee`.
- **Degree-$4$ count theorems (Theorem 3.9)**:
  `Papers.«arxiv-2606.22614».card_twoMinTwoMaxSet_eq`,
  `Papers.«arxiv-2606.22614».card_twoMinTwoMaxSet_int_eq`,
  `Papers.«arxiv-2606.22614».card_degree_four_heightFlipGraph`,
  `Papers.«arxiv-2606.22614».card_degree_four_heightFlipGraph_int`,
  `Papers.«arxiv-2606.22614».card_degree_four_miuraOrigamiFlipGraph`.

## Source correspondence

- `main.tex` (`arXiv:2606.22614v2`, Section 3,
  Theorem 3.9).
-/

public section

namespace Papers.arxiv_2606_22614

open Combinatorics.Grid OrigamiFlatFold

private local instance instDecidableEvenInt : DecidablePred (Even : ℤ → Prop) :=
  fun k ↦ decidable_of_iff (2 ∣ k) even_iff_two_dvd.symm

section CornerEdgeFamilies

private lemma admissibleConePairKindCount_top_bot_gap_one {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {c₁ : ℕ} (hc2n : c₁ + 2 < n) :
    admissibleConePairKindCount .ee ((⟨0, by omega⟩, ⟨c₁, by omega⟩) : Fin m × Fin n)
        (⟨m - 1, by omega⟩, ⟨c₁ + 1, by omega⟩) = m - 3 ∧
      admissibleConePairKindCount .ce ((⟨0, by omega⟩, ⟨c₁, by omega⟩) : Fin m × Fin n)
        (⟨m - 1, by omega⟩, ⟨c₁ + 1, by omega⟩) = 2 ∧
      admissibleConePairKindCount .cc ((⟨0, by omega⟩, ⟨c₁, by omega⟩) : Fin m × Fin n)
        (⟨m - 1, by omega⟩, ⟨c₁ + 1, by omega⟩) = 0 := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨c₁, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨c₁ + 1, by omega⟩)
  let f : ℕ → Finset (Fin m × Fin n) :=
    fun s ↦ strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - m))
  have hd : rectGridDist p₁ p₂ = m := by rw [rectGridDist_def]; dsimp only [p₁, p₂]; omega
  have hkind : ∀ s : ℕ, 1 ≤ s → s < m → (HasBoundaryPairKind .ee (f s) ↔ 2 ≤ s ∧ s ≤ m - 2) ∧
      (HasBoundaryPairKind .ce (f s) ↔ s = 1 ∨ s = m - 1) ∧ ¬ HasBoundaryPairKind .cc (f s) := by
    intro s hs1 hsm
    let u : Fin m × Fin n := (⟨s, by omega⟩, ⟨0, by omega⟩)
    let v : Fin m × Fin n := (⟨s - 1, by omega⟩, ⟨n - 1, by omega⟩)
    have hset : f s = {u, v} := strictLocalMaxSet_top_bot_gap_one hm hn hc2n hs1 hsm
    have huc : IsCornerCell u ↔ s = m - 1 := by simp [u, isCornerCell_iff]; omega
    have hue : IsNonCornerEdgeCell u ↔ s ≤ m - 2 := by
      simp [u, isNonCornerEdgeCell_iff, isBoundaryCell_iff, isCornerCell_iff]; omega
    have hvc : IsCornerCell v ↔ s = 1 := by simp [v, isCornerCell_iff]; omega
    have hve : IsNonCornerEdgeCell v ↔ 2 ≤ s := by
      simp [v, isNonCornerEdgeCell_iff, isBoundaryCell_iff, isCornerCell_iff]; omega
    have huvt : (u ≠ v) = True := eq_true (by simp [u, v, Prod.ext_iff, Fin.ext_iff]; omega)
    rw [hset]; simp only [hasBoundaryPairKind_ee, hasBoundaryPairKind_ce, hasBoundaryPairKind_cc,
      isEEPair_pair_iff, isCEPair_pair_iff, isCCPair_pair_iff, huc, hue, hvc, hve, huvt, true_and]
    exact ⟨and_comm, ⟨by rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [exact Or.inr h1; exact Or.inl h2],
      by rintro (rfl | rfl) <;> [exact Or.inr ⟨by omega, rfl⟩; exact Or.inl ⟨rfl, by omega⟩]⟩,
      fun ⟨h1, h2⟩ ↦ by omega⟩
  refine ⟨?_, ?_, admissibleConePairKindCount_eq_zero_of_forall .cc hd
    fun s hs1 hs2 ↦ (hkind s hs1 hs2).2.2⟩
  · rw [admissibleConePairKindCount_eq_card_of_iff .ee hd (Finset.Ico 2 (m - 1))
      (fun s hs ↦ by rw [Finset.mem_Ico] at hs; omega)
      (fun s hs1 hs2 ↦ by rw [(hkind s hs1 hs2).1, Finset.mem_Ico]; omega), Nat.card_Ico]; omega
  · rw [admissibleConePairKindCount_eq_card_of_iff .ce hd {1, m - 1}
      (fun s hs ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hs; omega)
      (fun s hs1 hs2 ↦ by rw [(hkind s hs1 hs2).2.1, Finset.mem_insert, Finset.mem_singleton]),
      Finset.card_pair (by omega)]

private lemma three_le_card_strictLocalMaxSet_top_bot_of_ne {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {c₁ c₂ : ℕ} (s : ℕ) (hc12 : c₁ + 2 ≤ c₂) (hc2n : c₂ + 1 < n)
    (hs1 : 1 ≤ s) (hsD : s < m - 1 + (c₂ - c₁)) (hne : c₁ = 0 → s < m + c₂ - 2) :
    3 ≤ (strictLocalMaxSet (conePairRaw ((⟨0, by omega⟩, ⟨c₁, by omega⟩) : Fin m × Fin n)
      (⟨m - 1, by omega⟩, ⟨c₂, by omega⟩)
      (2 * (s : ℤ) - ((m - 1 + (c₂ - c₁) : ℕ) : ℤ)))).card := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨c₁, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨c₂, by omega⟩)
  let S := strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - ((m - 1 + (c₂ - c₁) : ℕ) : ℤ)))
  have hmem := mem_strictLocalMaxSet_top_bot_iff hm hn (by omega : c₁ < c₂) hc2n hs1 hsD
  have hL : ∀ i (h : i = s ∧ i < m), (⟨i, h.2⟩, (⟨0, by omega⟩ : Fin n)) ∈ S :=
    fun _ h ↦ (hmem _).mpr (Or.inl ⟨Or.inl ⟨by dsimp; omega, h.1⟩, Or.inl rfl⟩)
  have hM : ∀ i j (h : c₁ < j ∧ j < c₂ ∧ i + j = s + c₁ ∧ i < m ∧ j < n),
      (⟨i, h.2.2.2.1⟩, ⟨j, h.2.2.2.2⟩) ∈ S := fun _ _ h ↦
    (hmem _).mpr (Or.inl ⟨Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1⟩), Or.inr (Or.inr ⟨h.1, h.2.1⟩)⟩)
  have hR : ∀ i (h : i + (c₂ - c₁) = s ∧ i < m),
      (⟨i, h.2⟩, (⟨n - 1, by omega⟩ : Fin n)) ∈ S := fun _ h ↦
    (hmem _).mpr (Or.inl ⟨Or.inr (Or.inr ⟨by dsimp; omega, h.1⟩), Or.inr (Or.inl rfl)⟩)
  rcases (by omega : s = 1 ∨ (2 ≤ s ∧ s < c₂ - c₁) ∨ (c₂ - c₁ ≤ s ∧ s ≤ m - 1) ∨
      (c₂ - c₁ ≤ s ∧ m ≤ s ∧ s ≤ m + (c₂ - c₁) - 3) ∨ (s = m + (c₂ - c₁) - 2 ∧ 0 < c₁)) with
      rfl | ⟨hs2, hsg⟩ | ⟨hsg, hsm⟩ | ⟨hsg, hms, hs3⟩ | ⟨rfl, hc1p⟩
  · exact three_le_card_of_col_lt (by dsimp; omega) (by dsimp; omega) (hL 1 (by omega))
      (hM 0 (c₁ + 1) (by omega)) ((hmem _).mpr (Or.inr (Or.inl ⟨rfl, by omega⟩)))
  · exact three_le_card_of_col_lt (by dsimp; omega) (by dsimp; omega)
      (hM 1 (c₁ + s - 1) (by omega)) (hM 0 (c₁ + s) (by omega))
      ((hmem _).mpr (Or.inr (Or.inl ⟨rfl, hsg⟩)))
  · exact three_le_card_of_col_lt (by dsimp; omega) (by dsimp; omega) (hL s (by omega))
      (hM (s - 1) (c₁ + 1) (by omega)) (hR (s - (c₂ - c₁)) (by omega))
  · exact three_le_card_of_col_lt (by dsimp; omega) (by dsimp; omega)
      (hM (m - 1) (c₁ + s - (m - 1)) (by omega)) (hM (m - 2) (c₁ + s - (m - 2)) (by omega))
      (hR (s - (c₂ - c₁)) (by omega))
  · exact three_le_card_of_col_lt (by dsimp; omega) (by dsimp; omega)
      ((hmem _).mpr (Or.inr (Or.inr ⟨rfl, hc1p, by omega⟩)))
      (hM (m - 1) (c₂ - 1) (by omega)) (hR (m - 2) (by omega))

private lemma admissibleConePairKindCount_top_bot_gap_ge_two_pos {m n : ℕ}
    (hm : 3 ≤ m) (hn : 3 ≤ n) {c₁ c₂ : ℕ} (hc1p : 0 < c₁) (hc12 : c₁ + 2 ≤ c₂)
    (hc2n : c₂ + 1 < n) (k : BoundaryPairKind) :
    admissibleConePairKindCount k ((⟨0, by omega⟩, ⟨c₁, by omega⟩) : Fin m × Fin n)
      (⟨m - 1, by omega⟩, ⟨c₂, by omega⟩) = 0 :=
  admissibleConePairKindCount_eq_zero_of_forall k (D := m - 1 + (c₂ - c₁))
    (by rw [rectGridDist_def]; dsimp only; omega) fun s hs1 hs2 hk ↦ by
      have h3 := three_le_card_strictLocalMaxSet_top_bot_of_ne hm hn s hc12 hc2n hs1 hs2
        (fun h ↦ absurd h (by omega))
      have h2 := hasBoundaryPairKind_card_eq_two hk; omega

private lemma admissibleConePairKindCount_topLeft_bot_ge_two {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {c₂ : ℕ} (hc2 : 2 ≤ c₂) (hc2n : c₂ + 1 < n) :
    admissibleConePairKindCount .ee ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n)
        (⟨m - 1, by omega⟩, ⟨c₂, by omega⟩) = 1 ∧
      admissibleConePairKindCount .ce ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n)
        (⟨m - 1, by omega⟩, ⟨c₂, by omega⟩) = 0 := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨c₂, by omega⟩)
  let f : ℕ → Finset (Fin m × Fin n) :=
    fun s ↦ strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - (m - 1 + c₂ : ℕ)))
  have hd : rectGridDist p₁ p₂ = m - 1 + c₂ := by rw [rectGridDist_def]; dsimp only [p₁, p₂]; omega
  let s₀ := m + c₂ - 2
  have hee : HasBoundaryPairKind .ee (f s₀) := by
    rw [show f s₀ = {(⟨m - 2, by omega⟩, ⟨n - 1, by omega⟩),
        (⟨m - 1, by omega⟩, ⟨c₂ - 1, by omega⟩)} from by
        ext v; have hm' := mem_strictLocalMaxSet_top_bot_iff hm hn (by omega : 0 < c₂) hc2n
          (by omega : 1 ≤ s₀) (by omega) v
        simp only [Nat.sub_zero] at hm'; rw [show f s₀ = _ from rfl, hm']
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
        have := v.1.isLt; have := v.2.isLt; omega]
    exact hasBoundaryPairKind_ee_pair (Or.inl (by dsimp; omega))
      (isNonCornerEdgeCell_mk _ _ (by omega) (by omega))
      (isNonCornerEdgeCell_mk _ _ (by omega) (by omega))
  have hne_s : ∀ s : ℕ, 1 ≤ s → s < m - 1 + c₂ → s ≠ s₀ → ∀ k : BoundaryPairKind,
      ¬ HasBoundaryPairKind k (f s) := fun s hs1 hsD _ _ hk ↦ by
    have h3 := three_le_card_strictLocalMaxSet_top_bot_of_ne hm hn s (c₁ := 0) hc2 hc2n hs1
      (by omega) (fun _ ↦ by omega)
    have h2 := hasBoundaryPairKind_card_eq_two hk
    dsimp only [f, p₁, p₂] at h2; simp only [Nat.sub_zero] at h3; omega
  refine ⟨?_, admissibleConePairKindCount_eq_zero_of_forall .ce hd fun s hs1 hs2 hk ↦ ?_⟩
  · rw [admissibleConePairKindCount_eq_card_of_iff .ee hd {s₀}
      (fun s hs ↦ by rw [Finset.mem_singleton] at hs; subst hs; omega) fun s hs1 hs2 ↦
      ⟨fun hk ↦ Finset.mem_singleton.mpr (by_contra fun hne ↦ hne_s s hs1 hs2 hne .ee hk),
       fun h ↦ by rw [Finset.mem_singleton.mp h]; exact hee⟩, Finset.card_singleton]
  · by_cases heq : s = s₀
    · subst heq; exact (by decide : BoundaryPairKind.ce ≠ .ee) (hasBoundaryPairKind_inj hk hee)
    · exact hne_s s hs1 hs2 heq .ce hk

private lemma admissibleConePairKindCount_topLeft_topEdge {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {c : ℕ} (hc1 : 1 ≤ c) (hcn : c + 1 < n) :
    admissibleConePairKindCount .ee ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n)
        (⟨0, by omega⟩, ⟨c, by omega⟩) = 0 ∧
      admissibleConePairKindCount .ce ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n)
        (⟨0, by omega⟩, ⟨c, by omega⟩) = c - 1 := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨0, by omega⟩, ⟨c, by omega⟩)
  have hd : rectGridDist p₁ p₂ = c := by rw [rectGridDist_def]; dsimp only [p₁, p₂]; omega
  have hce : ∀ s : ℕ, 1 ≤ s → s < c →
      HasBoundaryPairKind .ce (strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - c))) := by
    intro s hs1 hsc
    rw [show strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - c)) =
      {(⟨m - 1, by omega⟩, ⟨s, by omega⟩), (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)} from by
        ext v; rw [mem_strictLocalMaxSet_iff, isStrictLocalMax_add_sep (fun i ↦ (i : ℤ))
          (fun j ↦ if j ≤ c then min (j : ℤ) (2 * s - j) else 2 * s - 2 * c + j) (fun w ↦ by
            simp only [conePairRaw_apply, rectGridDist_def, p₁, p₂]; split_ifs <;> omega)]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
        have := v.1.isLt; have := v.2.isLt; constructor
        · rintro ⟨_, h2⟩; split_ifs at h2 <;> omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> refine ⟨by omega, ?_⟩ <;> split_ifs <;> omega,
      hasBoundaryPairKind_ce, isCEPair_pair_iff]
    exact Or.inr ⟨isNonCornerEdgeCell_mk _ _ (by omega) (by omega),
      by rw [isCornerCell_iff]; dsimp only; omega⟩
  refine ⟨admissibleConePairKindCount_eq_zero_of_forall .ee hd fun s hs1 hs2 hk ↦
      (by decide : BoundaryPairKind.ee ≠ .ce) (hasBoundaryPairKind_inj hk (hce s hs1 hs2)), ?_⟩
  rw [admissibleConePairKindCount_eq_Ico, hd, Finset.filter_eq_self.mpr fun s hs ↦ by
    rw [Finset.mem_Ico] at hs; exact hce s hs.1 hs.2, Nat.card_Ico]

private lemma sum_nonCornerEdgeCells_corner_iso {m n : ℕ} (σ : Fin m × Fin n ≃ Fin m × Fin n)
    (hdist : ∀ u v, rectGridDist (σ u) (σ v) = rectGridDist u v)
    (hcorner : ∀ v, IsCornerCell (σ v) ↔ IsCornerCell v)
    (hedge : ∀ v, IsNonCornerEdgeCell (σ v) ↔ IsNonCornerEdgeCell v)
    (k : BoundaryPairKind) (c : Fin m × Fin n) :
    ∑ e ∈ nonCornerEdgeCells m n, admissibleConePairKindCount k (σ c) e =
      ∑ e ∈ nonCornerEdgeCells m n, admissibleConePairKindCount k c e :=
  (Finset.sum_equiv σ (fun _ ↦ by simp only [mem_nonCornerEdgeCells_iff, hedge])
    (fun v _ ↦ (admissibleConePairKindCount_iso k σ hdist hcorner hedge c v).symm)).symm

private lemma sum_corner_nonCorner_eq_four_mul {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (k : BoundaryPairKind) : (twoMinTwoMaxFamily m n .ce k).card =
      4 * ∑ e ∈ nonCornerEdgeCells m n,
        admissibleConePairKindCount k ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n) e := by
  rw [card_twoMinTwoMaxFamily_eq_sum,
    show (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
        IsGridLexLT p.1 p.2 ∧ HasBoundaryPairKind .ce {p.1, p.2}) =
      Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
        IsGridLexLT p.1 p.2 ∧ ((p.1 ∈ cornerCells m n ∧ p.2 ∈ nonCornerEdgeCells m n) ∨
          (p.1 ∈ nonCornerEdgeCells m n ∧ p.2 ∈ cornerCells m n)) from by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hasBoundaryPairKind_ce,
        isCEPair_pair_iff, mem_cornerCells_iff, mem_nonCornerEdgeCells_iff],
    sum_lexBetween (disjoint_cornerCells_nonCornerEdgeCells m n)
      (admissibleConePairKindCount k) (fun u v ↦ admissibleConePairKindCount_comm k u v)]
  let c00 : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let c01 := gridColRevEquiv m n c00; let c10 := gridRowRevEquiv m n c00
  let c11 := gridRowRevEquiv m n c01
  have hsRow : ∀ c, ∑ e ∈ nonCornerEdgeCells m n,
      admissibleConePairKindCount k (gridRowRevEquiv m n c) e =
      ∑ e ∈ nonCornerEdgeCells m n, admissibleConePairKindCount k c e :=
    sum_nonCornerEdgeCells_corner_iso _ rectGridDist_gridRowRevEquiv
      (fun _ ↦ isCornerCell_gridRowRevEquiv) (fun _ ↦ isNonCornerEdgeCell_gridRowRevEquiv) k
  have hsCol : ∀ c, ∑ e ∈ nonCornerEdgeCells m n,
      admissibleConePairKindCount k (gridColRevEquiv m n c) e =
      ∑ e ∈ nonCornerEdgeCells m n, admissibleConePairKindCount k c e :=
    sum_nonCornerEdgeCells_corner_iso _ rectGridDist_gridColRevEquiv
      (fun _ ↦ isCornerCell_gridColRevEquiv) (fun _ ↦ isNonCornerEdgeCell_gridColRevEquiv) k
  rw [show cornerCells m n = {c00, c01, c10, c11} from by
      ext v; simp only [mem_cornerCells_iff, isCornerCell_four_iff hm hn, Finset.mem_insert,
        Finset.mem_singleton, c01, c10, c11, gridColRevEquiv_apply, gridRowRevEquiv_apply,
        Prod.ext_iff, Fin.ext_iff, c00, Fin.val_rev]]
  repeat' rw [Finset.sum_insert (by
    simp [c00, c01, c10, c11, Prod.ext_iff, Fin.ext_iff, Fin.val_rev]; omega)]
  rw [Finset.sum_singleton, hsRow c01, hsCol c00, hsRow c00]; ring

private lemma sum_topLeft_openEdges_eq {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (k : BoundaryPairKind) :
    (∑ e ∈ nonCornerEdgeCells m n,
        admissibleConePairKindCount k ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n) e) =
      (∑ e ∈ topOpenEdge m n,
          admissibleConePairKindCount k ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n) e) +
        (∑ e ∈ bottomOpenEdge m n,
          admissibleConePairKindCount k ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n) e) +
        (∑ e ∈ topOpenEdge n m,
          admissibleConePairKindCount k ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin n × Fin m) e) +
        (∑ e ∈ bottomOpenEdge n m,
          admissibleConePairKindCount k ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin n × Fin m) e) := by
  have hswap : ∀ (A : Finset (Fin m × Fin n)) (B : Finset (Fin n × Fin m)),
      (∀ v, v ∈ A ↔ gridSwapEquiv m n v ∈ B) →
      ∑ e ∈ A, admissibleConePairKindCount k ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n) e =
      ∑ e ∈ B, admissibleConePairKindCount k ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin n × Fin m) e :=
    fun A B hAB ↦ Finset.sum_equiv (gridSwapEquiv m n) (fun _ ↦ hAB _)
      fun _ _ ↦ by
        rw [← admissibleConePairKindCount_gridSwapEquiv (m := m) (n := n) k,
          show gridSwapEquiv m n (⟨0, by omega⟩, ⟨0, by omega⟩) =
            (⟨0, by omega⟩, ⟨0, by omega⟩) from by simp [gridSwapEquiv_apply]]
  rw [sum_nonCornerEdgeCells hm hn,
    hswap (leftOpenEdge m n) (topOpenEdge n m)
      (by simp [mem_leftOpenEdge_iff, mem_topOpenEdge_iff]),
    hswap (rightOpenEdge m n) (bottomOpenEdge n m)
      (by simp [mem_rightOpenEdge_iff, mem_bottomOpenEdge_iff])]

private lemma sum_topLeft_bottomOpenEdge_ee {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ∑ e ∈ bottomOpenEdge m n, admissibleConePairKindCount .ee
        ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n) e = m + n - 6 := by
  rw [sum_rowOpenEdge (m - 1) (by omega) _ (fun _ ↦ mem_bottomOpenEdge_iff) _
    (fun c ↦ if c = 1 then m - 3 else 1)]
  · rw [show Finset.Ico 1 (n - 1) = insert 1 (Finset.Ico 2 (n - 1)) from by
        ext c; simp only [Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      Finset.sum_congr rfl fun c hc ↦ ite_eq_right_iff.mpr fun h ↦
        by rw [Finset.mem_Ico] at hc; omega, Finset.sum_const, Nat.card_Ico, smul_eq_mul]; omega
  · intro c hc1 hc2; rcases (by omega : c = 1 ∨ 2 ≤ c) with rfl | hc2'
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact (admissibleConePairKindCount_top_bot_gap_one hm hn (c₁ := 0) (by omega)).1
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      exact (admissibleConePairKindCount_topLeft_bot_ge_two hm hn hc2' hc2).1

private lemma sum_topLeft_bottomOpenEdge_ce {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ∑ e ∈ bottomOpenEdge m n, admissibleConePairKindCount .ce
        ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n) e = 2 := by
  rw [sum_rowOpenEdge (m - 1) (by omega) _ (fun _ ↦ mem_bottomOpenEdge_iff) _
    (fun c ↦ if c = 1 then 2 else 0)]
  · rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (by simp; omega) h]
  · intro c hc1 hc2; rcases (by omega : c = 1 ∨ 2 ≤ c) with rfl | hc2'
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact (admissibleConePairKindCount_top_bot_gap_one hm hn (c₁ := 0) (by omega)).2.1
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      exact (admissibleConePairKindCount_topLeft_bot_ge_two hm hn hc2' hc2).2

/-- Exact count for $CE|EE$ ($m, n \ge 3$): $8(m + n - 6)$. -/
theorem card_twoMinTwoMaxFamily_ce_ee {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (twoMinTwoMaxFamily m n .ce .ee).card = 8 * (m + n - 6) := by
  have hT : ∀ {a b : ℕ} (_ha : 3 ≤ a) (_hb : 3 ≤ b), ∑ e ∈ topOpenEdge a b,
      admissibleConePairKindCount .ee ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin a × Fin b) e = 0 :=
    fun ha hb ↦ by rw [sum_rowOpenEdge 0 (by omega) _ (fun _ ↦ mem_topOpenEdge_iff) _ (fun _ ↦ 0)
      (fun c hc1 hc2 ↦ (admissibleConePairKindCount_topLeft_topEdge ha hb hc1 hc2).1),
      Finset.sum_const_zero]
  rw [sum_corner_nonCorner_eq_four_mul hm hn .ee, sum_topLeft_openEdges_eq hm hn .ee,
    hT hm hn, hT hn hm, sum_topLeft_bottomOpenEdge_ee hm hn, sum_topLeft_bottomOpenEdge_ee hn hm]
  omega

/-- Exact count for $EE|CE$ ($m, n \ge 3$): $8(m + n - 6)$. -/
theorem card_twoMinTwoMaxFamily_ee_ce {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (twoMinTwoMaxFamily m n .ee .ce).card = 8 * (m + n - 6) := by
  rw [card_twoMinTwoMaxFamily_swap]; exact card_twoMinTwoMaxFamily_ce_ee hm hn

private lemma two_mul_sum_Ico_sub_one (n : ℕ) (hn : 3 ≤ n) :
    2 * ∑ c ∈ Finset.Ico 1 (n - 1), (c - 1) = (n - 2) * (n - 3) := by
  rw [show ∑ c ∈ Finset.Ico 1 (n - 1), (c - 1) = ∑ k ∈ Finset.range (n - 2), k from
      Finset.sum_bij (fun c _ ↦ c - 1)
        (fun c hc ↦ by rw [Finset.mem_Ico] at hc; rw [Finset.mem_range]; omega)
        (fun a ha b hb h ↦ by rw [Finset.mem_Ico] at ha hb; omega)
        (fun k hk ↦ ⟨k + 1, by rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega, by omega⟩)
        (fun _ _ ↦ rfl), Finset.mul_sum]
  have hrange : ∀ r : ℕ, ∑ k ∈ Finset.range r, 2 * k = r * (r - 1) := fun r ↦ by
    induction r with | zero => simp | succ r ih =>
      rw [Finset.sum_range_succ, ih]; cases r with | zero => simp | succ r => simp; ring
  rw [hrange (n - 2), show (n - 2 - 1 : ℕ) = n - 3 by omega]

/-- Exact count for $CE|CE$ ($m, n \ge 3$): $2(m - 2)(m - 3) + 2(n - 2)(n - 3) + 16$. -/
theorem card_twoMinTwoMaxFamily_ce_ce {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (twoMinTwoMaxFamily m n .ce .ce).card =
      2 * (m - 2) * (m - 3) + 2 * (n - 2) * (n - 3) + 16 := by
  have hT : ∀ {a b : ℕ} (_ha : 3 ≤ a) (_hb : 3 ≤ b), ∑ e ∈ topOpenEdge a b,
      admissibleConePairKindCount .ce ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin a × Fin b) e =
      ∑ c ∈ Finset.Ico 1 (b - 1), (c - 1) := fun ha hb ↦
    sum_rowOpenEdge 0 (by omega) _ (fun _ ↦ mem_topOpenEdge_iff) _ (fun c ↦ c - 1) fun c hc1 hc2 ↦
      (admissibleConePairKindCount_topLeft_topEdge ha hb hc1 hc2).2
  rw [sum_corner_nonCorner_eq_four_mul hm hn .ce, sum_topLeft_openEdges_eq hm hn .ce,
    hT hm hn, hT hn hm, sum_topLeft_bottomOpenEdge_ce hm hn, sum_topLeft_bottomOpenEdge_ce hn hm,
    mul_add, mul_add, mul_add,
    show 4 * ∑ c ∈ Finset.Ico 1 (n - 1), (c - 1) =
        2 * (2 * ∑ c ∈ Finset.Ico 1 (n - 1), (c - 1)) by ring,
    show 4 * ∑ r ∈ Finset.Ico 1 (m - 1), (r - 1) =
        2 * (2 * ∑ r ∈ Finset.Ico 1 (m - 1), (r - 1)) by ring,
    two_mul_sum_Ico_sub_one n hn, two_mul_sum_Ico_sub_one m hm]; ring

end CornerEdgeFamilies

section EdgeEdgeFamily

private lemma admissibleConePairKindCount_ee_eq_zero_of_corner_avoid {m n : ℕ}
    {p₁ p₂ c : Fin m × Fin n} (hc : IsCornerCell c)
    (h11 : p₁.1 ≠ c.1) (h12 : p₁.2 ≠ c.2) (h21 : p₂.1 ≠ c.1) (h22 : p₂.2 ≠ c.2) :
    admissibleConePairKindCount .ee p₁ p₂ = 0 := by
  rw [admissibleConePairKindCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro δ _ hδ; exact not_isEEPair_of_corner_mem hc (mem_strictLocalMaxSet_iff.mpr
    (isStrictLocalMax_conePairRaw_of_corner_ne hc h11 h12 h21 h22 δ))
    ((hasBoundaryPairKind_ee _).mp hδ.2)

private lemma exists_avoiding_corner_ee_zero {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {a b : Fin m × Fin n}
    (noTB : ¬ ((a.1.1 = 0 ∧ b.1.1 = m - 1) ∨ (a.1.1 = m - 1 ∧ b.1.1 = 0)))
    (noLR : ¬ ((a.2.1 = 0 ∧ b.2.1 = n - 1) ∨ (a.2.1 = n - 1 ∧ b.2.1 = 0))) :
    admissibleConePairKindCount .ee a b = 0 := by
  let r := if a.1.1 ≠ 0 ∧ b.1.1 ≠ 0 then 0 else m - 1
  let c := if a.2.1 ≠ 0 ∧ b.2.1 ≠ 0 then 0 else n - 1
  exact admissibleConePairKindCount_ee_eq_zero_of_corner_avoid
    (c := (⟨r, by dsimp [r]; split_ifs <;> omega⟩, ⟨c, by dsimp [c]; split_ifs <;> omega⟩))
    (isCornerCell_iff.mpr ⟨by dsimp [r]; split_ifs <;> simp, by dsimp [c]; split_ifs <;> simp⟩)
    (Fin.ne_of_val_ne (by dsimp [r]; split_ifs <;> omega))
    (Fin.ne_of_val_ne (by dsimp [c]; split_ifs <;> omega))
    (Fin.ne_of_val_ne (by dsimp [r]; split_ifs <;> omega))
    (Fin.ne_of_val_ne (by dsimp [c]; split_ifs <;> omega))

private lemma admissibleConePairKindCount_ee_top_bot_sameCol {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {c : ℕ} (hc1 : 1 ≤ c) (hcn : c + 1 < n) :
    admissibleConePairKindCount .ee ((⟨0, by omega⟩, ⟨c, by omega⟩) : Fin m × Fin n)
      (⟨m - 1, by omega⟩, ⟨c, by omega⟩) = m - 2 := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨c, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨c, by omega⟩)
  have hd : rectGridDist p₁ p₂ = m - 1 := by rw [rectGridDist_def]; dsimp only [p₁, p₂]; omega
  rw [admissibleConePairKindCount_eq_Ico, hd, Finset.filter_eq_self.mpr fun s hs ↦ by
    rw [Finset.mem_Ico] at hs
    rw [show strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - (m - 1 : ℕ))) =
      {(⟨s, by omega⟩, ⟨0, by omega⟩), (⟨s, by omega⟩, ⟨n - 1, by omega⟩)} from by
        ext v; rw [mem_strictLocalMaxSet_iff, isStrictLocalMax_add_sep
          (fun i ↦ min (i : ℤ) (2 * s - i))
          (fun j ↦ if j ≤ c then (c : ℤ) - j else (j : ℤ) - c) (fun w ↦ by
            simp only [conePairRaw_apply, rectGridDist_def, p₁, p₂]; have := w.1.isLt
            split_ifs <;> omega)]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
        have := v.1.isLt; have := v.2.isLt; constructor
        · rintro ⟨h1, h2⟩; split_ifs at h2 <;> omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> refine ⟨by omega, ?_⟩ <;> split_ifs <;> omega]
    exact hasBoundaryPairKind_ee_pair (Or.inr (by dsimp; omega))
      (isNonCornerEdgeCell_mk _ _ (by omega) (by omega))
      (isNonCornerEdgeCell_mk _ _ (by omega) (by omega)), Nat.card_Ico]; omega

private lemma sum_top_bot_ee {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ∑ a ∈ topOpenEdge m n, ∑ b ∈ bottomOpenEdge m n, admissibleConePairKindCount .ee a b =
      (n - 2) * (m - 2) + 2 * (n - 3) * (m - 3) := by
  let g : ℕ → ℕ := fun c₁ ↦ ∑ b ∈ bottomOpenEdge m n, admissibleConePairKindCount .ee
    ((⟨0, by omega⟩, ⟨min c₁ (n - 1), by omega⟩) : Fin m × Fin n) b
  rw [sum_rowOpenEdge 0 (by omega) _ (fun _ ↦ mem_topOpenEdge_iff) _ g fun c₁ _ hc1n ↦ by
    simp only [g, min_eq_left (by omega : c₁ ≤ n - 1)]]
  have hrev : ∀ (r c : ℕ) (hr : r < m) (hc : c < n),
      gridColRevEquiv m n (⟨r, hr⟩, ⟨c, hc⟩) = (⟨r, hr⟩, ⟨n - 1 - c, by omega⟩) :=
    fun _ _ _ _ ↦ Prod.ext (by simp [gridColRevEquiv_apply])
      (Fin.ext (by simp [gridColRevEquiv_apply, Fin.val_rev]; omega))
  have hinner : ∀ c₁ ∈ Finset.Ico 1 (n - 1), g c₁ = ∑ c₂ ∈ Finset.Ico 1 (n - 1),
      ((if c₂ = c₁ then m - 2 else 0) + (if c₂ = c₁ + 1 then m - 3 else 0) +
        (if c₁ = c₂ + 1 then m - 3 else 0)) := by
    intro c₁ hc1; rw [Finset.mem_Ico] at hc1
    simp only [g, min_eq_left (by omega : c₁ ≤ n - 1)]
    refine sum_rowOpenEdge (m - 1) (by omega) _ (fun _ ↦ mem_bottomOpenEdge_iff) _ _
      fun c₂ hc21 hc2n ↦ ?_
    by_cases h0 : c₂ = c₁
    · subst h0; split_ifs <;> try omega
      simpa using admissibleConePairKindCount_ee_top_bot_sameCol hm hn hc1.1 (by omega)
    · by_cases h1 : c₂ = c₁ + 1
      · subst h1; split_ifs <;> try omega
        simpa using (admissibleConePairKindCount_top_bot_gap_one hm hn (by omega)).1
      · by_cases h2 : c₁ = c₂ + 1
        · subst h2; split_ifs <;> try omega
          rw [← admissibleConePairKindCount_gridColRevEquiv, hrev, hrev]
          simpa [show n - 1 - c₂ = (n - 2 - c₂) + 1 by omega,
            show n - 1 - (c₂ + 1) = n - 2 - c₂ by omega] using
            (admissibleConePairKindCount_top_bot_gap_one hm hn (c₁ := n - 2 - c₂) (by omega)).1
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
          rcases (by omega : c₁ + 2 ≤ c₂ ∨ c₂ + 2 ≤ c₁) with h12 | h21
          · exact admissibleConePairKindCount_top_bot_gap_ge_two_pos hm hn hc1.1 h12 hc2n .ee
          · rw [← admissibleConePairKindCount_gridColRevEquiv, hrev, hrev]
            exact admissibleConePairKindCount_top_bot_gap_ge_two_pos hm hn
              (c₁ := n - 1 - c₁) (c₂ := n - 1 - c₂) (by omega) (by omega) (by omega) .ee
  have hs2 : ∑ c₁ ∈ Finset.Ico 1 (n - 1), ∑ c₂ ∈ Finset.Ico 1 (n - 1),
      (if c₂ = c₁ + 1 then m - 3 else 0) = (n - 3) * (m - 3) := by
    rw [Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_ite_eq' _ _ _, ← Finset.sum_filter,
      show (Finset.Ico 1 (n - 1)).filter (· + 1 ∈ Finset.Ico 1 (n - 1)) =
        Finset.Ico 1 (n - 2) from by ext x; simp only [Finset.mem_filter, Finset.mem_Ico]; omega,
      Finset.sum_const, Nat.card_Ico, smul_eq_mul, show n - 2 - 1 = n - 3 by omega]
  rw [Finset.sum_congr rfl hinner]; simp only [Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun c₁ hc₁ ↦ by
      rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hc₁ h]),
    Finset.sum_const, Nat.card_Ico, smul_eq_mul, show n - 1 - 1 = n - 2 by omega,
    hs2, Finset.sum_comm, hs2]; ring

/-- Exact count for $EE|EE$ ($m, n \ge 3$): $2(m - 2)(n - 2) + 4(m - 3)(n - 3)$. -/
theorem card_twoMinTwoMaxFamily_ee_ee {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (twoMinTwoMaxFamily m n .ee .ee).card = 2 * (m - 2) * (n - 2) + 4 * (m - 3) * (n - 3) := by
  rw [card_twoMinTwoMaxFamily_eq_sum]
  let P := Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
    IsGridLexLT p.1 p.2 ∧ HasBoundaryPairKind .ee {p.1, p.2}
  let STB := Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦ IsGridLexLT p.1 p.2 ∧
    ((p.1 ∈ topOpenEdge m n ∧ p.2 ∈ bottomOpenEdge m n) ∨
      (p.1 ∈ bottomOpenEdge m n ∧ p.2 ∈ topOpenEdge m n))
  let SLR := Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦ IsGridLexLT p.1 p.2 ∧
    ((p.1 ∈ leftOpenEdge m n ∧ p.2 ∈ rightOpenEdge m n) ∨
      (p.1 ∈ rightOpenEdge m n ∧ p.2 ∈ leftOpenEdge m n))
  have hdTB : Disjoint (topOpenEdge m n) (bottomOpenEdge m n) := Finset.disjoint_left.mpr
    fun v h1 h2 ↦ by rw [mem_topOpenEdge_iff] at h1; rw [mem_bottomOpenEdge_iff] at h2; omega
  have hdLR : Disjoint (leftOpenEdge m n) (rightOpenEdge m n) := Finset.disjoint_left.mpr
    fun v h1 h2 ↦ by rw [mem_leftOpenEdge_iff] at h1; rw [mem_rightOpenEdge_iff] at h2; omega
  have hdTBLR : Disjoint STB SLR := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [STB, SLR, Finset.mem_filter, Finset.mem_univ, true_and, mem_topOpenEdge_iff,
      mem_bottomOpenEdge_iff, mem_leftOpenEdge_iff, mem_rightOpenEdge_iff] at h1 h2; omega
  have hsub : STB ∪ SLR ⊆ P := fun p hp ↦ by
    simp only [P, STB, SLR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      hasBoundaryPairKind_ee, isEEPair_pair_iff, mem_topOpenEdge_iff, mem_bottomOpenEdge_iff,
      mem_leftOpenEdge_iff, mem_rightOpenEdge_iff, isNonCornerEdgeCell_iff, isBoundaryCell_iff,
      isCornerCell_iff] at hp ⊢
    rcases hp with ⟨hlt, h⟩ | ⟨hlt, h⟩ <;> exact ⟨hlt, hlt.ne, by omega⟩
  have hzero : ∀ p ∈ P, p ∉ STB ∪ SLR → admissibleConePairKindCount .ee p.1 p.2 = 0 := by
    intro ⟨a, b⟩ hp hnot
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, hasBoundaryPairKind_ee,
      isEEPair_pair_iff] at hp
    have hrc : ∀ v : Fin m × Fin n, IsNonCornerEdgeCell v →
        ((v.1.1 = 0 ∨ v.1.1 = m - 1 → 1 ≤ v.2.1 ∧ v.2.1 + 1 < n) ∧
          (v.2.1 = 0 ∨ v.2.1 = n - 1 → 1 ≤ v.1.1 ∧ v.1.1 + 1 < m)) := fun v hv ↦ by
      rw [isNonCornerEdgeCell_iff, isBoundaryCell_iff, isCornerCell_iff] at hv
      have := v.1.isLt; have := v.2.isLt; omega
    have hlt := hp.1; have ha := hrc a hp.2.2.1; have hb := hrc b hp.2.2.2
    refine exists_avoiding_corner_ee_zero hm hn ?_ ?_
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> apply hnot ∘ Finset.mem_union_left _ <;>
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩
      · exact Or.inl ⟨(mem_topOpenEdge_iff).mpr ⟨h1, ha.1 (Or.inl h1)⟩,
          (mem_bottomOpenEdge_iff).mpr ⟨h2, hb.1 (Or.inr h2)⟩⟩
      · exact Or.inr ⟨(mem_bottomOpenEdge_iff).mpr ⟨h1, ha.1 (Or.inr h1)⟩,
          (mem_topOpenEdge_iff).mpr ⟨h2, hb.1 (Or.inl h2)⟩⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> apply hnot ∘ Finset.mem_union_right _ <;>
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩
      · exact Or.inl ⟨(mem_leftOpenEdge_iff).mpr ⟨h1, ha.2 (Or.inl h1)⟩,
          (mem_rightOpenEdge_iff).mpr ⟨h2, hb.2 (Or.inr h2)⟩⟩
      · exact Or.inr ⟨(mem_rightOpenEdge_iff).mpr ⟨h1, ha.2 (Or.inr h1)⟩,
          (mem_leftOpenEdge_iff).mpr ⟨h2, hb.2 (Or.inl h2)⟩⟩
  change ∑ p ∈ P, admissibleConePairKindCount .ee p.1 p.2 = _
  rw [← Finset.sum_subset hsub hzero, Finset.sum_union hdTBLR,
    sum_lexBetween hdTB (admissibleConePairKindCount .ee)
      (fun u v ↦ admissibleConePairKindCount_comm .ee u v),
    sum_lexBetween hdLR (admissibleConePairKindCount .ee)
      (fun u v ↦ admissibleConePairKindCount_comm .ee u v),
    sum_top_bot_ee hm hn,
    show ∑ a ∈ leftOpenEdge m n, ∑ b ∈ rightOpenEdge m n, admissibleConePairKindCount .ee a b =
      ∑ a ∈ topOpenEdge n m, ∑ b ∈ bottomOpenEdge n m, admissibleConePairKindCount .ee a b from
        Finset.sum_equiv (gridSwapEquiv m n)
          (fun _ ↦ by simp [mem_leftOpenEdge_iff, mem_topOpenEdge_iff])
          fun _ _ ↦ Finset.sum_equiv (gridSwapEquiv m n)
            (fun _ ↦ by simp [mem_rightOpenEdge_iff, mem_bottomOpenEdge_iff])
            fun _ _ ↦ (admissibleConePairKindCount_gridSwapEquiv _ _ _).symm,
    sum_top_bot_ee hn hm]; ring

end EdgeEdgeFamily

section DegreeFourCountTheorem

/-- Number of $(2, 2)$ height functions on $G_{m,n}$ for $m, n \ge 3$:
$2m^2 + 2n^2 + 6mn - 10(m + n) - 4$. -/
theorem card_twoMinTwoMaxSet_eq {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (Finset.univ.filter fun h : RectGridHeightFn m n ↦
        (strictLocalMinSet h).card = 2 ∧ (strictLocalMaxSet h).card = 2).card =
      2 * m ^ 2 + 2 * n ^ 2 + 6 * m * n - 10 * (m + n) - 4 := by
  rw [← twoMinTwoMaxSet_def]
  rw [card_twoMinTwoMaxSet_eq_sum_nineFamilies,
    card_twoMinTwoMaxFamily_cc_cc hm hn, card_twoMinTwoMaxFamily_cc_ce hm hn,
    card_twoMinTwoMaxFamily_cc_ee hm hn, card_twoMinTwoMaxFamily_ce_cc hm hn,
    card_twoMinTwoMaxFamily_ce_ce hm hn, card_twoMinTwoMaxFamily_ce_ee hm hn,
    card_twoMinTwoMaxFamily_ee_cc hm hn, card_twoMinTwoMaxFamily_ee_ce hm hn,
    card_twoMinTwoMaxFamily_ee_ee hm hn]
  have hge : 10 * (m + n) + 4 ≤ 2 * m ^ 2 + 2 * n ^ 2 + 6 * m * n := by nlinarith
  zify [hm, hn, show 10 * (m + n) ≤ 2 * m ^ 2 + 2 * n ^ 2 + 6 * m * n by omega,
    show 4 ≤ 2 * m ^ 2 + 2 * n ^ 2 + 6 * m * n - 10 * (m + n) by omega,
    show 6 ≤ m + n by omega, show 2 ≤ m by omega, show 2 ≤ n by omega]; ring

/-- Integer-valued form of `card_twoMinTwoMaxSet_eq` for $m, n \ge 3$. -/
theorem card_twoMinTwoMaxSet_int_eq {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ((Finset.univ.filter fun h : RectGridHeightFn m n ↦
        (strictLocalMinSet h).card = 2 ∧ (strictLocalMaxSet h).card = 2).card : ℤ) =
      2 * (m : ℤ) ^ 2 + 2 * (n : ℤ) ^ 2 + 6 * (m : ℤ) * (n : ℤ) - 10 * ((m : ℤ) + n) - 4 := by
  have hge : 10 * (m + n) + 4 ≤ 2 * m ^ 2 + 2 * n ^ 2 + 6 * m * n := by nlinarith
  rw [card_twoMinTwoMaxSet_eq hm hn]
  zify [show 10 * (m + n) ≤ 2 * m ^ 2 + 2 * n ^ 2 + 6 * m * n by omega,
    show 4 ≤ 2 * m ^ 2 + 2 * n ^ 2 + 6 * m * n - 10 * (m + n) by omega]

/-- **Degree-4 count on `heightFlipGraph` (Theorem 3.9)**: for $m, n \ge 3$, the
number of degree-$4$ vertices in `Combinatorics.Grid.heightFlipGraph` $m$ $n$ equals
$2m^2 + 2n^2 + 6mn - 10(m + n) - 4$. -/
theorem card_degree_four_heightFlipGraph {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (Finset.univ.filter fun h : RectGridHeightFn m n ↦
        (heightFlipGraph m n).degree h = 4).card =
      2 * m ^ 2 + 2 * n ^ 2 + 6 * m * n - 10 * (m + n) - 4 := by
  rw [show (Finset.univ.filter fun h : RectGridHeightFn m n ↦ (heightFlipGraph m n).degree h = 4) =
      Finset.univ.filter fun h : RectGridHeightFn m n ↦
        (strictLocalMinSet h).card = 2 ∧ (strictLocalMaxSet h).card = 2 from by
    ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      degree_eq_four_iff_two_min_two_max (by omega) (by omega) h]]
  exact card_twoMinTwoMaxSet_eq hm hn

/-- Integer-valued degree-$4$ count on `Combinatorics.Grid.heightFlipGraph` for $m, n \ge 3$. -/
theorem card_degree_four_heightFlipGraph_int {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ((Finset.univ.filter fun h : RectGridHeightFn m n ↦
        (heightFlipGraph m n).degree h = 4).card : ℤ) =
      2 * (m : ℤ) ^ 2 + 2 * (n : ℤ) ^ 2 + 6 * (m : ℤ) * (n : ℤ) - 10 * ((m : ℤ) + n) - 4 := by
  rw [show (Finset.univ.filter fun h : RectGridHeightFn m n ↦ (heightFlipGraph m n).degree h = 4) =
      Finset.univ.filter fun h : RectGridHeightFn m n ↦
        (strictLocalMinSet h).card = 2 ∧ (strictLocalMaxSet h).card = 2 from by
    ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      degree_eq_four_iff_two_min_two_max (by omega) (by omega) h]]
  exact card_twoMinTwoMaxSet_int_eq hm hn

/-- **Degree-4 Vertex Count (Theorem 3.9 on `miuraOrigamiFlipGraph`)**: for
$m, n \ge 3$ and any ordered abelian group `R` with $0 < \alpha_1 < \alpha_2$, the number of
degree-$4$ vertices of `OrigamiFlatFold.miuraOrigamiFlipGraph` $\alpha_1$ $\alpha_2$ $m$ $n$ equals
$2m^2 + 2n^2 + 6mn - 10(m + n) - 4$. -/
theorem card_degree_four_miuraOrigamiFlipGraph {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (Finset.univ.filter fun f :
        {g : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ g} ↦
        (miuraOrigamiFlipGraph α₁ α₂ m n).degree f = 4).card =
      2 * m ^ 2 + 2 * n ^ 2 + 6 * m * n - 10 * (m + n) - 4 := by
  rw [card_filter_degree_miuraOrigamiFlipGraph_eq h1 h2 (Or.inl ⟨by omega, by omega⟩) 4]
  exact card_degree_four_heightFlipGraph hm hn

end DegreeFourCountTheorem

end Papers.arxiv_2606_22614
