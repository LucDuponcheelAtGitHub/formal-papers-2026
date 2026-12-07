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

public import Papers.arxiv_2606_22614.ConePairFamilies

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boundary and Linear Cone-Pair Families for Degree-5 Vertices

Formalization of the four linear and boundary $k = 3$ cone-pair sums (`N_CC`, `N_CI`, `N_EI`,
and `N_CE`) used in the proof of the degree-$5$ count theorem (Theorem 3.12) on the
$m \times n$ Miura-ori flip graph for $m, n \ge 4$:

- `N_CC = 4`: `Papers.«arxiv-2606.22614».sum_conePair3_cc`.
- `N_CI = 4(m - 2)(n - 2)`: `Papers.«arxiv-2606.22614».sum_conePair3_ci`.
- `N_EI = 4(m - 2)(n - 3) + 4(n - 2)(m - 3) = 8mn + 48 - 20(m + n)`:
  `Papers.«arxiv-2606.22614».sum_conePair3_ei`,
  `Papers.«arxiv-2606.22614».sum_conePair3_ei_expanded`.
- `N_CE = 12(m + n - 6)`: `Papers.«arxiv-2606.22614».sum_conePair3_ce`.

## Main declarations

- `Papers.«arxiv-2606.22614».sum_conePair3_cc`
- `Papers.«arxiv-2606.22614».sum_conePair3_ci`
- `Papers.«arxiv-2606.22614».sum_conePair3_ei`
- `Papers.«arxiv-2606.22614».sum_conePair3_ei_expanded`
- `Papers.«arxiv-2606.22614».sum_conePair3_ce`

## Source correspondence

- `main.tex` (`arXiv:2606.22614v2`, Section 3,
  Theorem 3.12).
-/

public section

namespace Papers.arxiv_2606_22614

open Combinatorics.Grid

section SharedCountingHelpers

private lemma four_le_card_of_ne {α : Type*} {s : Finset α} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) : 4 ≤ s.card := by
  classical
  have h4 : ({a, b, c, d} : Finset α).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  exact h4 ▸ Finset.card_le_card fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption

private lemma four_le_card_of_col_lt {m n : ℕ} {s : Finset (Fin m × Fin n)}
    {a b c d : Fin m × Fin n} (hab : a.2.1 < b.2.1) (hbc : b.2.1 < c.2.1)
    (hcd : c.2.1 < d.2.1) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) :
    4 ≤ s.card :=
  four_le_card_of_ne
    (fun h ↦ by rw [h] at hab; omega) (fun h ↦ by rw [h] at hab; omega)
    (fun h ↦ by rw [h] at hab; omega) (fun h ↦ by rw [h] at hbc; omega)
    (fun h ↦ by rw [h] at hbc; omega) (fun h ↦ by rw [h] at hcd; omega)
    ha hb hc hd

private lemma card_eq_three_of_ne {α : Type*} [DecidableEq α] {s : Finset α} (a b c : α)
    (hs : s = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : s.card = 3 := by
  rw [hs, Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

private lemma card_le_two_of_subset_pair {α : Type*} [DecidableEq α] (s : Finset α) (a b : α)
    (hs : s ⊆ {a, b}) : s.card ≤ 2 :=
  (Finset.card_le_card hs).trans ((Finset.card_insert_le a {b}).trans (by simp))

private lemma sum_conePairKCount_equiv {m n m' n' : ℕ} (k : ℕ)
    (σ : Fin m × Fin n ≃ Fin m' × Fin n')
    (hdist : ∀ u v, rectGridDist (σ u) (σ v) = rectGridDist u v)
    (S : Finset (Fin m × Fin n)) (T : Finset (Fin m' × Fin n'))
    (hST : ∀ v, v ∈ S ↔ σ v ∈ T) (c : Fin m × Fin n) :
    ∑ x ∈ T, admissibleConePairKCount k (σ c) x = ∑ y ∈ S, admissibleConePairKCount k c y :=
  (Finset.sum_equiv σ hST fun _ _ ↦ (admissibleConePairKCount_iso k σ hdist _ _).symm).symm

private lemma sum_cornerCells_eq_four_mul {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (f : Fin m × Fin n → ℕ)
    (hrow : ∀ c, f (gridRowRevEquiv m n c) = f c)
    (hcol : ∀ c, f (gridColRevEquiv m n c) = f c) :
    ∑ c ∈ cornerCells m n, f c = 4 * f (⟨0, by omega⟩, ⟨0, by omega⟩) := by
  let c00 : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let c01 := gridColRevEquiv m n c00
  let c10 := gridRowRevEquiv m n c00
  let c11 := gridRowRevEquiv m n c01
  rw [show cornerCells m n = {c00, c01, c10, c11} from by
    ext v; simp only [mem_cornerCells_iff, isCornerCell_four_iff hm hn, Finset.mem_insert,
      Finset.mem_singleton, c01, c10, c11, gridColRevEquiv_apply, gridRowRevEquiv_apply,
      Prod.ext_iff, Fin.ext_iff, c00, Fin.val_rev]]
  repeat' rw [Finset.sum_insert (by
    simp [c00, c01, c10, c11, Prod.ext_iff, Fin.ext_iff, Fin.val_rev]; omega)]
  rw [Finset.sum_singleton, hrow c01, hcol c00, hrow c00]; ring

private lemma admissibleConePairKCount_eq_one {m n : ℕ} {p₁ p₂ : Fin m × Fin n} {D k k₀ : ℕ}
    (hd : rectGridDist p₁ p₂ = D) (hk1 : 1 ≤ k₀) (hkD : k₀ < D)
    (hcard : (strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (k₀ : ℤ) - D))).card = k)
    (hne : ∀ s, 1 ≤ s → s < D → s ≠ k₀ →
      (strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - D))).card ≠ k) :
    admissibleConePairKCount k p₁ p₂ = 1 := by
  rw [admissibleConePairKCount_eq_card_of_iff k hd {k₀}
    (fun s hs ↦ by rw [Finset.mem_singleton] at hs; subst hs; exact ⟨hk1, hkD⟩)
    (fun s hs1 hsD ↦ ⟨fun h ↦ Finset.mem_singleton.mpr (by_contra fun hne' ↦ hne s hs1 hsD hne' h),
      fun h ↦ by rw [Finset.mem_singleton.mp h]; exact hcard⟩), Finset.card_singleton]

private lemma admissibleConePairKCount_eq_two {m n : ℕ} {p₁ p₂ : Fin m × Fin n} {D k a b : ℕ}
    (hd : rectGridDist p₁ p₂ = D) (ha1 : 1 ≤ a) (hab : a < b) (hbD : b < D)
    (hca : (strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (a : ℤ) - D))).card = k)
    (hcb : (strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (b : ℤ) - D))).card = k)
    (hne : ∀ s, 1 ≤ s → s < D → s ≠ a → s ≠ b →
      (strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - D))).card ≠ k) :
    admissibleConePairKCount k p₁ p₂ = 2 := by
  rw [admissibleConePairKCount_eq_card_of_iff k hd {a, b}
    (fun s hs ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hs; omega)
    (fun s hs1 hsD ↦ ⟨fun h ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot; exact hne s hs1 hsD (fun h1 ↦ hnot (Or.inl h1))
          (fun h2 ↦ hnot (Or.inr h2)) h,
      fun h ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl <;> assumption⟩), Finset.card_pair (by omega)]

end SharedCountingHelpers

section CornerCornerLinearFamily

private lemma admissibleConePair3Count_topLeft_topRight {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    admissibleConePairKCount 3 ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n)
      (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = 0 := by
  refine admissibleConePairKCount_eq_zero_of_forall 3 (D := n - 1)
    (by rw [rectGridDist_def]; dsimp only; omega) fun s hs1 hs2 hk ↦ ?_
  have hle := card_strictLocalMaxSet_topLeft_topRight_le_one hm hn hs1 hs2
  omega

private lemma admissibleConePair3Count_topLeft_bottomRight {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    admissibleConePairKCount 3 ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n)
      (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) = 2 := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)
  let f : ℕ → Finset (Fin m × Fin n) :=
    fun s ↦ strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - (m + n - 2 : ℕ)))
  have hd : rectGridDist p₁ p₂ = m + n - 2 := by rw [rectGridDist_def]; dsimp only [p₁, p₂]; omega
  have hmem : ∀ {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s < m + n - 2) (v : Fin m × Fin n),
      v ∈ f s ↔ v.1.1 + v.2.1 = s := fun hs1 hs2 v ↦
    mem_strictLocalMaxSet_topLeft_bottomRight (by omega) (by omega) hs1 hs2 v
  have hc1 : (f 1).card ≠ 3 := by
    have hle := card_le_two_of_subset_pair (f 1) (⟨0, by omega⟩, ⟨1, by omega⟩)
      (⟨1, by omega⟩, ⟨0, by omega⟩) fun v hv ↦ by
      rw [hmem (by omega) (by omega)] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]; omega
    omega
  have hc2 : (f 2).card = 3 := card_eq_three_of_ne (⟨0, by omega⟩, ⟨2, by omega⟩)
    (⟨1, by omega⟩, ⟨1, by omega⟩) (⟨2, by omega⟩, ⟨0, by omega⟩)
    (by ext v; rw [hmem (by omega) (by omega)]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]; omega)
    (by simp [Prod.ext_iff, Fin.ext_iff]) (by simp [Prod.ext_iff, Fin.ext_iff])
    (by simp [Prod.ext_iff, Fin.ext_iff])
  have hc_hi2 : (f (m + n - 4)).card = 3 := card_eq_three_of_ne
    (⟨m - 3, by omega⟩, ⟨n - 1, by omega⟩) (⟨m - 2, by omega⟩, ⟨n - 2, by omega⟩)
    (⟨m - 1, by omega⟩, ⟨n - 3, by omega⟩)
    (by ext v; rw [hmem (by omega) (by omega)]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
        have := v.1.isLt; have := v.2.isLt; omega)
    (by simp [Prod.ext_iff, Fin.ext_iff]; omega) (by simp [Prod.ext_iff, Fin.ext_iff]; omega)
    (by simp [Prod.ext_iff, Fin.ext_iff]; omega)
  have hc_hi1 : (f (m + n - 3)).card ≠ 3 := by
    have hle := card_le_two_of_subset_pair (f (m + n - 3)) (⟨m - 2, by omega⟩, ⟨n - 1, by omega⟩)
      (⟨m - 1, by omega⟩, ⟨n - 2, by omega⟩) fun v hv ↦ by
      rw [hmem (by omega) (by omega)] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
      have := v.1.isLt; have := v.2.isLt; omega
    omega
  refine admissibleConePairKCount_eq_two hd (by omega) (by omega) (by omega) hc2 hc_hi2
    fun s hs1 hs2 hne2 hne4 ↦ ?_
  rcases (by omega : s = 1 ∨ s = m + n - 3 ∨ (3 ≤ s ∧ s ≤ m + n - 5)) with rfl | rfl | ⟨h3, h5⟩
  · exact hc1
  · exact hc_hi1
  · let i₀ := if s < n then 0 else s + 1 - n
    have hi₀ : i₀ + 3 < m ∧ 3 ≤ s - i₀ ∧ s - i₀ < n := by dsimp only [i₀]; split_ifs <;> omega
    have hput : ∀ a b (ha : a < m) (hb : b < n), a + b = s →
        (⟨a, ha⟩, ⟨b, hb⟩) ∈ f s := fun _ _ _ _ h ↦ (hmem (by omega) (by omega) _).mpr h
    have h4 := four_le_card_of_col_lt
      (a := (⟨i₀ + 3, by omega⟩, ⟨s - i₀ - 3, by omega⟩))
      (b := (⟨i₀ + 2, by omega⟩, ⟨s - i₀ - 2, by omega⟩))
      (c := (⟨i₀ + 1, by omega⟩, ⟨s - i₀ - 1, by omega⟩))
      (d := (⟨i₀, by omega⟩, ⟨s - i₀, by omega⟩))
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      (hput _ _ _ _ (by omega)) (hput _ _ _ _ (by omega))
      (hput _ _ _ _ (by omega)) (hput _ _ _ _ (by omega))
    dsimp only [f, p₁, p₂] at h4
    omega

/-- Corner--corner count for $3$ maxima ($m, n \ge 4$):
$\sum_{\{c_1, c_2\} \subseteq \mathcal{C}} N_3(c_1, c_2) = 4$. -/
theorem sum_conePair3_cc {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    ∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
        IsGridLexLT p.1 p.2 ∧ p.1 ∈ cornerCells m n ∧ p.2 ∈ cornerCells m n),
      admissibleConePairKCount 3 p.1 p.2 = 4 := by
  let c00 : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let c01 : Fin m × Fin n := (⟨0, by omega⟩, ⟨n - 1, by omega⟩)
  let c10 : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨0, by omega⟩)
  let c11 : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)
  have hP : (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
      IsGridLexLT p.1 p.2 ∧ p.1 ∈ cornerCells m n ∧ p.2 ∈ cornerCells m n) =
      {(c00, c01), (c00, c10), (c00, c11), (c01, c10), (c01, c11), (c10, c11)} := by
    ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cornerCells_iff,
      isCornerCell_four_iff (by omega : 3 ≤ m) (by omega : 3 ≤ n), Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨hlt, ha, hb⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> first
        | exact absurd hlt (by rw [isGridLexLT_iff, Fin.ext_iff]; dsimp; omega)
        | simp [c00, c01, c10, c11]
    · rcases h with h | h | h | h | h | h <;> cases h <;>
        exact ⟨by dsimp [c00, c01, c10, c11]; simp [isGridLexLT_iff, Fin.ext_iff]; omega,
          by dsimp [c00, c01, c10, c11]; simp, by dsimp [c00, c01, c10, c11]; simp⟩
  rw [hP]; repeat' rw [Finset.sum_insert (by
    simp [c00, c01, c10, c11, Prod.ext_iff, Fin.ext_iff]; omega)]
  rw [Finset.sum_singleton]
  have h00_01 := admissibleConePair3Count_topLeft_topRight (by omega : 3 ≤ m) (by omega : 3 ≤ n)
  have h00_10 : admissibleConePairKCount 3 c00 c10 = 0 := by
    rw [← admissibleConePairKCount_gridSwapEquiv]
    simpa [c00, c10] using admissibleConePair3Count_topLeft_topRight (by omega : 3 ≤ n)
      (by omega : 3 ≤ m)
  rw [show admissibleConePairKCount 3 c10 c11 = 0 from by
      rw [show c10 = gridRowRevEquiv m n c00 from by
        ext <;> simp [c00, c10, gridRowRevEquiv_apply, Fin.val_rev],
        show c11 = gridRowRevEquiv m n c01 from by
        ext <;> simp [c01, c11, gridRowRevEquiv_apply, Fin.val_rev],
        admissibleConePairKCount_gridRowRevEquiv, h00_01],
    show admissibleConePairKCount 3 c01 c11 = 0 from by
      rw [show c01 = gridColRevEquiv m n c00 from by
        ext <;> simp [c00, c01, gridColRevEquiv_apply, Fin.val_rev],
        show c11 = gridColRevEquiv m n c10 from by
        ext <;> simp [c10, c11, gridColRevEquiv_apply, Fin.val_rev],
        admissibleConePairKCount_gridColRevEquiv, h00_10],
    show admissibleConePairKCount 3 c01 c10 = admissibleConePairKCount 3 c00 c11 from by
      rw [show c01 = gridColRevEquiv m n c00 from by
        ext <;> simp [c00, c01, gridColRevEquiv_apply, Fin.val_rev],
        show c10 = gridColRevEquiv m n c11 from by
        ext <;> simp [c10, c11, gridColRevEquiv_apply, Fin.val_rev]; omega,
        admissibleConePairKCount_gridColRevEquiv],
    h00_01, h00_10, admissibleConePair3Count_topLeft_bottomRight hm hn]
  rfl

end CornerCornerLinearFamily

section CornerInteriorLinearFamily

private lemma isQualifyingOffRidgeCorner_topLeft_interior_iff {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n)
    {r s k : ℕ} (hr1 : 1 ≤ r) (hrm : r + 1 < m) (hs1 : 1 ≤ s) (hsn : s + 1 < n)
    (hk1 : 1 ≤ k) (hkD : k < r + s) (v : Fin m × Fin n) :
    IsQualifyingOffRidgeCorner ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n)
        (⟨r, by omega⟩, ⟨s, by omega⟩) (2 * (k : ℤ) - (r + s : ℕ)) v ↔
      (v = (⟨0, by omega⟩, ⟨n - 1, by omega⟩) ∧ k < s) ∨
        (v = (⟨m - 1, by omega⟩, ⟨0, by omega⟩) ∧ k < r) ∨
        v = (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) := by
  rw [isQualifyingOffRidgeCorner_iff, isCornerCell_four_iff (by omega) (by omega),
    onConePairRidge_iff]
  constructor
  · rintro ⟨hv, hnoff, hite⟩
    rw [rectGridDist_def, rectGridDist_def] at hnoff
    dsimp only at hnoff
    rcases hv with rfl | rfl | rfl | rfl
    · split_ifs at hite with hlt
      · exact absurd rfl hite.1
      · rw [rectGridDist_def, rectGridDist_def] at hlt; dsimp only at hlt hnoff; omega
    · split_ifs at hite with hlt
      · exact absurd rfl hite.1
      · rw [rectGridDist_def, rectGridDist_def] at hlt; dsimp only at hlt hnoff
        exact Or.inl ⟨rfl, by omega⟩
    · split_ifs at hite with hlt
      · exact absurd rfl hite.2
      · rw [rectGridDist_def, rectGridDist_def] at hlt; dsimp only at hlt hnoff
        exact Or.inr (Or.inl ⟨rfl, by omega⟩)
    · split_ifs at hite with hlt
      · rw [rectGridDist_def, rectGridDist_def] at hlt; dsimp only at hlt hnoff; omega
      · exact Or.inr (Or.inr rfl)
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl)
    · refine ⟨Or.inr (Or.inl rfl),
        by rw [rectGridDist_def, rectGridDist_def]; dsimp; omega, ?_⟩
      split_ifs with hlt
      · rw [rectGridDist_def, rectGridDist_def] at hlt; dsimp at hlt; omega
      · exact ⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne (by dsimp; omega)⟩
    · refine ⟨Or.inr (Or.inr (Or.inl rfl)),
        by rw [rectGridDist_def, rectGridDist_def]; dsimp; omega, ?_⟩
      split_ifs with hlt
      · rw [rectGridDist_def, rectGridDist_def] at hlt; dsimp at hlt; omega
      · exact ⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne (by dsimp; omega)⟩
    · refine ⟨Or.inr (Or.inr (Or.inr rfl)),
        by rw [rectGridDist_def, rectGridDist_def]; dsimp; omega, ?_⟩
      split_ifs with hlt
      · rw [rectGridDist_def, rectGridDist_def] at hlt; dsimp at hlt; omega
      · exact ⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne (by dsimp; omega)⟩

private lemma mem_strictLocalMaxSet_topLeft_interior_iff {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n)
    {r s k : ℕ} (hr1 : 1 ≤ r) (hrm : r + 1 < m) (hs1 : 1 ≤ s) (hsn : s + 1 < n)
    (hk1 : 1 ≤ k) (hkD : k < r + s) (v : Fin m × Fin n) :
    v ∈ strictLocalMaxSet (conePairRaw ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n)
      (⟨r, by omega⟩, ⟨s, by omega⟩) (2 * (k : ℤ) - (r + s : ℕ))) ↔
      (((v.1.1 ≤ r ∧ v.2.1 ≤ s ∧ v.1.1 + v.2.1 = k) ∨
        (v.1.1 ≤ r ∧ s < v.2.1 ∧ (v.1.1 : ℤ) = (k : ℤ) - s) ∨
        (r < v.1.1 ∧ v.2.1 ≤ s ∧ (v.2.1 : ℤ) = (k : ℤ) - r)) ∧
        (v.1.1 < r ∨ v.1.1 = m - 1) ∧ (v.2.1 < s ∨ v.2.1 = n - 1)) ∨
      ((v = (⟨0, by omega⟩, ⟨n - 1, by omega⟩) ∧ k < s) ∨
       (v = (⟨m - 1, by omega⟩, ⟨0, by omega⟩) ∧ k < r) ∨
       v = (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)) := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨r, by omega⟩, ⟨s, by omega⟩)
  let δ : ℤ := 2 * (k : ℤ) - (r + s : ℕ)
  have h1 : OnConePairRidge p₁ p₂ δ v ↔
      (v.1.1 ≤ r ∧ v.2.1 ≤ s ∧ v.1.1 + v.2.1 = k) ∨
      (v.1.1 ≤ r ∧ s < v.2.1 ∧ (v.1.1 : ℤ) = (k : ℤ) - s) ∨
      (r < v.1.1 ∧ v.2.1 ≤ s ∧ (v.2.1 : ℤ) = (k : ℤ) - r) := by
    rw [onConePairRidge_iff, rectGridDist_def, rectGridDist_def]; dsimp only [p₁, p₂, δ]
    by_cases hvr : v.1.1 ≤ r <;> by_cases hvs : v.2.1 ≤ s <;> omega
  have h2 : IsDoublyAdmissible p₁ p₂ v ↔
      (v.1.1 < r ∨ v.1.1 = m - 1) ∧ (v.2.1 < s ∨ v.2.1 = n - 1) := by
    rw [isDoublyAdmissible_iff, isAdmissibleRow_iff, isAdmissibleCol_iff]
    dsimp only [p₁, p₂]; omega
  have h3 := isQualifyingOffRidgeCorner_topLeft_interior_iff hm hn hr1 hrm hs1 hsn hk1 hkD v
  change v ∈ strictLocalMaxSet (conePairRaw p₁ p₂ δ) ↔ _
  rw [mem_strictLocalMaxSet_iff, isStrictLocalMax_conePairRaw_iff
    (by dsimp [p₁, p₂]; simp [Fin.ext_iff]; omega)
    (by dsimp [p₁, p₂]; simp [Fin.ext_iff]; omega), h1, h2, h3]

private lemma admissibleConePair3Count_topLeft_interior {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n)
    {p : Fin m × Fin n} (hp : p ∈ interiorCells m n) :
    admissibleConePairKCount 3 ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n) p = 1 := by
  rw [mem_interiorCells_iff, isInteriorCell_iff] at hp
  rcases hp with ⟨hr1, hrm, hs1, hsn⟩
  let r := p.1.1; let s := p.2.1
  rw [show p = (⟨r, p.1.isLt⟩, ⟨s, p.2.isLt⟩) from Prod.ext (Fin.ext rfl) (Fin.ext rfl)]
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨r, by omega⟩, ⟨s, by omega⟩)
  let f : ℕ → Finset (Fin m × Fin n) :=
    fun k ↦ strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (k : ℤ) - (r + s : ℕ)))
  have hd : rectGridDist p₁ p₂ = r + s := by rw [rectGridDist_def]; dsimp only [p₁, p₂]; omega
  have htop : (f (r + s - 1)).card = 3 := card_eq_three_of_ne
    (⟨r - 1, by omega⟩, ⟨n - 1, by omega⟩) (⟨m - 1, by omega⟩, ⟨s - 1, by omega⟩)
    (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)
    (by ext v; rw [show f (r + s - 1) = _ from rfl,
          mem_strictLocalMaxSet_topLeft_interior_iff hm hn hr1 hrm hs1 hsn (by omega) (by omega) v]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
        have := v.1.isLt; have := v.2.isLt; omega)
    (by simp [Prod.ext_iff, Fin.ext_iff]; omega) (by simp [Prod.ext_iff, Fin.ext_iff]; omega)
    (by simp [Prod.ext_iff, Fin.ext_iff]; omega)
  refine admissibleConePairKCount_eq_one hd (by omega) (by omega) htop fun k hk1 hkD hkne ↦ ?_
  have hmem := mem_strictLocalMaxSet_topLeft_interior_iff hm hn hr1 hrm hs1 hsn hk1 hkD
  let v₁ : Fin m × Fin n :=
    (⟨if k ≤ s then 0 else k - s, by split_ifs <;> omega⟩, ⟨n - 1, by omega⟩)
  let v₂ : Fin m × Fin n :=
    (⟨m - 1, by omega⟩, ⟨if k ≤ r then 0 else k - r, by split_ifs <;> omega⟩)
  let v₃ : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)
  let v₄ : Fin m × Fin n := (⟨min k (r - 1), by omega⟩, ⟨k - min k (r - 1), by omega⟩)
  have hv₁ : v₁ ∈ f k := by
    rw [show f k = _ from rfl, hmem v₁]; dsimp only [v₁]
    by_cases hks : k < s
    · right; left; exact ⟨by simp [Fin.ext_iff]; omega, hks⟩
    · left; split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> omega
  have hv₂ : v₂ ∈ f k := by
    rw [show f k = _ from rfl, hmem v₂]; dsimp only [v₂]
    by_cases hkr : k < r
    · right; right; left; exact ⟨by simp [Fin.ext_iff]; omega, hkr⟩
    · left; split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> omega
  have hv₃ : v₃ ∈ f k := by rw [show f k = _ from rfl, hmem v₃]; right; right; right; rfl
  have hv₄ : v₄ ∈ f k := by
    rw [show f k = _ from rfl, hmem v₄]; dsimp only [v₄]
    left; exact ⟨Or.inl ⟨by omega, by omega, by omega⟩, Or.inl (by omega), Or.inl (by omega)⟩
  have h4 := four_le_card_of_ne
    (by dsimp [v₁, v₂]; simp [Prod.ext_iff, Fin.ext_iff]; split_ifs <;> omega)
    (by dsimp [v₁, v₃]; simp [Prod.ext_iff, Fin.ext_iff]; split_ifs <;> omega)
    (by dsimp [v₁, v₄]; simp [Prod.ext_iff, Fin.ext_iff]; omega)
    (by dsimp [v₂, v₃]; simp [Prod.ext_iff, Fin.ext_iff]; split_ifs <;> omega)
    (by dsimp [v₂, v₄]; simp [Prod.ext_iff, Fin.ext_iff]; omega)
    (by dsimp [v₃, v₄]; simp [Prod.ext_iff, Fin.ext_iff]; omega)
    hv₁ hv₂ hv₃ hv₄
  dsimp only [f, p₁, p₂] at h4
  omega

/-- Corner--interior count for $3$ maxima ($m, n \ge 4$):
$\sum_{c \in \mathcal{C}} \sum_{p \in \mathcal{I}} N_3(c, p) = 4(m - 2)(n - 2)$. -/
theorem sum_conePair3_ci {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    ∑ c ∈ cornerCells m n, ∑ p ∈ interiorCells m n,
      admissibleConePairKCount 3 c p = 4 * (m - 2) * (n - 2) := by
  rw [sum_cornerCells_eq_four_mul (by omega : 3 ≤ m) (by omega : 3 ≤ n)
    (fun c ↦ ∑ p ∈ interiorCells m n, admissibleConePairKCount 3 c p)
    (sum_conePairKCount_equiv 3 (gridRowRevEquiv m n) rectGridDist_gridRowRevEquiv _ _
      fun _ ↦ by simp only [mem_interiorCells_iff, isInteriorCell_gridRowRevEquiv])
    (sum_conePairKCount_equiv 3 (gridColRevEquiv m n) rectGridDist_gridColRevEquiv _ _
      fun _ ↦ by simp only [mem_interiorCells_iff, isInteriorCell_gridColRevEquiv]),
    Finset.sum_congr rfl fun p hp ↦ admissibleConePair3Count_topLeft_interior hm hn hp,
    Finset.sum_const, card_interiorCells (by omega : 2 ≤ m) (by omega : 2 ≤ n), smul_eq_mul]
  ring

end CornerInteriorLinearFamily

section EdgeInteriorLinearFamily

private lemma admissibleConePair3Count_topEdge_interior_sameCol {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n)
    {c r : ℕ} (hc1 : 1 ≤ c) (hcn : c + 1 < n) (hr1 : 1 ≤ r) (hrm : r + 1 < m) :
    admissibleConePairKCount 3 ((⟨0, by omega⟩, ⟨c, by omega⟩) : Fin m × Fin n)
      (⟨r, by omega⟩, ⟨c, by omega⟩) = 0 := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨c, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨r, by omega⟩, ⟨c, by omega⟩)
  refine admissibleConePairKCount_eq_zero_of_forall 3 (D := r)
    (by rw [rectGridDist_def]; dsimp only [p₁, p₂]; omega) fun k hk1 hkr hk ↦ ?_
  have hmem : ∀ v : Fin m × Fin n, v ∈ strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (k : ℤ) - r)) ↔
      (v.1.1 = k ∨ v.1.1 = m - 1) ∧ (v.2.1 = 0 ∨ v.2.1 = n - 1) := fun v ↦ by
    rw [mem_strictLocalMaxSet_iff, isStrictLocalMax_add_sep
      (fun i ↦ if i ≤ r then min (i : ℤ) (2 * k - i) else 2 * k - 2 * r + i)
      (fun j ↦ if j ≤ c then (c : ℤ) - j else (j : ℤ) - c)
      (fun w ↦ by
        simp only [conePairRaw_apply, rectGridDist_def, p₁, p₂]
        have := w.1.isLt; split_ifs <;> omega)]
    have := v.1.isLt; have := v.2.isLt; constructor
    · rintro ⟨h1, h2⟩; split_ifs at h1 <;> split_ifs at h2 <;> omega
    · rintro ⟨h1, h2⟩; refine ⟨?_, ?_⟩ <;> split_ifs <;> omega
  have h4 := four_le_card_of_ne
    (a := (⟨k, by omega⟩, ⟨0, by omega⟩)) (b := (⟨k, by omega⟩, ⟨n - 1, by omega⟩))
    (c := (⟨m - 1, by omega⟩, ⟨0, by omega⟩)) (d := (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩))
    (by simp [Prod.ext_iff, Fin.ext_iff]; omega) (by simp [Prod.ext_iff, Fin.ext_iff]; omega)
    (by simp [Prod.ext_iff, Fin.ext_iff]; omega) (by simp [Prod.ext_iff, Fin.ext_iff]; omega)
    (by simp [Prod.ext_iff, Fin.ext_iff]; omega) (by simp [Prod.ext_iff, Fin.ext_iff]; omega)
    ((hmem _).mpr (by dsimp; omega)) ((hmem _).mpr (by dsimp; omega))
    ((hmem _).mpr (by dsimp; omega)) ((hmem _).mpr (by dsimp; omega))
  dsimp only [p₁, p₂] at h4; omega

private lemma isQualifyingOffRidgeCorner_topEdge_interior_iff {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n)
    {c r s k : ℕ} (hc1 : 1 ≤ c) (hcs : c < s) (hsn : s + 1 < n)
    (hr1 : 1 ≤ r) (hrm : r + 1 < m) (hk1 : 1 ≤ k) (hkD : k < r + (s - c)) (v : Fin m × Fin n) :
    IsQualifyingOffRidgeCorner ((⟨0, by omega⟩, ⟨c, by omega⟩) : Fin m × Fin n)
        (⟨r, by omega⟩, ⟨s, by omega⟩) (2 * (k : ℤ) - (r + (s - c) : ℕ)) v ↔
      (v = (⟨0, by omega⟩, ⟨n - 1, by omega⟩) ∧ k < s - c) ∨
        (v = (⟨m - 1, by omega⟩, ⟨0, by omega⟩) ∧ k ≠ r) ∨
        v = (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) := by
  rw [isQualifyingOffRidgeCorner_iff, isCornerCell_four_iff (by omega) (by omega),
    onConePairRidge_iff]
  constructor
  · rintro ⟨hv, hnoff, hite⟩
    rw [rectGridDist_def, rectGridDist_def] at hnoff
    dsimp only at hnoff
    rcases hv with rfl | rfl | rfl | rfl
    · split_ifs at hite with hlt
      · exact absurd rfl hite.1
      · rw [rectGridDist_def, rectGridDist_def] at hlt; dsimp only at hlt hnoff; omega
    · split_ifs at hite with hlt
      · exact absurd rfl hite.1
      · rw [rectGridDist_def, rectGridDist_def] at hlt; dsimp only at hlt hnoff
        exact Or.inl ⟨rfl, by omega⟩
    · split_ifs at hite with hlt
      · rw [rectGridDist_def, rectGridDist_def] at hlt; dsimp only at hlt hnoff
        exact Or.inr (Or.inl ⟨rfl, by omega⟩)
      · dsimp only at hnoff
        exact Or.inr (Or.inl ⟨rfl, by omega⟩)
    · split_ifs at hite with hlt
      · rw [rectGridDist_def, rectGridDist_def] at hlt; dsimp only at hlt hnoff; omega
      · exact Or.inr (Or.inr rfl)
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl)
    · refine ⟨Or.inr (Or.inl rfl),
        by rw [rectGridDist_def, rectGridDist_def]; dsimp; omega, ?_⟩
      split_ifs with hlt
      · rw [rectGridDist_def, rectGridDist_def] at hlt; dsimp at hlt; omega
      · exact ⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne (by dsimp; omega)⟩
    · refine ⟨Or.inr (Or.inr (Or.inl rfl)),
        by rw [rectGridDist_def, rectGridDist_def]; dsimp; omega, ?_⟩
      split_ifs <;> exact ⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne (by dsimp; omega)⟩
    · refine ⟨Or.inr (Or.inr (Or.inr rfl)),
        by rw [rectGridDist_def, rectGridDist_def]; dsimp; omega, ?_⟩
      split_ifs with hlt
      · rw [rectGridDist_def, rectGridDist_def] at hlt; dsimp at hlt; omega
      · exact ⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne (by dsimp; omega)⟩

private lemma mem_strictLocalMaxSet_topEdge_interior_iff {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n)
    {c r s k : ℕ} (hc1 : 1 ≤ c) (hcs : c < s) (hsn : s + 1 < n)
    (hr1 : 1 ≤ r) (hrm : r + 1 < m) (hk1 : 1 ≤ k) (hkD : k < r + (s - c)) (v : Fin m × Fin n) :
    v ∈ strictLocalMaxSet (conePairRaw ((⟨0, by omega⟩, ⟨c, by omega⟩) : Fin m × Fin n)
      (⟨r, by omega⟩, ⟨s, by omega⟩) (2 * (k : ℤ) - (r + (s - c) : ℕ))) ↔
      (((v.1.1 ≤ r ∧ v.2.1 ≤ c ∧ v.1.1 = k) ∨
        (v.1.1 ≤ r ∧ c < v.2.1 ∧ v.2.1 ≤ s ∧ v.1.1 + v.2.1 = k + c) ∨
        (v.1.1 ≤ r ∧ s < v.2.1 ∧ (v.1.1 : ℤ) = (k : ℤ) - (s - c)) ∨
        (r < v.1.1 ∧ v.2.1 ≤ c ∧ k = r) ∨
        (r < v.1.1 ∧ c < v.2.1 ∧ v.2.1 ≤ s ∧ (v.2.1 : ℤ) = (k : ℤ) - r + c)) ∧
        (v.1.1 < r ∨ v.1.1 = m - 1) ∧ (v.2.1 = 0 ∨ v.2.1 = n - 1 ∨ (c < v.2.1 ∧ v.2.1 < s))) ∨
      ((v = (⟨0, by omega⟩, ⟨n - 1, by omega⟩) ∧ k < s - c) ∨
       (v = (⟨m - 1, by omega⟩, ⟨0, by omega⟩) ∧ k ≠ r) ∨
       v = (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)) := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨c, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨r, by omega⟩, ⟨s, by omega⟩)
  let δ : ℤ := 2 * (k : ℤ) - (r + (s - c) : ℕ)
  have h1 : OnConePairRidge p₁ p₂ δ v ↔
      (v.1.1 ≤ r ∧ v.2.1 ≤ c ∧ v.1.1 = k) ∨
      (v.1.1 ≤ r ∧ c < v.2.1 ∧ v.2.1 ≤ s ∧ v.1.1 + v.2.1 = k + c) ∨
      (v.1.1 ≤ r ∧ s < v.2.1 ∧ (v.1.1 : ℤ) = (k : ℤ) - (s - c)) ∨
      (r < v.1.1 ∧ v.2.1 ≤ c ∧ k = r) ∨
      (r < v.1.1 ∧ c < v.2.1 ∧ v.2.1 ≤ s ∧ (v.2.1 : ℤ) = (k : ℤ) - r + c) := by
    rw [onConePairRidge_iff, rectGridDist_def, rectGridDist_def]; dsimp only [p₁, p₂, δ]
    have habs : ∀ a b : ℕ, (((a : ℤ) - b).natAbs : ℤ) =
        if a ≤ b then (b : ℤ) - a else (a : ℤ) - b := fun a b ↦ by split_ifs <;> omega
    simp only [Nat.cast_add, Nat.cast_sub hcs.le, habs]
    by_cases hvr : v.1.1 ≤ r <;> by_cases hvc : v.2.1 ≤ c <;> by_cases hvs : v.2.1 ≤ s <;>
      split_ifs <;> omega
  have h2 : IsDoublyAdmissible p₁ p₂ v ↔
      (v.1.1 < r ∨ v.1.1 = m - 1) ∧ (v.2.1 = 0 ∨ v.2.1 = n - 1 ∨ (c < v.2.1 ∧ v.2.1 < s)) := by
    rw [isDoublyAdmissible_iff, isAdmissibleRow_iff, isAdmissibleCol_iff]
    dsimp only [p₁, p₂]; omega
  have h3 := isQualifyingOffRidgeCorner_topEdge_interior_iff hm hn hc1 hcs hsn hr1 hrm hk1 hkD v
  change v ∈ strictLocalMaxSet (conePairRaw p₁ p₂ δ) ↔ _
  rw [mem_strictLocalMaxSet_iff, isStrictLocalMax_conePairRaw_iff
    (by dsimp [p₁, p₂]; simp [Fin.ext_iff]; omega)
    (by dsimp [p₁, p₂]; simp [Fin.ext_iff]; omega), h1, h2, h3]

private lemma admissibleConePair3Count_topEdge_interior_gt {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n)
    {c r s : ℕ} (hc1 : 1 ≤ c) (hcs : c < s) (hsn : s + 1 < n) (hr1 : 1 ≤ r) (hrm : r + 1 < m) :
    admissibleConePairKCount 3 ((⟨0, by omega⟩, ⟨c, by omega⟩) : Fin m × Fin n)
      (⟨r, by omega⟩, ⟨s, by omega⟩) = if s = c + 1 then 1 else 0 := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨c, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨r, by omega⟩, ⟨s, by omega⟩)
  let g := s - c
  let f : ℕ → Finset (Fin m × Fin n) :=
    fun k ↦ strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (k : ℤ) - (r + g : ℕ)))
  have hd : rectGridDist p₁ p₂ = r + g := by rw [rectGridDist_def]; dsimp only [p₁, p₂, g]; omega
  by_cases hg1 : s = c + 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hg1 h]
    have htop : (f r).card = 3 := card_eq_three_of_ne
      (⟨m - 1, by omega⟩, ⟨0, by omega⟩) (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)
      (⟨r - 1, by omega⟩, ⟨n - 1, by omega⟩)
      (by ext v; rw [show f r = _ from rfl, mem_strictLocalMaxSet_topEdge_interior_iff hm hn hc1
            hcs hsn hr1 hrm hr1 (by omega) v]
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
          have := v.1.isLt; have := v.2.isLt
          refine ⟨fun h ↦ by rcases h with ⟨h1 | h1 | h1 | h1 | h1, hr, hc⟩ | h | h | h <;> omega,
            ?_⟩
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, trivial⟩))),
              Or.inr h1, Or.inl h2⟩
          · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
          · exact Or.inl ⟨Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)),
              Or.inl (by omega), Or.inr (Or.inl h2)⟩)
      (by simp [Prod.ext_iff, Fin.ext_iff]; omega) (by simp [Prod.ext_iff, Fin.ext_iff]; omega)
      (by simp [Prod.ext_iff, Fin.ext_iff]; omega)
    refine admissibleConePairKCount_eq_one hd hr1 (by omega) htop fun k hk1 hkD hkne ↦ ?_
    have hm' := mem_strictLocalMaxSet_topEdge_interior_iff hm hn hc1 hcs hsn hr1 hrm hk1 hkD
    have h4 := four_le_card_of_ne
      (a := (⟨k, by omega⟩, ⟨0, by omega⟩)) (b := (⟨k - 1, by omega⟩, ⟨n - 1, by omega⟩))
      (c := (⟨m - 1, by omega⟩, ⟨0, by omega⟩)) (d := (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩))
      (by simp [Prod.ext_iff, Fin.ext_iff]; omega) (by simp [Prod.ext_iff, Fin.ext_iff]; omega)
      (by simp [Prod.ext_iff, Fin.ext_iff]; omega) (by simp [Prod.ext_iff, Fin.ext_iff]; omega)
      (by simp [Prod.ext_iff, Fin.ext_iff]; omega) (by simp [Prod.ext_iff, Fin.ext_iff]; omega)
      ((hm' _).mpr (Or.inl ⟨Or.inl ⟨by dsimp; omega, by dsimp; omega, rfl⟩,
        Or.inl (by dsimp; omega), Or.inl rfl⟩))
      ((hm' _).mpr (Or.inl ⟨Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega,
        by dsimp; omega⟩)), Or.inl (by dsimp; omega), Or.inr (Or.inl rfl)⟩))
      ((hm' _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))))
      ((hm' _).mpr (Or.inr (Or.inr (Or.inr rfl))))
    dsimp only [f, p₁, p₂, g]
    omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg1]
    refine admissibleConePairKCount_eq_zero_of_forall 3 hd fun k hk1 hkD hk ↦ ?_
    have hm' := mem_strictLocalMaxSet_topEdge_interior_iff hm hn hc1 hcs hsn hr1 hrm hk1 hkD
    let t := min k (g - 1)
    let u₁ : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨0, by omega⟩)
    let u₂ : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)
    let u₃ : Fin m × Fin n := (⟨if k ≤ g then 0 else k - g, by split_ifs <;> omega⟩,
      ⟨n - 1, by omega⟩)
    let u₄ : Fin m × Fin n := if k ≤ r + g - 2 then
      (⟨k - t, by omega⟩, ⟨c + t, by omega⟩) else (⟨m - 1, by omega⟩, ⟨s - 1, by omega⟩)
    have hu₁ : u₁ ∈ f k := by
      rw [show f k = _ from rfl, hm']; dsimp only [u₁]
      by_cases hkr : k = r
      · left; exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hkr⟩))),
          Or.inr rfl, Or.inl rfl⟩
      · right; right; left; exact ⟨rfl, hkr⟩
    have hu₂ : u₂ ∈ f k := by rw [show f k = _ from rfl, hm']; right; right; right; rfl
    have hu₃ : u₃ ∈ f k := by
      rw [show f k = _ from rfl, hm']; dsimp only [u₃]
      by_cases hkg : k < g
      · right; left; exact ⟨by simp [Fin.ext_iff]; omega, hkg⟩
      · left; split_ifs <;> refine ⟨Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩)),
          Or.inl ?_, Or.inr (Or.inl rfl)⟩ <;> omega
    have hu₄ : u₄ ∈ f k := by
      rw [show f k = _ from rfl, hm']; dsimp only [u₄]
      split_ifs with hkle
      · have hk_lt_r : k - t < r := by dsimp only [t]; omega
        left; exact ⟨Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega,
          by dsimp; omega⟩), Or.inl hk_lt_r, Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)⟩
      · left; exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega,
          by dsimp; omega, by dsimp; omega⟩))), Or.inr rfl,
          Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)⟩
    have hu4c : c < u₄.2.1 ∧ u₄.2.1 < s := by dsimp only [u₄]; split_ifs <;> dsimp only <;> omega
    have h4 := four_le_card_of_ne
      (by dsimp [u₁, u₂]; simp [Prod.ext_iff, Fin.ext_iff]; omega)
      (by dsimp [u₁, u₃]; simp [Prod.ext_iff, Fin.ext_iff]; split_ifs <;> omega)
      (by dsimp [u₁]; simp [Prod.ext_iff, Fin.ext_iff]; omega)
      (by dsimp [u₂, u₃]; simp [Prod.ext_iff, Fin.ext_iff]; split_ifs <;> omega)
      (by dsimp [u₂]; simp [Prod.ext_iff, Fin.ext_iff]; omega)
      (by dsimp [u₃]; simp [Prod.ext_iff, Fin.ext_iff]; omega)
      hu₁ hu₂ hu₃ hu₄
    dsimp only [g] at hk; dsimp only [f, g, p₁, p₂] at h4; omega

private lemma sum_topOpenEdge_interior {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    ∑ e ∈ topOpenEdge m n, ∑ p ∈ interiorCells m n, admissibleConePairKCount 3 e p =
      2 * (m - 2) * (n - 3) := by
  have hcol : ∀ {c r s : ℕ} (hc1 : 1 ≤ c) (hcn : c + 1 < n) (hr1 : 1 ≤ r) (hrm : r + 1 < m)
      (hs1 : 1 ≤ s) (hsn : s + 1 < n),
      admissibleConePairKCount 3 ((⟨0, by omega⟩, ⟨c, by omega⟩) : Fin m × Fin n)
        (⟨r, by omega⟩, ⟨s, by omega⟩) = if s = c + 1 ∨ c = s + 1 then 1 else 0 := by
    intro c r s hc1 hcn hr1 hrm hs1 hsn
    rcases lt_trichotomy c s with hcs | rfl | hsc
    · rw [admissibleConePair3Count_topEdge_interior_gt hm hn hc1 hcs hsn hr1 hrm]
      split_ifs <;> omega
    · rw [admissibleConePair3Count_topEdge_interior_sameCol hm hn hc1 hcn hr1 hrm]
      split_ifs <;> omega
    · rw [← admissibleConePairKCount_gridColRevEquiv]
      have hrev : ∀ a b (ha : a < m) (hb : b < n),
          gridColRevEquiv m n (⟨a, ha⟩, ⟨b, hb⟩) = (⟨a, ha⟩, ⟨n - 1 - b, by omega⟩) :=
        fun _ _ _ _ ↦ Prod.ext (by simp [gridColRevEquiv_apply])
          (Fin.ext (by simp [gridColRevEquiv_apply, Fin.val_rev]; omega))
      rw [hrev, hrev, admissibleConePair3Count_topEdge_interior_gt hm hn (c := n - 1 - c)
        (s := n - 1 - s) (by omega) (by omega) (by omega) hr1 hrm]
      split_ifs <;> omega
  have hinner : ∀ c (hc1 : 1 ≤ c) (hcn : c + 1 < n),
      (∑ p ∈ interiorCells m n, admissibleConePairKCount 3
        ((⟨0, by omega⟩, ⟨c, by omega⟩) : Fin m × Fin n) p) =
      (m - 2) * ((if c + 2 < n then 1 else 0) + (if 2 ≤ c then 1 else 0)) := by
    intro c hc1 hcn
    rw [show interiorCells m n = ((Finset.Ico 1 (m - 1)) ×ˢ Finset.Ico 1 (n - 1)).image
        (fun x : ℕ × ℕ ↦
          ((⟨min x.1 (m - 1), by omega⟩, ⟨min x.2 (n - 1), by omega⟩) : Fin m × Fin n)) from by
      ext v; simp only [mem_interiorCells_iff, isInteriorCell_iff, Finset.mem_image,
        Finset.mem_product, Finset.mem_Ico, Prod.ext_iff, Fin.ext_iff]
      refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨(v.1.1, v.2.1), ⟨⟨h1, by omega⟩, ⟨h3, by omega⟩⟩,
        by omega, by omega⟩, fun ⟨x, hx, e1, e2⟩ ↦ by omega⟩,
      Finset.sum_image (fun x hx y hy heq ↦ by
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico] at hx hy
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq; exact Prod.ext (by omega) (by omega)),
      Finset.sum_product]
    have hsum_s : ∑ s ∈ Finset.Ico 1 (n - 1), (if s = c + 1 ∨ c = s + 1 then 1 else 0) =
        (if c + 2 < n then 1 else 0) + (if 2 ≤ c then 1 else 0) := by
      rw [Finset.sum_congr rfl (fun s _ ↦ show (if s = c + 1 ∨ c = s + 1 then 1 else 0) =
          (if s = c + 1 then 1 else 0) + (if s = c - 1 then 1 else 0) from by split_ifs <;> omega),
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_Ico, show (1 ≤ c + 1 ∧ c + 1 < n - 1) ↔ c + 2 < n by omega,
        show (1 ≤ c - 1 ∧ c - 1 < n - 1) ↔ 2 ≤ c by omega]
    have hbody : ∑ r ∈ Finset.Ico 1 (m - 1), ∑ s ∈ Finset.Ico 1 (n - 1),
        admissibleConePairKCount 3 ((⟨0, by omega⟩, ⟨c, by omega⟩) : Fin m × Fin n)
          (⟨min (r, s).1 (m - 1), by omega⟩, ⟨min (r, s).2 (n - 1), by omega⟩) =
        ∑ r ∈ Finset.Ico 1 (m - 1), ∑ s ∈ Finset.Ico 1 (n - 1),
          if s = c + 1 ∨ c = s + 1 then 1 else 0 := by
      refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_Ico] at hr hs
      dsimp only
      simp only [min_eq_left (by omega : r ≤ m - 1), min_eq_left (by omega : s ≤ n - 1)]
      exact hcol hc1 hcn hr.1 (by omega) hs.1 (by omega)
    rw [hbody, Finset.sum_congr rfl (fun _ _ ↦ hsum_s), Finset.sum_const, Nat.card_Ico,
      smul_eq_mul, show m - 1 - 1 = m - 2 by omega]
  rw [sum_rowOpenEdge 0 (by omega) _ (fun _ ↦ mem_topOpenEdge_iff) _
    (fun c ↦ (m - 2) * ((if c + 2 < n then 1 else 0) + (if 2 ≤ c then 1 else 0))) hinner]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_add_distrib,
    show ∑ c ∈ Finset.Ico 1 (n - 1), (if c + 2 < n then 1 else 0) = n - 3 from by
      rw [← Finset.sum_filter, show (Finset.Ico 1 (n - 1)).filter (· + 2 < n) =
        Finset.Ico 1 (n - 2) from by ext x; simp only [Finset.mem_filter, Finset.mem_Ico]; omega,
        Finset.sum_const, Nat.card_Ico, smul_eq_mul]; omega,
    show ∑ c ∈ Finset.Ico 1 (n - 1), (if 2 ≤ c then 1 else 0) = n - 3 from by
      rw [← Finset.sum_filter, show (Finset.Ico 1 (n - 1)).filter (2 ≤ ·) =
        Finset.Ico 2 (n - 1) from by ext x; simp only [Finset.mem_filter, Finset.mem_Ico]; omega,
        Finset.sum_const, Nat.card_Ico, smul_eq_mul]; omega]
  ring

/-- Non-corner edge--interior count for $3$ maxima ($m, n \ge 4$):
$\sum_{e \in \mathcal{E}} \sum_{p \in \mathcal{I}} N_3(e, p) = 4(m - 2)(n - 3) + 4(n - 2)(m - 3)$.
-/
theorem sum_conePair3_ei {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    ∑ e ∈ nonCornerEdgeCells m n, ∑ p ∈ interiorCells m n,
      admissibleConePairKCount 3 e p = 4 * (m - 2) * (n - 3) + 4 * (n - 2) * (m - 3) := by
  have hbot : ∑ e ∈ bottomOpenEdge m n, ∑ p ∈ interiorCells m n, admissibleConePairKCount 3 e p =
      ∑ e ∈ topOpenEdge m n, ∑ p ∈ interiorCells m n, admissibleConePairKCount 3 e p := by
    refine Finset.sum_equiv (gridRowRevEquiv m n) (fun v ↦ ?_) (fun v _ ↦ ?_)
    · simp only [mem_bottomOpenEdge_iff, mem_topOpenEdge_iff, gridRowRevEquiv_apply, Fin.val_rev]
      have := v.1.isLt; omega
    · exact (sum_conePairKCount_equiv 3 (gridRowRevEquiv m n) rectGridDist_gridRowRevEquiv _ _
        (fun _ ↦ by simp only [mem_interiorCells_iff, isInteriorCell_gridRowRevEquiv]) v).symm
  have hleft : ∑ e ∈ leftOpenEdge m n, ∑ p ∈ interiorCells m n, admissibleConePairKCount 3 e p =
      ∑ e ∈ topOpenEdge n m, ∑ p ∈ interiorCells n m, admissibleConePairKCount 3 e p := by
    refine Finset.sum_equiv (gridSwapEquiv m n) (fun v ↦ ?_) (fun v _ ↦ ?_)
    · simp [mem_leftOpenEdge_iff, mem_topOpenEdge_iff, gridSwapEquiv_apply]
    · exact (sum_conePairKCount_equiv 3 (gridSwapEquiv m n) rectGridDist_gridSwapEquiv _ _
        (fun _ ↦ by simp only [mem_interiorCells_iff, isInteriorCell_gridSwapEquiv]) v).symm
  have hright : ∑ e ∈ rightOpenEdge m n, ∑ p ∈ interiorCells m n, admissibleConePairKCount 3 e p =
      ∑ e ∈ bottomOpenEdge n m, ∑ p ∈ interiorCells n m, admissibleConePairKCount 3 e p := by
    refine Finset.sum_equiv (gridSwapEquiv m n) (fun v ↦ ?_) (fun v _ ↦ ?_)
    · simp [mem_rightOpenEdge_iff, mem_bottomOpenEdge_iff, gridSwapEquiv_apply]
    · exact (sum_conePairKCount_equiv 3 (gridSwapEquiv m n) rectGridDist_gridSwapEquiv _ _
        (fun _ ↦ by simp only [mem_interiorCells_iff, isInteriorCell_gridSwapEquiv]) v).symm
  have hbot_sw : ∑ e ∈ bottomOpenEdge n m, ∑ p ∈ interiorCells n m, admissibleConePairKCount 3 e p =
      ∑ e ∈ topOpenEdge n m, ∑ p ∈ interiorCells n m, admissibleConePairKCount 3 e p := by
    refine Finset.sum_equiv (gridRowRevEquiv n m) (fun v ↦ ?_) (fun v _ ↦ ?_)
    · simp only [mem_bottomOpenEdge_iff, mem_topOpenEdge_iff, gridRowRevEquiv_apply, Fin.val_rev]
      have := v.1.isLt; omega
    · exact (sum_conePairKCount_equiv 3 (gridRowRevEquiv n m) rectGridDist_gridRowRevEquiv _ _
        (fun _ ↦ by simp only [mem_interiorCells_iff, isInteriorCell_gridRowRevEquiv]) v).symm
  rw [sum_nonCornerEdgeCells (by omega : 3 ≤ m) (by omega : 3 ≤ n), hbot, hleft, hright, hbot_sw,
    sum_topOpenEdge_interior hm hn, sum_topOpenEdge_interior hn hm]
  ring

/-- Expanded polynomial form of `sum_conePair3_ei` for $m, n \ge 4$:
$8mn + 48 - 20(m + n)$. -/
theorem sum_conePair3_ei_expanded {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    ∑ e ∈ nonCornerEdgeCells m n, ∑ p ∈ interiorCells m n,
      admissibleConePairKCount 3 e p = 8 * m * n + 48 - 20 * (m + n) := by
  rw [sum_conePair3_ei hm hn]
  have hle : 20 * (m + n) ≤ 8 * m * n + 48 := by nlinarith
  zify [hm, hn, hle, show 2 ≤ m by omega, show 2 ≤ n by omega,
    show 3 ≤ m by omega, show 3 ≤ n by omega]
  ring

end EdgeInteriorLinearFamily

section CornerEdgeLinearFamily

private lemma admissibleConePair3Count_topLeft_topEdge {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n)
    {c : ℕ} (hc1 : 1 ≤ c) (hcn : c + 1 < n) :
    admissibleConePairKCount 3 ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n)
      (⟨0, by omega⟩, ⟨c, by omega⟩) = 0 := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨0, by omega⟩, ⟨c, by omega⟩)
  refine admissibleConePairKCount_eq_zero_of_forall 3 (D := c)
    (by rw [rectGridDist_def]; dsimp only [p₁, p₂]; omega) fun s hs1 hsc hk ↦ ?_
  have hle := card_le_two_of_subset_pair
    (strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - c)))
    (⟨m - 1, by omega⟩, ⟨s, by omega⟩) (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) fun v hv ↦ by
    rw [mem_strictLocalMaxSet_iff, isStrictLocalMax_add_sep (fun i ↦ (i : ℤ))
      (fun j ↦ if j ≤ c then min (j : ℤ) (2 * s - j) else 2 * s - 2 * c + j) (fun w ↦ by
        simp only [conePairRaw_apply, rectGridDist_def, p₁, p₂]; split_ifs <;> omega)] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
    have := v.1.isLt; have := v.2.isLt; rcases hv with ⟨_, h2⟩; split_ifs at h2 <;> omega
  dsimp only [p₁, p₂] at hle; omega

private lemma admissibleConePair3Count_topLeft_bot_gap_one {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    admissibleConePairKCount 3 ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n)
      (⟨m - 1, by omega⟩, ⟨1, by omega⟩) = 0 := by
  refine admissibleConePairKCount_eq_zero_of_forall 3 (D := m)
    (by rw [rectGridDist_def]; dsimp only; omega) fun s hs1 hsm hk ↦ ?_
  rw [strictLocalMaxSet_top_bot_gap_one (by omega) (by omega) (c₁ := 0) (by omega) hs1 hsm] at hk
  have hle : ({((⟨s, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n),
      (⟨s - 1, by omega⟩, ⟨n - 1, by omega⟩)} : Finset (Fin m × Fin n)).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  omega

private lemma admissibleConePair3Count_topLeft_bot_two {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    admissibleConePairKCount 3 ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n)
      (⟨m - 1, by omega⟩, ⟨2, by omega⟩) = m - 1 := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨2, by omega⟩)
  let f : ℕ → Finset (Fin m × Fin n) :=
    fun s ↦ strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - (m + 1 : ℕ)))
  have hd : rectGridDist p₁ p₂ = m + 1 := by rw [rectGridDist_def]; dsimp only [p₁, p₂]; omega
  have hmem : ∀ {s : ℕ} (hs1 : 1 ≤ s) (hsD : s < m + 1) (v : Fin m × Fin n),
      v ∈ f s ↔ (((v.2.1 = 0 ∧ v.1.1 = s) ∨ (v.2.1 = 1 ∧ v.1.1 + 1 = s) ∨
          (2 ≤ v.2.1 ∧ v.1.1 + 2 = s)) ∧ (v.2.1 = 0 ∨ v.2.1 = n - 1 ∨ v.2.1 = 1)) ∨
        (v.1.1 = 0 ∧ v.2.1 = n - 1 ∧ s < 2) := by
    intro s hs1 hsD v
    have h0 := mem_strictLocalMaxSet_top_bot_iff (by omega : 3 ≤ m) (by omega : 3 ≤ n)
      (c₁ := 0) (c₂ := 2) (s := s) (by omega) (by omega) hs1 (by omega) v
    rw [show ((m - 1 + (2 - 0) : ℕ) : ℤ) = (m + 1 : ℕ) by omega] at h0
    simp only [Nat.sub_zero, Nat.add_zero, Prod.ext_iff, Fin.ext_iff] at h0
    rw [show f s = _ from rfl, h0]; omega
  have hcard3 : ∀ s : ℕ, 1 ≤ s → s ≤ m - 1 → (f s).card = 3 := fun s hs1 hsm ↦
    card_eq_three_of_ne (⟨s, by omega⟩, ⟨0, by omega⟩) (⟨s - 1, by omega⟩, ⟨1, by omega⟩)
      (⟨if s = 1 then 0 else s - 2, by split_ifs <;> omega⟩, ⟨n - 1, by omega⟩)
      (by ext v; rw [hmem hs1 (by omega) v]
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
          have := v.1.isLt; have := v.2.isLt; split_ifs <;> omega)
      (by simp [Prod.ext_iff, Fin.ext_iff])
      (by simp [Prod.ext_iff, Fin.ext_iff]; split_ifs <;> omega)
      (by simp [Prod.ext_iff, Fin.ext_iff]; split_ifs <;> omega)
  have hm_ne : (f m).card ≠ 3 := by
    have hle := card_le_two_of_subset_pair (f m) (⟨m - 1, by omega⟩, ⟨1, by omega⟩)
      (⟨m - 2, by omega⟩, ⟨n - 1, by omega⟩) fun v hv ↦ by
      rw [hmem (by omega) (by omega) v] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
      have := v.1.isLt; have := v.2.isLt; omega
    omega
  rw [admissibleConePairKCount_eq_card_of_iff 3 hd (Finset.Ico 1 m)
    (fun s hs ↦ by rw [Finset.mem_Ico] at hs; omega)
    fun s hs1 hsD ↦ ⟨fun hk ↦ Finset.mem_Ico.mpr ⟨hs1, by
        by_contra hge; exact hm_ne (by rw [show s = m by omega] at hk; exact hk)⟩,
      fun hs ↦ hcard3 s (Finset.mem_Ico.mp hs).1 (by rw [Finset.mem_Ico] at hs; omega)⟩,
    Nat.card_Ico]

private lemma admissibleConePair3Count_topLeft_bot_ge_three {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n)
    {c : ℕ} (hc3 : 3 ≤ c) (hcn : c + 1 < n) :
    admissibleConePairKCount 3 ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n)
      (⟨m - 1, by omega⟩, ⟨c, by omega⟩) = 2 := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨c, by omega⟩)
  let f : ℕ → Finset (Fin m × Fin n) :=
    fun s ↦ strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - ((m - 1 + c : ℕ) : ℤ)))
  have hd : rectGridDist p₁ p₂ = m - 1 + c := by rw [rectGridDist_def]; dsimp only [p₁, p₂]; omega
  have hmem : ∀ {s : ℕ} (hs1 : 1 ≤ s) (hsD : s < m - 1 + c) (v : Fin m × Fin n),
      v ∈ f s ↔ (((v.2.1 = 0 ∧ v.1.1 = s) ∨ (0 < v.2.1 ∧ v.2.1 < c ∧ v.1.1 + v.2.1 = s) ∨
          (c ≤ v.2.1 ∧ v.1.1 + c = s)) ∧ (v.2.1 = 0 ∨ v.2.1 = n - 1 ∨ (0 < v.2.1 ∧ v.2.1 < c))) ∨
        (v.1.1 = 0 ∧ v.2.1 = n - 1 ∧ s < c) := by
    intro s hs1 hsD v
    have h0 := mem_strictLocalMaxSet_top_bot_iff (by omega : 3 ≤ m) (by omega : 3 ≤ n)
      (c₁ := 0) (c₂ := c) (s := s) (by omega) hcn hs1 (by omega) v
    simp only [Nat.sub_zero, Nat.add_zero, Prod.ext_iff, Fin.ext_iff] at h0
    rw [show f s = _ from rfl, h0]; omega
  have h1 : (f 1).card = 3 := card_eq_three_of_ne
    (⟨1, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨1, by omega⟩) (⟨0, by omega⟩, ⟨n - 1, by omega⟩)
    (by ext v; rw [hmem (by omega) (by omega) v]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
        have := v.1.isLt; have := v.2.isLt; omega)
    (by simp [Prod.ext_iff, Fin.ext_iff]) (by simp [Prod.ext_iff, Fin.ext_iff])
    (by simp [Prod.ext_iff, Fin.ext_iff]; omega)
  have hhi2 : (f (m + c - 3)).card = 3 := card_eq_three_of_ne
    (⟨m - 1, by omega⟩, ⟨c - 2, by omega⟩) (⟨m - 2, by omega⟩, ⟨c - 1, by omega⟩)
    (⟨m - 3, by omega⟩, ⟨n - 1, by omega⟩)
    (by ext v; rw [hmem (by omega) (by omega) v]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
        have := v.1.isLt; have := v.2.isLt; omega)
    (by simp [Prod.ext_iff, Fin.ext_iff]; omega) (by simp [Prod.ext_iff, Fin.ext_iff]; omega)
    (by simp [Prod.ext_iff, Fin.ext_iff]; omega)
  have hhi1 : (f (m + c - 2)).card ≠ 3 := by
    have hle := card_le_two_of_subset_pair (f (m + c - 2))
      (⟨m - 1, by omega⟩, ⟨c - 1, by omega⟩) (⟨m - 2, by omega⟩, ⟨n - 1, by omega⟩) fun v hv ↦ by
      rw [hmem (by omega) (by omega) v] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
      have := v.1.isLt; have := v.2.isLt; omega
    omega
  refine admissibleConePairKCount_eq_two (D := m - 1 + c) (a := 1) (b := m + c - 3)
    hd (by omega) (by omega) (by omega) h1
    (by simpa [f, p₁, p₂, Nat.cast_add, show m + c - 3 = m - 1 + c - 2 by omega] using hhi2)
    fun s hs1 hsD hne1 hne3 ↦ ?_
  rcases (by omega : s = m + c - 2 ∨ (2 ≤ s ∧ s ≤ m + c - 4)) with rfl | ⟨hs2, hs4⟩
  · exact hhi1
  · have hm_cell : ∀ i j (hi : i < m) (hj : j < c), i + j = s →
        (⟨i, hi⟩, ⟨j, by omega⟩) ∈ f s := fun i j hi hj hij ↦ by
      rw [hmem (by omega) (by omega) _]
      by_cases hj0 : j = 0
      · left; exact ⟨Or.inl ⟨by dsimp; omega, by dsimp; omega⟩, Or.inl hj0⟩
      · left; exact ⟨Or.inr (Or.inl ⟨by dsimp; omega, hj, by dsimp; omega⟩),
          Or.inr (Or.inr ⟨by dsimp; omega, hj⟩)⟩
    let i₀ := if s < c then 0 else s - c + 1
    let i₃ := if s < c then 0 else s - c
    have hi₀ : i₀ + 2 < m ∧ 2 ≤ s - i₀ ∧ s - i₀ < c ∧ i₃ < m := by
      dsimp only [i₀, i₃]; split_ifs <;> omega
    have hv3 : ((⟨i₃, by omega⟩, ⟨n - 1, by omega⟩) : Fin m × Fin n) ∈ f s := by
      rw [hmem (by omega) (by omega) _]
      dsimp only [i₃]; split_ifs with hsc
      · exact Or.inr ⟨rfl, rfl, hsc⟩
      · exact Or.inl ⟨Or.inr (Or.inr ⟨by omega, by omega⟩), Or.inr (Or.inl rfl)⟩
    have h4 := four_le_card_of_col_lt
      (a := (⟨i₀ + 2, by omega⟩, ⟨s - i₀ - 2, by omega⟩))
      (b := (⟨i₀ + 1, by omega⟩, ⟨s - i₀ - 1, by omega⟩))
      (c := (⟨i₀, by omega⟩, ⟨s - i₀, by omega⟩))
      (d := (⟨i₃, by omega⟩, ⟨n - 1, by omega⟩))
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      (hm_cell _ _ _ (by omega) (by omega)) (hm_cell _ _ _ (by omega) (by omega))
      (hm_cell _ _ _ (by omega) (by omega)) hv3
    dsimp only [f, p₁, p₂] at h4
    omega

private lemma sum_topLeft_bottomOpenEdge_three {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    ∑ e ∈ bottomOpenEdge m n, admissibleConePairKCount 3
        ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n) e = m + 2 * n - 9 := by
  rw [sum_rowOpenEdge (m - 1) (by omega) _ (fun _ ↦ mem_bottomOpenEdge_iff) _
    (fun c ↦ if c = 1 then 0 else if c = 2 then m - 1 else 2)]
  · rw [show Finset.Ico 1 (n - 1) = insert 1 (insert 2 (Finset.Ico 3 (n - 1))) from by
        ext c; simp only [Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      Finset.sum_congr rfl (fun c hc ↦ show (if c = 1 then 0 else if c = 2 then m - 1 else 2) = 2
        from by rw [Finset.mem_Ico] at hc; split_ifs <;> omega),
      Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    omega
  · intro c hc1 hc2
    rcases (by omega : c = 1 ∨ c = 2 ∨ 3 ≤ c) with rfl | rfl | hc3
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact admissibleConePair3Count_topLeft_bot_gap_one hm hn
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      exact admissibleConePair3Count_topLeft_bot_two hm hn
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      exact admissibleConePair3Count_topLeft_bot_ge_three hm hn hc3 hc2

/-- Corner--edge count for $3$ maxima ($m, n \ge 4$):
$\sum_{c \in \mathcal{C}} \sum_{e \in \mathcal{E}} N_3(c, e) = 12(m + n - 6)$. -/
theorem sum_conePair3_ce {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    ∑ c ∈ cornerCells m n, ∑ e ∈ nonCornerEdgeCells m n,
      admissibleConePairKCount 3 c e = 12 * (m + n - 6) := by
  have hT : ∀ {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b), ∑ e ∈ topOpenEdge a b,
      admissibleConePairKCount 3 ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin a × Fin b) e = 0 :=
    fun ha hb ↦ by
      rw [sum_rowOpenEdge 0 (by omega) _ (fun _ ↦ mem_topOpenEdge_iff) _ (fun _ ↦ 0)
        (fun c hc1 hc2 ↦ admissibleConePair3Count_topLeft_topEdge ha hb hc1 hc2),
        Finset.sum_const_zero]
  have hswap : ∀ (A : Finset (Fin m × Fin n)) (B : Finset (Fin n × Fin m)),
      (∀ v, v ∈ A ↔ gridSwapEquiv m n v ∈ B) →
      ∑ e ∈ A, admissibleConePairKCount 3 ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n) e =
      ∑ e ∈ B, admissibleConePairKCount 3 ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin n × Fin m) e :=
    fun A B hAB ↦ Finset.sum_equiv (gridSwapEquiv m n) (fun _ ↦ hAB _) fun _ _ ↦ by
      rw [← admissibleConePairKCount_gridSwapEquiv (m := m) (n := n) 3,
        show gridSwapEquiv m n (⟨0, by omega⟩, ⟨0, by omega⟩) =
          (⟨0, by omega⟩, ⟨0, by omega⟩) from by simp [gridSwapEquiv_apply]]
  rw [sum_cornerCells_eq_four_mul (by omega : 3 ≤ m) (by omega : 3 ≤ n)
      (fun c ↦ ∑ e ∈ nonCornerEdgeCells m n, admissibleConePairKCount 3 c e)
      (sum_conePairKCount_equiv 3 (gridRowRevEquiv m n) rectGridDist_gridRowRevEquiv _ _
        fun _ ↦ by simp only [mem_nonCornerEdgeCells_iff, isNonCornerEdgeCell_gridRowRevEquiv])
      (sum_conePairKCount_equiv 3 (gridColRevEquiv m n) rectGridDist_gridColRevEquiv _ _
        fun _ ↦ by simp only [mem_nonCornerEdgeCells_iff, isNonCornerEdgeCell_gridColRevEquiv]),
    sum_nonCornerEdgeCells (by omega : 3 ≤ m) (by omega : 3 ≤ n),
    hswap (leftOpenEdge m n) (topOpenEdge n m)
      (by simp [mem_leftOpenEdge_iff, mem_topOpenEdge_iff]),
    hswap (rightOpenEdge m n) (bottomOpenEdge n m)
      (by simp [mem_rightOpenEdge_iff, mem_bottomOpenEdge_iff]),
    hT hm hn, hT hn hm,
    sum_topLeft_bottomOpenEdge_three hm hn, sum_topLeft_bottomOpenEdge_three hn hm]
  omega

end CornerEdgeLinearFamily

end Papers.arxiv_2606_22614
