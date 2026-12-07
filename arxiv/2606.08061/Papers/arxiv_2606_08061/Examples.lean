/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lies Beers, Raffaella Mulas, Jan Petr,
   "Cheeger-type inequalities for the second largest spectral gap from $1$ of the normalized
   Laplacian", arXiv:2606.08061v1, https://arxiv.org/abs/2606.08061. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.FriendshipGraph
public import Papers.arxiv_2606_08061.LowerBounds
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Explicit Two-Step Cheeger Examples: Complete Graphs, Petal Graphs, and Odd Cycles

This module formalizes Examples `\label{ex:complete}`, `\label{ex:petals}` (together with
Remark `\label{rmk:petals}`), and `\label{ex:oddcycle}` from Beers–Mulas–Petr
(`arXiv:2606.08061v2`) under standard Lean axioms:

1. **Complete graphs `Kₙ`**:
   - Exact formula `h̃(S) = (|S|(n - 2) + 1) / (n - 1)²` for every nonempty subset `S` (`2 ≤ n`).
   - Exact value `h̃(Kₙ) = (1 / 2) * (1 + 1 / (n - 1)²)` for even `n ≥ 2` and
     `h̃(Kₙ) = (1 / 2) * (1 - (n - 3) / (n - 1)²)` for odd `n ≥ 3`.
   - Strict bound `h̃(Kₙ) < 1 / 2` for every odd `n ≥ 5` (with `h̃(K₅) = 7 / 16`, whereas
     `h̃(K₃) = 1 / 2`), showing that `1 / 2 ≤ h̃(G)` for even-order regular graphs fails for odd
     orders, together with `lim_{n → ∞} h̃(Kₙ) = 1 / 2`.
2. **Petal (friendship) graphs (`\label{ex:petals}` and `\label{rmk:petals}`)**:
   - Stated directly on the canonical `m`-blade friendship graph `SimpleGraph.friendshipGraph m` on
     `Fin 1 ⊕ Σ _ : Fin m, Fin 2` (`2m + 1` vertices, `m` triangles sharing hub vertex `.inl 0`).
   - Exact subset expansion `h̃(S) = (k² + k m + 2 c k m + 2 c² m²) / (4 m (k + c m))` in terms of
     the hub indicator `c ∈ {0, 1}` and peripheral count `k`.
   - Exact constant `h̃(SimpleGraph.friendshipGraph m) = (⌊m / 2⌋ + 2m) / (4m)`, specializing to
     `5 / 8` when `m` is even and `(5m - 1) / (8m)` when `m` is odd.
   - Spectral gap `τ(SimpleGraph.friendshipGraph m)² = 1 / 4` (`1 ≤ m`) and sharpness equality
     `2 * h̃(SimpleGraph.friendshipGraph m) - 1 = τ(SimpleGraph.friendshipGraph m)²` for even `m`.
3. **Odd cycles `C_{2m+1}`**:
   - Exact subset expansion `h̃(S) = (|S| + l) / (2 |S|)` and count bound `l + 1 ≤ |S|` for
     nonempty subsets `S` with `|S| ≤ m`, where `l` counts vertices with two neighbors in `S`.
   - Exact constant `h̃(C_{2m+1}) = (2m - 1) / (2m)`, attained by an independent set of size `m`.

## Main declarations

- `Papers.arxiv_2606_08061.twoStepExpansion_top`,
  `Papers.arxiv_2606_08061.twoStepCheegerConstant_top_even`,
  `Papers.arxiv_2606_08061.twoStepCheegerConstant_top_odd`,
  `Papers.arxiv_2606_08061.twoStepCheegerConstant_top_odd_lt_half`,
  `Papers.arxiv_2606_08061.twoStepCheegerConstant_top_five`,
  `Papers.arxiv_2606_08061.tendsto_twoStepCheegerConstant_top`.
- `Papers.arxiv_2606_08061.twoStepExpansion_friendshipGraph`,
  `Papers.arxiv_2606_08061.twoStepCheegerConstant_friendshipGraph`,
  `Papers.arxiv_2606_08061.twoStepCheegerConstant_friendshipGraph_even`,
  `Papers.arxiv_2606_08061.twoStepCheegerConstant_friendshipGraph_odd`,
  `Papers.arxiv_2606_08061.sq_secondLargestSpectralGap_friendshipGraph`,
  `Papers.arxiv_2606_08061.two_mul_twoStepCheegerConstant_sub_one_eq_friendshipGraph_even`.
- `Papers.arxiv_2606_08061.twoStepExpansion_cycleGraph_odd`,
  `Papers.arxiv_2606_08061.twoStepCheegerConstant_cycleGraph_odd`.

## Source correspondence

Corresponds to `Cheeger.tex` (`arXiv:2606.08061v2`):
- Example 4.13 (`\label{ex:complete}`, `Cheeger.tex:640-668`) and Questions 1–2
  (`Cheeger.tex:754-762`).
- Example 4.14 (`\label{ex:petals}`, `Cheeger.tex:671-699`) and Remark 5.6
  (`\label{rmk:petals}`, `Cheeger.tex:920-922`).
- Example 4.15 (`\label{ex:oddcycle}`, `Cheeger.tex:705-718`).

## Formalization Notes

None.
-/

public section

open Finset Matrix SimpleGraph

namespace Papers.arxiv_2606_08061

section CompleteGraphExample

private lemma top_degree_fin {n : ℕ} (v : Fin n) :
    (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := by
  rw [← (⊤ : SimpleGraph (Fin n)).card_neighborFinset_eq_degree]
  have hnbr : (⊤ : SimpleGraph (Fin n)).neighborFinset v = Finset.univ.erase v := by
    ext w; simp [ne_comm]
  rw [hnbr, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

private lemma top_vol_fin {n : ℕ} (S : Finset (Fin n)) :
    (⊤ : SimpleGraph (Fin n)).vol S = S.card * (n - 1) := by
  rw [SimpleGraph.vol_def]
  simp_rw [top_degree_fin]
  simp

private lemma top_degreeIn_of_mem {n : ℕ} {S : Finset (Fin n)} {w : Fin n} (hw : w ∈ S) :
    (⊤ : SimpleGraph (Fin n)).degreeIn S w = S.card - 1 := by
  rw [SimpleGraph.degreeIn_def, SimpleGraph.neighborFinsetIn_def]
  have hfilt : S.filter ((⊤ : SimpleGraph (Fin n)).Adj w) = S.erase w := by
    ext y
    simp only [Finset.mem_filter, top_adj, Finset.mem_erase]
    exact ⟨fun ⟨hyS, hwy⟩ ↦ ⟨hwy.symm, hyS⟩, fun ⟨hyw, hyS⟩ ↦ ⟨hyS, hyw.symm⟩⟩
  rw [hfilt, Finset.card_erase_of_mem hw]

private lemma top_degreeIn_of_notMem {n : ℕ} {S : Finset (Fin n)} {w : Fin n} (hw : w ∉ S) :
    (⊤ : SimpleGraph (Fin n)).degreeIn S w = S.card := by
  rw [SimpleGraph.degreeIn_def, SimpleGraph.neighborFinsetIn_def]
  have hfilt : S.filter ((⊤ : SimpleGraph (Fin n)).Adj w) = S := by
    refine Finset.filter_true_of_mem fun y hy ↦ ?_
    simp only [top_adj]
    rintro rfl
    exact hw hy
  rw [hfilt]

/-- Two-step expansion of any nonempty vertex subset `S` in the complete graph `Kₙ` (`2 ≤ n`):
`h̃(S) = (|S|(n - 2) + 1) / (n - 1)²`. -/
theorem twoStepExpansion_top {n : ℕ} (hn : 2 ≤ n) {S : Finset (Fin n)} (hS : S.Nonempty) :
    twoStepExpansion (⊤ : SimpleGraph (Fin n)) S =
      ((S.card : ℝ) * ((n : ℝ) - 2) + 1) / ((n : ℝ) - 1) ^ 2 := by
  let G : SimpleGraph (Fin n) := ⊤
  have hScard_pos : 1 ≤ S.card := Finset.card_pos.mpr hS
  have hScard_le : S.card ≤ n := by simpa using S.card_le_univ
  have hs_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  rw [twoStepExpansion_def, ← Finset.sum_add_sum_compl S]
  have hvolS : (G.vol S : ℝ) = (S.card : ℝ) * ((n : ℝ) - 1) := by
    rw [top_vol_fin S, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hsumS : ∑ w ∈ S, ((G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ)) =
      (S.card : ℝ) * (((S.card : ℝ) - 1) ^ 2 / ((n : ℝ) - 1)) := by
    have hcongr : ∑ w ∈ S, ((G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ)) =
        ∑ _w ∈ S, (((S.card : ℝ) - 1) ^ 2 / ((n : ℝ) - 1)) := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [top_degreeIn_of_mem hw, top_degree_fin w,
        Nat.cast_sub hScard_pos, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hsumSc : ∑ w ∈ Sᶜ, ((G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ)) =
      ((n : ℝ) - (S.card : ℝ)) * ((S.card : ℝ) ^ 2 / ((n : ℝ) - 1)) := by
    have hcongr : ∑ w ∈ Sᶜ, ((G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ)) =
        ∑ _w ∈ Sᶜ, ((S.card : ℝ) ^ 2 / ((n : ℝ) - 1)) := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [top_degreeIn_of_notMem (Finset.mem_compl.mp hw), top_degree_fin w,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hcongr, Finset.sum_const, Finset.card_compl, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub hScard_le]
  rw [hvolS, hsumS, hsumSc]
  field_simp [hs_ne, hn1_ne]
  ring

/-- Two-step Cheeger constant of an even-order complete graph `Kₙ` (`2 ≤ n`):
`h̃(Kₙ) = (1 / 2) * (1 + 1 / (n - 1)²)`. -/
theorem twoStepCheegerConstant_top_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    twoStepCheegerConstant (⊤ : SimpleGraph (Fin n)) =
      (1 / 2 : ℝ) * (1 + 1 / ((n : ℝ) - 1) ^ 2) := by
  let G : SimpleGraph (Fin n) := ⊤
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hn2_nonneg : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS_mem, hS_eq⟩ :=
      exists_halfVolumeSubsets_eq_twoStepCheegerConstant G (by simpa using hn)
    obtain ⟨hSne, hvol⟩ := (mem_halfVolumeSubsets G).mp hS_mem
    have hScard_le : 2 * S.card ≤ n := by
      rw [top_vol_fin S, top_vol_fin Finset.univ, Finset.card_univ, Fintype.card_fin] at hvol
      have hd : 0 < n - 1 := by omega
      nlinarith
    have hs_real : (S.card : ℝ) ≤ (n : ℝ) / 2 := by
      have : (2 : ℝ) * S.card ≤ n := by exact_mod_cast hScard_le
      linarith
    rw [← hS_eq, twoStepExpansion_top hn hSne]
    have hnum : (S.card : ℝ) * ((n : ℝ) - 2) + 1 ≤ ((n : ℝ) / 2) * ((n : ℝ) - 2) + 1 := by
      nlinarith
    calc ((S.card : ℝ) * ((n : ℝ) - 2) + 1) / ((n : ℝ) - 1) ^ 2
        ≤ (((n : ℝ) / 2) * ((n : ℝ) - 2) + 1) / ((n : ℝ) - 1) ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = (1 / 2 : ℝ) * (1 + 1 / ((n : ℝ) - 1) ^ 2) := by
          field_simp [hn1_ne]
          ring
  · obtain ⟨k, rfl⟩ := heven
    let S₀ : Finset (Fin (k + k)) := Finset.univ.filter fun x : Fin (k + k) ↦ x.val < k
    have hcard_S₀ : S₀.card = k := by
      refine (Finset.card_bij (fun (x : Fin (k + k)) hx ↦
          (⟨x.val, (Finset.mem_filter.mp hx).2⟩ : Fin k))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i _ ↦ ⟨⟨i.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)).trans
        (Finset.card_fin k)
    have hSne : S₀.Nonempty := Finset.card_pos.mp (by rw [hcard_S₀]; omega)
    have hvol : 2 * G.vol S₀ ≤ G.vol Finset.univ := by
      rw [top_vol_fin S₀, top_vol_fin Finset.univ, hcard_S₀, Finset.card_univ, Fintype.card_fin]
      nlinarith
    have hle := twoStepExpansion_le_twoStepCheegerConstant G hSne hvol
    rw [twoStepExpansion_top hn hSne, hcard_S₀] at hle
    have hk1 : ((k + k : ℕ) : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ ((k + k : ℕ) : ℝ) := by exact_mod_cast hn
      linarith
    have hval : ((k : ℝ) * (((k + k : ℕ) : ℝ) - 2) + 1) / (((k + k : ℕ) : ℝ) - 1) ^ 2 =
        (1 / 2 : ℝ) * (1 + 1 / (((k + k : ℕ) : ℝ) - 1) ^ 2) := by
      have hcast : ((k + k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
      rw [hcast] at hk1 ⊢
      have h1 : (1 : ℝ) + 1 / (2 * (k : ℝ) - 1) ^ 2 =
          ((2 * (k : ℝ) - 1) ^ 2 + 1) / (2 * (k : ℝ) - 1) ^ 2 :=
        one_add_div (pow_ne_zero 2 hk1)
      rw [h1, ← mul_div_assoc]
      congr 1
      ring
    rwa [hval] at hle

/-- Two-step Cheeger constant of an odd-order complete graph `Kₙ` (`3 ≤ n`):
`h̃(Kₙ) = (1 / 2) * (1 - (n - 3) / (n - 1)²)`. -/
theorem twoStepCheegerConstant_top_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    twoStepCheegerConstant (⊤ : SimpleGraph (Fin n)) =
      (1 / 2 : ℝ) * (1 - ((n : ℝ) - 3) / ((n : ℝ) - 1) ^ 2) := by
  let G : SimpleGraph (Fin n) := ⊤
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hn2_nonneg : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS_mem, hS_eq⟩ :=
      exists_halfVolumeSubsets_eq_twoStepCheegerConstant G (by simp; omega)
    obtain ⟨hSne, hvol⟩ := (mem_halfVolumeSubsets G).mp hS_mem
    have hScard_le : 2 * S.card ≤ n := by
      rw [top_vol_fin S, top_vol_fin Finset.univ, Finset.card_univ, Fintype.card_fin] at hvol
      have hd : 0 < n - 1 := by omega
      nlinarith
    obtain ⟨k, rfl⟩ := hodd
    have hScard_le' : S.card ≤ k := by omega
    rw [← hS_eq, twoStepExpansion_top (by omega : 2 ≤ 2 * k + 1) hSne]
    have hnum : (S.card : ℝ) * (((2 * k + 1 : ℕ) : ℝ) - 2) + 1 ≤
        ((((2 * k + 1 : ℕ) : ℝ) - 1) / 2) * (((2 * k + 1 : ℕ) : ℝ) - 2) + 1 := by
      have hk_le : (S.card : ℝ) ≤ (((2 * k + 1 : ℕ) : ℝ) - 1) / 2 := by
        have : (S.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hScard_le'
        push_cast
        linarith
      nlinarith
    calc ((S.card : ℝ) * (((2 * k + 1 : ℕ) : ℝ) - 2) + 1) / (((2 * k + 1 : ℕ) : ℝ) - 1) ^ 2
        ≤ ((((2 * k + 1 : ℕ) : ℝ) - 1) / 2 * (((2 * k + 1 : ℕ) : ℝ) - 2) + 1) /
            (((2 * k + 1 : ℕ) : ℝ) - 1) ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = (1 / 2 : ℝ) * (1 - (((2 * k + 1 : ℕ) : ℝ) - 3) / (((2 * k + 1 : ℕ) : ℝ) - 1) ^ 2) := by
          have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
          rw [hcast] at hn1_ne ⊢
          field_simp [hn1_ne]
          ring
  · obtain ⟨k, rfl⟩ := hodd
    let S₀ : Finset (Fin (2 * k + 1)) :=
      Finset.univ.filter fun x : Fin (2 * k + 1) ↦ x.val < k
    have hcard_S₀ : S₀.card = k := by
      refine (Finset.card_bij (fun (x : Fin (2 * k + 1)) hx ↦
          (⟨x.val, (Finset.mem_filter.mp hx).2⟩ : Fin k))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i _ ↦ ⟨⟨i.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)).trans
        (Finset.card_fin k)
    have hSne : S₀.Nonempty := Finset.card_pos.mp (by rw [hcard_S₀]; omega)
    have hvol : 2 * G.vol S₀ ≤ G.vol Finset.univ := by
      rw [top_vol_fin S₀, top_vol_fin Finset.univ, hcard_S₀, Finset.card_univ, Fintype.card_fin]
      nlinarith
    have hle := twoStepExpansion_le_twoStepCheegerConstant G hSne hvol
    rw [twoStepExpansion_top (by omega : 2 ≤ 2 * k + 1) hSne, hcard_S₀] at hle
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hval : ((k : ℝ) * (((2 * k + 1 : ℕ) : ℝ) - 2) + 1) / (((2 * k + 1 : ℕ) : ℝ) - 1) ^ 2 =
        (1 / 2 : ℝ) * (1 - (((2 * k + 1 : ℕ) : ℝ) - 3) / (((2 * k + 1 : ℕ) : ℝ) - 1) ^ 2) := by
      have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hn1_ne ⊢
      field_simp [hn1_ne, hk_ne]
      ring
    rwa [hval] at hle

/-- For every odd `n ≥ 5`, `h̃(Kₙ) < 1 / 2` (whereas `h̃(K₃) = 1 / 2`), showing that Corollary
`\label{cor:regulareven}` fails for odd-order regular graphs. -/
theorem twoStepCheegerConstant_top_odd_lt_half {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    twoStepCheegerConstant (⊤ : SimpleGraph (Fin n)) < 1 / 2 := by
  rw [twoStepCheegerConstant_top_odd (by omega : 3 ≤ n) hodd]
  have hn3_pos : (0 : ℝ) < (n : ℝ) - 3 := by
    have : (5 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (5 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hpos : (0 : ℝ) < ((n : ℝ) - 3) / ((n : ℝ) - 1) ^ 2 := by positivity
  linarith

/-- Explicit value `h̃(K₅) = 7 / 16`, showing that any universal constant `c` with `c ≤ h̃(G)` on
graphs without isolated vertices satisfies `c ≤ 7 / 16 < 1 / 2`. -/
theorem twoStepCheegerConstant_top_five :
    twoStepCheegerConstant (⊤ : SimpleGraph (Fin 5)) = 7 / 16 := by
  rw [twoStepCheegerConstant_top_odd (by omega : 3 ≤ 5) ⟨2, rfl⟩]
  norm_num

/-- As `n → ∞`, `h̃(Kₙ)` converges to `1 / 2`. -/
theorem tendsto_twoStepCheegerConstant_top :
    Filter.Tendsto (fun n : ℕ ↦ twoStepCheegerConstant (⊤ : SimpleGraph (Fin n)))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ε⁻¹
  refine ⟨max 3 N₀, fun n hn ↦ ?_⟩
  have hn3 : 3 ≤ n := (le_max_left 3 N₀).trans hn
  have hn_real : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn3
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn_gt : ε⁻¹ < (n : ℝ) := hN₀.trans_le (Nat.cast_le.mpr ((le_max_right 3 N₀).trans hn))
  have hinv_lt : (1 : ℝ) / (n : ℝ) < ε := by
    rw [one_div]
    exact (inv_lt_comm₀ hε hn_pos).mp hn_gt
  rw [Real.dist_eq]
  have habs_le :
      |twoStepCheegerConstant (⊤ : SimpleGraph (Fin n)) - (1 / 2 : ℝ)| ≤ 1 / (n : ℝ) := by
    rcases Nat.even_or_odd n with heven | hodd
    · rw [twoStepCheegerConstant_top_even (by omega : 2 ≤ n) heven]
      have hdiff : (1 / 2 : ℝ) * (1 + 1 / ((n : ℝ) - 1) ^ 2) - 1 / 2 =
          1 / (2 * ((n : ℝ) - 1) ^ 2) := by
        field_simp [hn1_pos.ne']
        ring
      rw [hdiff, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hn_pos]
      nlinarith
    · rw [twoStepCheegerConstant_top_odd hn3 hodd]
      have hn3_nn : (0 : ℝ) ≤ (n : ℝ) - 3 := by linarith
      have hdiff : (1 / 2 : ℝ) * (1 - ((n : ℝ) - 3) / ((n : ℝ) - 1) ^ 2) - 1 / 2 =
          -(((n : ℝ) - 3) / (2 * ((n : ℝ) - 1) ^ 2)) := by
        field_simp [hn1_pos.ne']
        ring
      rw [hdiff, abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hn_pos]
      nlinarith
  exact habs_le.trans_lt hinv_lt

end CompleteGraphExample

section PetalGraphExample

private def auxPetalGraph (m : ℕ) : SimpleGraph (Unit ⊕ (Fin m ⊕ Fin m)) where
  Adj
    | .inl (), .inr _ => True
    | .inr _, .inl () => True
    | .inr (.inl i), .inr (.inr j) => i = j
    | .inr (.inr i), .inr (.inl j) => i = j
    | _, _ => False
  symm := ⟨fun u v ↦ by
    rcases u with ⟨⟩ | i | i <;> rcases v with ⟨⟩ | j | j <;> simp [eq_comm]⟩
  loopless := ⟨fun u ↦ by
    rcases u with ⟨⟩ | i | i <;> simp⟩

private instance instDecidableRelAuxPetalGraphAdj (m : ℕ) :
    DecidableRel (auxPetalGraph m).Adj := by
  intro u v
  rcases u with ⟨⟩ | i | i <;> rcases v with ⟨⟩ | j | j <;>
    simp only [auxPetalGraph] <;> infer_instance

private lemma auxPetalGraph_neighborFinset_center (m : ℕ) :
    (auxPetalGraph m).neighborFinset (Sum.inl ()) =
      (Finset.univ : Finset (Fin m ⊕ Fin m)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
  ext u
  rw [SimpleGraph.mem_neighborFinset]
  rcases u with ⟨⟩ | i | i <;> simp [auxPetalGraph]

private lemma auxPetalGraph_neighborFinset_left (m : ℕ) (i : Fin m) :
    (auxPetalGraph m).neighborFinset (Sum.inr (Sum.inl i)) =
      {Sum.inl (), Sum.inr (Sum.inr i)} := by
  ext u
  rw [SimpleGraph.mem_neighborFinset]
  rcases u with ⟨⟩ | j | j <;> simp [auxPetalGraph, eq_comm]

private lemma auxPetalGraph_neighborFinset_right (m : ℕ) (i : Fin m) :
    (auxPetalGraph m).neighborFinset (Sum.inr (Sum.inr i)) =
      {Sum.inl (), Sum.inr (Sum.inl i)} := by
  ext u
  rw [SimpleGraph.mem_neighborFinset]
  rcases u with ⟨⟩ | j | j <;> simp [auxPetalGraph, eq_comm]

private lemma auxPetalGraph_degree_center (m : ℕ) :
    (auxPetalGraph m).degree (Sum.inl ()) = 2 * m := by
  rw [← (auxPetalGraph m).card_neighborFinset_eq_degree, auxPetalGraph_neighborFinset_center,
    Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  omega

private lemma auxPetalGraph_degree_left (m : ℕ) (i : Fin m) :
    (auxPetalGraph m).degree (Sum.inr (Sum.inl i)) = 2 := by
  rw [← (auxPetalGraph m).card_neighborFinset_eq_degree, auxPetalGraph_neighborFinset_left,
    Finset.card_pair (by simp)]

private lemma auxPetalGraph_degree_right (m : ℕ) (i : Fin m) :
    (auxPetalGraph m).degree (Sum.inr (Sum.inr i)) = 2 := by
  rw [← (auxPetalGraph m).card_neighborFinset_eq_degree, auxPetalGraph_neighborFinset_right,
    Finset.card_pair (by simp)]

private lemma auxPetalGraph_degree_pos {m : ℕ} (hm : 1 ≤ m) (v : Unit ⊕ (Fin m ⊕ Fin m)) :
    0 < (auxPetalGraph m).degree v := by
  rcases v with ⟨⟩ | i | i
  · rw [auxPetalGraph_degree_center]; omega
  · rw [auxPetalGraph_degree_left]; omega
  · rw [auxPetalGraph_degree_right]; omega

private lemma auxPetalGraph_vol_univ (m : ℕ) :
    (auxPetalGraph m).vol Finset.univ = 6 * m := by
  rw [SimpleGraph.vol_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    auxPetalGraph_degree_center, auxPetalGraph_degree_left, auxPetalGraph_degree_right,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

private lemma auxPetalGraph_vol_eq (m : ℕ) (S : Finset (Unit ⊕ (Fin m ⊕ Fin m))) :
    (auxPetalGraph m).vol S =
      2 * m * (if Sum.inl () ∈ S then 1 else 0) +
        2 * (S.filter fun x : Unit ⊕ (Fin m ⊕ Fin m) ↦ x.isRight = true).card := by
  rw [SimpleGraph.vol_def,
    ← Finset.sum_filter_add_sum_filter_not S (fun x : Unit ⊕ (Fin m ⊕ Fin m) ↦ x.isRight = true)]
  have hleft : ∑ x ∈ S.filter (fun x : Unit ⊕ (Fin m ⊕ Fin m) ↦ ¬ x.isRight = true),
      (auxPetalGraph m).degree x = 2 * m * (if Sum.inl () ∈ S then 1 else 0) := by
    by_cases hcen : Sum.inl () ∈ S
    · have hfilt : S.filter (fun x : Unit ⊕ (Fin m ⊕ Fin m) ↦ ¬ x.isRight = true) =
          {Sum.inl ()} := by
        ext x; rcases x with ⟨⟩ | i | i <;> simp [hcen]
      rw [hfilt, Finset.sum_singleton, auxPetalGraph_degree_center]
      simp [hcen]
    · have hfilt : S.filter (fun x : Unit ⊕ (Fin m ⊕ Fin m) ↦ ¬ x.isRight = true) = ∅ := by
        ext x; rcases x with ⟨⟩ | i | i <;> simp [hcen]
      rw [hfilt, Finset.sum_empty]
      simp [hcen]
  have hright : ∑ x ∈ S.filter (fun x : Unit ⊕ (Fin m ⊕ Fin m) ↦ x.isRight = true),
      (auxPetalGraph m).degree x =
      2 * (S.filter fun x : Unit ⊕ (Fin m ⊕ Fin m) ↦ x.isRight = true).card := by
    have hcongr : ∑ x ∈ S.filter (fun x : Unit ⊕ (Fin m ⊕ Fin m) ↦ x.isRight = true),
        (auxPetalGraph m).degree x =
        ∑ _x ∈ S.filter (fun x : Unit ⊕ (Fin m ⊕ Fin m) ↦ x.isRight = true), 2 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rcases x with ⟨⟩ | i | i
      · simp at hx
      · exact auxPetalGraph_degree_left m i
      · exact auxPetalGraph_degree_right m i
    rw [hcongr, Finset.sum_const, smul_eq_mul]
    omega
  omega

private lemma auxPetalGraph_degreeIn_center (m : ℕ) (S : Finset (Unit ⊕ (Fin m ⊕ Fin m))) :
    (auxPetalGraph m).degreeIn S (Sum.inl ()) =
      (S.filter fun x : Unit ⊕ (Fin m ⊕ Fin m) ↦ x.isRight = true).card := by
  rw [SimpleGraph.degreeIn_def, SimpleGraph.neighborFinsetIn_eq_inter,
    auxPetalGraph_neighborFinset_center]
  congr 1
  ext x
  rcases x with ⟨⟩ | i | i <;> simp [and_comm]

private lemma auxPetalGraph_degreeIn_left (m : ℕ) (S : Finset (Unit ⊕ (Fin m ⊕ Fin m)))
    (i : Fin m) :
    (auxPetalGraph m).degreeIn S (Sum.inr (Sum.inl i)) =
      (if Sum.inl () ∈ S then 1 else 0) + (if Sum.inr (Sum.inr i) ∈ S then 1 else 0) := by
  rw [SimpleGraph.degreeIn_def, SimpleGraph.neighborFinsetIn_eq_inter,
    auxPetalGraph_neighborFinset_left]
  by_cases h1 : Sum.inl () ∈ S <;> by_cases h2 : Sum.inr (Sum.inr i) ∈ S
  · have hinter : ({Sum.inl (), Sum.inr (Sum.inr i)} : Finset _) ∩ S =
        {Sum.inl (), Sum.inr (Sum.inr i)} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.elim (· ▸ h1) (· ▸ h2)⟩⟩
    rw [hinter, Finset.card_pair (by simp)]
    simp [h1, h2]
  · have hinter : ({Sum.inl (), Sum.inr (Sum.inr i)} : Finset _) ∩ S = {Sum.inl ()} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hx, hxS⟩ ↦ hx.resolve_right (fun h ↦ h2 (h ▸ hxS)), ?_⟩
      rintro rfl; exact ⟨Or.inl rfl, h1⟩
    rw [hinter, Finset.card_singleton]
    simp [h1, h2]
  · have hinter : ({Sum.inl (), Sum.inr (Sum.inr i)} : Finset _) ∩ S =
        {Sum.inr (Sum.inr i)} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hx, hxS⟩ ↦ hx.resolve_left (fun h ↦ h1 (h ▸ hxS)), ?_⟩
      rintro rfl; exact ⟨Or.inr rfl, h2⟩
    rw [hinter, Finset.card_singleton]
    simp [h1, h2]
  · have hinter : ({Sum.inl (), Sum.inr (Sum.inr i)} : Finset _) ∩ S = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) <;> assumption
    rw [hinter, Finset.card_empty]
    simp [h1, h2]

private lemma auxPetalGraph_degreeIn_right (m : ℕ) (S : Finset (Unit ⊕ (Fin m ⊕ Fin m)))
    (i : Fin m) :
    (auxPetalGraph m).degreeIn S (Sum.inr (Sum.inr i)) =
      (if Sum.inl () ∈ S then 1 else 0) + (if Sum.inr (Sum.inl i) ∈ S then 1 else 0) := by
  rw [SimpleGraph.degreeIn_def, SimpleGraph.neighborFinsetIn_eq_inter,
    auxPetalGraph_neighborFinset_right]
  by_cases h1 : Sum.inl () ∈ S <;> by_cases h2 : Sum.inr (Sum.inl i) ∈ S
  · have hinter : ({Sum.inl (), Sum.inr (Sum.inl i)} : Finset _) ∩ S =
        {Sum.inl (), Sum.inr (Sum.inl i)} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.elim (· ▸ h1) (· ▸ h2)⟩⟩
    rw [hinter, Finset.card_pair (by simp)]
    simp [h1, h2]
  · have hinter : ({Sum.inl (), Sum.inr (Sum.inl i)} : Finset _) ∩ S = {Sum.inl ()} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hx, hxS⟩ ↦ hx.resolve_right (fun h ↦ h2 (h ▸ hxS)), ?_⟩
      rintro rfl; exact ⟨Or.inl rfl, h1⟩
    rw [hinter, Finset.card_singleton]
    simp [h1, h2]
  · have hinter : ({Sum.inl (), Sum.inr (Sum.inl i)} : Finset _) ∩ S =
        {Sum.inr (Sum.inl i)} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hx, hxS⟩ ↦ hx.resolve_left (fun h ↦ h1 (h ▸ hxS)), ?_⟩
      rintro rfl; exact ⟨Or.inr rfl, h2⟩
    rw [hinter, Finset.card_singleton]
    simp [h1, h2]
  · have hinter : ({Sum.inl (), Sum.inr (Sum.inl i)} : Finset _) ∩ S = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) <;> assumption
    rw [hinter, Finset.card_empty]
    simp [h1, h2]

private lemma auxPetalGraph_filter_isRight_card_eq_sum (m : ℕ)
    (S : Finset (Unit ⊕ (Fin m ⊕ Fin m))) :
    ((S.filter fun x : Unit ⊕ (Fin m ⊕ Fin m) ↦ x.isRight = true).card : ℝ) =
      (∑ i : Fin m, (if Sum.inr (Sum.inl i) ∈ S then (1 : ℝ) else 0)) +
        ∑ i : Fin m, (if Sum.inr (Sum.inr i) ∈ S then (1 : ℝ) else 0) := by
  have hfilt : (S.filter fun x : Unit ⊕ (Fin m ⊕ Fin m) ↦ x.isRight = true) =
      Finset.univ.filter fun x : Unit ⊕ (Fin m ⊕ Fin m) ↦ x ∈ S ∧ x.isRight = true := by
    ext x; simp
  have hcard : (S.filter fun x : Unit ⊕ (Fin m ⊕ Fin m) ↦ x.isRight = true).card =
      (∑ i : Fin m, (if Sum.inr (Sum.inl i) ∈ S then 1 else 0)) +
        ∑ i : Fin m, (if Sum.inr (Sum.inr i) ∈ S then 1 else 0) := by
    rw [hfilt, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp
  exact_mod_cast hcard

private lemma twoStepExpansion_auxPetalGraph {m : ℕ} (hm : 1 ≤ m)
    (S : Finset (Unit ⊕ (Fin m ⊕ Fin m))) (hS : S.Nonempty) :
    let c : ℝ := if Sum.inl () ∈ S then 1 else 0
    let k : ℝ := ((S.filter fun x : Unit ⊕ (Fin m ⊕ Fin m) ↦ x.isRight = true).card : ℝ)
    twoStepExpansion (auxPetalGraph m) S =
      (k ^ 2 + k * (m : ℝ) + 2 * c * k * (m : ℝ) + 2 * c ^ 2 * (m : ℝ) ^ 2) /
        (4 * (m : ℝ) * (k + c * (m : ℝ))) := by
  intro c k
  let G := auxPetalGraph m
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkc_pos : 0 < k + c * (m : ℝ) := by
    by_cases hcen : Sum.inl () ∈ S
    · have hc1 : c = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hcen h
      have hk0 : 0 ≤ k := Nat.cast_nonneg _
      have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      rw [hc1]
      linarith
    · have hc0 : c = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hcen
      obtain ⟨x, hx⟩ := hS
      have hxr : x.isRight = true := by
        rcases x with ⟨⟩ | i | i
        · exact False.elim (hcen hx)
        · rfl
        · rfl
      have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr
        (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxr⟩⟩)
      rw [hc0]
      linarith
  have hvolS : (G.vol S : ℝ) = 2 * (k + c * (m : ℝ)) := by
    rw [auxPetalGraph_vol_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    have hc_cast : ((if Sum.inl () ∈ S then 1 else 0 : ℕ) : ℝ) = c := by
      dsimp only [c]; split_ifs <;> simp
    rw [hc_cast]
    change 2 * (m : ℝ) * c + 2 * k = 2 * (k + c * (m : ℝ))
    ring
  rw [twoStepExpansion_def, hvolS, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  have hcen_term : ((G.degreeIn S (Sum.inl ()) : ℝ) ^ 2 / (G.degree (Sum.inl ()) : ℝ)) =
      k ^ 2 / (2 * (m : ℝ)) := by
    rw [auxPetalGraph_degreeIn_center, auxPetalGraph_degree_center, Nat.cast_mul]
    rfl
  let kL : ℝ := ∑ i : Fin m, (if Sum.inr (Sum.inl i) ∈ S then (1 : ℝ) else 0)
  let kR : ℝ := ∑ i : Fin m, (if Sum.inr (Sum.inr i) ∈ S then (1 : ℝ) else 0)
  have hleft_sum : ∑ i : Fin m,
      ((G.degreeIn S (Sum.inr (Sum.inl i)) : ℝ) ^ 2 / (G.degree (Sum.inr (Sum.inl i)) : ℝ)) =
      ((m : ℝ) * c ^ 2 + (2 * c + 1) * kR) / 2 := by
    have hcongr : ∀ i : Fin m,
        ((G.degreeIn S (Sum.inr (Sum.inl i)) : ℝ) ^ 2 / (G.degree (Sum.inr (Sum.inl i)) : ℝ)) =
          (c ^ 2 + (2 * c + 1) * (if Sum.inr (Sum.inr i) ∈ S then (1 : ℝ) else 0)) / 2 := by
      intro i
      rw [auxPetalGraph_degreeIn_left, auxPetalGraph_degree_left, Nat.cast_add]
      have hc_cast : ((if Sum.inl () ∈ S then 1 else 0 : ℕ) : ℝ) = c := by
        dsimp only [c]; split_ifs <;> simp
      have hb_cast : ((if Sum.inr (Sum.inr i) ∈ S then 1 else 0 : ℕ) : ℝ) =
          (if Sum.inr (Sum.inr i) ∈ S then (1 : ℝ) else 0) := by
        split_ifs <;> simp
      rw [hc_cast, hb_cast]
      by_cases hb : Sum.inr (Sum.inr i) ∈ S <;> simp [hb]; ring
    simp_rw [hcongr, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rfl
  have hright_sum : ∑ i : Fin m,
      ((G.degreeIn S (Sum.inr (Sum.inr i)) : ℝ) ^ 2 / (G.degree (Sum.inr (Sum.inr i)) : ℝ)) =
      ((m : ℝ) * c ^ 2 + (2 * c + 1) * kL) / 2 := by
    have hcongr : ∀ i : Fin m,
        ((G.degreeIn S (Sum.inr (Sum.inr i)) : ℝ) ^ 2 / (G.degree (Sum.inr (Sum.inr i)) : ℝ)) =
          (c ^ 2 + (2 * c + 1) * (if Sum.inr (Sum.inl i) ∈ S then (1 : ℝ) else 0)) / 2 := by
      intro i
      rw [auxPetalGraph_degreeIn_right, auxPetalGraph_degree_right, Nat.cast_add]
      have hc_cast : ((if Sum.inl () ∈ S then 1 else 0 : ℕ) : ℝ) = c := by
        dsimp only [c]; split_ifs <;> simp
      have ha_cast : ((if Sum.inr (Sum.inl i) ∈ S then 1 else 0 : ℕ) : ℝ) =
          (if Sum.inr (Sum.inl i) ∈ S then (1 : ℝ) else 0) := by
        split_ifs <;> simp
      rw [hc_cast, ha_cast]
      by_cases ha : Sum.inr (Sum.inl i) ∈ S <;> simp [ha]; ring
    simp_rw [hcongr, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rfl
  have hkLR : kL + kR = k := (auxPetalGraph_filter_isRight_card_eq_sum m S).symm
  rw [hcen_term, hleft_sum, hright_sum]
  have hsum_lr : ((m : ℝ) * c ^ 2 + (2 * c + 1) * kR) / 2 +
      ((m : ℝ) * c ^ 2 + (2 * c + 1) * kL) / 2 =
      (2 * (m : ℝ) * c ^ 2 + (2 * c + 1) * k) / 2 := by
    rw [← hkLR]
    ring
  rw [hsum_lr]
  field_simp [hm_ne, hkc_pos.ne']
  ring

private lemma twoStepCheegerConstant_auxPetalGraph {m : ℕ} (hm : 1 ≤ m) :
    twoStepCheegerConstant (auxPetalGraph m) =
      (((m / 2 : ℕ) : ℝ) + 2 * (m : ℝ)) / (4 * (m : ℝ)) := by
  let G := auxPetalGraph m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hcard : 2 ≤ Fintype.card (Unit ⊕ (Fin m ⊕ Fin m)) := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    omega
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS_mem, hS_eq⟩ := exists_halfVolumeSubsets_eq_twoStepCheegerConstant G hcard
    obtain ⟨hSne, hvol⟩ := (mem_halfVolumeSubsets G).mp hS_mem
    rw [auxPetalGraph_vol_eq, auxPetalGraph_vol_univ] at hvol
    rw [← hS_eq, twoStepExpansion_auxPetalGraph hm S hSne]
    let kNat : ℕ := (S.filter fun x : Unit ⊕ (Fin m ⊕ Fin m) ↦ x.isRight = true).card
    by_cases hcen : Sum.inl () ∈ S
    · have hk_le : kNat ≤ m / 2 := by
        simp only [hcen, ↓reduceIte] at hvol
        omega
      have hk_real : (kNat : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := Nat.cast_le.mpr hk_le
      have hkm_pos : (0 : ℝ) < (kNat : ℝ) + 1 * (m : ℝ) := by
        have : (0 : ℝ) ≤ kNat := Nat.cast_nonneg _
        linarith
      simp only [hcen, ↓reduceIte]
      have hfac : ((kNat : ℝ) ^ 2 + (kNat : ℝ) * (m : ℝ) + 2 * 1 * (kNat : ℝ) * (m : ℝ) +
          2 * 1 ^ 2 * (m : ℝ) ^ 2) / (4 * (m : ℝ) * ((kNat : ℝ) + 1 * (m : ℝ))) =
          ((kNat : ℝ) + 2 * (m : ℝ)) / (4 * (m : ℝ)) := by
        field_simp [hm_pos.ne', hkm_pos.ne']
        ring
      rw [hfac]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · have hk_le : kNat ≤ m + m / 2 := by
        simp only [hcen, ↓reduceIte] at hvol
        omega
      have hk_pos : (0 : ℝ) < kNat := by
        obtain ⟨x, hx⟩ := hSne
        have hxr : x.isRight = true := by
          rcases x with ⟨⟩ | i | i
          · exact False.elim (hcen hx)
          · rfl
          · rfl
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxr⟩⟩)
      have hk_real : (kNat : ℝ) ≤ (m : ℝ) + ((m / 2 : ℕ) : ℝ) := by
        exact_mod_cast hk_le
      simp only [hcen, ↓reduceIte]
      have hfac : ((kNat : ℝ) ^ 2 + (kNat : ℝ) * (m : ℝ) + 2 * 0 * (kNat : ℝ) * (m : ℝ) +
          2 * 0 ^ 2 * (m : ℝ) ^ 2) / (4 * (m : ℝ) * ((kNat : ℝ) + 0 * (m : ℝ))) =
          ((kNat : ℝ) + (m : ℝ)) / (4 * (m : ℝ)) := by
        field_simp [hm_pos.ne', hk_pos.ne']
        ring
      rw [hfac]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · let halfL : Finset (Unit ⊕ (Fin m ⊕ Fin m)) :=
      (Finset.univ.filter fun i : Fin m ↦ i.val < m / 2).image (Sum.inr ∘ Sum.inl)
    let S₀ : Finset (Unit ⊕ (Fin m ⊕ Fin m)) := insert (Sum.inl ()) halfL
    have hSne : S₀.Nonempty := Finset.insert_nonempty _ _
    have hfilt : (S₀.filter fun x : Unit ⊕ (Fin m ⊕ Fin m) ↦ x.isRight = true) = halfL := by
      ext x
      rcases x with ⟨⟩ | i | i <;> simp [S₀, halfL]
    have hcard_halfL : halfL.card = m / 2 := by
      rw [Finset.card_image_of_injective _ (Sum.inr_injective.comp Sum.inl_injective)]
      refine (Finset.card_bij (fun (i : Fin m) hi ↦
          (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (m / 2)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j _ ↦ ⟨⟨j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)).trans
        (Finset.card_fin (m / 2))
    have hcen0 : Sum.inl () ∈ S₀ := Finset.mem_insert_self _ _
    have hvol : 2 * G.vol S₀ ≤ G.vol Finset.univ := by
      rw [auxPetalGraph_vol_eq, auxPetalGraph_vol_univ, hfilt, hcard_halfL]
      simp only [hcen0, ↓reduceIte]
      omega
    have hle := twoStepExpansion_le_twoStepCheegerConstant G hSne hvol
    rw [twoStepExpansion_auxPetalGraph hm S₀ hSne] at hle
    rw [hfilt, hcard_halfL] at hle
    simp only [hcen0, ↓reduceIte] at hle
    have hkm_pos : (0 : ℝ) < ((m / 2 : ℕ) : ℝ) + 1 * (m : ℝ) := by
      have : (0 : ℝ) ≤ (m / 2 : ℕ) := Nat.cast_nonneg _
      linarith
    have hfac : (((m / 2 : ℕ) : ℝ) ^ 2 + ((m / 2 : ℕ) : ℝ) * (m : ℝ) +
        2 * 1 * ((m / 2 : ℕ) : ℝ) * (m : ℝ) + 2 * 1 ^ 2 * (m : ℝ) ^ 2) /
        (4 * (m : ℝ) * (((m / 2 : ℕ) : ℝ) + 1 * (m : ℝ))) =
        (((m / 2 : ℕ) : ℝ) + 2 * (m : ℝ)) / (4 * (m : ℝ)) := by
      field_simp [hm_pos.ne', hkm_pos.ne']
      ring
    rwa [hfac] at hle

private lemma auxPetalGraph_normWalkMatrix_mulVec_of_degInner_one_eq_zero {m : ℕ} (hm : 1 ≤ m)
    {f : Unit ⊕ (Fin m ⊕ Fin m) → ℝ} (hf1 : (auxPetalGraph m).degInner f 1 = 0) :
    (auxPetalGraph m).normWalkMatrix *ᵥ f = fun u ↦ match u with
      | .inl () => -(1 / 2 : ℝ) * f (.inl ())
      | .inr (.inl i) => (1 / 2 : ℝ) * (f (.inl ()) + f (.inr (.inr i)))
      | .inr (.inr i) => (1 / 2 : ℝ) * (f (.inl ()) + f (.inr (.inl i))) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_lr : ∑ i : Fin m, (f (.inr (.inl i)) + f (.inr (.inr i))) =
      -(m : ℝ) * f (.inl ()) := by
    rw [SimpleGraph.degInner_def, Fintype.sum_sum_type, Fintype.sum_sum_type] at hf1
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Pi.one_apply,
      mul_one, auxPetalGraph_degree_center, auxPetalGraph_degree_left, auxPetalGraph_degree_right,
      Nat.cast_mul, Nat.cast_ofNat] at hf1
    have hsplit : (∑ i : Fin m, f (.inr (.inl i)) * 2) + ∑ i : Fin m, f (.inr (.inr i)) * 2 =
        2 * ∑ i : Fin m, (f (.inr (.inl i)) + f (.inr (.inr i))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  ext u
  rw [SimpleGraph.normWalkMatrix_mulVec_apply]
  rcases u with ⟨⟩ | i | i
  · rw [auxPetalGraph_degree_center, Nat.cast_mul, Nat.cast_ofNat,
      auxPetalGraph_neighborFinset_center, Finset.sum_map, Function.Embedding.coeFn_mk,
      Fintype.sum_sum_type, ← Finset.sum_add_distrib, hsum_lr]
    field_simp [hm_ne]
  · rw [auxPetalGraph_degree_left, Nat.cast_ofNat, auxPetalGraph_neighborFinset_left,
      Finset.sum_pair (by simp)]
    ring
  · rw [auxPetalGraph_degree_right, Nat.cast_ofNat, auxPetalGraph_neighborFinset_right,
      Finset.sum_pair (by simp)]
    ring

private lemma auxPetalGraph_twoStepWalkMatrix_mulVec_of_degInner_one_eq_zero {m : ℕ} (hm : 1 ≤ m)
    {f : Unit ⊕ (Fin m ⊕ Fin m) → ℝ} (hf1 : (auxPetalGraph m).degInner f 1 = 0) :
    twoStepWalkMatrix (auxPetalGraph m) *ᵥ f = (1 / 4 : ℝ) • f := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_lr : ∑ i : Fin m, (f (.inr (.inl i)) + f (.inr (.inr i))) =
      -(m : ℝ) * f (.inl ()) := by
    rw [SimpleGraph.degInner_def, Fintype.sum_sum_type, Fintype.sum_sum_type] at hf1
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Pi.one_apply,
      mul_one, auxPetalGraph_degree_center, auxPetalGraph_degree_left, auxPetalGraph_degree_right,
      Nat.cast_mul, Nat.cast_ofNat] at hf1
    have hsplit : (∑ i : Fin m, f (.inr (.inl i)) * 2) + ∑ i : Fin m, f (.inr (.inr i)) * 2 =
        2 * ∑ i : Fin m, (f (.inr (.inl i)) + f (.inr (.inr i))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have h1 := auxPetalGraph_normWalkMatrix_mulVec_of_degInner_one_eq_zero hm hf1
  rw [twoStepWalkMatrix_def, ← Matrix.mulVec_mulVec f, h1]
  ext u
  rw [SimpleGraph.normWalkMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  rcases u with ⟨⟩ | i | i
  · rw [auxPetalGraph_degree_center, Nat.cast_mul, Nat.cast_ofNat,
      auxPetalGraph_neighborFinset_center, Finset.sum_map, Function.Embedding.coeFn_mk,
      Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    have hcongr : ∑ i : Fin m,
        ((1 / 2 : ℝ) * (f (.inl ()) + f (.inr (.inr i))) +
          (1 / 2 : ℝ) * (f (.inl ()) + f (.inr (.inl i)))) =
        ∑ i : Fin m, (f (.inl ()) + (1 / 2 : ℝ) * (f (.inr (.inl i)) + f (.inr (.inr i)))) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hsum_lr]
    field_simp [hm_ne]
    ring
  · rw [auxPetalGraph_degree_left, Nat.cast_ofNat, auxPetalGraph_neighborFinset_left,
      Finset.sum_pair (by simp)]
    ring
  · rw [auxPetalGraph_degree_right, Nat.cast_ofNat, auxPetalGraph_neighborFinset_right,
      Finset.sum_pair (by simp)]
    ring

private lemma sq_secondLargestSpectralGap_auxPetalGraph {m : ℕ} (hm : 1 ≤ m) :
    secondLargestSpectralGap (auxPetalGraph m) ^ 2 = 1 / 4 := by
  let G := auxPetalGraph m
  have hdeg : ∀ v : Unit ⊕ (Fin m ⊕ Fin m), 0 < G.degree v := auxPetalGraph_degree_pos hm
  obtain ⟨f, hf0, hf1, hfeq⟩ := exists_degInner_one_eq_zero_twoStepRayleigh_eq G hdeg
  have hff_ne : G.degInner f f ≠ 0 := (G.degInner_self_pos_of_ne_zero hdeg hf0).ne'
  rw [← hfeq, twoStepRayleigh_def,
    auxPetalGraph_twoStepWalkMatrix_mulVec_of_degInner_one_eq_zero hm hf1,
    G.degInner_smul_left, mul_div_cancel_right₀ _ hff_ne]

private def friendshipGraphIsoAux (m : ℕ) :
    SimpleGraph.friendshipGraph m ≃g auxPetalGraph m where
  toFun
    | .inl _ => .inl ()
    | .inr ⟨i, b⟩ => if b = 0 then .inr (.inl i) else .inr (.inr i)
  invFun
    | .inl () => .inl 0
    | .inr (.inl i) => .inr ⟨i, 0⟩
    | .inr (.inr i) => .inr ⟨i, 1⟩
  left_inv u := by
    rcases u with u | ⟨i, b⟩
    · simp [Subsingleton.elim u 0]
    · fin_cases b <;> rfl
  right_inv v := by
    rcases v with ⟨⟩ | i | i <;> rfl
  map_rel_iff' := by
    intro u v
    rcases u with u | ⟨i, b⟩ <;> rcases v with v | ⟨j, c⟩
    · simp [auxPetalGraph]
    · fin_cases c <;> simp [auxPetalGraph]
    · fin_cases b <;> simp [auxPetalGraph]
    · fin_cases b <;> fin_cases c <;> simp [auxPetalGraph, Sigma.ext_iff, eq_comm]

private lemma secondLargestSpectralGap_le_of_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    secondLargestSpectralGap H ≤ secondLargestSpectralGap G := by
  have hc : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  by_cases hW : 2 ≤ Fintype.card W
  · obtain ⟨i, hi_pos, hmax⟩ :=
      exists_abs_one_sub_normLapEigenvalue_eq_secondLargestSpectralGap H hW
    let j : Fin (Fintype.card V) := finCongr hc.symm i
    have hj_pos : 0 < j.val := hi_pos
    have heig : |1 - normLapEigenvalue H i| = |1 - normLapEigenvalue G j| := by
      rw [normLapEigenvalue_eq_one_sub_normAdjEigenvalue H i,
        normLapEigenvalue_eq_one_sub_normAdjEigenvalue G j,
        sub_sub_cancel, sub_sub_cancel, e.normAdjEigenvalue_eq i]
    rw [← hmax, heig]
    exact abs_one_sub_normLapEigenvalue_le_secondLargestSpectralGap G hj_pos
  · simp only [secondLargestSpectralGap_def H, hW, ↓reduceDIte]
    exact secondLargestSpectralGap_nonneg G

private lemma secondLargestSpectralGap_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    secondLargestSpectralGap H = secondLargestSpectralGap G :=
  le_antisymm (secondLargestSpectralGap_le_of_iso e) (secondLargestSpectralGap_le_of_iso e.symm)

/-- Two-step expansion `h̃(S)` of any nonempty subset `S` of the `m`-petal friendship graph
(`1 ≤ m`):
`h̃(S) = (k² + k m + 2 c k m + 2 c² m²) / (4 m (k + c m))`. -/
theorem twoStepExpansion_friendshipGraph {m : ℕ} (hm : 1 ≤ m)
    (S : Finset (Fin 1 ⊕ Σ _ : Fin m, Fin 2)) (hS : S.Nonempty) :
    let c : ℝ := if Sum.inl 0 ∈ S then 1 else 0
    let k : ℝ := ((S.filter fun x : Fin 1 ⊕ Σ _ : Fin m, Fin 2 ↦ x.isRight = true).card : ℝ)
    twoStepExpansion (SimpleGraph.friendshipGraph m) S =
      (k ^ 2 + k * (m : ℝ) + 2 * c * k * (m : ℝ) + 2 * c ^ 2 * (m : ℝ) ^ 2) /
        (4 * (m : ℝ) * (k + c * (m : ℝ))) := by
  intro c k
  let e := friendshipGraphIsoAux m
  let S' : Finset (Unit ⊕ (Fin m ⊕ Fin m)) := S.map e.toEquiv.toEmbedding
  have hc_eq : (if Sum.inl () ∈ S' then (1 : ℝ) else 0) = c := by
    have hmem : Sum.inl () ∈ S' ↔ Sum.inl 0 ∈ S := by
      change e (Sum.inl 0) ∈ S.map e.toEquiv.toEmbedding ↔ Sum.inl 0 ∈ S
      exact Finset.mem_map' e.toEquiv.toEmbedding
    dsimp only [c]
    simp only [hmem]
  have hk_eq :
      ((S'.filter fun x : Unit ⊕ (Fin m ⊕ Fin m) ↦ x.isRight = true).card : ℝ) = k := by
    have hisRight : ∀ u : Fin 1 ⊕ Σ _ : Fin m, Fin 2, (e u).isRight = u.isRight := by
      rintro (u | ⟨i, b⟩)
      · rfl
      · fin_cases b <;> rfl
    have hcard : (S'.filter fun x : Unit ⊕ (Fin m ⊕ Fin m) ↦ x.isRight = true).card =
        (S.filter fun x : Fin 1 ⊕ Σ _ : Fin m, Fin 2 ↦ x.isRight = true).card := by
      rw [Finset.filter_map, Finset.card_map]
      refine congrArg Finset.card (Finset.filter_congr fun u _ ↦ ?_)
      change (e u).isRight = true ↔ u.isRight = true
      rw [hisRight u]
    dsimp only [k]
    exact congrArg Nat.cast hcard
  rw [← twoStepExpansion_map_iso (SimpleGraph.friendshipGraph m) e S,
    twoStepExpansion_auxPetalGraph hm S' hS.map, hc_eq, hk_eq]

/-- Two-step Cheeger constant of the `m`-petal friendship graph (`1 ≤ m`):
`h̃(SimpleGraph.friendshipGraph m) = (⌊m / 2⌋ + 2m) / (4m)`. -/
theorem twoStepCheegerConstant_friendshipGraph {m : ℕ} (hm : 1 ≤ m) :
    twoStepCheegerConstant (SimpleGraph.friendshipGraph m) =
      (((m / 2 : ℕ) : ℝ) + 2 * (m : ℝ)) / (4 * (m : ℝ)) := by
  rw [← twoStepCheegerConstant_eq_of_iso (SimpleGraph.friendshipGraph m) (friendshipGraphIsoAux m),
    twoStepCheegerConstant_auxPetalGraph hm]

/-- Specialization of `twoStepCheegerConstant_friendshipGraph` to even `m`:
`h̃(SimpleGraph.friendshipGraph m) = 5 / 8`. -/
theorem twoStepCheegerConstant_friendshipGraph_even {m : ℕ} (hm : 1 ≤ m) (heven : Even m) :
    twoStepCheegerConstant (SimpleGraph.friendshipGraph m) = 5 / 8 := by
  rw [twoStepCheegerConstant_friendshipGraph hm]
  obtain ⟨k, rfl⟩ := heven
  have hdiv : (k + k) / 2 = k := by omega
  have hk_ne : (k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ ((k + k : ℕ) : ℝ) := by exact_mod_cast hm
    rw [Nat.cast_add] at this
    linarith
  rw [hdiv, Nat.cast_add]
  field_simp [hk_ne]
  ring

/-- Specialization of `twoStepCheegerConstant_friendshipGraph` to odd `m`:
`h̃(SimpleGraph.friendshipGraph m) = (5m - 1) / (8m)`. -/
theorem twoStepCheegerConstant_friendshipGraph_odd {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) :
    twoStepCheegerConstant (SimpleGraph.friendshipGraph m) = (5 * (m : ℝ) - 1) / (8 * (m : ℝ)) := by
  rw [twoStepCheegerConstant_friendshipGraph hm]
  obtain ⟨k, rfl⟩ := hodd
  have hdiv : (2 * k + 1) / 2 = k := by omega
  have hm_ne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hdiv]
  push_cast
  field_simp [hm_ne]
  ring

/-- Second largest spectral gap squared of the `m`-petal friendship graph (`1 ≤ m`):
`τ(SimpleGraph.friendshipGraph m)² = 1 / 4`. -/
theorem sq_secondLargestSpectralGap_friendshipGraph {m : ℕ} (hm : 1 ≤ m) :
    secondLargestSpectralGap (SimpleGraph.friendshipGraph m) ^ 2 = 1 / 4 := by
  rw [← secondLargestSpectralGap_eq_of_iso (friendshipGraphIsoAux m),
    sq_secondLargestSpectralGap_auxPetalGraph hm]

/-- Sharpness of `2 * h̃(G) - 1 ≤ τ(G)²` on `m`-petal friendship graphs with
even `m ≥ 1`:
`2 * h̃(SimpleGraph.friendshipGraph m) - 1 = τ(SimpleGraph.friendshipGraph m)²`. -/
theorem two_mul_twoStepCheegerConstant_sub_one_eq_friendshipGraph_even {m : ℕ} (hm : 1 ≤ m)
    (heven : Even m) :
    2 * twoStepCheegerConstant (SimpleGraph.friendshipGraph m) - 1 =
      secondLargestSpectralGap (SimpleGraph.friendshipGraph m) ^ 2 := by
  rw [twoStepCheegerConstant_friendshipGraph_even hm heven,
    sq_secondLargestSpectralGap_friendshipGraph hm]
  norm_num

end PetalGraphExample

section OddCycleExample

private lemma cycleGraph_odd_adj {m : ℕ} (hm : 1 ≤ m) (u v : Fin (2 * m + 1)) :
    (SimpleGraph.cycleGraph (2 * m + 1)).Adj u v ↔ u - v = 1 ∨ v - u = 1 := by
  rw [SimpleGraph.cycleGraph_adj', Fin.ext_iff, Fin.ext_iff]
  have h1 : ((1 : Fin (2 * m + 1))).val = 1 := by
    simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)]
  rw [h1]

private lemma cycleGraph_odd_neighborFinset {m : ℕ} (hm : 1 ≤ m) (v : Fin (2 * m + 1)) :
    (SimpleGraph.cycleGraph (2 * m + 1)).neighborFinset v = {v - 1, v + 1} := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  rw [cycleGraph_odd_adj hm, sub_eq_iff_eq_add', sub_eq_iff_eq_add', eq_sub_iff_add_eq, eq_comm]

private lemma cycleGraph_odd_sub_one_ne_add_one {m : ℕ} (hm : 1 ≤ m) (v : Fin (2 * m + 1)) :
    v - 1 ≠ v + 1 := by
  intro h
  have h11 : (1 : Fin (2 * m + 1)) + 1 = 0 := by
    calc (1 : Fin (2 * m + 1)) + 1 = (v + 1) - (v - 1) := by abel
      _ = (v + 1) - (v + 1) := by rw [h]
      _ = 0 := sub_self _
  have h1 : (1 : Fin (2 * m + 1)).val = 1 := by
    simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)]
  have hv := congrArg Fin.val h11
  rw [Fin.val_add, h1, Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 + 1 < 2 * m + 1)] at hv
  omega

private lemma cycleGraph_odd_degree {m : ℕ} (hm : 1 ≤ m) (v : Fin (2 * m + 1)) :
    (SimpleGraph.cycleGraph (2 * m + 1)).degree v = 2 := by
  rw [← (SimpleGraph.cycleGraph (2 * m + 1)).card_neighborFinset_eq_degree,
    cycleGraph_odd_neighborFinset hm v,
    Finset.card_pair (cycleGraph_odd_sub_one_ne_add_one hm v)]

private lemma cycleGraph_odd_degreeIn_le_two {m : ℕ} (hm : 1 ≤ m)
    (S : Finset (Fin (2 * m + 1))) (w : Fin (2 * m + 1)) :
    (SimpleGraph.cycleGraph (2 * m + 1)).degreeIn S w ≤ 2 := by
  calc (SimpleGraph.cycleGraph (2 * m + 1)).degreeIn S w
      ≤ (SimpleGraph.cycleGraph (2 * m + 1)).degree w := by
        rw [SimpleGraph.degreeIn_def, SimpleGraph.neighborFinsetIn_eq_inter,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card Finset.inter_subset_left
    _ = 2 := cycleGraph_odd_degree hm w

private lemma cycleGraph_odd_degreeIn_eq_two_iff {m : ℕ} (hm : 1 ≤ m)
    (S : Finset (Fin (2 * m + 1))) (w : Fin (2 * m + 1)) :
    (SimpleGraph.cycleGraph (2 * m + 1)).degreeIn S w = 2 ↔ w - 1 ∈ S ∧ w + 1 ∈ S := by
  rw [SimpleGraph.degreeIn_def, SimpleGraph.neighborFinsetIn_eq_inter,
    cycleGraph_odd_neighborFinset hm w]
  have hne : w - 1 ≠ w + 1 := cycleGraph_odd_sub_one_ne_add_one hm w
  constructor
  · intro hcard
    have hsub : ({w - 1, w + 1} : Finset (Fin (2 * m + 1))) ∩ S ⊆ {w - 1, w + 1} :=
      Finset.inter_subset_left
    have heq : ({w - 1, w + 1} : Finset (Fin (2 * m + 1))) ∩ S = {w - 1, w + 1} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hne])
    have h1 : w - 1 ∈ ({w - 1, w + 1} : Finset (Fin (2 * m + 1))) ∩ S := by
      rw [heq]; simp
    have h2 : w + 1 ∈ ({w - 1, w + 1} : Finset (Fin (2 * m + 1))) ∩ S := by
      rw [heq]; simp
    exact ⟨(Finset.mem_inter.mp h1).2, (Finset.mem_inter.mp h2).2⟩
  · rintro ⟨h1, h2⟩
    have heq : ({w - 1, w + 1} : Finset (Fin (2 * m + 1))) ∩ S = {w - 1, w + 1} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.elim (· ▸ h1) (· ▸ h2)⟩⟩
    rw [heq, Finset.card_pair hne]

private lemma cycleGraph_odd_vol_eq {m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin (2 * m + 1))) :
    (SimpleGraph.cycleGraph (2 * m + 1)).vol S = 2 * S.card := by
  rw [SimpleGraph.vol_def]
  simp_rw [cycleGraph_odd_degree hm]
  simp [mul_comm]

/-- Two-step expansion `h̃(S)` and double-neighbor count bound `l + 1 ≤ |S|` for any nonempty
vertex subset `S` of the odd cycle `C_{2m+1}` with `|S| ≤ m` (`1 ≤ m`):
`h̃(S) = (|S| + l) / (2 |S|)`. -/
theorem twoStepExpansion_cycleGraph_odd {m : ℕ} (hm : 1 ≤ m)
    {S : Finset (Fin (2 * m + 1))} (hS : S.Nonempty) (hScard : S.card ≤ m) :
    let l : ℕ :=
      (Finset.univ.filter fun w ↦ (SimpleGraph.cycleGraph (2 * m + 1)).degreeIn S w = 2).card
    l + 1 ≤ S.card ∧
      twoStepExpansion (SimpleGraph.cycleGraph (2 * m + 1)) S =
        ((S.card : ℝ) + (l : ℝ)) / (2 * (S.card : ℝ)) := by
  intro l
  let G := SimpleGraph.cycleGraph (2 * m + 1)
  let L : Finset (Fin (2 * m + 1)) := Finset.univ.filter fun w ↦ G.degreeIn S w = 2
  have hl_bound : l + 1 ≤ S.card := by
    let f : Fin (2 * m + 1) → Fin (2 * m + 1) := fun w ↦ w + 1
    have hsub : L.image f ⊆ S := by
      intro x hx
      obtain ⟨w, hwL, rfl⟩ := Finset.mem_image.mp hx
      have hw2 : G.degreeIn S w = 2 := (Finset.mem_filter.mp hwL).2
      exact ((cycleGraph_odd_degreeIn_eq_two_iff hm S w).mp hw2).2
    have hne : L.image f ≠ S := by
      intro heq
      obtain ⟨s₀, hs₀⟩ := hS
      have h1_val : (1 : Fin (2 * m + 1)).val = 1 := by
        simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)]
      have hsub2 : ∀ s ∈ S, s - (1 + 1) ∈ S := by
        intro s hs
        obtain ⟨w, hwL, hw_eq⟩ := Finset.mem_image.mp (heq ▸ hs)
        have hw2 : G.degreeIn S w = 2 := (Finset.mem_filter.mp hwL).2
        have hw1 : w - 1 ∈ S := ((cycleGraph_odd_degreeIn_eq_two_iff hm S w).mp hw2).1
        have hweq : w - 1 = s - (1 + 1) := by
          have hw' : w = s - 1 := eq_sub_of_add_eq hw_eq
          rw [hw', sub_sub]
        rwa [← hweq]
      let step2 : ℕ → Fin (2 * m + 1) := fun j ↦ ⟨(2 * j) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
      have hstep2_zero : step2 0 = 0 := Fin.ext (Nat.zero_mod _)
      have hstep2_succ : ∀ j : ℕ, step2 (j + 1) = step2 j + (1 + 1) := by
        intro j
        apply Fin.ext
        have h11_val : ((1 : Fin (2 * m + 1)) + 1).val = 2 := by
          rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt (by omega : 1 + 1 < 2 * m + 1)]
        simp only [step2, Fin.val_add, h11_val]
        rw [show 2 * (j + 1) = 2 * j + 2 by omega, ← Nat.mod_add_mod]
      have hiter2 : ∀ (j : ℕ) (s : Fin (2 * m + 1)), s ∈ S → s - step2 j ∈ S := by
        intro j
        induction j with
        | zero => intro s hs; simpa [hstep2_zero] using hs
        | succ j ih =>
          intro s hs
          rw [hstep2_succ j, ← sub_sub]
          exact hsub2 _ (ih s hs)
      have hstep2_m : step2 m = -1 := by
        refine eq_neg_of_add_eq_zero_left ?_
        apply Fin.ext
        simp only [step2, Fin.val_add, h1_val, Fin.val_zero]
        rw [Nat.mod_eq_of_lt (by omega : 2 * m < 2 * m + 1), Nat.mod_self]
      have hadd1 : ∀ s ∈ S, s + 1 ∈ S := fun s hs ↦ by
        have hmS := hiter2 m s hs
        rwa [hstep2_m, sub_neg_eq_add] at hmS
      let step : ℕ → Fin (2 * m + 1) := fun j ↦ ⟨j % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
      have hstep0 : step 0 = 0 := Fin.ext (Nat.zero_mod _)
      have hstep_succ : ∀ j : ℕ, step (j + 1) = step j + 1 := by
        intro j
        apply Fin.ext
        simp only [step, Fin.val_add, h1_val]
        rw [← Nat.mod_add_mod]
      have hwalk : ∀ j : ℕ, s₀ + step j ∈ S := by
        intro j
        induction j with
        | zero => simpa [hstep0] using hs₀
        | succ j ih =>
          rw [hstep_succ j, ← add_assoc]
          exact hadd1 _ ih
      have hSu : S = Finset.univ := by
        ext x
        simp only [Finset.mem_univ, iff_true]
        have hx : s₀ + step (x - s₀).val = x := by
          have hst : step (x - s₀).val = x - s₀ :=
            Fin.ext (Nat.mod_eq_of_lt (x - s₀).isLt)
          rw [hst, add_sub_cancel]
        rw [← hx]
        exact hwalk (x - s₀).val
      have hcard_u := congrArg Finset.card hSu
      simp only [Finset.card_univ, Fintype.card_fin] at hcard_u
      omega
    have hlt : (L.image f).card < S.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    rw [Finset.card_image_of_injective _ (add_left_injective 1)] at hlt
    exact hlt
  refine ⟨hl_bound, ?_⟩
  have hs_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
  rw [twoStepExpansion_def, cycleGraph_odd_vol_eq hm S, Nat.cast_mul, Nat.cast_ofNat]
  have hsq_id : ∀ w : Fin (2 * m + 1),
      ((G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ)) =
        ((G.degreeIn S w : ℝ) + (if G.degreeIn S w = 2 then (2 : ℝ) else 0)) / 2 := by
    intro w
    rw [cycleGraph_odd_degree hm w, Nat.cast_ofNat]
    have hd_le : G.degreeIn S w ≤ 2 := cycleGraph_odd_degreeIn_le_two hm S w
    rcases (by omega : G.degreeIn S w = 0 ∨ G.degreeIn S w = 1 ∨ G.degreeIn S w = 2) with
      h | h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl fun w _ ↦ hsq_id w, ← Finset.sum_div, Finset.sum_add_distrib]
  have hsum1 : ∑ w : Fin (2 * m + 1), (G.degreeIn S w : ℝ) = 2 * (S.card : ℝ) := by
    rw [← Nat.cast_sum, sum_degreeIn_eq_vol G S, cycleGraph_odd_vol_eq hm S,
      Nat.cast_mul, Nat.cast_ofNat]
  have hsum2 : ∑ w : Fin (2 * m + 1), (if G.degreeIn S w = 2 then (2 : ℝ) else 0) =
      2 * (l : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum1, hsum2]
  field_simp [hs_ne]

/-- Two-step Cheeger constant of the odd cycle `C_{2m+1}` (`1 ≤ m`):
`h̃(C_{2m+1}) = (2m - 1) / (2m)`. -/
theorem twoStepCheegerConstant_cycleGraph_odd {m : ℕ} (hm : 1 ≤ m) :
    twoStepCheegerConstant (SimpleGraph.cycleGraph (2 * m + 1)) =
      (2 * (m : ℝ) - 1) / (2 * (m : ℝ)) := by
  let G := SimpleGraph.cycleGraph (2 * m + 1)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hcard : 2 ≤ Fintype.card (Fin (2 * m + 1)) := by
    rw [Fintype.card_fin]; omega
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS_mem, hS_eq⟩ := exists_halfVolumeSubsets_eq_twoStepCheegerConstant G hcard
    obtain ⟨hSne, hvol⟩ := (mem_halfVolumeSubsets G).mp hS_mem
    have hScard_le : S.card ≤ m := by
      rw [cycleGraph_odd_vol_eq hm S, cycleGraph_odd_vol_eq hm Finset.univ,
        Finset.card_univ, Fintype.card_fin] at hvol
      omega
    obtain ⟨hl_le, hexp⟩ := twoStepExpansion_cycleGraph_odd hm hSne hScard_le
    rw [← hS_eq, hexp]
    have hs_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hSne)
    have hs_le_m : (S.card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hScard_le
    have hl_real : ((Finset.univ.filter fun w ↦ G.degreeIn S w = 2).card : ℝ) ≤
        (S.card : ℝ) - 1 := by
      have : ((Finset.univ.filter fun w ↦ G.degreeIn S w = 2).card : ℝ) + 1 ≤ (S.card : ℝ) := by
        exact_mod_cast hl_le
      linarith
    have hstep1 : ((S.card : ℝ) +
        ((Finset.univ.filter fun w ↦ G.degreeIn S w = 2).card : ℝ)) / (2 * (S.card : ℝ)) ≤
        (2 * (S.card : ℝ) - 1) / (2 * (S.card : ℝ)) := by
      refine div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hstep2 : (2 * (S.card : ℝ) - 1) / (2 * (S.card : ℝ)) ≤
        (2 * (m : ℝ) - 1) / (2 * (m : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact hstep1.trans hstep2
  · let emb : Fin m ↪ Fin (2 * m + 1) :=
      ⟨fun i ↦ ⟨2 * i.val, by omega⟩, fun i j h ↦ by
        have hv := congrArg Fin.val h
        dsimp only at hv
        exact Fin.ext (by omega)⟩
    have hemb : ∀ x : Fin m, (emb x).val = 2 * x.val := fun _ ↦ rfl
    let T : Finset (Fin (2 * m + 1)) := Finset.univ.map emb
    have hcard_T : T.card = m := by simp [T]
    have hTne : T.Nonempty := Finset.card_pos.mp (by rw [hcard_T]; omega)
    have hvol : 2 * G.vol T ≤ G.vol Finset.univ := by
      rw [cycleGraph_odd_vol_eq hm T, cycleGraph_odd_vol_eq hm Finset.univ,
        hcard_T, Finset.card_univ, Fintype.card_fin]
      omega
    have hindep : ∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v := by
      intro u hu v hv hadj
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
      have hadj' := SimpleGraph.cycleGraph_adj'.mp hadj
      have hi_val := hemb i
      have hj_val := hemb j
      have hsub1 : ((emb i - emb j).val) ≠ 1 := by
        rcases le_or_gt j.val i.val with hji | hij
        · rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]
          omega
        · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]
          omega
      have hsub2 : ((emb j - emb i).val) ≠ 1 := by
        rcases le_or_gt i.val j.val with hij | hji
        · rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]
          omega
        · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]
          omega
      exact hadj'.elim hsub1 hsub2
    have hdegIn_T : ∀ w ∈ T, G.degreeIn T w = 0 := by
      intro w hw
      rw [SimpleGraph.degreeIn_def, SimpleGraph.neighborFinsetIn_def, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro u hu hadj
      exact hindep w hw u hu hadj
    let L : Finset (Fin (2 * m + 1)) := Finset.univ.filter fun w ↦ G.degreeIn T w = 2
    have hl_ge : m - 1 ≤ L.card := by
      have hsum_Tc : ∑ w ∈ Tᶜ, G.degreeIn T w = 2 * m := by
        have htot := sum_degreeIn_eq_vol G T
        rw [← Finset.sum_add_sum_compl T, Finset.sum_eq_zero hdegIn_T, zero_add,
          cycleGraph_odd_vol_eq hm T, hcard_T] at htot
        exact htot
      have hle_Tc : ∑ w ∈ Tᶜ, G.degreeIn T w ≤
          ∑ w ∈ Tᶜ, (1 + if G.degreeIn T w = 2 then 1 else 0) := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        have hd_le : G.degreeIn T w ≤ 2 := cycleGraph_odd_degreeIn_le_two hm T w
        interval_cases h : G.degreeIn T w <;> simp
      have hsum_rhs : ∑ w ∈ Tᶜ, (1 + if G.degreeIn T w = 2 then 1 else 0) =
          (m + 1) + L.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_compl, Fintype.card_fin,
          hcard_T, smul_eq_mul, mul_one]
        congr 1
        · omega
        · have hL_sub : L ⊆ Tᶜ := by
            intro w hw
            rw [Finset.mem_compl]
            intro hwT
            have hw2 : G.degreeIn T w = 2 := (Finset.mem_filter.mp hw).2
            rw [hdegIn_T w hwT] at hw2
            omega
          rw [← Finset.sum_filter,
            show Tᶜ.filter (fun w ↦ G.degreeIn T w = 2) = L by
              ext w; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨hL_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩),
                h⟩⟩,
            Finset.sum_const, smul_eq_mul, mul_one]
      omega
    obtain ⟨hl_le, hexp⟩ := twoStepExpansion_cycleGraph_odd hm hTne (by omega : T.card ≤ m)
    have hl_le' : L.card + 1 ≤ T.card := hl_le
    have hl_eq : L.card = m - 1 := by omega
    have hle := twoStepExpansion_le_twoStepCheegerConstant G hTne hvol
    rw [hexp, hcard_T] at hle
    change (((m : ℝ) + (L.card : ℝ)) / (2 * (m : ℝ))) ≤ twoStepCheegerConstant G at hle
    rw [hl_eq, Nat.cast_sub hm, Nat.cast_one] at hle
    have hval : ((m : ℝ) + ((m : ℝ) - 1)) / (2 * (m : ℝ)) =
        (2 * (m : ℝ) - 1) / (2 * (m : ℝ)) := by ring
    rwa [hval] at hle

end OddCycleExample

end Papers.arxiv_2606_08061
