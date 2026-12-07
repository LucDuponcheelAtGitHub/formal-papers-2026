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

public import Papers.arxiv_2606_08061.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Exact Two-Step Cheeger Constants of Small Non-Bipartite Graphs

This module formalizes the five non-Platonic small connected non-bipartite graphs and their exact
two-step Cheeger constants `h̃` together with explicit maximizing subsets:

1. **Diamond graph** (`SimpleGraph.diamondGraph` on `Fin 4`): `h̃ = 2 / 3`, attained on `{0, 3}`.
2. **Bull graph** (`bullGraph` on `Fin 5`): `h̃ = 17 / 24`, attained on `{1, 4}`.
3. **Wagner graph** (`wagnerGraph` on `Fin 8`, the `3`-regular Möbius ladder $M_8$):
   `h̃ = 7 / 9`, attained on `{0, 3, 5, 6}`.
4. **`(6, 3)`-lollipop graph** (`lollipopGraph63` on `Fin 9`): `h̃ = 3 / 4`, attained on `{1}`.
5. **Petersen graph** (`SimpleGraph.petersenGraph` on `Fin 5 × Bool`): `h̃ = 31 / 45`, attained
   on `petersenCyanSet`.

## Main declarations

- `Papers.arxiv_2606_08061.connected_diamondGraph`, `not_isBipartite_diamondGraph`,
  `twoStepExpansion_diamondGraph_cyan`, `twoStepCheegerConstant_diamondGraph`.
- `Papers.arxiv_2606_08061.bullGraph`, `connected_bullGraph`, `not_isBipartite_bullGraph`,
  `twoStepExpansion_bullGraph_cyan`, `twoStepCheegerConstant_bullGraph`.
- `Papers.arxiv_2606_08061.wagnerGraph`, `connected_wagnerGraph`,
  `isRegularOfDegree_wagnerGraph`, `not_isBipartite_wagnerGraph`,
  `twoStepExpansion_wagnerGraph_cyan`, `twoStepCheegerConstant_wagnerGraph`.
- `Papers.arxiv_2606_08061.lollipopGraph63`, `connected_lollipopGraph63`,
  `not_isBipartite_lollipopGraph63`, `twoStepExpansion_lollipopGraph63_cyan`,
  `twoStepCheegerConstant_lollipopGraph63`.
- `Papers.arxiv_2606_08061.petersenCyanSet`, `connected_petersenGraph`,
  `not_isBipartite_petersenGraph`, `twoStepExpansion_petersenGraph_cyan`,
  `twoStepCheegerConstant_petersenGraph`.

## Source correspondence

Corresponds to Table 1 (`\label{table}`, `Cheeger.tex:726-750`) and Figure 2 (`\label{fig:graphs}`,
`graphs_table.tex:1-166`) of `arXiv:2606.08061v2`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2606_08061

section Helpers

private lemma connected_of_parent {V : Type*} {G : SimpleGraph V} (r : V) (p : V → V)
    (d : V → ℕ) (h0 : ∀ x, d x = 0 → x = r)
    (hs : ∀ x, d x ≠ 0 → G.Adj x (p x) ∧ d (p x) < d x) :
    G.Connected := by
  have hr : ∀ n x, d x ≤ n → G.Reachable x r := fun n ↦ by
    induction n with
    | zero => intro x hx; rw [h0 x (Nat.eq_zero_of_le_zero hx)]
    | succ n ih =>
      intro x hx
      by_cases hdx : d x = 0
      · rw [h0 x hdx]
      · obtain ⟨hadj, hlt⟩ := hs x hdx
        exact hadj.reachable.trans (ih (p x) (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hx)))
  have : Nonempty V := ⟨r⟩
  exact SimpleGraph.Connected.mk fun u v ↦ (hr (d u) u le_rfl).trans (hr (d v) v le_rfl).symm

private lemma not_isBipartite_of_triangle {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ¬ G.IsBipartite := by
  rintro ⟨col⟩
  have h1 : (col a).val ≠ (col b).val := fun h ↦ col.valid hab (Fin.ext h)
  have h2 : (col b).val ≠ (col c).val := fun h ↦ col.valid hbc (Fin.ext h)
  have h3 : (col c).val ≠ (col a).val := fun h ↦ col.valid hca (Fin.ext h)
  have ha := (col a).is_lt; have hb := (col b).is_lt; have hc := (col c).is_lt
  omega

private lemma not_isBipartite_of_five_cycle {V : Type*} {G : SimpleGraph V}
    {v₀ v₁ v₂ v₃ v₄ : V} (h0 : G.Adj v₀ v₁) (h1 : G.Adj v₁ v₂) (h2 : G.Adj v₂ v₃)
    (h3 : G.Adj v₃ v₄) (h4 : G.Adj v₄ v₀) :
    ¬ G.IsBipartite := by
  rintro ⟨col⟩
  have c0 : (col v₀).val ≠ (col v₁).val := fun h ↦ col.valid h0 (Fin.ext h)
  have c1 : (col v₁).val ≠ (col v₂).val := fun h ↦ col.valid h1 (Fin.ext h)
  have c2 : (col v₂).val ≠ (col v₃).val := fun h ↦ col.valid h2 (Fin.ext h)
  have c3 : (col v₃).val ≠ (col v₄).val := fun h ↦ col.valid h3 (Fin.ext h)
  have c4 : (col v₄).val ≠ (col v₀).val := fun h ↦ col.valid h4 (Fin.ext h)
  have b0 := (col v₀).is_lt; have b1 := (col v₁).is_lt; have b2 := (col v₂).is_lt
  have b3 := (col v₃).is_lt; have b4 := (col v₄).is_lt
  omega

private def scaledTwoStepNum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : ℕ) (S : Finset V) : ℕ :=
  ∑ w : V, G.degreeIn S w ^ 2 * (L / G.degree w)

private lemma twoStepExpansion_eq_scaledTwoStepNum_div {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℕ} (hL : 0 < L)
    (hdiv : ∀ w : V, 0 < G.degree w ∧ G.degree w ∣ L) (S : Finset V) :
    twoStepExpansion G S = (scaledTwoStepNum G L S : ℝ) / ((G.vol S * L : ℕ) : ℝ) := by
  rw [twoStepExpansion_def, scaledTwoStepNum]
  have hsum : (∑ w : V, (G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ)) =
      ((∑ w : V, G.degreeIn S w ^ 2 * (L / G.degree w) : ℕ) : ℝ) / (L : ℝ) := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    obtain ⟨hd_pos, hd_dvd⟩ := hdiv w
    have hmul : G.degree w * (L / G.degree w) = L := Nat.mul_div_cancel' hd_dvd
    have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    have hmulR : (G.degree w : ℝ) * ((L / G.degree w : ℕ) : ℝ) = (L : ℝ) := by exact_mod_cast hmul
    rw [Nat.cast_mul, Nat.cast_pow, ← hmulR, mul_div_mul_right _ _ (by
      intro h0; rw [h0, mul_zero] at hmulR; exact hL_ne hmulR.symm)]
  rw [hsum, Nat.cast_mul]
  ring

private lemma twoStepExpansion_eq_of_scaledTwoStepNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℕ} (hL : 0 < L)
    (hdiv : ∀ w : V, 0 < G.degree w ∧ G.degree w ∣ L) {S : Finset V} (hS : S.Nonempty)
    {a b : ℕ} (hb : 0 < b)
    (heq : scaledTwoStepNum G L S * b = a * (G.vol S * L)) :
    twoStepExpansion G S = (a : ℝ) / (b : ℝ) := by
  rw [twoStepExpansion_eq_scaledTwoStepNum_div G hL hdiv S]
  have hvol : 0 < G.vol S := G.vol_pos_of_nonempty (fun w ↦ (hdiv w).1) hS
  have hden : ((G.vol S * L : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hvol hL).ne'
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [div_eq_div_iff hden hbR]
  exact_mod_cast heq

private lemma twoStepExpansion_le_of_scaledTwoStepNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℕ} (hL : 0 < L)
    (hdiv : ∀ w : V, 0 < G.degree w ∧ G.degree w ∣ L) {S : Finset V} (hS : S.Nonempty)
    {a b : ℕ} (hb : 0 < b)
    (hle : scaledTwoStepNum G L S * b ≤ a * (G.vol S * L)) :
    twoStepExpansion G S ≤ (a : ℝ) / (b : ℝ) := by
  rw [twoStepExpansion_eq_scaledTwoStepNum_div G hL hdiv S]
  have hvol : 0 < G.vol S := G.vol_pos_of_nonempty (fun w ↦ (hdiv w).1) hS
  have hden : (0 : ℝ) < ((G.vol S * L : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hvol hL)
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_div_iff₀ hden hbR]
  exact_mod_cast hle

private lemma twoStepCheegerConstant_eq_of_witness {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V)
    {S₀ : Finset V} {q : ℝ} (hS₀ : S₀ ∈ halfVolumeSubsets G)
    (heq : twoStepExpansion G S₀ = q)
    (hle : ∀ S ∈ halfVolumeSubsets G, twoStepExpansion G S ≤ q) :
    twoStepCheegerConstant G = q := by
  obtain ⟨S, hS, hmax⟩ := exists_halfVolumeSubsets_eq_twoStepCheegerConstant G hcard
  obtain ⟨hSne, hSvol⟩ := (mem_halfVolumeSubsets G).mp hS₀
  exact le_antisymm (hmax ▸ hle S hS)
    (heq ▸ twoStepExpansion_le_twoStepCheegerConstant G hSne hSvol)

private lemma degreeIn_eq_sum_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (w : V) :
    G.degreeIn S w = ∑ u ∈ G.neighborFinset w, (decide (u ∈ S)).toNat := by
  rw [G.degreeIn_def, G.neighborFinsetIn_eq_inter, ← Finset.filter_mem_eq_inter,
    Finset.card_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ∈ S <;> simp [hu]

end Helpers

/-! ### 1. Diamond Graph (`Fin 4`, `h̃ = 2 / 3`) -/

section DiamondGraph

/-- `SimpleGraph.diamondGraph` is connected. -/
theorem connected_diamondGraph : SimpleGraph.diamondGraph.Connected :=
  connected_of_parent 1 (fun _ ↦ 1) (fun x ↦ if x = 1 then 0 else 1) (by decide) (by decide)

/-- `SimpleGraph.diamondGraph` is not bipartite. -/
theorem not_isBipartite_diamondGraph : ¬ SimpleGraph.diamondGraph.IsBipartite := by
  rw [← chromaticNumber_le_two_iff_isBipartite, chromaticNumber_diamondGraph]; norm_num

private lemma diamondGraph_deg_dvd_six :
    ∀ w : Fin 4, 0 < SimpleGraph.diamondGraph.degree w ∧ SimpleGraph.diamondGraph.degree w ∣ 6 := by
  decide

/-- On `SimpleGraph.diamondGraph`, the non-adjacent degree-`2` pair `{0, 3}` has two-step
expansion `2 / 3`. -/
theorem twoStepExpansion_diamondGraph_cyan :
    twoStepExpansion SimpleGraph.diamondGraph {0, 3} = 2 / 3 :=
  twoStepExpansion_eq_of_scaledTwoStepNum SimpleGraph.diamondGraph (by decide)
    diamondGraph_deg_dvd_six (Finset.insert_nonempty _ _) (a := 2) (b := 3) (by decide) (by decide)

/-- Exact two-step Cheeger constant `h̃ = 2 / 3` of `SimpleGraph.diamondGraph`. -/
theorem twoStepCheegerConstant_diamondGraph :
    twoStepCheegerConstant SimpleGraph.diamondGraph = 2 / 3 := by
  have hmem : ({0, 3} : Finset (Fin 4)) ∈ halfVolumeSubsets SimpleGraph.diamondGraph :=
    (mem_halfVolumeSubsets _).mpr ⟨Finset.insert_nonempty _ _, by decide⟩
  have hub : ∀ S : Finset (Fin 4), S ∈ halfVolumeSubsets SimpleGraph.diamondGraph →
      scaledTwoStepNum SimpleGraph.diamondGraph 6 S * 3 ≤
        2 * (SimpleGraph.diamondGraph.vol S * 6) := by
    rw [halfVolumeSubsets_def]; decide
  refine twoStepCheegerConstant_eq_of_witness SimpleGraph.diamondGraph (by decide) hmem
    twoStepExpansion_diamondGraph_cyan fun S hS ↦ ?_
  exact twoStepExpansion_le_of_scaledTwoStepNum SimpleGraph.diamondGraph (by decide)
    diamondGraph_deg_dvd_six ((mem_halfVolumeSubsets _).mp hS).1 (a := 2) (b := 3) (by decide)
    (hub S hS)

/-- Strict inequality `1 / 2 < h̃` for `SimpleGraph.diamondGraph`. -/
theorem one_half_lt_twoStepCheegerConstant_diamondGraph :
    (1 / 2 : ℝ) < twoStepCheegerConstant SimpleGraph.diamondGraph := by
  rw [twoStepCheegerConstant_diamondGraph]; norm_num

end DiamondGraph

/-! ### 2. Bull Graph (`Fin 5`, `h̃ = 17 / 24`) -/

section BullGraph

/-- The bull graph on `Fin 5` with edges `{0, 1}`, `{1, 2}`, `{1, 3}`, `{2, 3}`, and `{3, 4}`. -/
def bullGraph : SimpleGraph (Fin 5) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 3) ∨
    s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 4)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

/-- Decidable adjacency instance for `bullGraph`. -/
instance instDecidableRelBullGraphAdj : DecidableRel bullGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨
    s(u, v) = s(1, 3) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 4)))

/-- Definitional characterization of adjacency in `bullGraph`. -/
theorem bullGraph_def (u v : Fin 5) :
    bullGraph.Adj u v = (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 3) ∨
      s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 4)) := by rfl

/-- Adjacency characterization of `bullGraph`. -/
@[simp, grind =]
theorem bullGraph_adj (u v : Fin 5) :
    bullGraph.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 3) ∨
      s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 4) := by rfl

/-- `bullGraph` is connected. -/
theorem connected_bullGraph : bullGraph.Connected :=
  connected_of_parent 1 (fun x ↦ if x = 4 then 3 else 1)
    (fun x ↦ if x = 1 then 0 else if x = 4 then 2 else 1) (by decide) (by decide)

/-- `bullGraph` is not bipartite (contains the triangle `{1, 2, 3}`). -/
theorem not_isBipartite_bullGraph : ¬ bullGraph.IsBipartite :=
  not_isBipartite_of_triangle (a := (1 : Fin 5)) (b := 2) (c := 3)
    (by decide) (by decide) (by decide)

private lemma bullGraph_deg_dvd_six :
    ∀ w : Fin 5, 0 < bullGraph.degree w ∧ bullGraph.degree w ∣ 6 := by decide

/-- On `bullGraph`, the vertex subset `{1, 4}` has two-step expansion `17 / 24`. -/
theorem twoStepExpansion_bullGraph_cyan :
    twoStepExpansion bullGraph {1, 4} = 17 / 24 :=
  twoStepExpansion_eq_of_scaledTwoStepNum bullGraph (by decide) bullGraph_deg_dvd_six
    (Finset.insert_nonempty _ _) (a := 17) (b := 24) (by decide) (by decide)

/-- Exact two-step Cheeger constant `h̃ = 17 / 24` of `bullGraph`. -/
theorem twoStepCheegerConstant_bullGraph :
    twoStepCheegerConstant bullGraph = 17 / 24 := by
  have hmem : ({1, 4} : Finset (Fin 5)) ∈ halfVolumeSubsets bullGraph :=
    (mem_halfVolumeSubsets _).mpr ⟨Finset.insert_nonempty _ _, by decide⟩
  have hub : ∀ S : Finset (Fin 5), S ∈ halfVolumeSubsets bullGraph →
      scaledTwoStepNum bullGraph 6 S * 24 ≤ 17 * (bullGraph.vol S * 6) := by
    rw [halfVolumeSubsets_def]; decide
  refine twoStepCheegerConstant_eq_of_witness bullGraph (by decide) hmem
    twoStepExpansion_bullGraph_cyan fun S hS ↦ ?_
  exact twoStepExpansion_le_of_scaledTwoStepNum bullGraph (by decide) bullGraph_deg_dvd_six
    ((mem_halfVolumeSubsets _).mp hS).1 (a := 17) (b := 24) (by decide) (hub S hS)

/-- Strict inequality `1 / 2 < h̃` for `bullGraph`. -/
theorem one_half_lt_twoStepCheegerConstant_bullGraph :
    (1 / 2 : ℝ) < twoStepCheegerConstant bullGraph := by
  rw [twoStepCheegerConstant_bullGraph]; norm_num

end BullGraph

/-! ### 3. Wagner Graph (`Fin 8`, `h̃ = 7 / 9`) -/

section WagnerGraph

/-- The Wagner graph ($3$-regular Möbius ladder $M_8$) on `Fin 8`, consisting of the $8$-cycle
`v = u + 1 ∨ u = v + 1` together with the four main diagonals `v = u + 4 ∨ u = v + 4`. -/
def wagnerGraph : SimpleGraph (Fin 8) where
  Adj u v := v = u + 1 ∨ u = v + 1 ∨ v = u + 4 ∨ u = v + 4
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

/-- Decidable adjacency instance for `wagnerGraph`. -/
instance instDecidableRelWagnerGraphAdj : DecidableRel wagnerGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v = u + 1 ∨ u = v + 1 ∨ v = u + 4 ∨ u = v + 4))

/-- Definitional characterization of adjacency in `wagnerGraph`. -/
theorem wagnerGraph_def (u v : Fin 8) :
    wagnerGraph.Adj u v = (v = u + 1 ∨ u = v + 1 ∨ v = u + 4 ∨ u = v + 4) := by rfl

/-- Adjacency characterization of `wagnerGraph`. -/
@[simp, grind =]
theorem wagnerGraph_adj (u v : Fin 8) :
    wagnerGraph.Adj u v ↔ v = u + 1 ∨ u = v + 1 ∨ v = u + 4 ∨ u = v + 4 := by rfl

/-- Maximizing `4`-vertex subset `{0, 3, 5, 6}` of `wagnerGraph`. -/
def wagnerCyanSet : Finset (Fin 8) := {0, 3, 5, 6}

/-- Definitional expansion of `wagnerCyanSet`. -/
theorem wagnerCyanSet_def : wagnerCyanSet = ({0, 3, 5, 6} : Finset (Fin 8)) := by rfl

/-- Membership characterization of `wagnerCyanSet`. -/
@[simp, grind =]
theorem mem_wagnerCyanSet (v : Fin 8) :
    v ∈ wagnerCyanSet ↔ v = 0 ∨ v = 3 ∨ v = 5 ∨ v = 6 := by simp [wagnerCyanSet_def]

/-- `wagnerGraph` is connected. -/
theorem connected_wagnerGraph : wagnerGraph.Connected :=
  connected_of_parent 0 (fun x ↦ x - 1) (fun x ↦ x.val) (fun _ hx ↦ Fin.ext hx) (by decide)

/-- `wagnerGraph` is `3`-regular. -/
theorem isRegularOfDegree_wagnerGraph : wagnerGraph.IsRegularOfDegree 3 :=
  show ∀ v : Fin 8, wagnerGraph.degree v = 3 by decide

/-- `wagnerGraph` is not bipartite (contains the `5`-cycle `0 - 1 - 2 - 3 - 7 - 0`). -/
theorem not_isBipartite_wagnerGraph : ¬ wagnerGraph.IsBipartite :=
  not_isBipartite_of_five_cycle (v₀ := (0 : Fin 8)) (v₁ := 1) (v₂ := 2) (v₃ := 3) (v₄ := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma wagnerGraph_deg_dvd_three :
    ∀ w : Fin 8, 0 < wagnerGraph.degree w ∧ wagnerGraph.degree w ∣ 3 := by decide

/-- On `wagnerGraph`, the subset `{0, 3, 5, 6}` has two-step expansion `7 / 9`. -/
theorem twoStepExpansion_wagnerGraph_cyan :
    twoStepExpansion wagnerGraph {0, 3, 5, 6} = 7 / 9 :=
  twoStepExpansion_eq_of_scaledTwoStepNum wagnerGraph (by decide) wagnerGraph_deg_dvd_three
    (Finset.insert_nonempty _ _) (a := 7) (b := 9) (by decide) (by decide)

private def wagnerSumSq (x0 x1 x2 x3 x4 x5 x6 x7 : ℕ) : ℕ :=
  (x1 + x4 + x7) ^ 2 + (x0 + x2 + x5) ^ 2 + (x1 + x3 + x6) ^ 2 + (x2 + x4 + x7) ^ 2 +
    (x0 + x3 + x5) ^ 2 + (x1 + x4 + x6) ^ 2 + (x2 + x5 + x7) ^ 2 + (x0 + x3 + x6) ^ 2

private lemma wagner_bool_upper_with_zero :
    ∀ b1 b2 b3 b4 b5 b6 b7 : Bool,
      1 + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat + b7.toNat ≤ 4 →
      wagnerSumSq 1 b1.toNat b2.toNat b3.toNat b4.toNat b5.toNat b6.toNat b7.toNat * 9 ≤
        7 * ((1 + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat + b7.toNat) *
          9) := by decide

private lemma wagner_bool_upper_without_zero :
    ∀ b1 b2 b3 b4 b5 b6 b7 : Bool,
      1 ≤ b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat + b7.toNat →
      b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat + b7.toNat ≤ 4 →
      wagnerSumSq 0 b1.toNat b2.toNat b3.toNat b4.toNat b5.toNat b6.toNat b7.toNat * 9 ≤
        7 * ((b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat + b7.toNat) *
          9) := by decide

/-- Exact two-step Cheeger constant `h̃ = 7 / 9` of `wagnerGraph`. -/
theorem twoStepCheegerConstant_wagnerGraph :
    twoStepCheegerConstant wagnerGraph = 7 / 9 := by
  have hmem : ({0, 3, 5, 6} : Finset (Fin 8)) ∈ halfVolumeSubsets wagnerGraph :=
    (mem_halfVolumeSubsets _).mpr ⟨Finset.insert_nonempty _ _, by decide⟩
  have hvol_univ : wagnerGraph.vol Finset.univ = 24 := by decide
  refine twoStepCheegerConstant_eq_of_witness wagnerGraph (by decide) hmem
    twoStepExpansion_wagnerGraph_cyan fun S hS ↦ ?_
  obtain ⟨hSne, hSvol⟩ := (mem_halfVolumeSubsets _).mp hS
  have hvol_eq : wagnerGraph.vol S = 3 * S.card := by
    rw [wagnerGraph.vol_def]; simp_rw [isRegularOfDegree_wagnerGraph _]
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have hcard4 : S.card ≤ 4 := by omega
  have hcard_bits : S.card =
      (decide ((0 : Fin 8) ∈ S)).toNat + (decide ((1 : Fin 8) ∈ S)).toNat +
      (decide ((2 : Fin 8) ∈ S)).toNat + (decide ((3 : Fin 8) ∈ S)).toNat +
      (decide ((4 : Fin 8) ∈ S)).toNat + (decide ((5 : Fin 8) ∈ S)).toNat +
      (decide ((6 : Fin 8) ∈ S)).toNat + (decide ((7 : Fin 8) ∈ S)).toNat := by
    have hf : Finset.univ.filter (· ∈ S) = S := by ext v; simp
    conv_lhs => rw [← hf, Finset.card_filter, Fin.sum_univ_eight]
    have hto : ∀ v : Fin 8, (if v ∈ S then 1 else 0) = (decide (v ∈ S)).toNat := fun v ↦ by
      by_cases hv : v ∈ S <;> simp [hv]
    simp_rw [hto]
  have hnum_bits : scaledTwoStepNum wagnerGraph 3 S =
      wagnerSumSq (decide ((0 : Fin 8) ∈ S)).toNat (decide ((1 : Fin 8) ∈ S)).toNat
        (decide ((2 : Fin 8) ∈ S)).toNat (decide ((3 : Fin 8) ∈ S)).toNat
        (decide ((4 : Fin 8) ∈ S)).toNat (decide ((5 : Fin 8) ∈ S)).toNat
        (decide ((6 : Fin 8) ∈ S)).toNat (decide ((7 : Fin 8) ∈ S)).toNat := by
    have hdiv3 : ∀ w : Fin 8, 3 / wagnerGraph.degree w = 1 := by decide
    have hn : wagnerGraph.neighborFinset 0 = {1, 4, 7} ∧
        wagnerGraph.neighborFinset 1 = {0, 2, 5} ∧ wagnerGraph.neighborFinset 2 = {1, 3, 6} ∧
        wagnerGraph.neighborFinset 3 = {2, 4, 7} ∧ wagnerGraph.neighborFinset 4 = {0, 3, 5} ∧
        wagnerGraph.neighborFinset 5 = {1, 4, 6} ∧ wagnerGraph.neighborFinset 6 = {2, 5, 7} ∧
        wagnerGraph.neighborFinset 7 = {0, 3, 6} := by decide
    rw [scaledTwoStepNum, Fin.sum_univ_eight]
    simp_rw [hdiv3 _, mul_one, degreeIn_eq_sum_neighborFinset]
    rw [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1,
      hn.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2, wagnerSumSq]
    simp [add_assoc]
  refine twoStepExpansion_le_of_scaledTwoStepNum wagnerGraph (by decide) wagnerGraph_deg_dvd_three
    hSne (a := 7) (b := 9) (by decide) ?_
  rw [hnum_bits, hvol_eq, show 3 * S.card * 3 = S.card * 9 by ring, hcard_bits]
  by_cases h0 : (0 : Fin 8) ∈ S
  · simp only [h0, decide_true, Bool.toNat_true] at hcard_bits ⊢
    exact wagner_bool_upper_with_zero _ _ _ _ _ _ _ (by omega)
  · simp only [h0, decide_false, Bool.toNat_false, zero_add] at hcard_bits ⊢
    exact wagner_bool_upper_without_zero _ _ _ _ _ _ _ (by omega) (by omega)

/-- Strict inequality `1 / 2 < h̃` for `wagnerGraph`. -/
theorem one_half_lt_twoStepCheegerConstant_wagnerGraph :
    (1 / 2 : ℝ) < twoStepCheegerConstant wagnerGraph := by
  rw [twoStepCheegerConstant_wagnerGraph]; norm_num

end WagnerGraph

/-! ### 4. `(6, 3)`-Lollipop Graph (`Fin 9`, `h̃ = 3 / 4`) -/

section LollipopGraph63

/-- The `(6, 3)`-lollipop graph on `Fin 9`: path `0 - 1 - 2 - 3` joined at vertex `3` to the
complete graph $K_6$ on `{3, 4, 5, 6, 7, 8}`. -/
def lollipopGraph63 : SimpleGraph (Fin 9) where
  Adj u v := u ≠ v ∧ (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
    (3 ≤ u.val ∧ 3 ≤ v.val))
  symm := ⟨fun u v ⟨hne, h⟩ ↦ ⟨hne.symm, by rw [Sym2.eq_swap]; tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `lollipopGraph63`. -/
instance instDecidableRelLollipopGraph63Adj : DecidableRel lollipopGraph63.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨
    s(u, v) = s(2, 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val))))

/-- Definitional characterization of adjacency in `lollipopGraph63`. -/
theorem lollipopGraph63_def (u v : Fin 9) :
    lollipopGraph63.Adj u v = (u ≠ v ∧ (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨
      s(u, v) = s(2, 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val))) := by rfl

/-- Adjacency characterization of `lollipopGraph63`. -/
@[simp, grind =]
theorem lollipopGraph63_adj (u v : Fin 9) :
    lollipopGraph63.Adj u v ↔ u ≠ v ∧ (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨
      s(u, v) = s(2, 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val)) := by rfl

/-- `lollipopGraph63` is connected. -/
theorem connected_lollipopGraph63 : lollipopGraph63.Connected :=
  connected_of_parent 3 (fun x ↦ if h : x.val < 3 then ⟨x.val + 1, by omega⟩ else 3)
    (fun x ↦ if x = 3 then 0 else if x.val < 3 then 3 - x.val else 1) (by decide) (by decide)

/-- `lollipopGraph63` is not bipartite (contains the triangle `{3, 4, 5}`). -/
theorem not_isBipartite_lollipopGraph63 : ¬ lollipopGraph63.IsBipartite :=
  not_isBipartite_of_triangle (a := (3 : Fin 9)) (b := 4) (c := 5)
    (by decide) (by decide) (by decide)

private lemma lollipopGraph63_deg_dvd_thirty :
    ∀ w : Fin 9, 0 < lollipopGraph63.degree w ∧ lollipopGraph63.degree w ∣ 30 := by decide

/-- On `lollipopGraph63`, the singleton `{1}` has two-step expansion `3 / 4`. -/
theorem twoStepExpansion_lollipopGraph63_cyan :
    twoStepExpansion lollipopGraph63 {1} = 3 / 4 :=
  twoStepExpansion_eq_of_scaledTwoStepNum lollipopGraph63 (by decide)
    lollipopGraph63_deg_dvd_thirty (Finset.singleton_nonempty _) (a := 3) (b := 4)
    (by decide) (by decide)

private def lollipopVolFormula (b0 b1 b2 b3 r : ℕ) : ℕ :=
  b0 + 2 * b1 + 2 * b2 + 6 * b3 + 5 * r

private def lollipopNumFormula (b0 b1 b2 b3 r : ℕ) : ℕ :=
  b1 ^ 2 * 30 + (b0 + b2) ^ 2 * 15 + (b1 + b3) ^ 2 * 15 + (b2 + r) ^ 2 * 5 +
    r * ((b3 + (r - 1)) ^ 2 * 6) + (5 - r) * ((b3 + r) ^ 2 * 6)

private lemma lollipop_tail_sym_identity :
    ∀ b3 x4 x5 x6 x7 x8 : Bool,
      let r := x4.toNat + x5.toNat + x6.toNat + x7.toNat + x8.toNat
      (b3.toNat + (x5.toNat + (x6.toNat + (x7.toNat + x8.toNat)))) ^ 2 * 6 +
      (b3.toNat + (x4.toNat + (x6.toNat + (x7.toNat + x8.toNat)))) ^ 2 * 6 +
      (b3.toNat + (x4.toNat + (x5.toNat + (x7.toNat + x8.toNat)))) ^ 2 * 6 +
      (b3.toNat + (x4.toNat + (x5.toNat + (x6.toNat + x8.toNat)))) ^ 2 * 6 +
      (b3.toNat + (x4.toNat + (x5.toNat + (x6.toNat + x7.toNat)))) ^ 2 * 6 =
      r * ((b3.toNat + (r - 1)) ^ 2 * 6) + (5 - r) * ((b3.toNat + r) ^ 2 * 6) := by decide

private lemma lollipop_reduced_upper :
    ∀ x0 x1 x2 x3 : Bool, ∀ r : Fin 6,
      1 ≤ lollipopVolFormula x0.toNat x1.toNat x2.toNat x3.toNat r.val →
      2 * lollipopVolFormula x0.toNat x1.toNat x2.toNat x3.toNat r.val ≤ 36 →
      lollipopNumFormula x0.toNat x1.toNat x2.toNat x3.toNat r.val * 4 ≤
        3 * (lollipopVolFormula x0.toNat x1.toNat x2.toNat x3.toNat r.val * 30) := by
  decide

private lemma sum_fin9 (f : Fin 9 → ℕ) :
    (∑ v : Fin 9, f v) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp [Fin.sum_univ_succ]; ring

/-- Exact two-step Cheeger constant `h̃ = 3 / 4` of `lollipopGraph63`. -/
theorem twoStepCheegerConstant_lollipopGraph63 :
    twoStepCheegerConstant lollipopGraph63 = 3 / 4 := by
  have hmem : ({1} : Finset (Fin 9)) ∈ halfVolumeSubsets lollipopGraph63 :=
    (mem_halfVolumeSubsets _).mpr ⟨Finset.singleton_nonempty _, by decide⟩
  have hvol_univ : lollipopGraph63.vol Finset.univ = 36 := by decide
  refine twoStepCheegerConstant_eq_of_witness lollipopGraph63 (by decide) hmem
    twoStepExpansion_lollipopGraph63_cyan fun S hS ↦ ?_
  obtain ⟨hSne, hSvol⟩ := (mem_halfVolumeSubsets _).mp hS
  have hvol_pos : 1 ≤ lollipopGraph63.vol S :=
    lollipopGraph63.vol_pos_of_nonempty (fun w ↦ (lollipopGraph63_deg_dvd_thirty w).1) hSne
  let r := (decide ((4 : Fin 9) ∈ S)).toNat + (decide ((5 : Fin 9) ∈ S)).toNat +
    (decide ((6 : Fin 9) ∈ S)).toNat + (decide ((7 : Fin 9) ∈ S)).toNat +
    (decide ((8 : Fin 9) ∈ S)).toNat
  have hr_lt : r < 6 := by
    have hle : ∀ b : Bool, b.toNat ≤ 1 := by decide
    have := hle (decide ((4 : Fin 9) ∈ S)); have := hle (decide ((5 : Fin 9) ∈ S))
    have := hle (decide ((6 : Fin 9) ∈ S)); have := hle (decide ((7 : Fin 9) ∈ S))
    have := hle (decide ((8 : Fin 9) ∈ S)); dsimp [r]; omega
  have hvol_eq : lollipopGraph63.vol S =
      lollipopVolFormula (decide ((0 : Fin 9) ∈ S)).toNat (decide ((1 : Fin 9) ∈ S)).toNat
        (decide ((2 : Fin 9) ∈ S)).toNat (decide ((3 : Fin 9) ∈ S)).toNat r := by
    have hf : Finset.univ.filter (· ∈ S) = S := by ext v; simp
    have hd : lollipopGraph63.degree 0 = 1 ∧ lollipopGraph63.degree 1 = 2 ∧
        lollipopGraph63.degree 2 = 2 ∧ lollipopGraph63.degree 3 = 6 ∧
        lollipopGraph63.degree 4 = 5 ∧ lollipopGraph63.degree 5 = 5 ∧
        lollipopGraph63.degree 6 = 5 ∧ lollipopGraph63.degree 7 = 5 ∧
        lollipopGraph63.degree 8 = 5 := by decide
    have hite : ∀ (v : Fin 9) (d : ℕ), (if v ∈ S then d else 0) = d * (decide (v ∈ S)).toNat :=
      fun v d ↦ by by_cases hv : v ∈ S <;> simp [hv]
    conv_lhs => rw [lollipopGraph63.vol_def, ← hf, Finset.sum_filter, sum_fin9]
    rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1,
      hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2]
    simp_rw [hite]; dsimp [lollipopVolFormula, r]; ring
  have hnum_eq : scaledTwoStepNum lollipopGraph63 30 S =
      lollipopNumFormula (decide ((0 : Fin 9) ∈ S)).toNat (decide ((1 : Fin 9) ∈ S)).toNat
        (decide ((2 : Fin 9) ∈ S)).toNat (decide ((3 : Fin 9) ∈ S)).toNat r := by
    have hq : 30 / lollipopGraph63.degree 0 = 30 ∧ 30 / lollipopGraph63.degree 1 = 15 ∧
        30 / lollipopGraph63.degree 2 = 15 ∧ 30 / lollipopGraph63.degree 3 = 5 ∧
        30 / lollipopGraph63.degree 4 = 6 ∧ 30 / lollipopGraph63.degree 5 = 6 ∧
        30 / lollipopGraph63.degree 6 = 6 ∧ 30 / lollipopGraph63.degree 7 = 6 ∧
        30 / lollipopGraph63.degree 8 = 6 := by decide
    have hn : lollipopGraph63.neighborFinset 0 = {1} ∧
        lollipopGraph63.neighborFinset 1 = {0, 2} ∧ lollipopGraph63.neighborFinset 2 = {1, 3} ∧
        lollipopGraph63.neighborFinset 3 = {2, 4, 5, 6, 7, 8} ∧
        lollipopGraph63.neighborFinset 4 = {3, 5, 6, 7, 8} ∧
        lollipopGraph63.neighborFinset 5 = {3, 4, 6, 7, 8} ∧
        lollipopGraph63.neighborFinset 6 = {3, 4, 5, 7, 8} ∧
        lollipopGraph63.neighborFinset 7 = {3, 4, 5, 6, 8} ∧
        lollipopGraph63.neighborFinset 8 = {3, 4, 5, 6, 7} := by decide
    rw [scaledTwoStepNum, sum_fin9, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1,
      hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2]
    simp_rw [degreeIn_eq_sum_neighborFinset]
    rw [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1,
      hn.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton]
    have htail := lollipop_tail_sym_identity (decide ((3 : Fin 9) ∈ S))
      (decide ((4 : Fin 9) ∈ S)) (decide ((5 : Fin 9) ∈ S)) (decide ((6 : Fin 9) ∈ S))
      (decide ((7 : Fin 9) ∈ S)) (decide ((8 : Fin 9) ∈ S))
    dsimp [lollipopNumFormula, r] at htail ⊢
    rw [show (decide ((2 : Fin 9) ∈ S)).toNat +
        ((decide ((4 : Fin 9) ∈ S)).toNat + ((decide ((5 : Fin 9) ∈ S)).toNat +
        ((decide ((6 : Fin 9) ∈ S)).toNat + ((decide ((7 : Fin 9) ∈ S)).toNat +
        (decide ((8 : Fin 9) ∈ S)).toNat)))) =
        (decide ((2 : Fin 9) ∈ S)).toNat +
        ((decide ((4 : Fin 9) ∈ S)).toNat + (decide ((5 : Fin 9) ∈ S)).toNat +
        (decide ((6 : Fin 9) ∈ S)).toNat + (decide ((7 : Fin 9) ∈ S)).toNat +
        (decide ((8 : Fin 9) ∈ S)).toNat) by ring]
    omega
  refine twoStepExpansion_le_of_scaledTwoStepNum lollipopGraph63 (by decide)
    lollipopGraph63_deg_dvd_thirty hSne (a := 3) (b := 4) (by decide) ?_
  rw [hnum_eq, hvol_eq]
  exact lollipop_reduced_upper _ _ _ _ ⟨r, hr_lt⟩ (by dsimp; omega) (by dsimp; omega)

/-- Strict inequality `1 / 2 < h̃` for `lollipopGraph63`. -/
theorem one_half_lt_twoStepCheegerConstant_lollipopGraph63 :
    (1 / 2 : ℝ) < twoStepCheegerConstant lollipopGraph63 := by
  rw [twoStepCheegerConstant_lollipopGraph63]; norm_num

end LollipopGraph63

/-! ### 5. Petersen Graph (`Fin 5 × Bool`, `h̃ = 31 / 45`) -/

section PetersenGraph

/-- Maximizing `5`-vertex subset `{(1, false), (4, false), (2, true), (3, true), (4, true)}` of
`SimpleGraph.petersenGraph`. -/
def petersenCyanSet : Finset (Fin 5 × Bool) :=
  {(1, false), (4, false), (2, true), (3, true), (4, true)}

/-- Definitional expansion of `petersenCyanSet`. -/
theorem petersenCyanSet_def :
    petersenCyanSet =
      ({(1, false), (4, false), (2, true), (3, true), (4, true)} : Finset (Fin 5 × Bool)) := by
  rfl

/-- Membership characterization of `petersenCyanSet`. -/
@[simp, grind =]
theorem mem_petersenCyanSet (x : Fin 5 × Bool) :
    x ∈ petersenCyanSet ↔
      x = (1, false) ∨ x = (4, false) ∨ x = (2, true) ∨ x = (3, true) ∨ x = (4, true) := by
  simp [petersenCyanSet_def]

/-- `SimpleGraph.petersenGraph` is connected. -/
theorem connected_petersenGraph : SimpleGraph.petersenGraph.Connected :=
  connected_of_parent (0, false)
    (fun x ↦ if x.2 then (x.1, false)
      else if x.1 = 1 ∨ x.1 = 2 then (x.1 - 1, false) else (x.1 + 1, false))
    (fun x ↦ (if x.1 = 0 then 0 else if x.1 = 1 ∨ x.1 = 4 then 1 else 2) +
      (if x.2 then 1 else 0))
    (by decide) (by decide)

/-- `SimpleGraph.petersenGraph` is not bipartite (contains the outer `5`-cycle on `(i, false)`). -/
theorem not_isBipartite_petersenGraph : ¬ SimpleGraph.petersenGraph.IsBipartite :=
  not_isBipartite_of_five_cycle
    (v₀ := ((0 : Fin 5), false)) (v₁ := (1, false)) (v₂ := (2, false))
    (v₃ := (3, false)) (v₄ := (4, false))
    (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma petersenGraph_deg_dvd_three :
    ∀ w : Fin 5 × Bool,
      0 < SimpleGraph.petersenGraph.degree w ∧ SimpleGraph.petersenGraph.degree w ∣ 3 := fun w ↦ by
  rw [SimpleGraph.isRegularOfDegree_petersenGraph w]; exact ⟨by decide, dvd_rfl⟩

/-- On `SimpleGraph.petersenGraph`, `petersenCyanSet` has two-step expansion `31 / 45`. -/
theorem twoStepExpansion_petersenGraph_cyan :
    twoStepExpansion SimpleGraph.petersenGraph petersenCyanSet = 31 / 45 :=
  twoStepExpansion_eq_of_scaledTwoStepNum SimpleGraph.petersenGraph (by decide)
    petersenGraph_deg_dvd_three (by rw [petersenCyanSet_def]; exact Finset.insert_nonempty _ _)
    (a := 31) (b := 45) (by decide) (by decide)

private lemma petersen_srg_pair_identity :
    ∀ p : (Fin 5 × Bool) × (Fin 5 × Bool),
      (SimpleGraph.petersenGraph.neighborFinset p.1 ∩
          SimpleGraph.petersenGraph.neighborFinset p.2).card +
        (if SimpleGraph.petersenGraph.Adj p.1 p.2 then 1 else 0) =
      1 + (if p.1 = p.2 then 2 else 0) := by decide

private lemma sum_degreeIn_sq_eq_sum_common_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (∑ w : V, G.degreeIn S w ^ 2) =
      ∑ u ∈ S, ∑ v ∈ S, (G.neighborFinset u ∩ G.neighborFinset v).card := by
  have hdeg : ∀ w : V, G.degreeIn S w = ∑ u ∈ S, if G.Adj w u then 1 else 0 := fun w ↦ by
    rw [G.degreeIn_def, G.neighborFinsetIn_def, Finset.card_filter]
  simp_rw [hdeg, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hinter : (G.neighborFinset u ∩ G.neighborFinset v) =
      Finset.univ.filter (fun w : V ↦ G.Adj w u ∧ G.Adj w v) := by
    ext w; simp [G.mem_neighborFinset, G.adj_comm]
  rw [hinter, Finset.card_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases h1 : G.Adj w u <;> by_cases h2 : G.Adj w v <;> simp [h1, h2]

private def outerAdjCount (A : Finset (Fin 5)) : ℕ :=
  ∑ i ∈ A, ∑ j ∈ A, if j = i + 1 ∨ i = j + 1 then 1 else 0

private def innerAdjCount (B : Finset (Fin 5)) : ℕ :=
  ∑ i ∈ B, ∑ j ∈ B, if j = i + 2 ∨ i = j + 2 then 1 else 0

private lemma outer_four_ge_six : ∀ A : Finset (Fin 5), 4 ≤ A.card → 6 ≤ outerAdjCount A := by
  decide

private lemma inner_four_ge_six : ∀ B : Finset (Fin 5), 4 ≤ B.card → 6 ≤ innerAdjCount B := by
  decide

private lemma outer_three_dichotomy :
    ∀ A : Finset (Fin 5), A.card = 3 →
      2 ≤ outerAdjCount A ∧ (4 ≤ outerAdjCount A ∨ 2 ≤ innerAdjCount Aᶜ) := by decide

private lemma inner_three_dichotomy :
    ∀ B : Finset (Fin 5), B.card = 3 →
      2 ≤ innerAdjCount B ∧ (4 ≤ innerAdjCount B ∨ 2 ≤ outerAdjCount Bᶜ) := by decide

private lemma inter_pos_of_card_three_two {A B : Finset (Fin 5)}
    (hA : A.card = 3) (hB : B.card = 2) (hne : B ≠ Aᶜ) : 1 ≤ (A ∩ B).card := by
  have hnot_sub : ¬ B ⊆ Aᶜ := fun hsub ↦ hne (Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_compl, Fintype.card_fin, hA, hB]))
  obtain ⟨x, hxB, hxnot⟩ := Finset.not_subset.mp hnot_sub
  exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨Finset.notMem_compl.mp hxnot, hxB⟩⟩

private lemma sum_petersen_subset (S : Finset (Fin 5 × Bool)) (g : Fin 5 × Bool → ℕ) :
    (∑ u ∈ S, g u) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ (i, false) ∈ S), g (i, false)) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ (i, true) ∈ S), g (i, true) := by
  have hf : Finset.univ.filter (· ∈ S) = S := by ext u; simp
  conv_lhs => rw [← hf, Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool, Finset.sum_add_distrib]
  rw [Finset.sum_filter, Finset.sum_filter, add_comm]

private lemma petersen_ordered_adj_ge_four_of_card_five (S : Finset (Fin 5 × Bool))
    (hcard : S.card = 5) :
    4 ≤ ∑ u ∈ S, ∑ v ∈ S, if SimpleGraph.petersenGraph.Adj u v then 1 else 0 := by
  let S₀ : Finset (Fin 5) := Finset.univ.filter fun i ↦ (i, false) ∈ S
  let S₁ : Finset (Fin 5) := Finset.univ.filter fun i ↦ (i, true) ∈ S
  have hcards : S₀.card + S₁.card = 5 := by
    have hc := sum_petersen_subset S (fun _ ↦ 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hc; dsimp [S₀, S₁]; omega
  have hsum_split :
      (∑ u ∈ S, ∑ v ∈ S, if SimpleGraph.petersenGraph.Adj u v then 1 else 0) =
        outerAdjCount S₀ + innerAdjCount S₁ + 2 * (S₀ ∩ S₁).card := by
    rw [sum_petersen_subset]; simp_rw [sum_petersen_subset]
    change (∑ i ∈ S₀, ((∑ j ∈ S₀, if SimpleGraph.petersenGraph.Adj (i, false) (j, false)
            then 1 else 0) +
          ∑ j ∈ S₁, if SimpleGraph.petersenGraph.Adj (i, false) (j, true) then 1 else 0)) +
        (∑ i ∈ S₁, ((∑ j ∈ S₀, if SimpleGraph.petersenGraph.Adj (i, true) (j, false)
            then 1 else 0) +
          ∑ j ∈ S₁, if SimpleGraph.petersenGraph.Adj (i, true) (j, true) then 1 else 0)) = _
    simp only [Finset.sum_add_distrib, SimpleGraph.petersenGraph_adj]
    have hsp1 : (∑ i ∈ S₀, ∑ j ∈ S₁, if i = j then 1 else 0) = (S₀ ∩ S₁).card := by
      have hf1 : S₀.filter (· ∈ S₁) = S₀ ∩ S₁ := by ext i; simp [Finset.mem_inter]
      rw [← hf1, Finset.card_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi1 : i ∈ S₁ <;> simp [hi1]
    have hsp2 : (∑ i ∈ S₁, ∑ j ∈ S₀, if i = j then 1 else 0) = (S₀ ∩ S₁).card := by
      have hf2 : S₁.filter (· ∈ S₀) = S₀ ∩ S₁ := by ext i; simp [Finset.mem_inter, and_comm]
      rw [← hf2, Finset.card_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi0 : i ∈ S₀ <;> simp [hi0]
    rw [hsp1, hsp2]
    change (outerAdjCount S₀ + (S₀ ∩ S₁).card) + ((S₀ ∩ S₁).card + innerAdjCount S₁) = _
    omega
  rw [hsum_split]
  by_cases h04 : 4 ≤ S₀.card
  · have := outer_four_ge_six S₀ h04; omega
  by_cases h14 : 4 ≤ S₁.card
  · have := inner_four_ge_six S₁ h14; omega
  by_cases h03 : S₀.card = 3
  · obtain ⟨_, hdic⟩ := outer_three_dichotomy S₀ h03
    rcases hdic with _ | _
    · omega
    · by_cases heq : S₁ = S₀ᶜ
      · rw [heq]; omega
      · have := inter_pos_of_card_three_two h03 (by omega) heq; omega
  · have h13 : S₁.card = 3 := by omega
    obtain ⟨_, hdic⟩ := inner_three_dichotomy S₁ h13
    rcases hdic with _ | _
    · omega
    · by_cases heq : S₀ = S₁ᶜ
      · rw [heq]; omega
      · have := Finset.inter_comm S₁ S₀ ▸ inter_pos_of_card_three_two h13 (by omega) heq; omega

/-- Exact two-step Cheeger constant `h̃ = 31 / 45` of `SimpleGraph.petersenGraph`. -/
theorem twoStepCheegerConstant_petersenGraph :
    twoStepCheegerConstant SimpleGraph.petersenGraph = 31 / 45 := by
  have hcardV : Fintype.card (Fin 5 × Bool) = 10 := by decide
  have hvol_eq : ∀ S : Finset (Fin 5 × Bool),
      SimpleGraph.petersenGraph.vol S = 3 * S.card := fun S ↦ by
    rw [SimpleGraph.petersenGraph.vol_def]
    simp_rw [SimpleGraph.isRegularOfDegree_petersenGraph _]
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hmem : petersenCyanSet ∈ halfVolumeSubsets SimpleGraph.petersenGraph := by
    rw [mem_halfVolumeSubsets, hvol_eq, hvol_eq]
    have hc1 : petersenCyanSet.card = 5 := by decide
    have hc2 : (Finset.univ : Finset (Fin 5 × Bool)).card = 10 := by decide
    exact ⟨by rw [petersenCyanSet_def]; exact Finset.insert_nonempty _ _, by omega⟩
  refine twoStepCheegerConstant_eq_of_witness SimpleGraph.petersenGraph (by omega) hmem
    twoStepExpansion_petersenGraph_cyan fun S hS ↦ ?_
  obtain ⟨hSne, hSvol⟩ := (mem_halfVolumeSubsets _).mp hS
  rw [hvol_eq, hvol_eq, Finset.card_univ, hcardV] at hSvol
  have hk_pos : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have hk_le : S.card ≤ 5 := by omega
  have hnum_eq : scaledTwoStepNum SimpleGraph.petersenGraph 3 S =
      ∑ w : Fin 5 × Bool, SimpleGraph.petersenGraph.degreeIn S w ^ 2 := by
    rw [scaledTwoStepNum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [SimpleGraph.isRegularOfDegree_petersenGraph w, Nat.div_self (by decide), mul_one]
  have hsrg : (∑ w : Fin 5 × Bool, SimpleGraph.petersenGraph.degreeIn S w ^ 2) +
      (∑ u ∈ S, ∑ v ∈ S, if SimpleGraph.petersenGraph.Adj u v then 1 else 0) =
      S.card ^ 2 + 2 * S.card := by
    rw [sum_degreeIn_sq_eq_sum_common_neighbors, ← Finset.sum_add_distrib]
    trans ∑ u ∈ S, ∑ v ∈ S, (1 + (if u = v then 2 else 0))
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ petersen_srg_pair_identity (u, v)
    · have hdiag : (∑ u ∈ S, ∑ v ∈ S, if u = v then 2 else 0) = S.card * 2 := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ 2) fun u hu ↦ by simp [hu]]
        rw [Finset.sum_const, smul_eq_mul]
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      rw [hdiag, sq]; ring
  refine twoStepExpansion_le_of_scaledTwoStepNum SimpleGraph.petersenGraph (by decide)
    petersenGraph_deg_dvd_three hSne (a := 31) (b := 45) (by decide) ?_
  rw [hnum_eq, hvol_eq]
  by_cases hk5 : S.card = 5
  · have hm4 := petersen_ordered_adj_ge_four_of_card_five S hk5
    rw [hk5] at hsrg ⊢; omega
  · have hk4 : S.card ≤ 4 := by omega
    have hsq_le : S.card ^ 2 ≤ 4 * S.card := by rw [sq]; exact Nat.mul_le_mul_right S.card hk4
    omega

/-- Strict inequality `1 / 2 < h̃` for `SimpleGraph.petersenGraph`. -/
theorem one_half_lt_twoStepCheegerConstant_petersenGraph :
    (1 / 2 : ℝ) < twoStepCheegerConstant SimpleGraph.petersenGraph := by
  rw [twoStepCheegerConstant_petersenGraph]; norm_num

end PetersenGraph

end Papers.arxiv_2606_08061
