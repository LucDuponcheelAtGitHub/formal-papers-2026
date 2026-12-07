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
public import PaperLib.Combinatorics.ElectricalNetwork.Platonic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Exact Two-Step Cheeger Constants and Spectral Gaps of Platonic Graphs

This module computes the exact two-step Cheeger constants `h̃` and squared second-largest spectral
gaps `τ²` for the three non-bipartite Platonic graphs on their canonical carriers:

1. **Octahedral graph** (`SimpleGraph.octahedronGraph` on `Fin 6`, `4`-regular):
   `h̃ = 7 / 12` (attained on `{0, 1, 5}`) and `τ² = 1 / 4`.
2. **Icosahedral graph** (`SimpleGraph.icosahedronGraph` on `Fin 12`, `5`-regular):
   `h̃ = 3 / 5` (attained on `{0, 1, 2, 3, 4, 10}`) and `τ² = 1 / 5`, proved via an exact
   `5`-square sum-of-squares identity.
3. **Dodecahedral graph** (`SimpleGraph.dodecahedronGraph` on `Fin 20`, `3`-regular):
   `h̃ = 7 / 9` (attained on `dodecahedronCyanSet`) and `τ² = 5 / 9`, proved via an exact
   `13`-square sum-of-squares identity.

## Main declarations

- `Papers.arxiv_2606_08061.octahedronCyanSet`,
  `Papers.arxiv_2606_08061.not_isBipartite_octahedronGraph`,
  `Papers.arxiv_2606_08061.twoStepExpansion_octahedronGraph_cyan`,
  `Papers.arxiv_2606_08061.twoStepCheegerConstant_octahedronGraph`,
  `Papers.arxiv_2606_08061.secondLargestSpectralGap_octahedronGraph_sq`.
- `Papers.arxiv_2606_08061.icosahedronCyanSet`,
  `Papers.arxiv_2606_08061.not_isBipartite_icosahedronGraph`,
  `Papers.arxiv_2606_08061.twoStepExpansion_icosahedronGraph_cyan`,
  `Papers.arxiv_2606_08061.twoStepCheegerConstant_icosahedronGraph`,
  `Papers.arxiv_2606_08061.secondLargestSpectralGap_icosahedronGraph_sq`.
- `Papers.arxiv_2606_08061.dodecahedronCyanSet`,
  `Papers.arxiv_2606_08061.not_isBipartite_dodecahedronGraph`,
  `Papers.arxiv_2606_08061.twoStepExpansion_dodecahedronGraph_cyan`,
  `Papers.arxiv_2606_08061.twoStepCheegerConstant_dodecahedronGraph`,
  `Papers.arxiv_2606_08061.secondLargestSpectralGap_dodecahedronGraph_sq`.

## Source correspondence

Corresponds to Table 1 (`\label{table}`, `Cheeger.tex:736,744,746`) and Figure 2
(`\label{fig:graphs}`, `graphs_table.tex:40-66,167-280`) of `arXiv:2606.08061v2`.

## Formalization Notes

See `README.md#formalization-notes`: `octahedronGraph_chung_lemma_counterexample` shows that
equality `1 / 2 = 1 / 2` holds at `S = {0, 5}` in the inequality of Remark 4.4 (`\label{rmk:geom}`,
`Cheeger.tex:494`) on `SimpleGraph.octahedronGraph` (connected, non-complete, non-bipartite).
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2606_08061

section Helpers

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

private lemma vol_eq_of_isRegularOfDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (S : Finset V) :
    G.vol S = d * S.card := by
  rw [G.vol_def]
  simp_rw [hreg _]
  rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma twoStepExpansion_regular_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d)
    (S : Finset V) :
    twoStepExpansion G S =
      (∑ w : V, (∑ u ∈ G.neighborFinset w, if u ∈ S then (1 : ℝ) else 0) ^ 2) /
        ((d : ℝ) ^ 2 * (S.card : ℝ)) := by
  have hdeg : ∀ v : V, 0 < G.degree v := fun v ↦ (hreg v).symm ▸ hd
  rw [twoStepExpansion_def, vol_eq_of_isRegularOfDegree hreg S, Nat.cast_mul]
  have hsum : (∑ w : V, (G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ)) =
      (∑ w : V, (∑ u ∈ G.neighborFinset w, if u ∈ S then (1 : ℝ) else 0) ^ 2) / (d : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hreg w]
    congr 2
    rw [G.degreeIn_def, G.neighborFinsetIn_eq_inter, ← Finset.filter_mem_eq_inter,
      Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u ∈ S <;> simp [hu]
  rw [hsum]
  ring

private lemma twoStepRayleigh_regular_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d)
    (f : V → ℝ) :
    twoStepRayleigh G f =
      (∑ w : V, (∑ u ∈ G.neighborFinset w, f u) ^ 2) / ((d : ℝ) ^ 2 * ∑ v : V, f v ^ 2) := by
  have hdeg : ∀ v : V, 0 < G.degree v := fun v ↦ (hreg v).symm ▸ hd
  rw [twoStepRayleigh_eq_sum G hdeg]
  simp_rw [hreg _]
  rw [← Finset.mul_sum, ← Finset.mul_sum, div_eq_mul_inv]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hd_ne]

private lemma degInner_one_eq_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (f : V → ℝ) :
    G.degInner f 1 = (d : ℝ) * ∑ v : V, f v := by
  rw [G.degInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [hreg v, Pi.one_apply, mul_one, mul_comm]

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

private lemma regular_sos_twoStepExpansion_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d)
    {a c : ℝ} (hc : 0 ≤ c)
    (hsos : ∀ x : V → ℝ,
      ∑ w : V, (∑ u ∈ G.neighborFinset w, x u) ^ 2 ≤
        a * (∑ v : V, x v ^ 2) + c * (∑ v : V, x v) ^ 2)
    {S : Finset V} (hS : S ∈ halfVolumeSubsets G) :
    twoStepExpansion G S ≤ (a + c * ((Fintype.card V : ℝ) / 2)) / (d : ℝ) ^ 2 := by
  classical
  obtain ⟨hSne, hSvol⟩ := (mem_halfVolumeSubsets G).mp hS
  rw [vol_eq_of_isRegularOfDegree hreg, vol_eq_of_isRegularOfDegree hreg, Finset.card_univ] at hSvol
  have hk_le : 2 * S.card ≤ Fintype.card V := Nat.le_of_mul_le_mul_left
    (by linarith : d * (2 * S.card) ≤ d * Fintype.card V) hd
  have hk_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hSne)
  have hd_pos : (0 : ℝ) < (d : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hd) 2
  let x : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
  have hx1 : (∑ v : V, x v) = S.card := by
    have hf : Finset.univ.filter (· ∈ S) = S := by ext v; simp
    rw [show (∑ v : V, x v) = ∑ v ∈ Finset.univ.filter (· ∈ S), (1 : ℝ) from
      (Finset.sum_filter _ _).symm, hf, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hx2 : (∑ v : V, x v ^ 2) = S.card := by
    rw [← hx1]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ S <;> simp [x, hv]
  have hbound := hsos x
  rw [hx1, hx2] at hbound
  have hkR : (S.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
    have : (2 : ℝ) * S.card ≤ Fintype.card V := by exact_mod_cast hk_le
    linarith
  have hsq : (S.card : ℝ) ^ 2 ≤ ((Fintype.card V : ℝ) / 2) * (S.card : ℝ) := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hkR hk_pos.le
  have hnum : (∑ w : V, (∑ u ∈ G.neighborFinset w, x u) ^ 2) ≤
      (a + c * ((Fintype.card V : ℝ) / 2)) * (S.card : ℝ) := by
    nlinarith
  rw [twoStepExpansion_regular_eq hreg hd S, div_le_div_iff₀ (mul_pos hd_pos hk_pos) hd_pos]
  nlinarith

private lemma regular_sos_secondLargestSpectralGap_sq_eq {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) {a c : ℝ}
    (hsos : ∀ x : V → ℝ,
      ∑ w : V, (∑ u ∈ G.neighborFinset w, x u) ^ 2 ≤
        a * (∑ v : V, x v ^ 2) + c * (∑ v : V, x v) ^ 2)
    {f₀ : V → ℝ} (hf₀_sum : ∑ v : V, f₀ v = 0) (hf₀_sq : 0 < ∑ v : V, f₀ v ^ 2)
    (hf₀_eq : ∑ w : V, (∑ u ∈ G.neighborFinset w, f₀ u) ^ 2 = a * ∑ v : V, f₀ v ^ 2) :
    secondLargestSpectralGap G ^ 2 = a / (d : ℝ) ^ 2 := by
  have hdeg : ∀ v : V, 0 < G.degree v := fun v ↦ (hreg v).symm ▸ hd
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hd) 2
  refine le_antisymm ?_ ?_
  · obtain ⟨f, hf_ne, hf1, hfeq⟩ := exists_degInner_one_eq_zero_twoStepRayleigh_eq G hdeg
    rw [← hfeq, twoStepRayleigh_regular_eq hreg hd f]
    rw [degInner_one_eq_of_isRegularOfDegree hreg] at hf1
    have hsum0 : ∑ v : V, f v = 0 := (mul_eq_zero.mp hf1).resolve_left hd_ne
    have hff_pos : 0 < ∑ v : V, f v ^ 2 := by
      obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hf_ne
      exact Finset.sum_pos' (fun v _ ↦ sq_nonneg (f v))
        ⟨v₀, Finset.mem_univ v₀, sq_pos_of_ne_zero hv₀⟩
    have hb := hsos f
    rw [hsum0, zero_pow (by decide), mul_zero, add_zero] at hb
    rw [div_le_div_iff₀ (mul_pos hd2_pos hff_pos) hd2_pos]
    nlinarith
  · have hf₀_orth : G.degInner f₀ 1 = 0 := by
      rw [degInner_one_eq_of_isRegularOfDegree hreg, hf₀_sum, mul_zero]
    have hle := twoStepRayleigh_le_sq_secondLargestSpectralGap G hdeg hf₀_orth
    rw [twoStepRayleigh_regular_eq hreg hd f₀, hf₀_eq] at hle
    have hsimp : a * (∑ v : V, f₀ v ^ 2) / ((d : ℝ) ^ 2 * ∑ v : V, f₀ v ^ 2) =
        a / (d : ℝ) ^ 2 := mul_div_mul_right a ((d : ℝ) ^ 2) hf₀_sq.ne'
    rwa [hsimp] at hle

private lemma neighborFinset_sum_triple {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (w a b c : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hadj : ∀ u : V, G.Adj w u ↔ u = a ∨ u = b ∨ u = c) (x : V → ℝ) :
    ∑ u ∈ G.neighborFinset w, x u = x a + x b + x c := by
  classical
  have hset : G.neighborFinset w = {a, b, c} := by
    ext u; simp [G.mem_neighborFinset, hadj u]
  rw [hset, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, add_assoc]

private lemma neighborFinset_sum_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (w a b c d : V)
    (h1 : a ∉ ({b, c, d} : Finset V)) (h2 : b ∉ ({c, d} : Finset V)) (h3 : c ≠ d)
    (hadj : ∀ u : V, G.Adj w u ↔ u = a ∨ u = b ∨ u = c ∨ u = d) (x : V → ℝ) :
    ∑ u ∈ G.neighborFinset w, x u = x a + x b + x c + x d := by
  have hset : G.neighborFinset w = {a, b, c, d} := by
    ext u; simp [G.mem_neighborFinset, hadj u]
  rw [hset, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_insert (Finset.notMem_singleton.mpr h3), Finset.sum_singleton]
  ring

private lemma neighborFinset_sum_five {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (w a b c d e : V)
    (h1 : a ∉ ({b, c, d, e} : Finset V)) (h2 : b ∉ ({c, d, e} : Finset V))
    (h3 : c ∉ ({d, e} : Finset V)) (h4 : d ≠ e)
    (hadj : ∀ u : V, G.Adj w u ↔ u = a ∨ u = b ∨ u = c ∨ u = d ∨ u = e) (x : V → ℝ) :
    ∑ u ∈ G.neighborFinset w, x u = x a + x b + x c + x d + x e := by
  have hset : G.neighborFinset w = {a, b, c, d, e} := by
    ext u; simp [G.mem_neighborFinset, hadj u]
  rw [hset, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert (Finset.notMem_singleton.mpr h4), Finset.sum_singleton]
  ring

end Helpers

/-! ### 1. Octahedral Graph (`Fin 6`, `h̃ = 7 / 12`, `τ² = 1 / 4`) -/

section OctahedronGraph

/-- Maximizing `3`-vertex subset `{0, 1, 5}` of `SimpleGraph.octahedronGraph`. -/
def octahedronCyanSet : Finset (Fin 6) := {0, 1, 5}

/-- Definitional expansion of `octahedronCyanSet`. -/
theorem octahedronCyanSet_def : octahedronCyanSet = ({0, 1, 5} : Finset (Fin 6)) := by rfl

/-- Membership characterization of `octahedronCyanSet`. -/
@[simp, grind =]
theorem mem_octahedronCyanSet (v : Fin 6) :
    v ∈ octahedronCyanSet ↔ v = 0 ∨ v = 1 ∨ v = 5 := by
  simp [octahedronCyanSet_def]

/-- `SimpleGraph.octahedronGraph` is not bipartite (contains the triangle `{0, 1, 2}`). -/
theorem not_isBipartite_octahedronGraph : ¬ SimpleGraph.octahedronGraph.IsBipartite :=
  not_isBipartite_of_triangle (a := (0 : Fin 6)) (b := 1) (c := 2)
    (by decide) (by decide) (by decide)

private lemma sum_fin6 (f : Fin 6 → ℝ) :
    (∑ v : Fin 6, f v) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ]; ring

private lemma octahedron_neighbor_sum_sq (x : Fin 6 → ℝ) :
    (∑ w : Fin 6, (∑ u ∈ SimpleGraph.octahedronGraph.neighborFinset w, x u) ^ 2) =
      2 * ((x 1 + x 2 + x 3 + x 4) ^ 2 + (x 0 + x 2 + x 3 + x 5) ^ 2 +
        (x 0 + x 1 + x 4 + x 5) ^ 2) := by
  rw [sum_fin6,
    neighborFinset_sum_four 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide),
    neighborFinset_sum_four 1 0 2 3 5 (by decide) (by decide) (by decide) (by decide),
    neighborFinset_sum_four 2 0 1 4 5 (by decide) (by decide) (by decide) (by decide),
    neighborFinset_sum_four 3 0 1 4 5 (by decide) (by decide) (by decide) (by decide),
    neighborFinset_sum_four 4 0 2 3 5 (by decide) (by decide) (by decide) (by decide),
    neighborFinset_sum_four 5 1 2 3 4 (by decide) (by decide) (by decide) (by decide)]
  ring

private lemma octahedron_sos_identity (x : Fin 6 → ℝ) :
    4 * (∑ v : Fin 6, x v ^ 2) + 2 * (∑ v : Fin 6, x v) ^ 2 -
      ∑ w : Fin 6, (∑ u ∈ SimpleGraph.octahedronGraph.neighborFinset w, x u) ^ 2 =
      2 * ((x 0 - x 5) ^ 2 + (x 1 - x 4) ^ 2 + (x 2 - x 3) ^ 2) := by
  rw [sum_fin6, sum_fin6, octahedron_neighbor_sum_sq]
  ring

/-- On `SimpleGraph.octahedronGraph`, `{0, 1, 5}` has two-step expansion `7 / 12`. -/
theorem twoStepExpansion_octahedronGraph_cyan :
    twoStepExpansion SimpleGraph.octahedronGraph {0, 1, 5} = 7 / 12 := by
  have hc : ({0, 1, 5} : Finset (Fin 6)).card = 3 := by decide
  rw [twoStepExpansion_regular_eq SimpleGraph.isRegularOfDegree_octahedronGraph (by decide),
    octahedron_neighbor_sum_sq, hc]
  norm_num

/-- Exact two-step Cheeger constant `h̃ = 7 / 12` of `SimpleGraph.octahedronGraph`. -/
theorem twoStepCheegerConstant_octahedronGraph :
    twoStepCheegerConstant SimpleGraph.octahedronGraph = 7 / 12 := by
  have hmem : ({0, 1, 5} : Finset (Fin 6)) ∈ halfVolumeSubsets SimpleGraph.octahedronGraph := by
    rw [mem_halfVolumeSubsets]
    exact ⟨Finset.insert_nonempty _ _, by decide⟩
  have hpair_ub : ∀ a b c : Fin 3,
      1 ≤ a.val + b.val + c.val → a.val + b.val + c.val ≤ 3 →
      12 * (2 * ((b.val + c.val) ^ 2 + (a.val + c.val) ^ 2 + (a.val + b.val) ^ 2)) ≤
        7 * (16 * (a.val + b.val + c.val)) := by decide
  refine twoStepCheegerConstant_eq_of_witness SimpleGraph.octahedronGraph (by decide) hmem
    twoStepExpansion_octahedronGraph_cyan fun S hS ↦ ?_
  obtain ⟨hSne, hSvol⟩ := (mem_halfVolumeSubsets _).mp hS
  rw [vol_eq_of_isRegularOfDegree SimpleGraph.isRegularOfDegree_octahedronGraph,
    vol_eq_of_isRegularOfDegree SimpleGraph.isRegularOfDegree_octahedronGraph] at hSvol
  have huniv : (Finset.univ : Finset (Fin 6)).card = 6 := by decide
  rw [huniv] at hSvol
  have hk1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have hk3 : S.card ≤ 3 := by omega
  let b : Fin 6 → ℕ := fun v ↦ if v ∈ S then 1 else 0
  have hb_card : b 0 + b 5 + (b 1 + b 4) + (b 2 + b 3) = S.card := by
    have hsum : ∑ v : Fin 6, b v = S.card := by
      have hf : Finset.univ.filter (· ∈ S) = S := by ext v; simp
      rw [show (∑ v : Fin 6, b v) = ∑ v ∈ Finset.univ.filter (· ∈ S), 1 from
        (Finset.sum_filter _ _).symm, hf, Finset.sum_const, smul_eq_mul, mul_one]
    rw [← hsum, Fin.sum_univ_six]
    omega
  have hs0 : b 0 + b 5 < 3 := by dsimp [b]; split_ifs <;> omega
  have hs1 : b 1 + b 4 < 3 := by dsimp [b]; split_ifs <;> omega
  have hs2 : b 2 + b 3 < 3 := by dsimp [b]; split_ifs <;> omega
  have hub := hpair_ub ⟨b 0 + b 5, hs0⟩ ⟨b 1 + b 4, hs1⟩ ⟨b 2 + b 3, hs2⟩
    (by dsimp; omega) (by dsimp; omega)
  rw [twoStepExpansion_regular_eq SimpleGraph.isRegularOfDegree_octahedronGraph (by decide),
    octahedron_neighbor_sum_sq]
  have hcast : ∀ v : Fin 6, (if v ∈ S then (1 : ℝ) else 0) = (b v : ℝ) := fun v ↦ by
    dsimp [b]; split_ifs <;> simp
  simp_rw [hcast]
  have hk_pos : (0 : ℝ) < ((4 : ℕ) : ℝ) ^ 2 * (S.card : ℝ) := by
    have : (0 : ℝ) < S.card := Nat.cast_pos.mpr hk1
    positivity
  rw [div_le_div_iff₀ hk_pos (by norm_num)]
  have hubR : (12 : ℝ) * (2 * ((((b 1 : ℝ) + b 4) + (b 2 + b 3)) ^ 2 +
      (((b 0 : ℝ) + b 5) + (b 2 + b 3)) ^ 2 + (((b 0 : ℝ) + b 5) + (b 1 + b 4)) ^ 2)) ≤
      7 * (16 * (S.card : ℝ)) := by
    rw [← hb_card]
    exact_mod_cast hub
  push_cast at hk_pos ⊢
  linarith

/-- Strict inequality `1 / 2 < h̃` for `SimpleGraph.octahedronGraph`. -/
theorem one_half_lt_twoStepCheegerConstant_octahedronGraph :
    (1 / 2 : ℝ) < twoStepCheegerConstant SimpleGraph.octahedronGraph := by
  rw [twoStepCheegerConstant_octahedronGraph]; norm_num

/-- Exact squared second-largest spectral gap `τ² = 1 / 4` of `SimpleGraph.octahedronGraph`. -/
theorem secondLargestSpectralGap_octahedronGraph_sq :
    secondLargestSpectralGap SimpleGraph.octahedronGraph ^ 2 = 1 / 4 := by
  have hsos : ∀ x : Fin 6 → ℝ,
      ∑ w : Fin 6, (∑ u ∈ SimpleGraph.octahedronGraph.neighborFinset w, x u) ^ 2 ≤
        4 * (∑ v : Fin 6, x v ^ 2) + 2 * (∑ v : Fin 6, x v) ^ 2 := fun x ↦ by
    have h := octahedron_sos_identity x
    have hnn : 0 ≤ 2 * ((x 0 - x 5) ^ 2 + (x 1 - x 4) ^ 2 + (x 2 - x 3) ^ 2) := by positivity
    linarith
  let f₀ : Fin 6 → ℝ := fun v ↦ if v = 0 ∨ v = 5 then 1 else if v = 1 ∨ v = 4 then -1 else 0
  have hf₀_sum : ∑ v : Fin 6, f₀ v = 0 := by rw [sum_fin6]; norm_num [f₀]
  have hf₀_sq : 0 < ∑ v : Fin 6, f₀ v ^ 2 := by rw [sum_fin6]; norm_num [f₀]
  have hf₀_eq : (∑ w : Fin 6, (∑ u ∈ SimpleGraph.octahedronGraph.neighborFinset w, f₀ u) ^ 2) =
      4 * ∑ v : Fin 6, f₀ v ^ 2 := by
    rw [octahedron_neighbor_sum_sq, sum_fin6]; norm_num [f₀]
  rw [regular_sos_secondLargestSpectralGap_sq_eq SimpleGraph.isRegularOfDegree_octahedronGraph
    (by decide) hsos hf₀_sum hf₀_sq hf₀_eq]
  norm_num

/-- Counterexample on the connected, non-complete, non-bipartite `4`-regular octahedral graph to the
strict inequality `>` written in Remark 4.4 (`\label{rmk:geom}`, `Cheeger.tex:494`): for the
antipodal pair `S = {0, 5}`, both `τ² + (1 - τ²) * (vol S / vol V)` and `vol S / vol N(S)` equal
`1 / 2`. -/
theorem octahedronGraph_chung_lemma_counterexample :
    SimpleGraph.octahedronGraph.Connected ∧
      SimpleGraph.octahedronGraph ≠ ⊤ ∧
      ¬ SimpleGraph.octahedronGraph.IsBipartite ∧
      (∀ v : Fin 6, 0 < SimpleGraph.octahedronGraph.degree v) ∧
      let G := SimpleGraph.octahedronGraph
      let S : Finset (Fin 6) := {0, 5}
      S.Nonempty ∧
      2 * G.vol S ≤ G.vol Finset.univ ∧
      secondLargestSpectralGap G ^ 2 +
          (1 - secondLargestSpectralGap G ^ 2) * ((G.vol S : ℝ) / (G.vol Finset.univ : ℝ)) =
        (G.vol S : ℝ) / (G.vol (G.finsetNeighborFinset S) : ℝ) := by
  refine ⟨SimpleGraph.connected_octahedronGraph, ?_, not_isBipartite_octahedronGraph,
    fun v ↦ by rw [SimpleGraph.isRegularOfDegree_octahedronGraph v]; decide, ?_⟩
  · intro htop
    have hadj : SimpleGraph.octahedronGraph.Adj 0 5 := by rw [htop]; decide
    exact absurd hadj (by decide)
  · dsimp only
    have hvolS : SimpleGraph.octahedronGraph.vol ({0, 5} : Finset (Fin 6)) = 8 := by decide
    have hvolV : SimpleGraph.octahedronGraph.vol (Finset.univ : Finset (Fin 6)) = 24 := by decide
    have hN : SimpleGraph.octahedronGraph.finsetNeighborFinset ({0, 5} : Finset (Fin 6)) =
        {1, 2, 3, 4} := by
      ext u
      simp only [SimpleGraph.mem_finsetNeighborFinset, Finset.mem_insert, Finset.mem_singleton]
      fin_cases u <;> decide
    have hvolN : SimpleGraph.octahedronGraph.vol ({1, 2, 3, 4} : Finset (Fin 6)) = 16 := by decide
    refine ⟨Finset.insert_nonempty _ _, by omega, ?_⟩
    rw [secondLargestSpectralGap_octahedronGraph_sq, hN, hvolS, hvolV, hvolN]
    norm_num

end OctahedronGraph

/-! ### 2. Icosahedral Graph (`Fin 12`, `h̃ = 3 / 5`, `τ² = 1 / 5`) -/

section IcosahedronGraph

/-- Maximizing `6`-vertex closed-cap subset `{0, 1, 2, 3, 4, 10}` of
`SimpleGraph.icosahedronGraph`. -/
def icosahedronCyanSet : Finset (Fin 12) := {0, 1, 2, 3, 4, 10}

/-- Definitional expansion of `icosahedronCyanSet`. -/
theorem icosahedronCyanSet_def :
    icosahedronCyanSet = ({0, 1, 2, 3, 4, 10} : Finset (Fin 12)) := by rfl

/-- Membership characterization of `icosahedronCyanSet`. -/
@[simp, grind =]
theorem mem_icosahedronCyanSet (v : Fin 12) :
    v ∈ icosahedronCyanSet ↔ v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 10 := by
  simp [icosahedronCyanSet_def]

/-- `SimpleGraph.icosahedronGraph` is not bipartite (contains the triangle `{0, 1, 10}`). -/
theorem not_isBipartite_icosahedronGraph : ¬ SimpleGraph.icosahedronGraph.IsBipartite :=
  not_isBipartite_of_triangle (a := (0 : Fin 12)) (b := 1) (c := 10)
    (by decide) (by decide) (by decide)

private lemma sum_fin12 (f : Fin 12 → ℝ) :
    (∑ v : Fin 12, f v) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp [Fin.sum_univ_succ]; ring

private lemma icosahedron_neighbor_sum_sq (x : Fin 12 → ℝ) :
    (∑ w : Fin 12, (∑ u ∈ SimpleGraph.icosahedronGraph.neighborFinset w, x u) ^ 2) =
      (x 1 + x 4 + x 5 + x 6 + x 10) ^ 2 +
      (x 0 + x 2 + x 6 + x 7 + x 10) ^ 2 +
      (x 1 + x 3 + x 7 + x 8 + x 10) ^ 2 +
      (x 2 + x 4 + x 8 + x 9 + x 10) ^ 2 +
      (x 0 + x 3 + x 5 + x 9 + x 10) ^ 2 +
      (x 0 + x 4 + x 6 + x 9 + x 11) ^ 2 +
      (x 0 + x 1 + x 5 + x 7 + x 11) ^ 2 +
      (x 1 + x 2 + x 6 + x 8 + x 11) ^ 2 +
      (x 2 + x 3 + x 7 + x 9 + x 11) ^ 2 +
      (x 3 + x 4 + x 5 + x 8 + x 11) ^ 2 +
      (x 0 + x 1 + x 2 + x 3 + x 4) ^ 2 +
      (x 5 + x 6 + x 7 + x 8 + x 9) ^ 2 := by
  rw [sum_fin12,
    neighborFinset_sum_five 0 1 4 5 6 10 (by decide) (by decide) (by decide) (by decide)
      (by decide),
    neighborFinset_sum_five 1 0 2 6 7 10 (by decide) (by decide) (by decide) (by decide)
      (by decide),
    neighborFinset_sum_five 2 1 3 7 8 10 (by decide) (by decide) (by decide) (by decide)
      (by decide),
    neighborFinset_sum_five 3 2 4 8 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide),
    neighborFinset_sum_five 4 0 3 5 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide),
    neighborFinset_sum_five 5 0 4 6 9 11 (by decide) (by decide) (by decide) (by decide)
      (by decide),
    neighborFinset_sum_five 6 0 1 5 7 11 (by decide) (by decide) (by decide) (by decide)
      (by decide),
    neighborFinset_sum_five 7 1 2 6 8 11 (by decide) (by decide) (by decide) (by decide)
      (by decide),
    neighborFinset_sum_five 8 2 3 7 9 11 (by decide) (by decide) (by decide) (by decide)
      (by decide),
    neighborFinset_sum_five 9 3 4 5 8 11 (by decide) (by decide) (by decide) (by decide)
      (by decide),
    neighborFinset_sum_five 10 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide),
    neighborFinset_sum_five 11 5 6 7 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide)]

private lemma icosahedron_sos_identity (x : Fin 12 → ℝ) :
    5 * (∑ v : Fin 12, x v ^ 2) + (5 / 3 : ℝ) * (∑ v : Fin 12, x v) ^ 2 -
      ∑ w : Fin 12, (∑ u ∈ SimpleGraph.icosahedronGraph.neighborFinset w, x u) ^ 2 =
      (5 / 3 : ℝ) * (x 0 - (1 / 5) * x 1 - (1 / 5) * x 2 - (1 / 5) * x 3 - (1 / 5) * x 4 -
        (1 / 5) * x 5 - (1 / 5) * x 6 - (1 / 5) * x 7 + x 8 - (1 / 5) * x 9 -
        (1 / 5) * x 10 - (1 / 5) * x 11) ^ 2 +
      (8 / 5 : ℝ) * (x 1 - (1 / 4) * x 2 - (1 / 4) * x 3 - (1 / 4) * x 4 - (1 / 4) * x 5 -
        (1 / 4) * x 6 - (1 / 4) * x 7 + x 9 - (1 / 4) * x 10 - (1 / 4) * x 11) ^ 2 +
      (3 / 2 : ℝ) * (x 2 - (1 / 3) * x 3 - (1 / 3) * x 4 + x 5 - (1 / 3) * x 6 -
        (1 / 3) * x 7 - (1 / 3) * x 10 - (1 / 3) * x 11) ^ 2 +
      (4 / 3 : ℝ) * (x 3 - (1 / 2) * x 4 + x 6 - (1 / 2) * x 7 - (1 / 2) * x 10 -
        (1 / 2) * x 11) ^ 2 +
      (x 4 + x 7 - x 10 - x 11) ^ 2 := by
  rw [sum_fin12, sum_fin12, icosahedron_neighbor_sum_sq]
  ring

private lemma icosahedron_sos_bound (x : Fin 12 → ℝ) :
    ∑ w : Fin 12, (∑ u ∈ SimpleGraph.icosahedronGraph.neighborFinset w, x u) ^ 2 ≤
      5 * (∑ v : Fin 12, x v ^ 2) + (5 / 3 : ℝ) * (∑ v : Fin 12, x v) ^ 2 := by
  have h := icosahedron_sos_identity x
  have hnn : 0 ≤ 5 * (∑ v : Fin 12, x v ^ 2) + (5 / 3 : ℝ) * (∑ v : Fin 12, x v) ^ 2 -
      ∑ w : Fin 12, (∑ u ∈ SimpleGraph.icosahedronGraph.neighborFinset w, x u) ^ 2 := by
    rw [h]; positivity
  linarith

/-- On `SimpleGraph.icosahedronGraph`, `{0, 1, 2, 3, 4, 10}` has two-step expansion `3 / 5`. -/
theorem twoStepExpansion_icosahedronGraph_cyan :
    twoStepExpansion SimpleGraph.icosahedronGraph {0, 1, 2, 3, 4, 10} = 3 / 5 := by
  have hc : ({0, 1, 2, 3, 4, 10} : Finset (Fin 12)).card = 6 := by decide
  rw [twoStepExpansion_regular_eq SimpleGraph.isRegularOfDegree_icosahedronGraph (by decide),
    icosahedron_neighbor_sum_sq, hc]
  norm_num

/-- Exact two-step Cheeger constant `h̃ = 3 / 5` of `SimpleGraph.icosahedronGraph`. -/
theorem twoStepCheegerConstant_icosahedronGraph :
    twoStepCheegerConstant SimpleGraph.icosahedronGraph = 3 / 5 := by
  have hmem :
      ({0, 1, 2, 3, 4, 10} : Finset (Fin 12)) ∈
        halfVolumeSubsets SimpleGraph.icosahedronGraph := by
    rw [mem_halfVolumeSubsets,
      vol_eq_of_isRegularOfDegree SimpleGraph.isRegularOfDegree_icosahedronGraph,
      vol_eq_of_isRegularOfDegree SimpleGraph.isRegularOfDegree_icosahedronGraph]
    have hc1 : ({0, 1, 2, 3, 4, 10} : Finset (Fin 12)).card = 6 := by decide
    have hc2 : (Finset.univ : Finset (Fin 12)).card = 12 := by decide
    exact ⟨Finset.insert_nonempty _ _, by omega⟩
  refine twoStepCheegerConstant_eq_of_witness SimpleGraph.icosahedronGraph (by decide) hmem
    twoStepExpansion_icosahedronGraph_cyan fun S hS ↦ ?_
  have hle := regular_sos_twoStepExpansion_le SimpleGraph.isRegularOfDegree_icosahedronGraph
    (by decide) (a := 5) (c := 5 / 3) (by norm_num) icosahedron_sos_bound hS
  rw [Fintype.card_fin] at hle
  exact hle.trans_eq (by norm_num)

/-- Strict inequality `1 / 2 < h̃` for `SimpleGraph.icosahedronGraph`. -/
theorem one_half_lt_twoStepCheegerConstant_icosahedronGraph :
    (1 / 2 : ℝ) < twoStepCheegerConstant SimpleGraph.icosahedronGraph := by
  rw [twoStepCheegerConstant_icosahedronGraph]; norm_num

/-- Exact squared second-largest spectral gap `τ² = 1 / 5` of `SimpleGraph.icosahedronGraph`. -/
theorem secondLargestSpectralGap_icosahedronGraph_sq :
    secondLargestSpectralGap SimpleGraph.icosahedronGraph ^ 2 = 1 / 5 := by
  let f₀ : Fin 12 → ℝ := fun v ↦ if v ∈ icosahedronCyanSet then 1 else -1
  have hf₀_sum : ∑ v : Fin 12, f₀ v = 0 := by rw [sum_fin12]; norm_num [f₀, icosahedronCyanSet_def]
  have hf₀_sq : 0 < ∑ v : Fin 12, f₀ v ^ 2 := by
    rw [sum_fin12]; norm_num [f₀, icosahedronCyanSet_def]
  have hf₀_eq :
      (∑ w : Fin 12, (∑ u ∈ SimpleGraph.icosahedronGraph.neighborFinset w, f₀ u) ^ 2) =
        5 * ∑ v : Fin 12, f₀ v ^ 2 := by
    rw [icosahedron_neighbor_sum_sq, sum_fin12]; norm_num [f₀, icosahedronCyanSet_def]
  rw [regular_sos_secondLargestSpectralGap_sq_eq SimpleGraph.isRegularOfDegree_icosahedronGraph
    (by decide) icosahedron_sos_bound hf₀_sum hf₀_sq hf₀_eq]
  norm_num

end IcosahedronGraph

/-! ### 3. Dodecahedral Graph (`Fin 20`, `h̃ = 7 / 9`, `τ² = 5 / 9`) -/

section DodecahedronGraph

/-- Maximizing `10`-vertex cap subset `{4, 5, 6, 7, 8, 13, 15, 16, 17, 19}` of
`SimpleGraph.dodecahedronGraph`. -/
def dodecahedronCyanSet : Finset (Fin 20) :=
  {4, 5, 6, 7, 8, 13, 15, 16, 17, 19}

/-- Definitional expansion of `dodecahedronCyanSet`. -/
theorem dodecahedronCyanSet_def :
    dodecahedronCyanSet = ({4, 5, 6, 7, 8, 13, 15, 16, 17, 19} : Finset (Fin 20)) := by rfl

/-- Membership characterization of `dodecahedronCyanSet`. -/
@[simp, grind =]
theorem mem_dodecahedronCyanSet (v : Fin 20) :
    v ∈ dodecahedronCyanSet ↔
      v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨
        v = 13 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 19 := by
  simp [dodecahedronCyanSet_def]

/-- `SimpleGraph.dodecahedronGraph` is not bipartite (contains the `5`-cycle
`0 - 1 - 2 - 12 - 10 - 0`). -/
theorem not_isBipartite_dodecahedronGraph : ¬ SimpleGraph.dodecahedronGraph.IsBipartite :=
  not_isBipartite_of_five_cycle (v₀ := (0 : Fin 20)) (v₁ := 1) (v₂ := 2) (v₃ := 12) (v₄ := 10)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma sum_fin20 (f : Fin 20 → ℝ) :
    (∑ v : Fin 20, f v) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
      f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 := by
  simp [Fin.sum_univ_succ]; ring

private lemma dodecahedron_neighbor_sum_sq (x : Fin 20 → ℝ) :
    (∑ w : Fin 20, (∑ u ∈ SimpleGraph.dodecahedronGraph.neighborFinset w, x u) ^ 2) =
      (x 1 + x 9 + x 10) ^ 2 + (x 0 + x 2 + x 11) ^ 2 + (x 1 + x 3 + x 12) ^ 2 +
      (x 2 + x 4 + x 13) ^ 2 + (x 3 + x 5 + x 14) ^ 2 + (x 4 + x 6 + x 15) ^ 2 +
      (x 5 + x 7 + x 16) ^ 2 + (x 6 + x 8 + x 17) ^ 2 + (x 7 + x 9 + x 18) ^ 2 +
      (x 0 + x 8 + x 19) ^ 2 + (x 0 + x 12 + x 18) ^ 2 + (x 1 + x 13 + x 19) ^ 2 +
      (x 2 + x 10 + x 14) ^ 2 + (x 3 + x 11 + x 15) ^ 2 + (x 4 + x 12 + x 16) ^ 2 +
      (x 5 + x 13 + x 17) ^ 2 + (x 6 + x 14 + x 18) ^ 2 + (x 7 + x 15 + x 19) ^ 2 +
      (x 8 + x 10 + x 16) ^ 2 + (x 9 + x 11 + x 17) ^ 2 := by
  rw [sum_fin20,
    neighborFinset_sum_triple 0 1 9 10 (by decide) (by decide) (by decide) (by decide),
    neighborFinset_sum_triple 1 0 2 11 (by decide) (by decide) (by decide) (by decide),
    neighborFinset_sum_triple 2 1 3 12 (by decide) (by decide) (by decide) (by decide),
    neighborFinset_sum_triple 3 2 4 13 (by decide) (by decide) (by decide) (by decide),
    neighborFinset_sum_triple 4 3 5 14 (by decide) (by decide) (by decide) (by decide),
    neighborFinset_sum_triple 5 4 6 15 (by decide) (by decide) (by decide) (by decide),
    neighborFinset_sum_triple 6 5 7 16 (by decide) (by decide) (by decide) (by decide),
    neighborFinset_sum_triple 7 6 8 17 (by decide) (by decide) (by decide) (by decide),
    neighborFinset_sum_triple 8 7 9 18 (by decide) (by decide) (by decide) (by decide),
    neighborFinset_sum_triple 9 0 8 19 (by decide) (by decide) (by decide) (by decide),
    neighborFinset_sum_triple 10 0 12 18 (by decide) (by decide) (by decide) (by decide),
    neighborFinset_sum_triple 11 1 13 19 (by decide) (by decide) (by decide) (by decide),
    neighborFinset_sum_triple 12 2 10 14 (by decide) (by decide) (by decide) (by decide),
    neighborFinset_sum_triple 13 3 11 15 (by decide) (by decide) (by decide) (by decide),
    neighborFinset_sum_triple 14 4 12 16 (by decide) (by decide) (by decide) (by decide),
    neighborFinset_sum_triple 15 5 13 17 (by decide) (by decide) (by decide) (by decide),
    neighborFinset_sum_triple 16 6 14 18 (by decide) (by decide) (by decide) (by decide),
    neighborFinset_sum_triple 17 7 15 19 (by decide) (by decide) (by decide) (by decide),
    neighborFinset_sum_triple 18 8 10 16 (by decide) (by decide) (by decide) (by decide),
    neighborFinset_sum_triple 19 9 11 17 (by decide) (by decide) (by decide) (by decide)]

private lemma dodecahedron_sos_identity (x : Fin 20 → ℝ) :
    5 * (∑ v : Fin 20, x v ^ 2) + (1 / 5 : ℝ) * (∑ v : Fin 20, x v) ^ 2 -
      ∑ w : Fin 20, (∑ u ∈ SimpleGraph.dodecahedronGraph.neighborFinset w, x u) ^ 2 =
      (11 / 5 : ℝ) * (x 0 + (1 / 11) * x 1 - (4 / 11) * x 2 + (1 / 11) * x 3 +
        (1 / 11) * x 4 + (1 / 11) * x 5 + (1 / 11) * x 6 + (1 / 11) * x 7 -
        (4 / 11) * x 8 + (1 / 11) * x 9 + (1 / 11) * x 10 - (4 / 11) * x 11 -
        (4 / 11) * x 12 + (1 / 11) * x 13 + (1 / 11) * x 14 + (1 / 11) * x 15 +
        (1 / 11) * x 16 + (1 / 11) * x 17 - (4 / 11) * x 18 - (4 / 11) * x 19) ^ 2 +
      (24 / 11 : ℝ) * (x 1 + (1 / 8) * x 2 - (3 / 8) * x 3 + (1 / 12) * x 4 +
        (1 / 12) * x 5 + (1 / 12) * x 6 + (1 / 12) * x 7 + (1 / 8) * x 8 -
        (3 / 8) * x 9 - (3 / 8) * x 10 + (1 / 8) * x 11 - (1 / 3) * x 12 -
        (3 / 8) * x 13 + (1 / 12) * x 14 + (1 / 12) * x 15 + (1 / 12) * x 16 +
        (1 / 12) * x 17 + (1 / 8) * x 18 - (1 / 3) * x 19) ^ 2 +
      (15 / 8 : ℝ) * (x 2 + (1 / 5) * x 3 - (2 / 5) * x 4 + (2 / 15) * x 5 +
        (2 / 15) * x 6 + (2 / 15) * x 7 - (1 / 15) * x 8 + (1 / 5) * x 9 -
        (1 / 3) * x 10 - (3 / 5) * x 11 - (1 / 3) * x 13 - (2 / 5) * x 14 +
        (2 / 15) * x 15 + (2 / 15) * x 16 + (2 / 15) * x 17 - (1 / 15) * x 18) ^ 2 +
      (9 / 5 : ℝ) * (x 3 + (2 / 9) * x 4 - (4 / 9) * x 5 + (1 / 9) * x 6 +
        (1 / 9) * x 7 + (2 / 9) * x 8 - (1 / 9) * x 9 - (2 / 9) * x 11 -
        (5 / 9) * x 12 - (1 / 3) * x 14 - (4 / 9) * x 15 + (1 / 9) * x 16 +
        (1 / 9) * x 17 + (2 / 9) * x 18) ^ 2 +
      (16 / 9 : ℝ) * (x 4 + (1 / 4) * x 5 - (7 / 16) * x 6 + (1 / 8) * x 7 +
        (1 / 16) * x 8 + (1 / 4) * x 9 - (1 / 16) * x 11 - (1 / 4) * x 12 -
        (9 / 16) * x 13 - (5 / 16) * x 15 - (7 / 16) * x 16 + (1 / 8) * x 17 +
        (1 / 16) * x 18 + (3 / 16) * x 19) ^ 2 +
      (5 / 3 : ℝ) * (x 5 + (1 / 4) * x 6 - (1 / 2) * x 7 + (1 / 4) * x 8 +
        (1 / 5) * x 10 + (3 / 20) * x 11 - (1 / 4) * x 13 - (3 / 5) * x 14 -
        (1 / 20) * x 15 - (7 / 20) * x 16 - (1 / 2) * x 17 + (1 / 4) * x 18 +
        (3 / 20) * x 19) ^ 2 +
      (5 / 3 : ℝ) * (x 6 + (1 / 4) * x 7 - (1 / 2) * x 8 + (1 / 4) * x 9 +
        (3 / 20) * x 10 + (1 / 5) * x 11 + (3 / 20) * x 12 - (1 / 4) * x 14 -
        (3 / 5) * x 15 - (1 / 20) * x 16 - (7 / 20) * x 17 - (1 / 2) * x 18 +
        (1 / 4) * x 19) ^ 2 +
      (25 / 16 : ℝ) * (x 7 + (2 / 5) * x 8 - (3 / 5) * x 9 + (7 / 25) * x 10 +
        (8 / 25) * x 11 + (7 / 25) * x 12 + (4 / 25) * x 13 - (1 / 25) * x 14 -
        (8 / 25) * x 15 - (17 / 25) * x 16 - (3 / 25) * x 17 - (6 / 25) * x 18 -
        (11 / 25) * x 19) ^ 2 +
      (x 8 + x 9 - (4 / 5) * x 10 - (1 / 5) * x 11 + (1 / 5) * x 12 + (2 / 5) * x 13 +
        (2 / 5) * x 14 + (1 / 5) * x 15 - (1 / 5) * x 16 - (4 / 5) * x 17 -
        (3 / 5) * x 18 - (3 / 5) * x 19) ^ 2 +
      (4 / 5 : ℝ) * (x 10 - (1 / 2) * x 11 - (1 / 2) * x 14 + x 15 -
        (1 / 2) * x 16 - (1 / 2) * x 19) ^ 2 +
      (3 / 5 : ℝ) * (x 11 - (2 / 3) * x 12 - (1 / 3) * x 14 + x 16 -
        (2 / 3) * x 17 - (1 / 3) * x 19) ^ 2 +
      (8 / 15 : ℝ) * (x 12 - (3 / 4) * x 13 - (1 / 4) * x 14 + x 17 -
        (3 / 4) * x 18 - (1 / 4) * x 19) ^ 2 +
      (1 / 2 : ℝ) * (x 13 - x 14 + x 18 - x 19) ^ 2 := by
  rw [sum_fin20, sum_fin20, dodecahedron_neighbor_sum_sq]
  ring

private lemma dodecahedron_sos_bound (x : Fin 20 → ℝ) :
    ∑ w : Fin 20, (∑ u ∈ SimpleGraph.dodecahedronGraph.neighborFinset w, x u) ^ 2 ≤
      5 * (∑ v : Fin 20, x v ^ 2) + (1 / 5 : ℝ) * (∑ v : Fin 20, x v) ^ 2 := by
  have h := dodecahedron_sos_identity x
  have hnn : 0 ≤ 5 * (∑ v : Fin 20, x v ^ 2) + (1 / 5 : ℝ) * (∑ v : Fin 20, x v) ^ 2 -
      ∑ w : Fin 20, (∑ u ∈ SimpleGraph.dodecahedronGraph.neighborFinset w, x u) ^ 2 := by
    rw [h]; positivity
  linarith

private lemma card_dodecahedronCyanSet : dodecahedronCyanSet.card = 10 := by
  rw [dodecahedronCyanSet_def]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp

/-- On `SimpleGraph.dodecahedronGraph`, `dodecahedronCyanSet` has two-step expansion `7 / 9`. -/
theorem twoStepExpansion_dodecahedronGraph_cyan :
    twoStepExpansion SimpleGraph.dodecahedronGraph dodecahedronCyanSet = 7 / 9 := by
  rw [twoStepExpansion_regular_eq SimpleGraph.isRegularOfDegree_dodecahedronGraph (by decide),
    dodecahedron_neighbor_sum_sq, card_dodecahedronCyanSet]
  norm_num [dodecahedronCyanSet_def]

/-- Exact two-step Cheeger constant `h̃ = 7 / 9` of `SimpleGraph.dodecahedronGraph`. -/
theorem twoStepCheegerConstant_dodecahedronGraph :
    twoStepCheegerConstant SimpleGraph.dodecahedronGraph = 7 / 9 := by
  have hmem : dodecahedronCyanSet ∈ halfVolumeSubsets SimpleGraph.dodecahedronGraph := by
    rw [mem_halfVolumeSubsets,
      vol_eq_of_isRegularOfDegree SimpleGraph.isRegularOfDegree_dodecahedronGraph,
      vol_eq_of_isRegularOfDegree SimpleGraph.isRegularOfDegree_dodecahedronGraph,
      card_dodecahedronCyanSet, Finset.card_univ, Fintype.card_fin]
    exact ⟨by rw [dodecahedronCyanSet_def]; exact Finset.insert_nonempty _ _, by omega⟩
  refine twoStepCheegerConstant_eq_of_witness SimpleGraph.dodecahedronGraph (by decide) hmem
    twoStepExpansion_dodecahedronGraph_cyan fun S hS ↦ ?_
  have hle := regular_sos_twoStepExpansion_le SimpleGraph.isRegularOfDegree_dodecahedronGraph
    (by decide) (a := 5) (c := 1 / 5) (by norm_num) dodecahedron_sos_bound hS
  rw [Fintype.card_fin] at hle
  exact hle.trans_eq (by norm_num)

/-- Strict inequality `1 / 2 < h̃` for `SimpleGraph.dodecahedronGraph`. -/
theorem one_half_lt_twoStepCheegerConstant_dodecahedronGraph :
    (1 / 2 : ℝ) < twoStepCheegerConstant SimpleGraph.dodecahedronGraph := by
  rw [twoStepCheegerConstant_dodecahedronGraph]; norm_num

/-- Exact squared second-largest spectral gap `τ² = 5 / 9` of `SimpleGraph.dodecahedronGraph`. -/
theorem secondLargestSpectralGap_dodecahedronGraph_sq :
    secondLargestSpectralGap SimpleGraph.dodecahedronGraph ^ 2 = 5 / 9 := by
  let f₀ : Fin 20 → ℝ := fun v ↦ if v ∈ dodecahedronCyanSet then 1 else -1
  have hf₀_sum : ∑ v : Fin 20, f₀ v = 0 := by
    rw [sum_fin20]; norm_num [f₀, dodecahedronCyanSet_def]
  have hf₀_sq : 0 < ∑ v : Fin 20, f₀ v ^ 2 := by
    rw [sum_fin20]; norm_num [f₀, dodecahedronCyanSet_def]
  have hf₀_eq :
      (∑ w : Fin 20, (∑ u ∈ SimpleGraph.dodecahedronGraph.neighborFinset w, f₀ u) ^ 2) =
        5 * ∑ v : Fin 20, f₀ v ^ 2 := by
    rw [dodecahedron_neighbor_sum_sq, sum_fin20]; norm_num [f₀, dodecahedronCyanSet_def]
  rw [regular_sos_secondLargestSpectralGap_sq_eq SimpleGraph.isRegularOfDegree_dodecahedronGraph
    (by decide) dodecahedron_sos_bound hf₀_sum hf₀_sq hf₀_eq]
  norm_num

end DodecahedronGraph

end Papers.arxiv_2606_08061
