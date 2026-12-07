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
public import Papers.arxiv_2606_08061.LowerBounds
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Structural Properties and Lower Bounds for the Two-Step Cheeger Constant

This module formalizes the general structural properties and lower bounds for the two-step
Cheeger constant `h̃(G)` of Beers–Mulas–Petr (`arXiv:2606.08061v2`), all proved under standard
Lean axioms:

1. **Sharp upper bound and equality characterization**: `h̃(S) ≤ 1`, `h̃(G) ≤ 1`, and
   `h̃(G) = 1 ↔ G.IsBipartite ∨ ¬ G.Connected` on nonempty graphs without isolated vertices.
2. **Sedrakyan's inequality, open-neighborhood volume lower bound, and Chung's upper bound**:
   `vol(S) / vol(N(S)) ≤ h̃(S) ≤ h̃(G)` on `SimpleGraph.finsetNeighborFinset` for nonempty subsets
   `S` with `2 * vol(S) ≤ vol(V)`, together with the sharp upper bounds
   `vol(S) / vol(N(S)) ≤ τ(G)² + (1 - τ(G)²) * (vol(S) / vol(V))` and
   `vol(S) / vol(N(S)) ≤ (τ(G)² + 1) / 2` and the `SimpleGraph.cycleGraph 4` equality witness.
3. **Bipartite graphs and half-volume partitions**: `h̃(G) = 1` and `τ(G) = 1` on bipartite
   graphs, `1 / 2 ≤ h̃(G)` whenever a subset has volume `vol(V) / 2`, and `1 / 2 ≤ h̃(G)` on
   even-order regular graphs.
4. **Equitable neighborhood partitions and extremal coloring lower bound**: `ν ≤ h̃(G)` when
   `e(w, S) / deg(w) = ν` on `N(S)`, the Coutinho–Grandsire–Passos equitability theorem for
   colorings attaining `λₙ = χ / (χ - 1)`, the resulting bound `1 / (χ - 1) ≤ h̃(G)`, and its
   sharpness on bipartite graphs and `SimpleGraph.cycleGraph 3`.
5. **Complement symmetry**: `h̃(Sᶜ) = h̃(S)` whenever `2 * vol(S) = vol(V)`.

## Main declarations

- `Papers.arxiv_2606_08061.twoStepExpansion_le_one`,
  `Papers.arxiv_2606_08061.twoStepCheegerConstant_le_one`,
  `Papers.arxiv_2606_08061.twoStepCheegerConstant_eq_one_iff`.
- `Papers.arxiv_2606_08061.sedrakyan_ineq`,
  `Papers.arxiv_2606_08061.vol_div_vol_finsetNeighborFinset_le_twoStepExpansion`,
  `Papers.arxiv_2606_08061.vol_div_vol_finsetNeighborFinset_le_twoStepCheegerConstant`,
  `Papers.arxiv_2606_08061.max_vol_div_vol_finsetNeighborFinset_le_twoStepCheegerConstant`,
  `Papers.arxiv_2606_08061.vol_div_vol_finsetNeighborFinset_le_sq_secondLargestSpectralGap_add`,
  `vol_div_vol_finsetNeighborFinset_le_sq_secondLargestSpectralGap_add_one_div_two`,
  `max_vol_div_vol_finsetNeighborFinset_le_sq_secondLargestSpectralGap_add_one_div_two`,
  `Papers.arxiv_2606_08061.cycleGraph_four_chung_lemma_counterexample`.
- `Papers.arxiv_2606_08061.IsBipartite.twoStepCheegerConstant_eq_one`,
  `Papers.arxiv_2606_08061.IsBipartite.secondLargestSpectralGap_eq_one`,
  `Papers.arxiv_2606_08061.one_half_le_twoStepCheegerConstant_of_exists_vol_eq_half`,
  `Papers.arxiv_2606_08061.IsRegularOfDegree.one_half_le_twoStepCheegerConstant_of_even_card`.
- `Papers.arxiv_2606_08061.twoStepCheegerConstant_ge_of_equitable`,
  `Papers.arxiv_2606_08061.equitable_coloring_of_normLapEigenvalue_last_eq`,
  `Papers.arxiv_2606_08061.one_div_chromaticNumber_sub_one_le_twoStepCheegerConstant`,
  `Papers.arxiv_2606_08061.bipartite_coloring_bound_sharp`,
  `Papers.arxiv_2606_08061.cycleGraph_three_coloring_bound_sharp`.
- `Papers.arxiv_2606_08061.twoStepExpansion_compl_eq_of_vol_eq_half`.

## Source correspondence

Corresponds to Section 4 of `Cheeger.tex` (`arXiv:2606.08061v2`):
- `\label{prop:h1}`, Remark 4.4 (`\label{rmk:geom}`, `Cheeger.tex:492-504`), Corollary 4.7
  (`Cheeger.tex:533-538`),
  Remark 4.11 (`Cheeger.tex:612-616`), and Proposition 4.12 (`Cheeger.tex:620-635`).

## Formalization Notes

See `README.md#formalization-notes`: Remark 4.4 (`\label{rmk:geom}`, `Cheeger.tex:494-500`)
writes strict `>` when quoting Chung (1997), Lemma 6.2, whereas the sharp inequality holds with
`≥` (`vol_div_vol_finsetNeighborFinset_le_sq_secondLargestSpectralGap_add`) and equality `1 = 1`
occurs across all three displayed expressions on the connected non-complete `4`-cycle
`SimpleGraph.cycleGraph 4` at `S = {0, 2}` (`cycleGraph_four_chung_lemma_counterexample`).
-/

public section

open Finset Matrix SimpleGraph
open scoped InnerProductSpace

namespace Papers.arxiv_2606_08061

section UpperBoundAndCharacterization

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Universal upper bound `h̃(S) ≤ 1` for every vertex subset `S`. -/
theorem twoStepExpansion_le_one (hdeg : ∀ v : V, 0 < G.degree v) (S : Finset V) :
    twoStepExpansion G S ≤ 1 := by
  rw [twoStepExpansion_eq_twoStepRayleigh_indicator G hdeg S]
  exact twoStepRayleigh_le_one G _

/-- Universal upper bound `h̃(G) ≤ 1` on the two-step Cheeger constant. -/
theorem twoStepCheegerConstant_le_one (hdeg : ∀ v : V, 0 < G.degree v) :
    twoStepCheegerConstant G ≤ 1 := by
  rw [twoStepCheegerConstant_def]
  split_ifs with h
  · obtain ⟨S, _, hS⟩ :=
      Finset.mem_image.mp (Finset.max'_mem ((halfVolumeSubsets G).image (twoStepExpansion G)) _)
    rw [← hS]
    exact twoStepExpansion_le_one G hdeg S
  · exact zero_le_one

private lemma twoStepExpansion_eq_one_of_edgeCutCount_eq_zero [DecidableEq V]
    (hdeg : ∀ v : V, 0 < G.degree v) {S : Finset V} (hS : S.Nonempty)
    (hcut : G.edgeCutCount S = 0) :
    twoStepExpansion G S = 1 := by
  have hno_edge : ∀ u v : V, u ∈ S → v ∉ S → ¬ G.Adj u v := by
    intro u v hu hv hadj
    rw [G.edgeCutCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcut
    exact hcut (Finset.mem_univ (u, v)) ⟨hu, hv, hadj⟩
  have hdegIn : ∀ w : V, G.degreeIn S w = if w ∈ S then G.degree w else 0 := by
    intro w
    rw [G.degreeIn_def, G.neighborFinsetIn_def]
    by_cases hw : w ∈ S
    · have hfilt : S.filter (G.Adj w) = G.neighborFinset w := by
        ext v
        simp only [Finset.mem_filter, G.mem_neighborFinset]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by_contra fun hv ↦ hno_edge w v hw hv h, h⟩⟩
      simp [hw, hfilt, G.card_neighborFinset_eq_degree]
    · have hfilt : S.filter (G.Adj w) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v hv hadj
        exact hno_edge v w hv hw hadj.symm
      simp [hw, hfilt]
  have hsum : (∑ w : V, ((G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ))) = (G.vol S : ℝ) := by
    have hterm : ∀ w : V, ((G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ)) =
        if w ∈ S then (G.degree w : ℝ) else 0 := by
      intro w
      rw [hdegIn w]
      by_cases hw : w ∈ S
      · have hdw : (G.degree w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg w).ne'
        simp only [hw, ↓reduceIte]
        field_simp [hdw]
      · simp [hw]
    simp_rw [hterm, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (· ∈ S) = S := by ext v; simp
    rw [hfilt, G.vol_def, Nat.cast_sum]
  have hvpos : (G.vol S : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (G.vol_pos_of_nonempty hdeg hS).ne'
  rw [twoStepExpansion_def, hsum, one_div, inv_mul_cancel₀ hvpos]

private lemma exists_halfVolume_twoStepExpansion_eq_one_of_coloring_two
    [Nonempty V] (hdeg : ∀ v : V, 0 < G.degree v) (c : G.Coloring (Fin 2)) :
    ∃ S ∈ halfVolumeSubsets G, twoStepExpansion G S = 1 := by
  classical
  let S₀ : Finset V := Finset.univ.filter fun v ↦ c v = 0
  let S₁ : Finset V := Finset.univ.filter fun v ↦ c v = 1
  have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  have hcompl : S₀ᶜ = S₁ := by
    ext v
    simp only [S₀, S₁, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h01 (c v) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hdegIn : ∀ w : V, G.degreeIn S₀ w = if w ∈ S₀ then 0 else G.degree w := by
    intro w
    rw [G.degreeIn_def, G.neighborFinsetIn_def]
    by_cases hw : w ∈ S₀
    · have hcw : c w = 0 := (Finset.mem_filter.mp hw).2
      have hfilt : S₀.filter (G.Adj w) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v hv hadj
        exact c.valid hadj (hcw.trans (Finset.mem_filter.mp hv).2.symm)
      simp [hw, hfilt]
    · have hcw : c w ≠ 0 := fun h ↦ hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)
      have hcw1 : c w = 1 := (h01 (c w)).resolve_left hcw
      have hfilt : S₀.filter (G.Adj w) = G.neighborFinset w := by
        ext v
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, G.mem_neighborFinset]
        refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
        have hne : c w ≠ c v := c.valid h
        rcases h01 (c v) with hv0 | hv1
        · exact hv0
        · exact False.elim (hne (hcw1.trans hv1.symm))
      simp [hw, hfilt, G.card_neighborFinset_eq_degree]
  have hvol_eq : G.vol S₀ = G.vol S₁ := by
    have hs := sum_degreeIn_eq_vol G S₀
    simp_rw [hdegIn, Finset.sum_ite, Finset.sum_const_zero, zero_add] at hs
    have hnot : (Finset.univ.filter fun x ↦ x ∉ S₀) = S₀ᶜ := by ext x; simp
    rw [hnot, hcompl, ← G.vol_def] at hs
    exact hs.symm
  have hvol_add := G.vol_add_vol_compl S₀
  rw [hcompl, ← hvol_eq] at hvol_add
  have hv_univ_pos : 0 < G.vol Finset.univ :=
    G.vol_pos_of_nonempty hdeg ⟨‹Nonempty V›.some, Finset.mem_univ _⟩
  have hS₀_pos : 0 < G.vol S₀ := by omega
  have hS₀_ne : S₀.Nonempty := by
    rw [G.vol_pos_iff] at hS₀_pos
    obtain ⟨u, hu, _⟩ := hS₀_pos
    exact ⟨u, hu⟩
  have hsum : (∑ w : V, ((G.degreeIn S₀ w : ℝ) ^ 2 / (G.degree w : ℝ))) = (G.vol S₁ : ℝ) := by
    have hterm : ∀ w : V, ((G.degreeIn S₀ w : ℝ) ^ 2 / (G.degree w : ℝ)) =
        if w ∈ S₁ then (G.degree w : ℝ) else 0 := by
      intro w
      rw [hdegIn w, ← hcompl]
      by_cases hw : w ∈ S₀
      · have hw' : w ∉ S₀ᶜ := by simp [hw]
        simp [hw, hw']
      · have hw' : w ∈ S₀ᶜ := Finset.mem_compl.mpr hw
        have hdw : (G.degree w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg w).ne'
        simp only [hw, hw', ↓reduceIte]
        field_simp [hdw]
    simp_rw [hterm, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (· ∈ S₁) = S₁ := by ext v; simp
    rw [hfilt, G.vol_def, Nat.cast_sum]
  refine ⟨S₀, (mem_halfVolumeSubsets G).mpr ⟨hS₀_ne, by omega⟩, ?_⟩
  have hv0_ne : (G.vol S₀ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (G.vol_pos_of_nonempty hdeg hS₀_ne).ne'
  rw [twoStepExpansion_def, hsum, ← hvol_eq, one_div, inv_mul_cancel₀ hv0_ne]

/-- On any nonempty graph without isolated vertices, `h̃(G) = 1` if and only if `G` is bipartite
or disconnected. -/
theorem twoStepCheegerConstant_eq_one_iff [Nonempty V] (hdeg : ∀ v : V, 0 < G.degree v) :
    twoStepCheegerConstant G = 1 ↔ G.IsBipartite ∨ ¬ G.Connected := by
  classical
  have hcard := two_le_card_of_forall_degree_pos G hdeg
  constructor
  · intro h1
    obtain ⟨S, hS_mem, hS_eq⟩ := exists_halfVolumeSubsets_eq_twoStepCheegerConstant G hcard
    rw [h1] at hS_eq
    obtain ⟨hSne, hvol⟩ := (mem_halfVolumeSubsets G).mp hS_mem
    let vV : ℝ := G.vol Finset.univ
    let vS : ℝ := G.vol S
    have hvS_pos : 0 < vS := Nat.cast_pos.mpr (G.vol_pos_of_nonempty hdeg hSne)
    have h2vS : 2 * vS ≤ vV := by dsimp only [vS, vV]; exact_mod_cast hvol
    have hvV_pos : 0 < vV := by linarith
    let c : ℝ := vS / vV
    let f : V → ℝ := Set.indicator (↑S : Set V) (1 : V → ℝ)
    let g : V → ℝ := f - c • (1 : V → ℝ)
    have hf1 : G.degInner f 1 = vS := by
      dsimp only [vS]
      rw [G.degInner_def, G.vol_def, Nat.cast_sum]
      have hfilt : Finset.univ.filter (· ∈ S) = S := by ext v; simp
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : u ∈ S <;> simp [f, hu]
    have h11 : G.degInner 1 1 = vV := by
      dsimp only [vV]
      rw [G.degInner_def, G.vol_def, Nat.cast_sum]
      simp
    have hff : G.degInner f f = vS := by
      dsimp only [vS]
      rw [G.degInner_def, G.vol_def, Nat.cast_sum]
      have hfilt : Finset.univ.filter (· ∈ S) = S := by ext v; simp
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : u ∈ S <;> simp [f, hu]
    have hg1 : G.degInner g 1 = 0 := by
      rw [G.degInner_sub_left, G.degInner_smul_left, hf1, h11]
      dsimp only [c]
      field_simp [hvV_pos.ne']
      ring
    have hg_ne : g ≠ 0 := by
      intro hg0
      obtain ⟨u₀, hu₀⟩ := hSne
      have hgu₀ := congrFun hg0 u₀
      simp only [g, f, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
        Set.indicator_of_mem (Finset.mem_coe.mpr hu₀), Pi.zero_apply, sub_eq_zero] at hgu₀
      have hc1 : c = 1 := hgu₀.symm
      dsimp only [c] at hc1
      rw [div_eq_one_iff_eq hvV_pos.ne'] at hc1
      linarith
    have hgg_pos : 0 < G.degInner g g := G.degInner_self_pos_of_ne_zero hdeg hg_ne
    have hf_decomp : f = c • (1 : V → ℝ) + g := by simp [g]
    have hM1 : twoStepWalkMatrix G *ᵥ (1 : V → ℝ) = 1 := by
      rw [twoStepWalkMatrix_def, ← Matrix.mulVec_mulVec (1 : V → ℝ),
        G.normWalkMatrix_mulVec_one hdeg, G.normWalkMatrix_mulVec_one hdeg]
    have hff_expand : G.degInner f f = c ^ 2 * vV + G.degInner g g := by
      calc G.degInner f f
          = G.degInner (c • (1 : V → ℝ) + g) (c • (1 : V → ℝ) + g) := by rw [← hf_decomp]
        _ = c ^ 2 * G.degInner 1 1 + 2 * c * G.degInner g 1 + G.degInner g g := by
            rw [G.degInner_add_left, G.degInner_add_right, G.degInner_add_right,
              G.degInner_smul_left, G.degInner_smul_right, G.degInner_smul_left,
              G.degInner_smul_right, G.degInner_comm 1 g]
            ring
        _ = c ^ 2 * vV + G.degInner g g := by rw [h11, hg1]; ring
    have hMg1 : G.degInner (twoStepWalkMatrix G *ᵥ g) 1 = 0 := by
      rw [degInner_twoStepWalkMatrix_comm, hM1, hg1]
    have hMff_expand : G.degInner (twoStepWalkMatrix G *ᵥ f) f =
        c ^ 2 * vV + G.degInner (twoStepWalkMatrix G *ᵥ g) g := by
      have hMf : twoStepWalkMatrix G *ᵥ f = c • (1 : V → ℝ) + twoStepWalkMatrix G *ᵥ g := by
        rw [hf_decomp, Matrix.mulVec_add, Matrix.mulVec_smul, hM1]
      calc G.degInner (twoStepWalkMatrix G *ᵥ f) f
          = G.degInner (c • (1 : V → ℝ) + twoStepWalkMatrix G *ᵥ g) (c • (1 : V → ℝ) + g) := by
            rw [hMf, ← hf_decomp]
        _ = c ^ 2 * G.degInner 1 1 + c * G.degInner g 1 +
              c * G.degInner (twoStepWalkMatrix G *ᵥ g) 1 +
              G.degInner (twoStepWalkMatrix G *ᵥ g) g := by
            rw [G.degInner_add_left, G.degInner_add_right, G.degInner_add_right,
              G.degInner_smul_left, G.degInner_smul_right, G.degInner_smul_left,
              G.degInner_smul_right, G.degInner_comm 1 g]
            ring
        _ = c ^ 2 * vV + G.degInner (twoStepWalkMatrix G *ᵥ g) g := by rw [h11, hg1, hMg1]; ring
    have hRQ_f : twoStepRayleigh G f = 1 := by
      rw [← twoStepExpansion_eq_twoStepRayleigh_indicator G hdeg S]; exact hS_eq
    have hMff_eq_ff : G.degInner (twoStepWalkMatrix G *ᵥ f) f = G.degInner f f := by
      rw [twoStepRayleigh_def] at hRQ_f
      have hff_ne : G.degInner f f ≠ 0 := by linarith
      exact (div_eq_one_iff_eq hff_ne).mp hRQ_f
    have hMgg_eq_gg : G.degInner (twoStepWalkMatrix G *ᵥ g) g = G.degInner g g := by linarith
    have hRQ_g : twoStepRayleigh G g = 1 := by
      rw [twoStepRayleigh_def, hMgg_eq_gg, div_self hgg_pos.ne']
    have htau_sq : 1 ≤ secondLargestSpectralGap G ^ 2 := by
      rw [← hRQ_g]
      exact twoStepRayleigh_le_sq_secondLargestSpectralGap G hdeg hg1
    have htau_eq : secondLargestSpectralGap G = 1 := by
      refine le_antisymm (secondLargestSpectralGap_le_one G) ?_
      by_contra hlt
      push Not at hlt
      have hsq_lt : secondLargestSpectralGap G ^ 2 < 1 := by
        nlinarith [secondLargestSpectralGap_nonneg G]
      linarith
    by_cases hconn : G.Connected
    · left
      obtain ⟨i, hi_pos, hi_eq⟩ :=
        exists_abs_one_sub_normLapEigenvalue_eq_secondLargestSpectralGap G hcard
      rw [htau_eq, normLapEigenvalue_eq_one_sub_normAdjEigenvalue, sub_sub_cancel] at hi_eq
      have hμ1_lt : G.normAdjEigenvalue ⟨1, hcard⟩ < 1 :=
        hconn.normAdjEigenvalue_one_lt_one hcard
      have h1_le_i : (⟨1, hcard⟩ : Fin (Fintype.card V)) ≤ i := Fin.mk_le_mk.mpr hi_pos
      have hμi_lt : G.normAdjEigenvalue i < 1 :=
        (G.normAdjEigenvalue_antitone h1_le_i).trans_lt hμ1_lt
      have hμi_neg : G.normAdjEigenvalue i = -1 := by
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hi_eq with hpos | hneg
        · linarith
        · exact hneg
      let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
      have hi_le_last : i ≤ last := Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.is_lt)
      have hlast_eq : G.normAdjEigenvalue last = -1 :=
        le_antisymm ((G.normAdjEigenvalue_antitone hi_le_last).trans_eq hμi_neg)
          (G.neg_one_le_normAdjEigenvalue last)
      exact (hconn.normAdjEigenvalue_last_eq_neg_one_iff hcard).mp hlast_eq
    · exact Or.inr hconn
  · rintro (⟨⟨c⟩⟩ | hnot)
    · obtain ⟨S, hS_mem, hS_eq⟩ :=
        exists_halfVolume_twoStepExpansion_eq_one_of_coloring_two G hdeg c
      obtain ⟨hSne, hvol⟩ := (mem_halfVolumeSubsets G).mp hS_mem
      exact le_antisymm (twoStepCheegerConstant_le_one G hdeg)
        (hS_eq ▸ twoStepExpansion_le_twoStepCheegerConstant G hSne hvol)
    · obtain ⟨C, hCne, hCn, hcut⟩ := G.exists_edgeCutCount_eq_zero_of_not_connected hnot
      have hCc_ne : Cᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ hCn (by
        ext x
        have hx := Finset.notMem_empty x
        rw [← h0, Finset.mem_compl] at hx
        exact iff_of_true (not_not.mp hx) (Finset.mem_univ x))
      have hvol_sum := G.vol_add_vol_compl C
      rcases le_total (G.vol C) (G.vol Cᶜ) with hle | hge
      · have hexp := twoStepExpansion_eq_one_of_edgeCutCount_eq_zero G hdeg hCne hcut
        exact le_antisymm (twoStepCheegerConstant_le_one G hdeg)
          (hexp ▸ twoStepExpansion_le_twoStepCheegerConstant G hCne (by omega))
      · have hexp := twoStepExpansion_eq_one_of_edgeCutCount_eq_zero G hdeg hCc_ne
          ((G.edgeCutCount_compl C).trans hcut)
        exact le_antisymm (twoStepCheegerConstant_le_one G hdeg)
          (hexp ▸ twoStepExpansion_le_twoStepCheegerConstant G hCc_ne (by omega))

end UpperBoundAndCharacterization

section NeighborhoodLowerBound

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sedrakyan's inequality: `(∑_{i ∈ s} uᵢ)² / (∑_{i ∈ s} vᵢ) ≤ ∑_{i ∈ s} uᵢ² / vᵢ` when `vᵢ > 0`
on `s` and `∑_{i ∈ s} vᵢ > 0`. -/
theorem sedrakyan_ineq {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hv : ∀ i ∈ s, 0 < v i) (hvsum : 0 < ∑ i ∈ s, v i) :
    (∑ i ∈ s, u i) ^ 2 / (∑ i ∈ s, v i) ≤ ∑ i ∈ s, u i ^ 2 / v i := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i ↦ u i / Real.sqrt (v i)) (fun i ↦ Real.sqrt (v i))
  have hprod : (∑ i ∈ s, (u i / Real.sqrt (v i)) * Real.sqrt (v i)) = ∑ i ∈ s, u i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hv i hi)).ne'
  have hsq1 : (∑ i ∈ s, (u i / Real.sqrt (v i)) ^ 2) = ∑ i ∈ s, u i ^ 2 / v i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [div_pow, Real.sq_sqrt (hv i hi).le]
  have hsq2 : (∑ i ∈ s, Real.sqrt (v i) ^ 2) = ∑ i ∈ s, v i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact Real.sq_sqrt (hv i hi).le
  rw [hprod, hsq1, hsq2] at hcs
  exact (div_le_iff₀ hvsum).mpr hcs

/-- Open-neighborhood volume lower bound `vol(S) / vol(N(S)) ≤ h̃(S)` for every nonempty `S`. -/
theorem vol_div_vol_finsetNeighborFinset_le_twoStepExpansion [DecidableEq V]
    (hdeg : ∀ v : V, 0 < G.degree v) {S : Finset V} (hS : S.Nonempty) :
    (G.vol S : ℝ) / (G.vol (G.finsetNeighborFinset S) : ℝ) ≤ twoStepExpansion G S := by
  have hvS_pos : (0 : ℝ) < G.vol S := Nat.cast_pos.mpr (G.vol_pos_of_nonempty hdeg hS)
  have hsum_degIn :
      (∑ w ∈ G.finsetNeighborFinset S, (G.degreeIn S w : ℝ)) = (G.vol S : ℝ) := by
    rw [← Nat.cast_sum, sum_finsetNeighborFinset_degreeIn_eq_vol G S]
  have hN_ne : (G.finsetNeighborFinset S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0, Finset.sum_empty] at hsum_degIn
    linarith
  have hvN_pos : (0 : ℝ) < G.vol (G.finsetNeighborFinset S) :=
    Nat.cast_pos.mpr (G.vol_pos_of_nonempty hdeg hN_ne)
  have hsed := sedrakyan_ineq (G.finsetNeighborFinset S)
    (fun w ↦ (G.degreeIn S w : ℝ)) (fun w ↦ (G.degree w : ℝ))
    (fun w _ ↦ Nat.cast_pos.mpr (hdeg w))
    (by simpa only [G.vol_def, Nat.cast_sum] using hvN_pos)
  rw [hsum_degIn] at hsed
  have hsed' : (G.vol S : ℝ) ^ 2 / (G.vol (G.finsetNeighborFinset S) : ℝ) ≤
      ∑ w ∈ G.finsetNeighborFinset S, ((G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ)) := by
    simpa only [G.vol_def, Nat.cast_sum] using hsed
  calc (G.vol S : ℝ) / (G.vol (G.finsetNeighborFinset S) : ℝ)
      = (1 / (G.vol S : ℝ)) *
          ((G.vol S : ℝ) ^ 2 / (G.vol (G.finsetNeighborFinset S) : ℝ)) := by
        field_simp [hvS_pos.ne']
    _ ≤ (1 / (G.vol S : ℝ)) *
          ∑ w ∈ G.finsetNeighborFinset S, ((G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ)) :=
        mul_le_mul_of_nonneg_left hsed' (one_div_nonneg.mpr hvS_pos.le)
    _ = twoStepExpansion G S := (twoStepExpansion_eq_sum_finsetNeighborFinset G S).symm

/-- Open-neighborhood volume lower bound `vol(S) / vol(N(S)) ≤ h̃(G)` for every nonempty `S` with
`2 * vol(S) ≤ vol(V)`. -/
theorem vol_div_vol_finsetNeighborFinset_le_twoStepCheegerConstant [DecidableEq V]
    (hdeg : ∀ v : V, 0 < G.degree v) {S : Finset V} (hS : S.Nonempty)
    (hvol : 2 * G.vol S ≤ G.vol Finset.univ) :
    (G.vol S : ℝ) / (G.vol (G.finsetNeighborFinset S) : ℝ) ≤ twoStepCheegerConstant G :=
  (vol_div_vol_finsetNeighborFinset_le_twoStepExpansion G hdeg hS).trans
    (twoStepExpansion_le_twoStepCheegerConstant G hS hvol)

/-- Maximum open-neighborhood volume ratio lower bound
`max_{∅ ≠ S ⊆ V, 2 * vol(S) ≤ vol(V)} vol(S) / vol(N(S)) ≤ h̃(G)` on any nonempty graph without
isolated vertices. -/
theorem max_vol_div_vol_finsetNeighborFinset_le_twoStepCheegerConstant [DecidableEq V]
    [Nonempty V] (hdeg : ∀ v : V, 0 < G.degree v) :
    ((halfVolumeSubsets G).image fun S ↦
      (G.vol S : ℝ) / (G.vol (G.finsetNeighborFinset S) : ℝ)).max'
      ((halfVolumeSubsets_nonempty G (two_le_card_of_forall_degree_pos G hdeg)).image _) ≤
      twoStepCheegerConstant G := by
  refine Finset.max'_le _ _ _ fun x hx ↦ ?_
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hSne, hvol⟩ := (mem_halfVolumeSubsets G).mp hS
  exact vol_div_vol_finsetNeighborFinset_le_twoStepCheegerConstant G hdeg hSne hvol

/-- Complement identity and sharp spectral-gap upper bound
`vol(S) / vol(N(S)) ≤ τ(G)² + (1 - τ(G)²) * (vol(S) / vol(V))` for every nonempty subset `S` of a
nonempty graph without isolated vertices. -/
theorem vol_div_vol_finsetNeighborFinset_le_sq_secondLargestSpectralGap_add
    [DecidableEq V] [Nonempty V] (hdeg : ∀ v : V, 0 < G.degree v)
    {S : Finset V} (hS : S.Nonempty) :
    secondLargestSpectralGap G ^ 2 +
        (1 - secondLargestSpectralGap G ^ 2) *
          ((G.vol S : ℝ) / (G.vol Finset.univ : ℝ)) =
      1 - (1 - secondLargestSpectralGap G ^ 2) *
        ((G.vol Sᶜ : ℝ) / (G.vol Finset.univ : ℝ)) ∧
      (G.vol S : ℝ) / (G.vol (G.finsetNeighborFinset S) : ℝ) ≤
        secondLargestSpectralGap G ^ 2 +
          (1 - secondLargestSpectralGap G ^ 2) *
            ((G.vol S : ℝ) / (G.vol Finset.univ : ℝ)) := by
  let vV : ℝ := G.vol Finset.univ
  let vS : ℝ := G.vol S
  let vSc : ℝ := G.vol Sᶜ
  let τ : ℝ := secondLargestSpectralGap G
  have hvV_pos : 0 < vV :=
    Nat.cast_pos.mpr (G.vol_pos_of_nonempty hdeg ⟨‹Nonempty V›.some, Finset.mem_univ _⟩)
  have hv_add : vS + vSc = vV := by
    dsimp only [vS, vSc, vV]
    exact_mod_cast G.vol_add_vol_compl S
  refine ⟨?_, ?_⟩
  · change τ ^ 2 + (1 - τ ^ 2) * (vS / vV) = 1 - (1 - τ ^ 2) * (vSc / vV)
    have hvV_ne : vV ≠ 0 := hvV_pos.ne'
    field_simp [hvV_ne]
    linear_combination (1 - τ ^ 2) * hv_add
  · by_cases hSn : S = Finset.univ
    · have hN_univ : G.finsetNeighborFinset Finset.univ = Finset.univ := by
        ext w
        simp only [Finset.mem_univ, iff_true]
        rw [mem_finsetNeighborFinset_iff_degreeIn_pos, G.degreeIn_univ]
        exact hdeg w
      rw [hSn, hN_univ]
      change vV / vV ≤ τ ^ 2 + (1 - τ ^ 2) * (vV / vV)
      rw [div_self hvV_pos.ne']
      linarith
    · have hSc_ne : Sᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ hSn (by
        ext x
        have hx := Finset.notMem_empty x
        rw [← h0, Finset.mem_compl] at hx
        exact iff_of_true (not_not.mp hx) (Finset.mem_univ x))
      have hvSc_pos : 0 < vSc := Nat.cast_pos.mpr (G.vol_pos_of_nonempty hdeg hSc_ne)
      have hlow := lowerBoundSubsetQuotient_le_sq_secondLargestSpectralGap G hdeg hS hSn
      rw [lowerBoundSubsetQuotient_def] at hlow
      change (vV / vSc) * twoStepExpansion G S - vS / vSc ≤ τ ^ 2 at hlow
      have hmul := mul_le_mul_of_nonneg_right hlow (div_nonneg hvSc_pos.le hvV_pos.le)
      have hlhs : ((vV / vSc) * twoStepExpansion G S - vS / vSc) * (vSc / vV) =
          twoStepExpansion G S - vS / vV := by
        field_simp [hvSc_pos.ne', hvV_pos.ne']
      have hrhs : τ ^ 2 * (vSc / vV) = τ ^ 2 - τ ^ 2 * (vS / vV) := by
        have hvSc_eq : vSc = vV - vS := by linarith
        rw [hvSc_eq]
        field_simp [hvV_pos.ne']
      have hexp_le : twoStepExpansion G S ≤ τ ^ 2 + (1 - τ ^ 2) * (vS / vV) := by linarith
      exact (vol_div_vol_finsetNeighborFinset_le_twoStepExpansion G hdeg hS).trans hexp_le

/-- Half-volume specialization `vol(S) / vol(N(S)) ≤ (τ(G)² + 1) / 2` for every nonempty subset
`S` satisfying `2 * vol(S) ≤ vol(V)`. -/
theorem vol_div_vol_finsetNeighborFinset_le_sq_secondLargestSpectralGap_add_one_div_two
    [DecidableEq V] [Nonempty V] (hdeg : ∀ v : V, 0 < G.degree v)
    {S : Finset V} (hS : S.Nonempty) (hvol : 2 * G.vol S ≤ G.vol Finset.univ) :
    (G.vol S : ℝ) / (G.vol (G.finsetNeighborFinset S) : ℝ) ≤
      (secondLargestSpectralGap G ^ 2 + 1) / 2 := by
  have hle := (vol_div_vol_finsetNeighborFinset_le_sq_secondLargestSpectralGap_add G hdeg hS).2
  have hvV_pos : (0 : ℝ) < G.vol Finset.univ :=
    Nat.cast_pos.mpr (G.vol_pos_of_nonempty hdeg ⟨‹Nonempty V›.some, Finset.mem_univ _⟩)
  have hratio : (G.vol S : ℝ) / (G.vol Finset.univ : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hvV_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : (2 : ℝ) * G.vol S ≤ G.vol Finset.univ := by exact_mod_cast hvol
    linarith
  have htau_sq : secondLargestSpectralGap G ^ 2 ≤ 1 :=
    pow_le_one₀ (secondLargestSpectralGap_nonneg G) (secondLargestSpectralGap_le_one G)
  have hmul :
      (1 - secondLargestSpectralGap G ^ 2) * ((G.vol S : ℝ) / (G.vol Finset.univ : ℝ)) ≤
        (1 - secondLargestSpectralGap G ^ 2) * (1 / 2) :=
    mul_le_mul_of_nonneg_left hratio (sub_nonneg.mpr htau_sq)
  linarith

/-- Maximum open-neighborhood volume ratio upper bound
`max_{∅ ≠ S ⊆ V, 2 * vol(S) ≤ vol(V)} vol(S) / vol(N(S)) ≤ (τ(G)² + 1) / 2` on any nonempty
graph without isolated vertices. -/
theorem max_vol_div_vol_finsetNeighborFinset_le_sq_secondLargestSpectralGap_add_one_div_two
    [DecidableEq V] [Nonempty V] (hdeg : ∀ v : V, 0 < G.degree v) :
    let hne := halfVolumeSubsets_nonempty G (two_le_card_of_forall_degree_pos G hdeg)
    (((halfVolumeSubsets G).image fun S ↦
      (G.vol S : ℝ) / (G.vol (G.finsetNeighborFinset S) : ℝ)).max' (hne.image _)) ≤
      (secondLargestSpectralGap G ^ 2 + 1) / 2 := by
  intro hne
  refine Finset.max'_le _ _ _ fun x hx ↦ ?_
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hSne, hvol⟩ := (mem_halfVolumeSubsets G).mp hS
  exact vol_div_vol_finsetNeighborFinset_le_sq_secondLargestSpectralGap_add_one_div_two
    G hdeg hSne hvol

end NeighborhoodLowerBound

/-- On the connected non-complete `4`-cycle `SimpleGraph.cycleGraph 4` at `S = {0, 2}`,
`vol(S) / vol(N(S)) = 1` and equality `1 = 1` holds across all three spectral-gap neighborhood
volume bounds. -/
theorem cycleGraph_four_chung_lemma_counterexample :
    let G := SimpleGraph.cycleGraph 4
    let S : Finset (Fin 4) := {0, 2}
    let hne := halfVolumeSubsets_nonempty G (by decide)
    G.Connected ∧
      G ≠ ⊤ ∧
      (∀ v : Fin 4, 0 < G.degree v) ∧
      S.Nonempty ∧
      2 * G.vol S ≤ G.vol Finset.univ ∧
      (G.vol S : ℝ) / (G.vol (G.finsetNeighborFinset S) : ℝ) = 1 ∧
      secondLargestSpectralGap G ^ 2 +
          (1 - secondLargestSpectralGap G ^ 2) *
            ((G.vol S : ℝ) / (G.vol Finset.univ : ℝ)) =
        (G.vol S : ℝ) / (G.vol (G.finsetNeighborFinset S) : ℝ) ∧
      (secondLargestSpectralGap G ^ 2 + 1) / 2 =
        (G.vol S : ℝ) / (G.vol (G.finsetNeighborFinset S) : ℝ) ∧
      (secondLargestSpectralGap G ^ 2 + 1) / 2 =
        (((halfVolumeSubsets G).image fun T ↦
          (G.vol T : ℝ) / (G.vol (G.finsetNeighborFinset T) : ℝ)).max' (hne.image _)) := by
  intro G S hne
  have hdeg_eq : ∀ v : Fin 4, G.degree v = 2 := fun v ↦
    SimpleGraph.cycleGraph_degree_three_le (n := 1)
  have hdeg : ∀ v : Fin 4, 0 < G.degree v := fun v ↦ by rw [hdeg_eq v]; decide
  have hSne : S.Nonempty := by decide
  have hvolS : G.vol S = 4 := by
    rw [G.vol_def]
    simp_rw [hdeg_eq]
    decide
  have hvolV : G.vol (Finset.univ : Finset (Fin 4)) = 8 := by
    rw [G.vol_def]
    simp_rw [hdeg_eq]
    decide
  have hvol_le : 2 * G.vol S ≤ G.vol Finset.univ := by omega
  have hNS : G.finsetNeighborFinset S = {1, 3} := by
    ext u
    simp only [SimpleGraph.mem_finsetNeighborFinset, S, Finset.mem_insert, Finset.mem_singleton]
    fin_cases u <;> decide
  have hvolNS : G.vol (G.finsetNeighborFinset S) = 4 := by
    rw [hNS, G.vol_def]
    simp_rw [hdeg_eq]
    decide
  have hratio1 : (G.vol S : ℝ) / (G.vol (G.finsetNeighborFinset S) : ℝ) = 1 := by
    rw [hvolS, hvolNS]
    norm_num
  let c : G.Coloring (Fin 2) :=
    ⟨fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩, by
      intro u v hadj
      fin_cases u <;> fin_cases v <;> revert hadj <;> decide⟩
  have htau_sq : secondLargestSpectralGap G ^ 2 = 1 :=
    (lowerBoundSubsetQuotient_bipartite_eq_one G hdeg c).2
  have hS_mem : S ∈ halfVolumeSubsets G := (mem_halfVolumeSubsets G).mpr ⟨hSne, hvol_le⟩
  have hmax_ge : 1 ≤
      (((halfVolumeSubsets G).image fun T ↦
        (G.vol T : ℝ) / (G.vol (G.finsetNeighborFinset T) : ℝ)).max' (hne.image _)) := by
    rw [← hratio1]
    exact Finset.le_max' _ _
      (Finset.mem_image_of_mem
        (fun T ↦ (G.vol T : ℝ) / (G.vol (G.finsetNeighborFinset T) : ℝ)) hS_mem)
  have hmax_le :
      (((halfVolumeSubsets G).image fun T ↦
        (G.vol T : ℝ) / (G.vol (G.finsetNeighborFinset T) : ℝ)).max' (hne.image _)) ≤ 1 := by
    have hle :=
      max_vol_div_vol_finsetNeighborFinset_le_sq_secondLargestSpectralGap_add_one_div_two G hdeg
    dsimp only at hle
    linarith
  have hmax_eq :
      (((halfVolumeSubsets G).image fun T ↦
        (G.vol T : ℝ) / (G.vol (G.finsetNeighborFinset T) : ℝ)).max' (hne.image _)) = 1 :=
    le_antisymm hmax_le hmax_ge
  refine ⟨SimpleGraph.connected_cycleGraph_add_one,
    mt SimpleGraph.cycleGraph_eq_top_iff.mp (by decide), hdeg, hSne, hvol_le, hratio1, ?_, ?_, ?_⟩
  · rw [htau_sq, hratio1]; ring
  · rw [htau_sq, hratio1]; norm_num
  · rw [htau_sq, hmax_eq]; norm_num

section BipartiteAndHalfVolume

variable {V : Type*} [Fintype V]

/-- On any nonempty bipartite graph without isolated vertices, `h̃(G) = 1`. -/
theorem IsBipartite.twoStepCheegerConstant_eq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    [Nonempty V] (hbip : G.IsBipartite) (hdeg : ∀ v : V, 0 < G.degree v) :
    twoStepCheegerConstant G = 1 :=
  (twoStepCheegerConstant_eq_one_iff G hdeg).mpr (Or.inl hbip)

/-- On any nonempty bipartite graph without isolated vertices, `τ(G) = 1`. -/
theorem IsBipartite.secondLargestSpectralGap_eq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableEq V] [Nonempty V] (hbip : G.IsBipartite) (hdeg : ∀ v : V, 0 < G.degree v) :
    secondLargestSpectralGap G = 1 := by
  have hcard := two_le_card_of_forall_degree_pos G hdeg
  refine le_antisymm (secondLargestSpectralGap_le_one G) ?_
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let C := G.connectedComponentMk v₀
  have hcomp_bip : (G.induce C.supp).IsBipartite := by
    obtain ⟨c⟩ := hbip
    exact ⟨c.comp (SimpleGraph.Embedding.induce C.supp).toHom⟩
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlast : G.normAdjEigenvalue last = -1 :=
    (G.normAdjEigenvalue_last_eq_neg_one_iff).mpr ⟨C, ⟨v₀, rfl, hdeg v₀⟩, hcomp_bip⟩
  have hge := abs_one_sub_normLapEigenvalue_le_secondLargestSpectralGap G
    (i := last) (by dsimp [last]; omega)
  rw [normLapEigenvalue_eq_one_sub_normAdjEigenvalue, sub_sub_cancel, hlast] at hge
  simpa using hge

/-- Whenever a subset `S` satisfies `2 * vol(S) = vol(V)`, `1 / 2 ≤ h̃(G)`. -/
theorem one_half_le_twoStepCheegerConstant_of_exists_vol_eq_half (G : SimpleGraph V)
    [DecidableRel G.Adj] [Nonempty V] (hdeg : ∀ v : V, 0 < G.degree v)
    (hex : ∃ S : Finset V, 2 * G.vol S = G.vol Finset.univ) :
    (1 / 2 : ℝ) ≤ twoStepCheegerConstant G := by
  classical
  obtain ⟨S, hS_vol⟩ := hex
  have hv_univ_pos : 0 < G.vol Finset.univ :=
    G.vol_pos_of_nonempty hdeg ⟨‹Nonempty V›.some, Finset.mem_univ _⟩
  have hvS_pos : 0 < G.vol S := by omega
  have hSne : S.Nonempty := by
    rw [G.vol_pos_iff] at hvS_pos
    obtain ⟨u, hu, _⟩ := hvS_pos
    exact ⟨u, hu⟩
  have hle_N := vol_div_vol_finsetNeighborFinset_le_twoStepCheegerConstant G hdeg hSne (by omega)
  have hN_ne : (G.finsetNeighborFinset S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have hs := sum_finsetNeighborFinset_degreeIn_eq_vol G S
    rw [h0, Finset.sum_empty] at hs
    omega
  have hN_le_V : (G.vol (G.finsetNeighborFinset S) : ℝ) ≤ (G.vol Finset.univ : ℝ) :=
    Nat.cast_le.mpr (G.vol_mono (Finset.subset_univ _))
  have hvN_pos : (0 : ℝ) < G.vol (G.finsetNeighborFinset S) :=
    Nat.cast_pos.mpr (G.vol_pos_of_nonempty hdeg hN_ne)
  have hhalf : (1 / 2 : ℝ) ≤ (G.vol S : ℝ) / (G.vol (G.finsetNeighborFinset S) : ℝ) := by
    have h2 : (2 : ℝ) * G.vol S = G.vol Finset.univ := by exact_mod_cast hS_vol
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hvN_pos]
    linarith
  exact hhalf.trans hle_N

/-- On any nonempty `k`-regular graph (`k ≥ 1`) with an even number of vertices, `1 / 2 ≤ h̃(G)`. -/
theorem IsRegularOfDegree.one_half_le_twoStepCheegerConstant_of_even_card
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) (heven : Even (Fintype.card V)) :
    (1 / 2 : ℝ) ≤ twoStepCheegerConstant G := by
  have hdeg : ∀ v : V, 0 < G.degree v := fun v ↦ by rw [hreg.degree_eq v]; omega
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (n := Fintype.card V / 2) (by simp; omega)
  have hvolS : G.vol S = S.card * k := by
    rw [G.vol_def]
    simp_rw [hreg.degree_eq]
    simp
  have hvolV : G.vol Finset.univ = Fintype.card V * k := by
    rw [G.vol_def]
    simp_rw [hreg.degree_eq]
    simp
  have h2card : 2 * (Fintype.card V / 2) = Fintype.card V := Nat.two_mul_div_two_of_even heven
  refine one_half_le_twoStepCheegerConstant_of_exists_vol_eq_half G hdeg ⟨S, ?_⟩
  rw [hvolS, hvolV, hScard, ← Nat.mul_assoc, h2card]

end BipartiteAndHalfVolume

section EquitableAndColoring

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- If `S` is nonempty with `2 * vol(S) ≤ vol(V)` and every vertex `w ∈ N(S)` satisfies
`e(w, S) / deg(w) = ν`, then `ν ≤ h̃(G)`. -/
theorem twoStepCheegerConstant_ge_of_equitable [DecidableEq V] (hdeg : ∀ v : V, 0 < G.degree v)
    {S : Finset V} (hS : S.Nonempty) (hvol : 2 * G.vol S ≤ G.vol Finset.univ)
    {ν : ℝ} (heq : ∀ w ∈ G.finsetNeighborFinset S, (G.degreeIn S w : ℝ) / (G.degree w : ℝ) = ν) :
    ν ≤ twoStepCheegerConstant G := by
  have hterm : ∀ w ∈ G.finsetNeighborFinset S,
      ((G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ)) = ν * (G.degreeIn S w : ℝ) := by
    intro w hw
    have hdw : (G.degree w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg w).ne'
    have hratio := heq w hw
    rw [div_eq_iff hdw] at hratio
    calc (G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ)
        = ((G.degreeIn S w : ℝ) * (ν * (G.degree w : ℝ))) / (G.degree w : ℝ) := by
          rw [sq, ← hratio]
      _ = ν * (G.degreeIn S w : ℝ) := by field_simp [hdw]
  have hvS_ne : (G.vol S : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (G.vol_pos_of_nonempty hdeg hS).ne'
  have hexp : twoStepExpansion G S = ν := by
    rw [twoStepExpansion_eq_sum_finsetNeighborFinset, Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      ← Nat.cast_sum, sum_finsetNeighborFinset_degreeIn_eq_vol G S]
    field_simp [hvS_ne]
  exact hexp ▸ twoStepExpansion_le_twoStepCheegerConstant G hS hvol

private lemma normWalkMatrix_eigenvector_of_degInner_eq
    (hdeg : ∀ v : V, 0 < G.degree v) {μ : ℝ}
    (hmin : ∀ f : V → ℝ, μ * G.degInner f f ≤ G.degInner f (G.normWalkMatrix *ᵥ f))
    {g : V → ℝ} (heq : G.degInner g (G.normWalkMatrix *ᵥ g) = μ * G.degInner g g) :
    G.normWalkMatrix *ᵥ g = μ • g := by
  have horth : ∀ h : V → ℝ,
      G.degInner (G.normWalkMatrix *ᵥ g) h - μ * G.degInner g h = 0 := by
    intro h
    let b := G.degInner (G.normWalkMatrix *ᵥ g) h - μ * G.degInner g h
    let a := G.degInner h (G.normWalkMatrix *ᵥ h) - μ * G.degInner h h
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * a := by
      intro t
      have hm := hmin (g + t • h)
      have hlhs : G.degInner (g + t • h) (g + t • h) =
          G.degInner g g + 2 * t * G.degInner g h + t ^ 2 * G.degInner h h := by
        rw [G.degInner_add_left, G.degInner_add_right, G.degInner_add_right,
          G.degInner_smul_left, G.degInner_smul_right, G.degInner_smul_left,
          G.degInner_smul_right, G.degInner_comm h g]
        ring
      have hrhs : G.degInner (g + t • h) (G.normWalkMatrix *ᵥ (g + t • h)) =
          G.degInner g (G.normWalkMatrix *ᵥ g) + 2 * t * G.degInner (G.normWalkMatrix *ᵥ g) h +
            t ^ 2 * G.degInner h (G.normWalkMatrix *ᵥ h) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, G.degInner_add_left, G.degInner_add_right,
          G.degInner_add_right, G.degInner_smul_left, G.degInner_smul_right,
          G.degInner_smul_left, G.degInner_smul_right, G.degInner_normWalkMatrix_comm g h,
          G.degInner_comm h (G.normWalkMatrix *ᵥ g)]
        ring
      rw [hlhs, hrhs] at hm
      dsimp only [a, b]
      linarith
    let c : ℝ := |a| + 1
    have hc_pos : 0 < c := by positivity
    have ha_le : a ≤ c := (le_abs_self a).trans (by dsimp [c]; linarith)
    have hspec := hquad (-b / c)
    have hsq_le : (-b / c) ^ 2 * a ≤ (-b / c) ^ 2 * c :=
      mul_le_mul_of_nonneg_left ha_le (sq_nonneg _)
    have hsimp : 2 * (-b / c) * b + (-b / c) ^ 2 * c = -(b ^ 2 / c) := by
      field_simp [hc_pos.ne']
      ring
    have hb2_le : b ^ 2 / c ≤ 0 := by linarith
    have hb2_zero : b ^ 2 = 0 :=
      le_antisymm (by have := (div_le_iff₀ hc_pos).mp hb2_le; linarith) (sq_nonneg b)
    exact sq_eq_zero_iff.mp hb2_zero
  let diff := G.normWalkMatrix *ᵥ g - μ • g
  have hdiff0 : G.degInner diff diff = 0 := by
    have h1 := horth diff
    rwa [← G.degInner_smul_left μ g diff, ← G.degInner_sub_left] at h1
  have hdiff_eq : diff = 0 := by
    ext u
    exact (G.degInner_self_eq_zero_iff diff).mp hdiff0 u (hdeg u).ne'
  exact sub_eq_zero.mp hdiff_eq

/-- Coutinho–Grandsire–Passos equitability theorem: if a nonempty graph without isolated vertices
admits a proper `χ`-coloring (`χ ≥ 2`) and `λₙ = χ / (χ - 1)`, then every color class `Vᵢ` has
equitable neighborhood degrees `e(w, Vᵢ) = deg(w) / (χ - 1)` for `w ∉ Vᵢ` and `0` for `w ∈ Vᵢ`. -/
theorem equitable_coloring_of_normLapEigenvalue_last_eq [DecidableEq V] [Nonempty V]
    (hdeg : ∀ v : V, 0 < G.degree v) {χ : ℕ} (hχ : 2 ≤ χ) (c : G.Coloring (Fin χ))
    (heig : normLapEigenvalue G
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      (χ : ℝ) / ((χ : ℝ) - 1)) (i : Fin χ) (w : V) :
    (G.degreeIn (Finset.univ.filter fun v ↦ c v = i) w : ℝ) =
      if c w = i then 0 else (G.degree w : ℝ) / ((χ : ℝ) - 1) := by
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let r : ℝ := (χ : ℝ) - 1
  have hχ_ge2 : (2 : ℝ) ≤ (χ : ℝ) := Nat.cast_le.mpr hχ
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hχ_ne : (χ : ℝ) ≠ 0 := by linarith
  have hμ_last : G.normAdjEigenvalue last = -1 / r := by
    change normLapEigenvalue G last = (χ : ℝ) / ((χ : ℝ) - 1) at heig
    rw [normLapEigenvalue_eq_one_sub_normAdjEigenvalue] at heig
    have hr_ne' : (χ : ℝ) - 1 ≠ 0 := by dsimp [r] at hr_ne; exact hr_ne
    have h1 : (1 - G.normAdjEigenvalue last) * ((χ : ℝ) - 1) = (χ : ℝ) :=
      ((div_eq_iff hr_ne').mp heig.symm).symm
    dsimp only [r]
    rw [eq_div_iff hr_ne']
    linarith
  let g : Fin χ → V → ℝ := fun j v ↦ if c v = j then r else -1
  have hsum_sq : ∀ u : V, (∑ j : Fin χ, g j u ^ 2) = r * (χ : ℝ) := by
    intro u
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (c u))]
    have herase : (∑ j ∈ Finset.univ.erase (c u), g j u ^ 2) =
        ∑ _j ∈ Finset.univ.erase (c u), (1 : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [g, Ne.symm (Finset.mem_erase.mp hj).1]
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ χ), Nat.cast_one]
    simp only [g, ↓reduceIte]
    dsimp only [r]
    ring
  have hsum_prod : ∀ u v : V, G.Adj u v → (∑ j : Fin χ, g j u * g j v) = -(χ : ℝ) := by
    intro u v hadj
    have hne : c u ≠ c v := c.valid hadj
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (c u))]
    have hcv_mem : c v ∈ Finset.univ.erase (c u) :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hcv_mem]
    have herase : (∑ j ∈ (Finset.univ.erase (c u)).erase (c v), g j u * g j v) =
        ∑ _j ∈ (Finset.univ.erase (c u)).erase (c v), (1 : ℝ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjv : j ≠ c v := (Finset.mem_erase.mp hj).1
      have hju : j ≠ c u := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [g, hju.symm, hjv.symm]
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem hcv_mem,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ χ - 1),
      Nat.cast_sub (by omega : 1 ≤ χ), Nat.cast_one]
    simp only [g, ↓reduceIte, hne, hne.symm]
    dsimp only [r]
    ring
  have hsum_gg : (∑ j : Fin χ, G.degInner (g j) (g j)) =
      r * (χ : ℝ) * (G.vol Finset.univ : ℝ) := by
    simp_rw [G.degInner_def, ← sq]
    rw [Finset.sum_comm]
    have hterm : ∀ u : V, (∑ j : Fin χ, g j u ^ 2 * (G.degree u : ℝ)) =
        r * (χ : ℝ) * (G.degree u : ℝ) := fun u ↦ by
      rw [← Finset.sum_mul, hsum_sq u]
    simp_rw [hterm, ← Finset.mul_sum, G.vol_def, Nat.cast_sum]
  have hdegInner_walk : ∀ j : Fin χ,
      G.degInner (g j) (G.normWalkMatrix *ᵥ g j) =
        ∑ u : V, ∑ v ∈ G.neighborFinset u, g j u * g j v := by
    intro j
    rw [G.degInner_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [G.normWalkMatrix_mulVec_apply]
    have hdu : (G.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg u).ne'
    have hcancel : g j u * ((G.degree u : ℝ)⁻¹ * ∑ v ∈ G.neighborFinset u, g j v) *
        (G.degree u : ℝ) = g j u * ∑ v ∈ G.neighborFinset u, g j v := by
      field_simp [hdu]
    rw [hcancel, Finset.mul_sum]
  have hsum_walk : (∑ j : Fin χ, G.degInner (g j) (G.normWalkMatrix *ᵥ g j)) =
      -(χ : ℝ) * (G.vol Finset.univ : ℝ) := by
    simp_rw [hdegInner_walk]
    rw [Finset.sum_comm]
    have hterm : ∀ u : V, (∑ j : Fin χ, ∑ v ∈ G.neighborFinset u, g j u * g j v) =
        -(χ : ℝ) * (G.degree u : ℝ) := by
      intro u
      rw [Finset.sum_comm]
      have hinner : ∀ v ∈ G.neighborFinset u, (∑ j : Fin χ, g j u * g j v) = -(χ : ℝ) :=
        fun v hv ↦ hsum_prod u v ((G.mem_neighborFinset u v).mp hv)
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, G.card_neighborFinset_eq_degree,
        nsmul_eq_mul, mul_comm]
    simp_rw [hterm, ← Finset.mul_sum, G.vol_def, Nat.cast_sum]
  have hgap_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin χ)),
      0 ≤ r * G.degInner (g j) (G.normWalkMatrix *ᵥ g j) + G.degInner (g j) (g j) := by
    intro j _
    have hray := G.normAdjEigenvalue_last_mul_degInner_le (g j)
    change G.normAdjEigenvalue last * G.degInner (g j) (g j) ≤
      G.degInner (g j) (G.normWalkMatrix *ᵥ g j) at hray
    rw [hμ_last] at hray
    have hmul := mul_le_mul_of_nonneg_left hray hr_pos.le
    have hsimp : r * (-1 / r * G.degInner (g j) (g j)) = -G.degInner (g j) (g j) := by
      field_simp [hr_ne]
    linarith
  have hgap_sum : (∑ j : Fin χ,
      (r * G.degInner (g j) (G.normWalkMatrix *ᵥ g j) + G.degInner (g j) (g j))) = 0 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_walk, hsum_gg]
    ring
  have hgap_i := (Finset.sum_eq_zero_iff_of_nonneg hgap_nonneg).mp hgap_sum i (Finset.mem_univ i)
  have hquad_i : G.degInner (g i) (G.normWalkMatrix *ᵥ g i) =
      G.normAdjEigenvalue last * G.degInner (g i) (g i) := by
    rw [hμ_last]
    have hdiv : G.degInner (g i) (G.normWalkMatrix *ᵥ g i) = -G.degInner (g i) (g i) / r :=
      eq_div_of_mul_eq hr_ne (by rw [mul_comm]; linarith)
    rw [hdiv]
    ring
  have heig_i : G.normWalkMatrix *ᵥ g i = G.normAdjEigenvalue last • g i :=
    normWalkMatrix_eigenvector_of_degInner_eq G hdeg
      G.normAdjEigenvalue_last_mul_degInner_le hquad_i
  have heig_w := congrFun heig_i w
  rw [G.normWalkMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, hμ_last] at heig_w
  let Vi : Finset V := Finset.univ.filter fun v ↦ c v = i
  have hnbr_sum : (∑ v ∈ G.neighborFinset w, g i v) =
      (χ : ℝ) * (G.degreeIn Vi w : ℝ) - (G.degree w : ℝ) := by
    have hsplit : (∑ v ∈ G.neighborFinset w, g i v) =
        (∑ v ∈ (G.neighborFinset w).filter (fun v ↦ c v = i), r) +
          ∑ v ∈ (G.neighborFinset w).filter (fun v ↦ ¬ c v = i), (-1 : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (G.neighborFinset w) (fun v ↦ c v = i)]
      congr 1
      · exact Finset.sum_congr rfl fun v hv ↦ by simp [g, (Finset.mem_filter.mp hv).2]
      · exact Finset.sum_congr rfl fun v hv ↦ by simp [g, (Finset.mem_filter.mp hv).2]
    have hfilt_eq : (G.neighborFinset w).filter (fun v ↦ c v = i) = G.neighborFinsetIn Vi w := by
      ext v
      simp [Vi, G.mem_neighborFinset, G.mem_neighborFinsetIn, and_comm]
    have hcard_not : ((G.neighborFinset w).filter (fun v ↦ ¬ c v = i)).card =
        G.degree w - G.degreeIn Vi w := by
      have htot := Finset.card_filter_add_card_filter_not (s := G.neighborFinset w)
        (p := fun v ↦ c v = i)
      rw [hfilt_eq, ← G.degreeIn_def, G.card_neighborFinset_eq_degree] at htot
      omega
    have hle_deg : G.degreeIn Vi w ≤ G.degree w :=
      (G.degreeIn_mono_set (Finset.subset_univ Vi) w).trans_eq (G.degreeIn_univ w)
    rw [hsplit, hfilt_eq, Finset.sum_const, ← G.degreeIn_def, nsmul_eq_mul, Finset.sum_const,
      hcard_not, nsmul_eq_mul, Nat.cast_sub hle_deg]
    dsimp only [r]
    ring
  have hdw_ne : (G.degree w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg w).ne'
  rw [hnbr_sum] at heig_w
  by_cases hcw : c w = i
  · simp only [g, hcw, ↓reduceIte] at heig_w ⊢
    have h0 : (χ : ℝ) * (G.degreeIn Vi w : ℝ) = 0 := by
      field_simp [hr_ne, hdw_ne] at heig_w
      linarith
    exact (mul_eq_zero.mp h0).resolve_left hχ_ne
  · simp only [g, hcw, ↓reduceIte] at heig_w ⊢
    field_simp [hr_ne, hdw_ne] at heig_w
    dsimp only [r] at heig_w
    have hmul : (χ : ℝ) * ((G.degreeIn Vi w : ℝ) * ((χ : ℝ) - 1)) = (χ : ℝ) * (G.degree w : ℝ) := by
      linear_combination heig_w
    have h1 := mul_left_cancel₀ hχ_ne hmul
    exact (eq_div_iff hr_ne).mpr h1

/-- Lower bound `1 / (χ - 1) ≤ h̃(G)` whenever a nonempty graph `G` without isolated vertices
satisfies `λₙ = χ / (χ - 1)`, where `χ` is the chromatic number of `G`. -/
theorem one_div_chromaticNumber_sub_one_le_twoStepCheegerConstant [DecidableEq V] [Nonempty V]
    (hdeg : ∀ v : V, 0 < G.degree v)
    (heig : normLapEigenvalue G
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      (G.chromaticNumber.toNat : ℝ) / ((G.chromaticNumber.toNat : ℝ) - 1)) :
    (1 : ℝ) / ((G.chromaticNumber.toNat : ℝ) - 1) ≤ twoStepCheegerConstant G := by
  let χ : ℕ := G.chromaticNumber.toNat
  obtain ⟨c⟩ := G.colorable_chromaticNumber_of_fintype
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hpos_v₀ : 0 < (G.neighborFinset v₀).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hdeg v₀
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hpos_v₀
  have hne_col : (c v₀).val ≠ (c w₀).val :=
    Fin.val_ne_of_ne (c.valid ((G.mem_neighborFinset v₀ w₀).mp hw₀))
  have hχ_nat : 2 ≤ χ := by
    have := (c v₀).isLt
    have := (c w₀).isLt
    omega
  let i₀ : Fin χ := ⟨0, by omega⟩
  let S : Finset V := Finset.univ.filter fun v ↦ c v = i₀
  have hdegIn_eq : ∀ w : V, (G.degreeIn S w : ℝ) =
      if c w = i₀ then 0 else (G.degree w : ℝ) / ((χ : ℝ) - 1) :=
    equitable_coloring_of_normLapEigenvalue_last_eq G hdeg hχ_nat c heig i₀
  have hr_pos : (0 : ℝ) < (χ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (χ : ℝ) := Nat.cast_le.mpr hχ_nat
    linarith
  have hvol_rel : (G.vol S : ℝ) = (G.vol Sᶜ : ℝ) / ((χ : ℝ) - 1) := by
    have hsum := sum_degreeIn_eq_vol G S
    have hsum_r : (G.vol S : ℝ) = ∑ w : V, (G.degreeIn S w : ℝ) := by
      rw [← Nat.cast_sum, hsum]
    rw [hsum_r, ← Finset.sum_add_sum_compl S]
    have h1 : (∑ w ∈ S, (G.degreeIn S w : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      simp [hdegIn_eq w, (Finset.mem_filter.mp hw).2]
    have h2 : (∑ w ∈ Sᶜ, (G.degreeIn S w : ℝ)) = (G.vol Sᶜ : ℝ) / ((χ : ℝ) - 1) := by
      have hterm : ∀ w ∈ Sᶜ, (G.degreeIn S w : ℝ) = (G.degree w : ℝ) / ((χ : ℝ) - 1) := by
        intro w hw
        have hcw : c w ≠ i₀ := fun h ↦
          (Finset.mem_compl.mp hw) (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)
        simp [hdegIn_eq w, hcw]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, G.vol_def, Nat.cast_sum]
    rw [h1, h2, zero_add]
  have hv_univ_pos : (0 : ℝ) < G.vol Finset.univ :=
    Nat.cast_pos.mpr (G.vol_pos_of_nonempty hdeg ⟨‹Nonempty V›.some, Finset.mem_univ _⟩)
  have hv_sum_r : (G.vol S : ℝ) + (G.vol Sᶜ : ℝ) = (G.vol Finset.univ : ℝ) := by
    exact_mod_cast G.vol_add_vol_compl S
  have hvS_pos : (0 : ℝ) < G.vol S := by
    by_contra hle0
    push Not at hle0
    have hvS0 : (G.vol S : ℝ) = 0 := le_antisymm hle0 (Nat.cast_nonneg _)
    rw [hvS0, eq_comm, div_eq_zero_iff] at hvol_rel
    rcases hvol_rel with hvSc0 | hr0
    · linarith
    · linarith
  have hSne : S.Nonempty := by
    have hvS_nat : 0 < G.vol S := by exact_mod_cast hvS_pos
    rw [G.vol_pos_iff] at hvS_nat
    obtain ⟨u, hu, _⟩ := hvS_nat
    exact ⟨u, hu⟩
  have hvol_le : 2 * G.vol S ≤ G.vol Finset.univ := by
    have h1 : (1 : ℝ) ≤ (χ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (χ : ℝ) := Nat.cast_le.mpr hχ_nat
      linarith
    have hle_r : (G.vol S : ℝ) ≤ (G.vol Sᶜ : ℝ) := by
      rw [hvol_rel]
      exact div_le_self (Nat.cast_nonneg _) h1
    have hle_nat : G.vol S ≤ G.vol Sᶜ := by exact_mod_cast hle_r
    have hadd := G.vol_add_vol_compl S
    omega
  refine twoStepCheegerConstant_ge_of_equitable G hdeg hSne hvol_le fun w hw ↦ ?_
  have hpos_degIn : 0 < G.degreeIn S w := (mem_finsetNeighborFinset_iff_degreeIn_pos G).mp hw
  have hcw : c w ≠ i₀ := by
    intro hcw
    have h0 := hdegIn_eq w
    simp only [hcw, ↓reduceIte] at h0
    exact (Nat.cast_ne_zero.mpr hpos_degIn.ne') h0
  have hdw_ne : (G.degree w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg w).ne'
  simp only [hdegIn_eq w, hcw, ↓reduceIte]
  dsimp only [χ] at hr_pos ⊢
  field_simp [hdw_ne, hr_pos.ne']

/-- On any nonempty bipartite graph without isolated vertices, `χ = 2`, `λₙ = 2`, and the
coloring lower bound `h̃(G) = 1 / (χ - 1)` holds with equality. -/
theorem bipartite_coloring_bound_sharp [DecidableEq V] [Nonempty V]
    (hbip : G.IsBipartite) (hdeg : ∀ v : V, 0 < G.degree v) :
    G.chromaticNumber.toNat = 2 ∧
      normLapEigenvalue G ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 2 ∧
      twoStepCheegerConstant G = 1 / ((G.chromaticNumber.toNat : ℝ) - 1) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hpos_v₀ : 0 < (G.neighborFinset v₀).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hdeg v₀
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hpos_v₀
  have hadj : G.Adj v₀ w₀ := (G.mem_neighborFinset v₀ w₀).mp hw₀
  have hχ_enat : G.chromaticNumber = 2 :=
    le_antisymm hbip.chromaticNumber_le (G.two_le_chromaticNumber_of_adj hadj)
  have hχ : G.chromaticNumber.toNat = 2 := by rw [hχ_enat]; rfl
  let C := G.connectedComponentMk v₀
  have hcomp_bip : (G.induce C.supp).IsBipartite := by
    obtain ⟨c⟩ := hbip
    exact ⟨c.comp (SimpleGraph.Embedding.induce C.supp).toHom⟩
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlast : G.normAdjEigenvalue last = -1 :=
    (G.normAdjEigenvalue_last_eq_neg_one_iff).mpr ⟨C, ⟨v₀, rfl, hdeg v₀⟩, hcomp_bip⟩
  have hlam : normLapEigenvalue G last = 2 := by
    rw [normLapEigenvalue_eq_one_sub_normAdjEigenvalue, hlast]
    norm_num
  have hh : twoStepCheegerConstant G = 1 := IsBipartite.twoStepCheegerConstant_eq_one hbip hdeg
  refine ⟨hχ, hlam, ?_⟩
  rw [hh, hχ]
  norm_num

end EquitableAndColoring

/-- On the `3`-cycle `SimpleGraph.cycleGraph 3`, `χ = 3`, `λ₃ = 3 / 2`, and `h̃ = 1 / 2`, so the
coloring lower bound `h̃ = 1 / (χ - 1)` holds with equality. -/
theorem cycleGraph_three_coloring_bound_sharp :
    (SimpleGraph.cycleGraph 3).chromaticNumber.toNat = 3 ∧
      normLapEigenvalue (SimpleGraph.cycleGraph 3) ⟨2, by decide⟩ = 3 / 2 ∧
      twoStepCheegerConstant (SimpleGraph.cycleGraph 3) = 1 / 2 ∧
      twoStepCheegerConstant (SimpleGraph.cycleGraph 3) =
        1 / (((SimpleGraph.cycleGraph 3).chromaticNumber.toNat : ℝ) - 1) := by
  let G := SimpleGraph.cycleGraph 3
  have hχ : G.chromaticNumber.toNat = 3 := by
    change (SimpleGraph.cycleGraph 3).chromaticNumber.toNat = 3
    rw [SimpleGraph.cycleGraph_three_eq_top, SimpleGraph.chromaticNumber_top, Fintype.card_fin]
    rfl
  let e : (⊤ : SimpleGraph (Fin 3)) ≃g G :=
    ⟨Equiv.refl (Fin 3), by
      intro u v
      change (SimpleGraph.cycleGraph 3).Adj u v ↔ (⊤ : SimpleGraph (Fin 3)).Adj u v
      rw [SimpleGraph.cycleGraph_three_eq_top]⟩
  have hlam : normLapEigenvalue G ⟨2, by decide⟩ = 3 / 2 := by
    rw [normLapEigenvalue_eq_one_sub_normAdjEigenvalue, e.normAdjEigenvalue_eq]
    have hidx : finCongr (Fintype.card_congr e.toEquiv).symm ⟨2, by decide⟩ = 2 := by decide
    rw [hidx, SimpleGraph.normAdjEigenvalue_top_fin_three]
    norm_num
  have hdeg_eq : ∀ v : Fin 3, G.degree v = 2 := fun v ↦
    SimpleGraph.cycleGraph_degree_three_le (n := 0)
  have hdeg : ∀ v : Fin 3, 0 < G.degree v := fun v ↦ by rw [hdeg_eq v]; decide
  have hh_ge : (1 / 2 : ℝ) ≤ twoStepCheegerConstant G := by
    have heig : normLapEigenvalue G ⟨Fintype.card (Fin 3) - 1,
        Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
        (G.chromaticNumber.toNat : ℝ) / ((G.chromaticNumber.toNat : ℝ) - 1) := by
      have hlast : (⟨Fintype.card (Fin 3) - 1,
          Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ : Fin (Fintype.card (Fin 3))) =
          ⟨2, by decide⟩ := by ext; decide
      rw [hlast, hlam, hχ]
      norm_num
    have hbound := one_div_chromaticNumber_sub_one_le_twoStepCheegerConstant G hdeg heig
    rw [hχ] at hbound
    norm_num at hbound ⊢
    exact hbound
  have hh_le : twoStepCheegerConstant G ≤ 1 / 2 := by
    rw [twoStepCheegerConstant_def]
    split_ifs with hne
    · refine Finset.max'_le _ _ _ fun x hx ↦ ?_
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hSne, hvol⟩ := (mem_halfVolumeSubsets G).mp hS
      have hvolS : G.vol S = 2 * S.card := by
        rw [G.vol_def]
        simp_rw [hdeg_eq]
        simp [mul_comm]
      have hvolV : G.vol (Finset.univ : Finset (Fin 3)) = 6 := by
        rw [G.vol_def]
        simp_rw [hdeg_eq]
        decide
      have hpos_card : 0 < S.card := Finset.card_pos.mpr hSne
      have hcard1 : S.card = 1 := by omega
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hdegIn_u : ∀ w : Fin 3, G.degreeIn {u} w = if w = u then 0 else 1 := by
        intro w
        fin_cases u <;> fin_cases w <;> decide
      rw [twoStepExpansion_def, G.vol_singleton, hdeg_eq u]
      simp_rw [hdeg_eq, hdegIn_u, Fin.sum_univ_three]
      fin_cases u <;> norm_num
    · norm_num
  have hh : twoStepCheegerConstant G = 1 / 2 := le_antisymm hh_le hh_ge
  refine ⟨hχ, hlam, hh, ?_⟩
  rw [hh, hχ]
  norm_num

section ComplementSymmetry

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Complement symmetry `h̃(Sᶜ) = h̃(S)` whenever `2 * vol(S) = vol(V)`. -/
theorem twoStepExpansion_compl_eq_of_vol_eq_half [DecidableEq V]
    (hdeg : ∀ v : V, 0 < G.degree v) {S : Finset V} (hvol : 2 * G.vol S = G.vol Finset.univ) :
    twoStepExpansion G Sᶜ = twoStepExpansion G S := by
  have hvol_sum := G.vol_add_vol_compl S
  have hvol_eq : G.vol Sᶜ = G.vol S := by omega
  have hterm : ∀ w : V, ((G.degreeIn Sᶜ w : ℝ) ^ 2 / (G.degree w : ℝ)) =
      (G.degree w : ℝ) - 2 * (G.degreeIn S w : ℝ) +
        ((G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ)) := by
    intro w
    have hle : G.degreeIn S w ≤ G.degree w :=
      (G.degreeIn_mono_set (Finset.subset_univ S) w).trans_eq (G.degreeIn_univ w)
    have hcompl_w : (G.degreeIn Sᶜ w : ℝ) = (G.degree w : ℝ) - (G.degreeIn S w : ℝ) := by
      rw [degreeIn_compl G S w, Nat.cast_sub hle]
    have hdw : (G.degree w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg w).ne'
    rw [hcompl_w]
    field_simp [hdw]
    ring
  rw [twoStepExpansion_def, twoStepExpansion_def, hvol_eq]
  congr 1
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hv_univ : (∑ w : V, (G.degree w : ℝ)) = (G.vol Finset.univ : ℝ) := by
    rw [G.vol_def, Nat.cast_sum]
  have hv_S : (∑ w : V, (G.degreeIn S w : ℝ)) = (G.vol S : ℝ) := by
    rw [← Nat.cast_sum, sum_degreeIn_eq_vol G S]
  rw [hv_univ, hv_S]
  have hvol_r : (2 : ℝ) * (G.vol S : ℝ) = (G.vol Finset.univ : ℝ) := by exact_mod_cast hvol
  linarith

end ComplementSymmetry

end Papers.arxiv_2606_08061
