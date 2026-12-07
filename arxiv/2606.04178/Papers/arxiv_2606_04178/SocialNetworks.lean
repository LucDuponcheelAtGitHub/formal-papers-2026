module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Guillaume and Tyriana Williams, "A
   Structural Approach to Burning Number", arXiv:2606.04178 (v3), https://arxiv.org/abs/2606.04178.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import PaperLib.Combinatorics.SimpleGraph.BurningBounds
public import Papers.arxiv_2606_04178.MaxDegreeTwo
public import Papers.arxiv_2606_04178.Preliminaries

/-!
# Social Network Burning Simulations and Parameter Deductions

Formalizes the graph density parameter (`Papers.arxiv_2606_04178.graphDensity`,
$|E(G)| / \binom{|V|}{2}$) and center/diameter/radius monotonicity recalled at the end of Section 2
together with the high-density small-diameter / burning-number threshold and the mathematical
deductions and graph realizations for the figures and simulations in Section 1 (Figure 1, `50`-user
Facebook network: `50` vertices with `0` isolated nodes and severe visual edge occlusion making the
adjacency list non-reconstructible from the bitmap) and Section 4 (Subsections 4.1–4.4, Figures
5–8) of Jean Guillaume and Tyriana Williams, *A Structural Approach to Burning Number*
(`arXiv:2606.04178v3`).

## Summary of figure readings and realizations

- **Figure 1 (`SmallFacebookNetwork.png`)**: `50` labeled nodes `1..50` with `0` isolated nodes; no
  metric/burning claim in Section 1, and collinear/overlapping edges make full recovery impossible.
- **Figure 5 (`5Peoplesocialmedia.png`)**: uniquely `pathGraph 5` on `Fin 5` (`|E| = 4`, density
  `2/5`, `rad = 2`, `diam = 4`, `center = {2}`, `b = 3`).
- **Figure 6 (`10Peoplesocialmedia.png`)**: exact `10`-vertex, `18`-edge graph
  `Papers.arxiv_2606_04178.socialSimTenGraph` (`|E| = 18`, density
  `18/45 = 2/5 = graphDensity (pathGraph 5)`, `maxDegree = 5`, `rad = 2`, `diam = 3`,
  `center = {2, 3, 6, 8}`, `b = 3` via strict sequence `![0, 6, 9]`), plus
  `socialSimTenNoChordGraph` (without bottom chord `(1, 5)`, `|E| = 17`, density `17/45`) and
  `socialSimTenBurnTwoGraph_counterexample` (`README.md#formalization-notes`).
- **Figure 7 (`25Peoplesocialmedia.png`)**: `25`-vertex spring layout with heavy line-of-sight
  occlusion precluding unique full-edge recovery; visible non-edges at every vertex imply
  `maxDegree ≤ 22 < 23` and hence `b ≥ 3` via
  `three_le_burningNumber_of_maxDegree_lt_twentyThree`.
  `Papers.arxiv_2606_04178.socialSimTwentyFiveGraph` is a concrete `134`-edge realization of
  the Section 4.3 table parameters `(25, 2, 3, ≤ 3)` (`|E| = 134`, density `67/150 > 2/5`,
  `maxDegree = 19`, `rad = 2`, `diam = 3`, `center = ({0, 7, 19, 23, 24}ᶜ : Set (Fin 25))`,
  `b = 3` via strict sequence `![0, 3, 23]`).
- **Figure 8 (`50Peoplesocialmedia.png`)**: `50`-vertex spring layout with heavy visual occlusion;
  the Section 4.4 summary table reports `(n, Rad, Diam, b(G)) = (50, 1, 2, 2)`, whereas visible
  non-edges in the raster bitmap eliminate any universal vertex (`Rad ≥ 2` in the drawn image).
  `Papers.arxiv_2606_04178.socialSimFiftyGraph` realizes `(50, 1, 2, 2)` via a `coneGraph` over a
  `24`-regular circulant on `Fin 49` (`|E| = 637`, density `13/25 > 67/150`, `rad = 1`, `diam = 2`,
  `center = {49}`, `b = 2` via strict sequence `![49, 0]`).

## Source correspondence

- Section 2 (center, density, metric monotonicity, line 249, `arXiv:2606.04178v3`):
  `Papers.arxiv_2606_04178.graphDensity`, `Papers.arxiv_2606_04178.graphDensity_mono_of_le`,
  `Papers.arxiv_2606_04178.radius_anti_of_le`, `Papers.arxiv_2606_04178.diam_anti_of_le`,
  `Papers.arxiv_2606_04178.isUniversal_mem_center`,
  `Papers.arxiv_2606_04178.center_eq_setOf_isUniversal`,
  `Papers.arxiv_2606_04178.diam_le_two_of_two_mul_card_edgeFinset_gt`,
  `Papers.arxiv_2606_04178.burningNumber_le_three_of_graphDensity_gt`.
- Section 4.1 (`5`-user simulation, lines 339–368):
  `Papers.arxiv_2606_04178.burningNumber_eq_three_of_connected_diam_four_radius_two`,
  `Papers.arxiv_2606_04178.pathGraph_five_social_simulation`.
- Section 4.2 (`10`-user simulation, lines 374–397):
  `Papers.arxiv_2606_04178.two_le_and_burningNumber_le_three_of_connected_diam_three_radius_two`,
  `Papers.arxiv_2606_04178.socialSimTenGraph_invariants`,
  `Papers.arxiv_2606_04178.socialSimTenGraph_density_eq_pathFive`,
  `Papers.arxiv_2606_04178.socialSimTenNoChordGraph_invariants`,
  `Papers.arxiv_2606_04178.socialSimTenBurnTwoGraph_counterexample`.
- Section 4.3 (`25`-user simulation, lines 403–427):
  `Papers.arxiv_2606_04178.three_le_burningNumber_of_maxDegree_lt_twentyThree`,
  `Papers.arxiv_2606_04178.socialSimTwentyFiveGraph_invariants`.
- Section 4.4 (`50`-user simulation, lines 431–455):
  `Papers.arxiv_2606_04178.burningNumber_eq_two_of_connected_diam_two_radius_one`,
  `Papers.arxiv_2606_04178.socialSimFiftyGraph_invariants`,
  `Papers.arxiv_2606_04178.socialSim_density_monotonicity`.
- Section 4 Takeaways (line 461): `Papers.arxiv_2606_04178.diam_anti_of_le`,
  `Papers.arxiv_2606_04178.radius_anti_of_le`, `SimpleGraph.burningNumber_anti`.

## Formalization Notes

See `README.md#formalization-notes` for Section 4.2 (`18/45 = 2/5 = 4/10`, refuting the
strict density increase claim at line 376, plus the `⌈√(4 + 1)⌉` vs `⌈√(3 + 1)⌉` diameter
substitution at line 377) and Section 4.4 (`Rad ≥ 2` in `50Peoplesocialmedia.png` vs `Rad = 1` in
the summary table).
-/

@[expose] public section

namespace Papers.arxiv_2606_04178

open SimpleGraph

/-! ### Graph Density and High-Density Diameter Threshold -/

section GraphDensity

variable {V : Type*} [Fintype V]

/-- The **graph density** $|E(G)| / \binom{|V|}{2} \in \mathbb{Q}$ of a finite simple graph `G`.
Note `(Fintype.card V).choose 2 > 0` whenever `[Nontrivial V]`. -/
def graphDensity (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  (G.edgeFinset.card : ℚ) / ((Fintype.card V).choose 2 : ℚ)

/-- Definitional expansion of `Papers.arxiv_2606_04178.graphDensity`. -/
lemma graphDensity_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphDensity G = (G.edgeFinset.card : ℚ) / ((Fintype.card V).choose 2 : ℚ) := rfl

/-- Graph density is always nonnegative. -/
theorem graphDensity_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] : 0 ≤ graphDensity G :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Graph density is at most `1`. -/
theorem graphDensity_le_one (G : SimpleGraph V) [DecidableRel G.Adj] : graphDensity G ≤ 1 := by
  rw [graphDensity_def]
  rcases Nat.eq_zero_or_pos ((Fintype.card V).choose 2) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]; exact zero_le_one
  · rw [div_le_one (by exact_mod_cast hpos)]
    exact_mod_cast G.card_edgeFinset_le_card_choose_two

/-- Adding edges cannot decrease graph density. -/
theorem graphDensity_mono_of_le {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGH : G ≤ H) : graphDensity G ≤ graphDensity H := by
  rw [graphDensity_def, graphDensity_def]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast Finset.card_le_card (edgeFinset_mono hGH)) (Nat.cast_nonneg _)

/-- On a nontrivial finite vertex type, `graphDensity G = 0` holds if and only if `G = ⊥`. -/
@[simp]
theorem graphDensity_eq_zero_iff_eq_bot [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    graphDensity G = 0 ↔ G = ⊥ := by
  have hpos : 0 < (Fintype.card V).choose 2 := Nat.choose_pos Fintype.one_lt_card
  rw [graphDensity_def, div_eq_zero_iff]
  have hne : (((Fintype.card V).choose 2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  simp only [hne, or_false, Nat.cast_eq_zero, Finset.card_eq_zero]
  classical
  rw [← edgeFinset_bot, edgeFinset_inj]

/-- On a nontrivial finite vertex type, `graphDensity G = 1` holds if and only if `G = ⊤`. -/
@[simp]
theorem graphDensity_eq_one_iff_eq_top [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    graphDensity G = 1 ↔ G = ⊤ := by
  classical
  have hpos : 0 < (Fintype.card V).choose 2 := Nat.choose_pos Fintype.one_lt_card
  have htop_card : (⊤ : SimpleGraph V).edgeFinset.card = (Fintype.card V).choose 2 :=
    card_edgeFinset_top_eq_card_choose_two
  rw [graphDensity_def, div_eq_one_iff_eq (by exact_mod_cast hpos.ne')]
  norm_cast
  have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := edgeFinset_mono le_top
  refine ⟨fun h ↦ edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le hsub (htop_card ▸ h.ge)), ?_⟩
  rintro rfl
  rw [← htop_card]
  congr 1; ext e; simp

/-- Quantitative high-density small-diameter principle: if a finite simple graph `G` on
`n = Fintype.card V ≥ 2` vertices has strictly more than `(n - 1)(n - 2) / 2` edges (written
without division as `(Fintype.card V - 1) * (Fintype.card V - 2) < 2 * G.edgeFinset.card`), then
`G` is connected and `G.diam ≤ 2` (whence `G.burningNumber ≤ 3`). -/
theorem diam_le_two_of_two_mul_card_edgeFinset_gt [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdens : (Fintype.card V - 1) * (Fintype.card V - 2) < 2 * G.edgeFinset.card) :
    G.Connected ∧ G.diam ≤ 2 := by
  classical
  have hn : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hsum_deg : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hcommon : ∀ u w : V, u ≠ w → ¬ G.Adj u w → ∃ z : V, G.Adj u z ∧ G.Adj w z := by
    intro u w huw hnadj
    by_contra! hdisj
    have hdisj_fin : Disjoint (G.neighborFinset u) (G.neighborFinset w) :=
      Finset.disjoint_left.mpr fun z hzu hzw ↦
        hdisj z ((G.mem_neighborFinset u z).mp hzu) ((G.mem_neighborFinset w z).mp hzw)
    have hsub : G.neighborFinset u ∪ G.neighborFinset w ⊆ (Finset.univ.erase u).erase w := by
      intro z hz
      rcases Finset.mem_union.mp hz with hzu | hzw
      · have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hzu
        exact Finset.mem_erase.mpr ⟨fun hzw_eq ↦ hnadj (hzw_eq ▸ huz),
          Finset.mem_erase.mpr ⟨huz.ne', Finset.mem_univ z⟩⟩
      · have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp hzw
        exact Finset.mem_erase.mpr ⟨hwz.ne',
          Finset.mem_erase.mpr ⟨fun hzu_eq ↦ hnadj (hzu_eq ▸ hwz.symm), Finset.mem_univ z⟩⟩
    have hcard_er : ((Finset.univ.erase u).erase w : Finset V).card = Fintype.card V - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      omega
    have hdeg_sum_uw : G.degree u + G.degree w ≤ Fintype.card V - 2 := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
        ← Finset.card_union_of_disjoint hdisj_fin]
      exact (Finset.card_le_card hsub).trans_eq hcard_er
    have hsplit : ∑ v : V, G.degree v =
        G.degree u + G.degree w + ∑ x ∈ (Finset.univ.erase u).erase w, G.degree x := by
      have hu_mem : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
      have hw_mem : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩
      rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ _ hw_mem, add_assoc]
    have hrest_sharp : ∀ x ∈ (Finset.univ.erase u).erase w, G.degree x ≤ Fintype.card V - 2 := by
      intro x hx
      have hnot_both : ¬ (G.Adj x u ∧ G.Adj x w) := fun ⟨hxu, hxw⟩ ↦ hdisj x hxu.symm hxw.symm
      rcases not_and_or.mp hnot_both with hnu | hnw
      · have hsub_x : G.neighborFinset x ⊆ (Finset.univ.erase x).erase u := fun y hy ↦ by
          have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
          exact Finset.mem_erase.mpr ⟨fun hyu ↦ hnu (hyu ▸ hxy),
            Finset.mem_erase.mpr ⟨hxy.ne', Finset.mem_univ y⟩⟩
        have hx_ne_u : x ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
        have hc : ((Finset.univ.erase x).erase u : Finset V).card = Fintype.card V - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx_ne_u.symm, Finset.mem_univ u⟩),
            Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
          omega
        rw [← card_neighborFinset_eq_degree]
        exact (Finset.card_le_card hsub_x).trans_eq hc
      · have hsub_x : G.neighborFinset x ⊆ (Finset.univ.erase x).erase w := fun y hy ↦ by
          have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
          exact Finset.mem_erase.mpr ⟨fun hyw ↦ hnw (hyw ▸ hxy),
            Finset.mem_erase.mpr ⟨hxy.ne', Finset.mem_univ y⟩⟩
        have hx_ne_w : x ≠ w := (Finset.mem_erase.mp hx).1
        have hc : ((Finset.univ.erase x).erase w : Finset V).card = Fintype.card V - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx_ne_w.symm, Finset.mem_univ w⟩),
            Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
          omega
        rw [← card_neighborFinset_eq_degree]
        exact (Finset.card_le_card hsub_x).trans_eq hc
    have hsum_rest' : ∑ x ∈ (Finset.univ.erase u).erase w, G.degree x ≤
        (Fintype.card V - 2) * (Fintype.card V - 2) := by
      calc
        ∑ x ∈ (Finset.univ.erase u).erase w, G.degree x
          ≤ ∑ _x ∈ (Finset.univ.erase u).erase w, (Fintype.card V - 2) :=
            Finset.sum_le_sum hrest_sharp
        _ = (Fintype.card V - 2) * (Fintype.card V - 2) := by simp [hcard_er]
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 2 := ⟨Fintype.card V - 2, by omega⟩
    have ha : Fintype.card V - 2 = k := by omega
    have hb : Fintype.card V - 1 = k + 1 := by omega
    rw [ha] at hdeg_sum_uw hsum_rest'
    rw [hb, ha] at hdens
    nlinarith [hsum_deg, hsplit, hdeg_sum_uw, hsum_rest', hdens]
  have hed_le : ∀ u w : V, G.edist u w ≤ 2 := fun u w ↦ by
    by_cases huw : u = w
    · subst huw; simp
    · by_cases hadj : G.Adj u w
      · exact (edist_le (Adj.toWalk hadj)).trans (by simp)
      · obtain ⟨z, huz, hwz⟩ := hcommon u w huw hadj
        exact (edist_le (Walk.cons huz (Adj.toWalk hwz.symm))).trans (by simp)
  have hconn : G.Connected :=
    ⟨fun u w ↦ edist_ne_top_iff_reachable.mp ((hed_le u w).trans_lt (by decide : (2 : ℕ∞) < ⊤)).ne⟩
  refine ⟨hconn, ?_⟩
  rw [SimpleGraph.diam]
  exact ENat.toNat_le_of_le_natCast (ediam_le_of_edist_le hed_le)

/-- Density threshold for `burningNumber ≤ 3`: on a nontrivial finite simple graph `G`, if
`1 - 2 / (Fintype.card V : ℚ) < graphDensity G`, then `G` is connected, `G.diam ≤ 2`, and
`G.burningNumber ≤ 3`. -/
theorem burningNumber_le_three_of_graphDensity_gt [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdens : (1 : ℚ) - 2 / (Fintype.card V : ℚ) < graphDensity G) :
    G.Connected ∧ G.diam ≤ 2 ∧ G.burningNumber ≤ 3 := by
  have hn : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hpos_n : (0 : ℚ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hpos_c : (0 : ℚ) < ((Fintype.card V).choose 2 : ℚ) := by
    exact_mod_cast Nat.choose_pos hn
  have hcn_eq : (2 * (Fintype.card V).choose 2 : ℚ) =
      (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) := by
    have hnat : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
      rw [Nat.choose_two_right,
        Nat.mul_div_cancel' (Nat.even_mul_pred_self (Fintype.card V)).two_dvd]
    exact_mod_cast (by
      rw [hnat, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]
      norm_num : ((2 * (Fintype.card V).choose 2 : ℕ) : ℚ) =
        (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1))
  have hmul : ((Fintype.card V).choose 2 : ℚ) * (Fintype.card V : ℚ) *
      (1 - 2 / (Fintype.card V : ℚ)) <
      ((Fintype.card V).choose 2 : ℚ) * (Fintype.card V : ℚ) * graphDensity G :=
    mul_lt_mul_of_pos_left hdens (mul_pos hpos_c hpos_n)
  have hlhs : ((Fintype.card V).choose 2 : ℚ) * (Fintype.card V : ℚ) *
      (1 - 2 / (Fintype.card V : ℚ)) =
      ((Fintype.card V).choose 2 : ℚ) * ((Fintype.card V : ℚ) - 2) := by
    rw [mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ hpos_n.ne']
  have hrhs : ((Fintype.card V).choose 2 : ℚ) * (Fintype.card V : ℚ) * graphDensity G =
      (G.edgeFinset.card : ℚ) * (Fintype.card V : ℚ) := by
    rw [graphDensity_def, mul_right_comm, mul_div_cancel₀ _ hpos_c.ne']
  rw [hlhs, hrhs] at hmul
  have h2mul : (2 * ((Fintype.card V).choose 2 : ℚ)) * ((Fintype.card V : ℚ) - 2) <
      (Fintype.card V : ℚ) * (2 * (G.edgeFinset.card : ℚ)) := by
    nlinarith [hmul]
  rw [hcn_eq, mul_assoc] at h2mul
  have hq : ((Fintype.card V : ℚ) - 1) * ((Fintype.card V : ℚ) - 2) <
      2 * (G.edgeFinset.card : ℚ) :=
    lt_of_mul_lt_mul_left h2mul hpos_n.le
  have hnat_edge : (Fintype.card V - 1) * (Fintype.card V - 2) < 2 * G.edgeFinset.card := by
    rw [← @Nat.cast_lt ℚ]
    push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card V),
      Nat.cast_sub (by omega : 2 ≤ Fintype.card V)]
    exact hq
  obtain ⟨hconn, hdiam⟩ := diam_le_two_of_two_mul_card_edgeFinset_gt hnat_edge
  exact ⟨hconn, hdiam, hconn.burningNumber_le_diam_add_one.trans (by omega)⟩

end GraphDensity

/-! ### Metric Monotonicity and Graph Center Lemmas -/

section MetricAndCenter

variable {V : Type*}

/-- Adding edges cannot increase extended radius. -/
theorem radius_anti_of_le {G H : SimpleGraph V} (hGH : G ≤ H) : H.radius ≤ G.radius :=
  iInf_mono fun _ ↦ iSup_mono fun _ ↦ edist_anti hGH

/-- Adding edges cannot increase diameter of a connected finite simple graph. -/
theorem diam_anti_of_le [Finite V] {G H : SimpleGraph V} (hconn : G.Connected) (hGH : G ≤ H) :
    H.diam ≤ G.diam := by
  have hne : G.ediam ≠ ⊤ := by
    have : Nonempty V := hconn.nonempty
    exact connected_iff_ediam_ne_top.mp hconn
  exact ENat.toNat_le_toNat (ediam_anti hGH) hne

/-- Any universal vertex of a nontrivial simple graph belongs to `G.center`. -/
theorem isUniversal_mem_center [Nontrivial V] {G : SimpleGraph V} {u : V}
    (hu : G.IsUniversal u) : u ∈ G.center := by
  rw [mem_center_iff]
  refine le_antisymm ?_ radius_le_eccent
  have hecc : G.eccent u = 1 := (eccent_eq_one_iff u).mpr hu
  have hrad : 1 ≤ G.radius := Order.one_le_iff_ne_zero.mpr G.radius_ne_zero_of_nontrivial
  exact hecc.le.trans hrad

/-- Whenever a nontrivial simple graph has at least one universal vertex, `G.center` is the exact
set of universal vertices. -/
theorem center_eq_setOf_isUniversal [Nontrivial V] {G : SimpleGraph V}
    (hex : ∃ u : V, G.IsUniversal u) : G.center = {u : V | G.IsUniversal u} := by
  obtain ⟨u₀, hu₀⟩ := hex
  have hrad1 : G.radius = 1 :=
    le_antisymm ((radius_le_eccent (u := u₀)).trans ((eccent_eq_one_iff u₀).mpr hu₀).le)
      (Order.one_le_iff_ne_zero.mpr G.radius_ne_zero_of_nontrivial)
  ext u
  change G.eccent u = G.radius ↔ ∀ ⦃v : V⦄, u ≠ v → G.Adj u v
  rw [hrad1, eccent_eq_one_iff]

end MetricAndCenter

/-! ### Helper Bitwise Distance and Metric Lemmas -/

section PrivateHelpers

private lemma ceil_sqrt_five_eq_three : ⌈Real.sqrt ((5 : ℕ) : ℝ)⌉₊ = 3 := by
  refine le_antisymm ?_ (Nat.succ_le_of_lt ?_)
  · rw [Nat.ceil_le, Real.sqrt_le_iff]; norm_num
  · rw [← not_le, Nat.ceil_le, Real.sqrt_le_iff]; norm_num

private lemma ceil_sqrt_four_eq_two : ⌈Real.sqrt ((4 : ℕ) : ℝ)⌉₊ = 2 := by
  refine le_antisymm ?_ (Nat.succ_le_of_lt ?_)
  · rw [Nat.ceil_le, Real.sqrt_le_iff]; norm_num
  · rw [← not_le, Nat.ceil_le, Real.sqrt_le_iff]; norm_num

private lemma ceil_sqrt_three_eq_two : ⌈Real.sqrt ((3 : ℕ) : ℝ)⌉₊ = 2 := by
  refine le_antisymm ?_ (Nat.succ_le_of_lt ?_)
  · rw [Nat.ceil_le, Real.sqrt_le_iff]; norm_num
  · rw [← not_le, Nat.ceil_le, Real.sqrt_le_iff]; norm_num

private lemma exists_testBit_of_ne_zero : ∀ {m c : ℕ}, c < 2 ^ m → c ≠ 0 →
    ∃ k < m, c.testBit k = true
  | 0, c, hc, hne => by
    simp only [Nat.pow_zero, Nat.lt_one_iff] at hc
    exact (hne hc).elim
  | m + 1, c, hc, hne => by
    by_cases hmod : c % 2 = 1
    · refine ⟨0, Nat.succ_pos m, ?_⟩
      simp [Nat.testBit_zero, hmod]
    · have hdiv_ne : c / 2 ≠ 0 := by omega
      have hdiv_lt : c / 2 < 2 ^ m := by
        rw [Nat.pow_succ] at hc; omega
      obtain ⟨k, hk, hbit⟩ := exists_testBit_of_ne_zero hdiv_lt hdiv_ne
      refine ⟨k + 1, Nat.succ_lt_succ hk, ?_⟩
      simpa [Nat.testBit_succ] using hbit

private lemma exists_fin_testBit_of_land_ne_zero {n : ℕ} {a b : ℕ} (ha : a < 2 ^ n)
    (hne : a &&& b ≠ 0) :
    ∃ z : Fin n, a.testBit z.val = true ∧ b.testBit z.val = true := by
  have hle : a &&& b < 2 ^ n := lt_of_le_of_lt Nat.and_le_left ha
  obtain ⟨k, hk, hbit⟩ := exists_testBit_of_ne_zero hle hne
  rw [Nat.testBit_and, Bool.and_eq_true] at hbit
  exact ⟨⟨k, hk⟩, hbit⟩

private lemma not_exists_testBit_of_land_eq_zero {a b : ℕ} (h0 : a &&& b = 0) (k : ℕ) :
    ¬ (a.testBit k = true ∧ b.testBit k = true) := by
  rintro ⟨ha, hb⟩
  have hbit : (a &&& b).testBit k = true := by simp [Nat.testBit_and, ha, hb]
  rw [h0] at hbit
  simp at hbit

private lemma three_le_edist_of_no_short_walk {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hn1 : ¬ G.Adj u v) (hn2 : ∀ z : V, ¬ (G.Adj u z ∧ G.Adj z v)) :
    3 ≤ G.edist u v := by
  by_contra! hlt
  have hle2 : G.edist u v ≤ 2 := Order.le_of_lt_add_one hlt
  have hne_top : G.edist u v ≠ ⊤ := (hle2.trans_lt (by decide : (2 : ℕ∞) < ⊤)).ne
  obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top hne_top
  have hwlen : w.length ≤ 2 := by rw [← ENat.natCast_le_natCast, hw]; exact hle2
  rcases w with _ | @⟨_, z, _, huz, w₁⟩
  · exact hne rfl
  · rcases w₁ with _ | @⟨_, y, _, hzy, w₂⟩
    · exact hn1 huz
    · rcases w₂ with _ | _
      · exact hn2 z ⟨huz, hzy⟩
      · simp only [Walk.length_cons] at hwlen; omega

private lemma edist_le_two_of_mask {n : ℕ} {masks : Fin n → ℕ} {G : SimpleGraph (Fin n)}
    (hadj : ∀ u v : Fin n, G.Adj u v ↔ (masks u).testBit v.val = true)
    (hlt : ∀ u : Fin n, masks u < 2 ^ n)
    {u v : Fin n}
    (h : u = v ∨ G.Adj u v ∨ masks u &&& masks v ≠ 0) :
    G.edist u v ≤ 2 := by
  rcases h with rfl | huv | hland
  · simp
  · exact (edist_le (Adj.toWalk huv)).trans (by simp)
  · obtain ⟨z, hzu, hzv⟩ := exists_fin_testBit_of_land_ne_zero (hlt u) hland
    have huz : G.Adj u z := (hadj u z).mpr hzu
    have hzv' : G.Adj z v := ((hadj v z).mpr hzv).symm
    exact (edist_le (Walk.cons huz (Adj.toWalk hzv'))).trans (by simp)

private lemma edist_le_three_of_adj_edist_le_two {V : Type*} {G : SimpleGraph V} {u c v : V}
    (huc : G.Adj u c) (hcv : G.edist c v ≤ 2) : G.edist u v ≤ 3 := by
  have h1 : G.edist u c ≤ 1 := by simpa using edist_le (Adj.toWalk huc)
  exact (@SimpleGraph.edist_triangle _ G u c v).trans ((add_le_add h1 hcv).trans (by decide))

private lemma three_le_edist_of_mask {n : ℕ} {masks : Fin n → ℕ} {G : SimpleGraph (Fin n)}
    (hadj : ∀ u v : Fin n, G.Adj u v ↔ (masks u).testBit v.val = true)
    {u v : Fin n} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (hzero : masks u &&& masks v = 0) :
    3 ≤ G.edist u v :=
  three_le_edist_of_no_short_walk hne hnadj fun z ⟨huz, hzv⟩ ↦
    not_exists_testBit_of_land_eq_zero hzero z.val
      ⟨(hadj u z).mp huz, (hadj v z).mp hzv.symm⟩

private lemma card_edgeFinset_of_sum_degrees {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hsum : ∑ v : V, G.degree v = 2 * k) :
    G.edgeFinset.card = k := by
  have h := G.sum_degrees_eq_twice_card_edges
  omega

private lemma card_sub_one_le_maxDegree_of_isUniversal {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} (hu : G.IsUniversal u) :
    Fintype.card V - 1 ≤ G.maxDegree := by
  classical
  have hsub : Finset.univ.erase u ⊆ G.neighborFinset u := fun v hv ↦
    (G.mem_neighborFinset u v).mpr (hu (Finset.ne_of_mem_erase hv).symm)
  have hcard : Fintype.card V - 1 ≤ G.degree u := by
    rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ u),
      ← card_neighborFinset_eq_degree]
    exact Finset.card_le_card hsub
  exact hcard.trans (G.degree_le_maxDegree u)

private lemma mod_49_cases (x : ℕ) (hx : x < 98) : x % 49 = if x < 49 then x else x - 49 := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have hsub : x - 49 < 49 := by omega
    exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt hsub)

private lemma edist_le_three_of_cover {V : Type*} {G : SimpleGraph V} {D : Set V}
    (hD : ∀ c ∈ D, ∀ v : V, G.edist c v ≤ 2)
    (hdom : ∀ u : V, ∃ c ∈ D, G.Adj u c) : ∀ u v : V, G.edist u v ≤ 3 := fun u v ↦ by
  obtain ⟨c, hc, huc⟩ := hdom u
  exact edist_le_three_of_adj_edist_le_two huc (hD c hc v)

private lemma radius_eq_two_of_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : V} (hc : ∀ v : V, G.edist c v ≤ 2)
    (hmax : G.maxDegree + 1 < Fintype.card V) : G.radius = 2 := by
  refine le_antisymm ((radius_le_eccent (u := c)).trans (iSup_le hc)) (le_iInf fun u ↦ ?_)
  by_contra! hlt
  have hle1 : G.eccent u ≤ 1 := Order.le_of_lt_add_one hlt
  have huniv : G.IsUniversal u := fun v huv ↦
    (edist_le_one_iff_adj_or_eq.mp (edist_le_eccent.trans hle1)).resolve_right huv
  have hle := card_sub_one_le_maxDegree_of_isUniversal huniv
  omega

private lemma center_eq_of_radius_two {V : Type*} {G : SimpleGraph V} {C : Set V}
    (hrad : G.radius = 2) (hle : ∀ c ∈ C, ∀ v : V, G.edist c v ≤ 2)
    (hwit : ∀ u : V, u ∉ C → ∃ v : V, 3 ≤ G.edist u v) : G.center = C := by
  ext u
  rw [mem_center_iff, hrad]
  constructor
  · intro hecc
    by_contra hnot
    obtain ⟨v, hv⟩ := hwit u hnot
    exact absurd (hv.trans (edist_le_eccent.trans hecc.le)) (by decide)
  · intro hu
    exact le_antisymm (iSup_le (hle u hu)) (hrad ▸ radius_le_eccent)

private lemma exists_three_le_edist_of_mask_fn {n : ℕ} {masks : Fin n → ℕ}
    {G : SimpleGraph (Fin n)}
    (hadj : ∀ u v : Fin n, G.Adj u v ↔ (masks u).testBit v.val = true)
    {C : Set (Fin n)} (far : Fin n → Fin n)
    (hfar : ∀ u : Fin n, u ∉ C →
      u ≠ far u ∧ ¬ ((masks u).testBit (far u).val = true) ∧ masks u &&& masks (far u) = 0) :
    ∀ u : Fin n, u ∉ C → ∃ v : Fin n, 3 ≤ G.edist u v := fun u hu ↦ by
  obtain ⟨hne, hnadj, hzero⟩ := hfar u hu
  exact ⟨far u, three_le_edist_of_mask hadj hne (fun h ↦ hnadj ((hadj u (far u)).mp h)) hzero⟩

private lemma exists_three_le_edist_fin_ten {masks : Fin 10 → ℕ} {G : SimpleGraph (Fin 10)}
    (hadj : ∀ u v : Fin 10, G.Adj u v ↔ (masks u).testBit v.val = true)
    (h0 : 0 ≠ (9 : Fin 10) ∧ ¬ (masks 0).testBit 9 = true ∧ masks 0 &&& masks 9 = 0)
    (h1 : 1 ≠ (9 : Fin 10) ∧ ¬ (masks 1).testBit 9 = true ∧ masks 1 &&& masks 9 = 0)
    (h4 : 4 ≠ (7 : Fin 10) ∧ ¬ (masks 4).testBit 7 = true ∧ masks 4 &&& masks 7 = 0)
    (h5 : 5 ≠ (9 : Fin 10) ∧ ¬ (masks 5).testBit 9 = true ∧ masks 5 &&& masks 9 = 0)
    (h7 : 7 ≠ (4 : Fin 10) ∧ ¬ (masks 7).testBit 4 = true ∧ masks 7 &&& masks 4 = 0)
    (h9 : 9 ≠ (0 : Fin 10) ∧ ¬ (masks 9).testBit 0 = true ∧ masks 9 &&& masks 0 = 0) :
    ∀ u : Fin 10, u ∉ ({2, 3, 6, 8} : Set (Fin 10)) → ∃ v : Fin 10, 3 ≤ G.edist u v := by
  refine exists_three_le_edist_of_mask_fn hadj ![9, 9, 0, 0, 7, 9, 0, 4, 0, 0] fun u hu ↦ ?_
  fin_cases u
  · exact h0
  · exact h1
  · exact (hu (by simp)).elim
  · exact (hu (by simp)).elim
  · exact h4
  · exact h5
  · exact (hu (by simp)).elim
  · exact h7
  · exact (hu (by simp)).elim
  · exact h9

private lemma diam_eq_three_of_edist {V : Type*} {G : SimpleGraph V}
    (hall : ∀ u v : V, G.edist u v ≤ 3) {u₀ v₀ : V} (h3 : G.edist u₀ v₀ = 3) :
    G.diam = 3 := by
  have hediam : G.ediam = 3 :=
    le_antisymm (ediam_le_of_edist_le hall) (h3 ▸ edist_le_ediam (G := G) (u := u₀) (v := v₀))
  rw [SimpleGraph.diam, hediam]; rfl

private lemma isStrictBurningSeq_three_of_masks {n : ℕ} {masks : Fin n → ℕ}
    {G : SimpleGraph (Fin n)}
    (hadj : ∀ u v : Fin n, G.Adj u v ↔ (masks u).testBit v.val = true)
    (hlt : ∀ u : Fin n, masks u < 2 ^ n)
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac3 : (1 : ℕ∞) < G.edist a c)
    (hcov : ∀ y : Fin n,
      (a = y ∨ G.Adj a y ∨ masks a &&& masks y ≠ 0) ∨ (y = b ∨ G.Adj b y) ∨ y = c) :
    IsStrictBurningSeq G 3 ![a, b, c] := by
  refine ⟨?_, fun j k hjk ↦ ?_⟩
  · rw [isBurningSeq_iff]
    intro y
    rcases hcov y with h0 | h1 | rfl
    · refine ⟨0, ?_⟩
      change G.edist a y ≤ ((2 : ℕ) : ℕ∞)
      exact edist_le_two_of_mask hadj hlt h0
    · refine ⟨1, ?_⟩
      rcases h1 with rfl | hadj1
      · simp
      · exact (edist_le (Adj.toWalk hadj1)).trans (by simp)
    · exact ⟨2, by simp⟩
  · change j.val < k.val at hjk
    fin_cases j <;> fin_cases k
    · exact absurd hjk (by decide)
    · change (0 : ℕ∞) < G.edist a b
      exact pos_iff_ne_zero.mpr fun h ↦ hab (edist_eq_zero_iff.mp h)
    · change (1 : ℕ∞) < G.edist a c
      exact hac3
    · exact absurd hjk (by decide)
    · exact absurd hjk (by decide)
    · change (0 : ℕ∞) < G.edist b c
      exact pos_iff_ne_zero.mpr fun h ↦ hbc (edist_eq_zero_iff.mp h)
    · exact absurd hjk (by decide)
    · exact absurd hjk (by decide)
    · exact absurd hjk (by decide)

end PrivateHelpers

/-! ### General Social-Network Parameter Deductions -/

section MetricDeductions

/-- Connected finite simple graphs with `diam = 4` and `radius = 2` satisfy `burningNumber = 3`
(`⌈√(4 + 1)⌉ = 3 ≤ b(G) ≤ 2 + 1`). -/
theorem burningNumber_eq_three_of_connected_diam_four_radius_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hdiam : G.diam = 4) (hrad : G.radius = 2) :
    G.burningNumber = 3 := by
  have h1 := hconn.ceil_sqrt_diam_add_one_le_burningNumber
  have h2 := hconn.burningNumber_le_radius_add_one
  rw [hdiam, ceil_sqrt_five_eq_three] at h1
  have h2' : G.burningNumber ≤ 3 := by rw [hrad] at h2; simpa using h2
  omega

/-- Connected finite simple graphs with `diam = 3` and `radius = 2` satisfy
`2 ≤ burningNumber ≤ 3` (`⌈√(3 + 1)⌉ = 2`, not `3`). -/
theorem two_le_and_burningNumber_le_three_of_connected_diam_three_radius_two {V : Type*}
    [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) (hdiam : G.diam = 3)
    (hrad : G.radius = 2) : 2 ≤ G.burningNumber ∧ G.burningNumber ≤ 3 := by
  have h1 := hconn.ceil_sqrt_diam_add_one_le_burningNumber
  have h2 := hconn.burningNumber_le_radius_add_one
  rw [hdiam, ceil_sqrt_four_eq_two] at h1
  have h2' : G.burningNumber ≤ 3 := by rw [hrad] at h2; simpa using h2
  exact ⟨h1, h2'⟩

private lemma burningNumber_eq_three_of_diam_three_rad_two_maxDeg {V : Type*} [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hdiam : G.diam = 3) (hrad : G.radius = 2)
    (hmax : G.maxDegree + 2 < Fintype.card V) : G.burningNumber = 3 := by
  have hle3 := (two_le_and_burningNumber_le_three_of_connected_diam_three_radius_two
    hconn hdiam hrad).2
  have hge2 := two_le_burningNumber G
  have hne2 : G.burningNumber ≠ 2 := by
    intro h2
    have hge := burningNumber_eq_two_iff_card_sub_two_le_maxDegree.mp h2
    omega
  omega

/-- Connected finite simple graphs with `diam = 2` and `radius = 1` satisfy `burningNumber = 2`
(`⌈√(2 + 1)⌉ = 2 ≤ b(G) ≤ 1 + 1`). -/
theorem burningNumber_eq_two_of_connected_diam_two_radius_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hdiam : G.diam = 2) (hrad : G.radius = 1) :
    G.burningNumber = 2 := by
  have h1 := hconn.ceil_sqrt_diam_add_one_le_burningNumber
  have h2 := hconn.burningNumber_le_radius_add_one
  rw [hdiam, ceil_sqrt_three_eq_two] at h1
  have h2' : G.burningNumber ≤ 2 := by rw [hrad] at h2; simpa using h2
  omega

end MetricDeductions

/-! ### 5-User Network (`pathGraph 5` from `5Peoplesocialmedia.png`) -/

section FiveUserNetwork

/-- Complete graph-theoretic invariants of `pathGraph 5`: connected, `|E| = 4`,
`graphDensity = 2 / 5`, `radius = 2`, `diam = 4`, `center = {2}`, `burningNumber = 3`, and strict
`3`-round burning sequence `![0, 4, 2]`. -/
theorem pathGraph_five_social_simulation :
    (pathGraph 5).Connected ∧
      (pathGraph 5).edgeFinset.card = 4 ∧
      graphDensity (pathGraph 5) = 2 / 5 ∧
      (pathGraph 5).radius = 2 ∧
      (pathGraph 5).diam = 4 ∧
      (pathGraph 5).center = {2} ∧
      (pathGraph 5).burningNumber = 3 ∧
      IsStrictBurningSeq (pathGraph 5) 3 ![0, 4, 2] := by
  have hconn : (pathGraph 5).Connected := (isTree_pathGraph.mpr (by decide)).connected
  have hedge : (pathGraph 5).edgeFinset.card = 4 := by
    refine card_edgeFinset_of_sum_degrees ?_
    have hdeg : ∀ v : Fin 5, (pathGraph 5).degree v = ![1, 2, 2, 2, 1] v := fun v ↦ by
      fin_cases v <;> decide
    rw [Finset.sum_congr rfl fun v _ ↦ hdeg v]
    decide
  have hdens : graphDensity (pathGraph 5) = 2 / 5 := by
    have hch : (5 : ℕ).choose 2 = 10 := by decide
    rw [graphDensity_def, hedge, Fintype.card_fin, hch]
    norm_num
  have hecc : ∀ u : Fin 5, (pathGraph 5).eccent u =
      ((max u.val (4 - u.val) : ℕ) : ℕ∞) := fun u ↦ by
    refine le_antisymm (iSup_le fun v ↦ ?_) ?_
    · rw [edist_pathGraph, Nat.cast_le]
      have hu := u.isLt; have hv := v.isLt; omega
    · rcases le_total (4 - u.val) u.val with h | h
      · rw [Nat.max_eq_left h]
        refine le_trans ?_ (edist_le_eccent (G := pathGraph 5) (u := u) (v := 0))
        rw [edist_pathGraph]; simp
      · rw [Nat.max_eq_right h]
        refine le_trans ?_ (edist_le_eccent (G := pathGraph 5) (u := u) (v := 4))
        rw [edist_pathGraph, Nat.cast_le]
        have hu := u.isLt; dsimp; omega
  have hrad : (pathGraph 5).radius = 2 := by
    refine le_antisymm ?_ (le_iInf fun u ↦ ?_)
    · refine (radius_le_eccent (G := pathGraph 5) (u := 2)).trans_eq ?_
      rw [hecc 2]; rfl
    · rw [hecc u]
      change ((2 : ℕ) : ℕ∞) ≤ ((max u.val (4 - u.val) : ℕ) : ℕ∞)
      rw [Nat.cast_le]
      fin_cases u <;> decide
  have hctr : (pathGraph 5).center = {2} := by
    ext u
    rw [mem_center_iff, hrad, Set.mem_singleton_iff, hecc u]
    fin_cases u <;> decide
  have hdiam : (pathGraph 5).diam = 4 := by
    have hediam : (pathGraph 5).ediam = 4 := by
      refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) ?_
      · rw [edist_pathGraph]
        change ((Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) : ℕ) : ℕ∞) ≤ ((4 : ℕ) : ℕ∞)
        rw [Nat.cast_le]
        have h1 := u.isLt; have h2 := v.isLt; omega
      · refine le_trans ?_ (edist_le_ediam (G := pathGraph 5) (u := 0) (v := 4))
        rw [edist_pathGraph]; rfl
    rw [SimpleGraph.diam, hediam]; rfl
  have hstrict : IsStrictBurningSeq (pathGraph 5) 3 ![0, 4, 2] := by
    refine ⟨?_, fun j k hjk ↦ ?_⟩
    · rw [isBurningSeq_iff]
      intro y
      fin_cases y
      · exact ⟨0, by simp⟩
      · exact ⟨0, by rw [Matrix.cons_val_zero, edist_pathGraph]; decide⟩
      · exact ⟨0, by rw [Matrix.cons_val_zero, edist_pathGraph]; decide⟩
      · exact ⟨1, by
          change (pathGraph 5).edist 4 3 ≤ ((1 : ℕ) : ℕ∞)
          rw [edist_pathGraph]; decide⟩
      · exact ⟨1, by simp⟩
    · change j.val < k.val at hjk
      fin_cases j <;> fin_cases k
      · exact absurd hjk (by decide)
      · change (0 : ℕ∞) < (pathGraph 5).edist 0 4
        rw [edist_pathGraph]; decide
      · change (1 : ℕ∞) < (pathGraph 5).edist 0 2
        rw [edist_pathGraph]; decide
      · exact absurd hjk (by decide)
      · exact absurd hjk (by decide)
      · change (0 : ℕ∞) < (pathGraph 5).edist 4 2
        rw [edist_pathGraph]; decide
      · exact absurd hjk (by decide)
      · exact absurd hjk (by decide)
      · exact absurd hjk (by decide)
  exact ⟨hconn, hedge, hdens, hrad, hdiam, hctr,
    burningNumber_eq_three_of_connected_diam_four_radius_two hconn hdiam hrad, hstrict⟩

end FiveUserNetwork

/-! ### 10-User Network (`10Peoplesocialmedia.png` and `README.md#formalization-notes` §3
Counterexample) -/

section TenUserNetwork

/-- Adjacency bitmasks for the `10`-vertex, `18`-edge graph on `Fin 10`. -/
def socialSimTenMasks : Fin 10 → ℕ :=
  ![0x01e, 0x039, 0x0c1, 0x0c3, 0x123, 0x052, 0x1ac, 0x24c, 0x250, 0x180]

/-- Explicit `10`-vertex, `18`-edge simple graph on `Fin 10`. -/
def socialSimTenGraph : SimpleGraph (Fin 10) where
  Adj u v := (socialSimTenMasks u).testBit v.val = true
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

/-- Decidable adjacency instance for `Papers.arxiv_2606_04178.socialSimTenGraph`. -/
instance instDecidableRelSocialSimTenGraphAdj : DecidableRel socialSimTenGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((socialSimTenMasks u).testBit v.val = true))

private lemma socialSimTenGraph_adj_iff (u v : Fin 10) :
    socialSimTenGraph.Adj u v ↔ (socialSimTenMasks u).testBit v.val = true := Iff.rfl

private lemma socialSimTenMasks_lt : ∀ u : Fin 10, socialSimTenMasks u < 2 ^ 10 := by decide

/-- Complete graph-theoretic invariants of `socialSimTenGraph`: connected, `|E| = 18`,
`graphDensity = 2 / 5` (equal to `pathGraph 5`), `maxDegree = 5` (at vertex `6`), `radius = 2`,
`diam = 3`, `center = {2, 3, 6, 8}`, `burningNumber = 3`, and strict `3`-round burning sequence
`![0, 6, 9]`. -/
theorem socialSimTenGraph_invariants :
    socialSimTenGraph.Connected ∧
      socialSimTenGraph.edgeFinset.card = 18 ∧
      graphDensity socialSimTenGraph = 2 / 5 ∧
      socialSimTenGraph.maxDegree = 5 ∧
      socialSimTenGraph.radius = 2 ∧
      socialSimTenGraph.diam = 3 ∧
      socialSimTenGraph.center = ({2, 3, 6, 8} : Set (Fin 10)) ∧
      socialSimTenGraph.burningNumber = 3 ∧
      IsStrictBurningSeq socialSimTenGraph 3 ![0, 6, 9] := by
  have hedge : socialSimTenGraph.edgeFinset.card = 18 := by
    refine card_edgeFinset_of_sum_degrees ?_
    have hdeg : ∀ v : Fin 10, socialSimTenGraph.degree v =
        ![4, 4, 3, 4, 4, 3, 5, 4, 3, 2] v := fun v ↦ by fin_cases v <;> decide
    rw [Finset.sum_congr rfl fun v _ ↦ hdeg v]
    decide
  have hdens : graphDensity socialSimTenGraph = 2 / 5 := by
    have hch : (10 : ℕ).choose 2 = 45 := by decide
    rw [graphDensity_def, hedge, Fintype.card_fin, hch]
    norm_num
  have hmax : socialSimTenGraph.maxDegree = 5 := by
    refine le_antisymm ?_ ?_
    · exact socialSimTenGraph.maxDegree_le_of_forall_degree_le 5 fun v ↦ by fin_cases v <;> decide
    · have h6 : socialSimTenGraph.degree 6 = 5 := by decide
      exact h6 ▸ socialSimTenGraph.degree_le_maxDegree 6
  have hcenter_le : ∀ c ∈ ({2, 3, 6, 8} : Set (Fin 10)),
      ∀ v : Fin 10, socialSimTenGraph.edist c v ≤ 2 := fun c hc v ↦ by
    have hstep : c = v ∨ socialSimTenGraph.Adj c v ∨
        socialSimTenMasks c &&& socialSimTenMasks v ≠ 0 := by
      rcases hc with rfl | rfl | rfl | rfl <;> fin_cases v <;> decide
    exact edist_le_two_of_mask socialSimTenGraph_adj_iff socialSimTenMasks_lt hstep
  have hall : ∀ u v : Fin 10, socialSimTenGraph.edist u v ≤ 3 :=
    edist_le_three_of_cover hcenter_le fun u ↦ by
      have hdom : socialSimTenGraph.Adj u 2 ∨ socialSimTenGraph.Adj u 3 ∨
          socialSimTenGraph.Adj u 6 ∨ socialSimTenGraph.Adj u 8 := by fin_cases u <;> decide
      rcases hdom with h | h | h | h
      · exact ⟨2, by simp, h⟩
      · exact ⟨3, by simp, h⟩
      · exact ⟨6, by simp, h⟩
      · exact ⟨8, by simp, h⟩
  have hconn : socialSimTenGraph.Connected :=
    ⟨fun u v ↦ edist_ne_top_iff_reachable.mp ((hall u v).trans_lt (by decide : (3 : ℕ∞) < ⊤)).ne⟩
  have hrad : socialSimTenGraph.radius = 2 :=
    radius_eq_two_of_le_two (hcenter_le 2 (by simp)) (by rw [Fintype.card_fin, hmax]; omega)
  have hctr : socialSimTenGraph.center = ({2, 3, 6, 8} : Set (Fin 10)) :=
    center_eq_of_radius_two hrad hcenter_le
      (exists_three_le_edist_fin_ten socialSimTenGraph_adj_iff
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have h09 : socialSimTenGraph.edist 0 9 = 3 :=
    le_antisymm (hall 0 9)
      (three_le_edist_of_mask socialSimTenGraph_adj_iff (by decide) (by decide) (by decide))
  have hdiam : socialSimTenGraph.diam = 3 := diam_eq_three_of_edist hall h09
  have hbn : socialSimTenGraph.burningNumber = 3 :=
    burningNumber_eq_three_of_diam_three_rad_two_maxDeg hconn hdiam hrad
      (by rw [Fintype.card_fin, hmax]; omega)
  have hstrict : IsStrictBurningSeq socialSimTenGraph 3 ![0, 6, 9] :=
    isStrictBurningSeq_three_of_masks socialSimTenGraph_adj_iff socialSimTenMasks_lt
      (by decide) (by decide) (by rw [h09]; decide) fun y ↦ by fin_cases y <;> decide
  exact ⟨hconn, hedge, hdens, hmax, hrad, hdiam, hctr, hbn, hstrict⟩

/-- Density equality check: `socialSimTenGraph` (`|E| = 18`, order `10`) has the exact same graph
density `2 / 5` as `pathGraph 5` (`|E| = 4`, order `5`). -/
theorem socialSimTenGraph_density_eq_pathFive :
    graphDensity socialSimTenGraph = graphDensity (pathGraph 5) := by
  rw [socialSimTenGraph_invariants.2.2.1, pathGraph_five_social_simulation.2.2.1]

/-- Variant of `socialSimTenGraph` omitting the chord `(1, 5)`: `17` edges,
`graphDensity = 17 / 45 < 2 / 5`, preserving `radius = 2`, `diam = 3`, `center = {2, 3, 6, 8}`,
`burningNumber = 3`, and strict burning sequence `![0, 6, 9]`. -/
def socialSimTenNoChordMasks : Fin 10 → ℕ :=
  ![0x01e, 0x019, 0x0c1, 0x0c3, 0x123, 0x050, 0x1ac, 0x24c, 0x250, 0x180]

/-- Simple graph obtained from `socialSimTenGraph` by removing edge `{1, 5}`. -/
def socialSimTenNoChordGraph : SimpleGraph (Fin 10) where
  Adj u v := (socialSimTenNoChordMasks u).testBit v.val = true
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

/-- Decidable adjacency instance for `Papers.arxiv_2606_04178.socialSimTenNoChordGraph`. -/
instance instDecidableRelSocialSimTenNoChordGraphAdj :
    DecidableRel socialSimTenNoChordGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((socialSimTenNoChordMasks u).testBit v.val = true))

private lemma socialSimTenNoChordGraph_adj_iff (u v : Fin 10) :
    socialSimTenNoChordGraph.Adj u v ↔ (socialSimTenNoChordMasks u).testBit v.val = true := Iff.rfl

private lemma socialSimTenNoChordMasks_lt : ∀ u : Fin 10, socialSimTenNoChordMasks u < 2 ^ 10 := by
  decide

/-- Invariants of `socialSimTenNoChordGraph`: omitting `{1, 5}` preserves connectivity,
`radius = 2`, `diam = 3`, `center = {2, 3, 6, 8}`, `burningNumber = 3`, and strict `![0, 6, 9]`,
while `|E| = 17` and `graphDensity = 17 / 45 < graphDensity (pathGraph 5)`. -/
theorem socialSimTenNoChordGraph_invariants :
    socialSimTenNoChordGraph.Connected ∧
      socialSimTenNoChordGraph.edgeFinset.card = 17 ∧
      graphDensity socialSimTenNoChordGraph = 17 / 45 ∧
      graphDensity socialSimTenNoChordGraph < graphDensity (pathGraph 5) ∧
      socialSimTenNoChordGraph.radius = 2 ∧
      socialSimTenNoChordGraph.diam = 3 ∧
      socialSimTenNoChordGraph.center = ({2, 3, 6, 8} : Set (Fin 10)) ∧
      socialSimTenNoChordGraph.burningNumber = 3 ∧
      IsStrictBurningSeq socialSimTenNoChordGraph 3 ![0, 6, 9] := by
  have hedge : socialSimTenNoChordGraph.edgeFinset.card = 17 := by
    refine card_edgeFinset_of_sum_degrees ?_
    have hdeg : ∀ v : Fin 10, socialSimTenNoChordGraph.degree v =
        ![4, 3, 3, 4, 4, 2, 5, 4, 3, 2] v := fun v ↦ by fin_cases v <;> decide
    rw [Finset.sum_congr rfl fun v _ ↦ hdeg v]
    decide
  have hdens : graphDensity socialSimTenNoChordGraph = 17 / 45 := by
    have hch : (10 : ℕ).choose 2 = 45 := by decide
    rw [graphDensity_def, hedge, Fintype.card_fin, hch]
    norm_num
  have hdens_lt : graphDensity socialSimTenNoChordGraph < graphDensity (pathGraph 5) := by
    rw [hdens, pathGraph_five_social_simulation.2.2.1]; norm_num
  have hmax : socialSimTenNoChordGraph.maxDegree ≤ 5 :=
    socialSimTenNoChordGraph.maxDegree_le_of_forall_degree_le 5 fun v ↦ by fin_cases v <;> decide
  have hcenter_le : ∀ c ∈ ({2, 3, 6, 8} : Set (Fin 10)),
      ∀ v : Fin 10, socialSimTenNoChordGraph.edist c v ≤ 2 := fun c hc v ↦ by
    have hstep : c = v ∨ socialSimTenNoChordGraph.Adj c v ∨
        socialSimTenNoChordMasks c &&& socialSimTenNoChordMasks v ≠ 0 := by
      rcases hc with rfl | rfl | rfl | rfl <;> fin_cases v <;> decide
    exact edist_le_two_of_mask socialSimTenNoChordGraph_adj_iff socialSimTenNoChordMasks_lt hstep
  have hall : ∀ u v : Fin 10, socialSimTenNoChordGraph.edist u v ≤ 3 :=
    edist_le_three_of_cover hcenter_le fun u ↦ by
      have hdom : socialSimTenNoChordGraph.Adj u 2 ∨ socialSimTenNoChordGraph.Adj u 3 ∨
          socialSimTenNoChordGraph.Adj u 6 ∨ socialSimTenNoChordGraph.Adj u 8 := by
        fin_cases u <;> decide
      rcases hdom with h | h | h | h
      · exact ⟨2, by simp, h⟩
      · exact ⟨3, by simp, h⟩
      · exact ⟨6, by simp, h⟩
      · exact ⟨8, by simp, h⟩
  have hconn : socialSimTenNoChordGraph.Connected :=
    ⟨fun u v ↦ edist_ne_top_iff_reachable.mp ((hall u v).trans_lt (by decide : (3 : ℕ∞) < ⊤)).ne⟩
  have hrad : socialSimTenNoChordGraph.radius = 2 :=
    radius_eq_two_of_le_two (hcenter_le 2 (by simp)) (by rw [Fintype.card_fin]; omega)
  have hctr : socialSimTenNoChordGraph.center = ({2, 3, 6, 8} : Set (Fin 10)) :=
    center_eq_of_radius_two hrad hcenter_le
      (exists_three_le_edist_fin_ten socialSimTenNoChordGraph_adj_iff
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have h09 : socialSimTenNoChordGraph.edist 0 9 = 3 :=
    le_antisymm (hall 0 9)
      (three_le_edist_of_mask socialSimTenNoChordGraph_adj_iff (by decide) (by decide) (by decide))
  have hdiam : socialSimTenNoChordGraph.diam = 3 := diam_eq_three_of_edist hall h09
  have hbn : socialSimTenNoChordGraph.burningNumber = 3 :=
    burningNumber_eq_three_of_diam_three_rad_two_maxDeg hconn hdiam hrad
      (by rw [Fintype.card_fin]; omega)
  have hstrict : IsStrictBurningSeq socialSimTenNoChordGraph 3 ![0, 6, 9] :=
    isStrictBurningSeq_three_of_masks socialSimTenNoChordGraph_adj_iff socialSimTenNoChordMasks_lt
      (by decide) (by decide) (by rw [h09]; decide) fun y ↦ by fin_cases y <;> decide
  exact ⟨hconn, hedge, hdens, hdens_lt, hrad, hdiam, hctr, hbn, hstrict⟩

/-- Explicit `10`-vertex simple graph with `Rad = 2`, `Diam = 3`, and `b(G) = 2`: vertex `0` is
adjacent to `1..8` (degree `8 = 10 - 2`), and leaf `9` is adjacent only to `1`. -/
def socialSimTenBurnTwoGraph : SimpleGraph (Fin 10) where
  Adj u v :=
    (u = 0 ∧ v ≠ 0 ∧ v ≠ 9) ∨ (v = 0 ∧ u ≠ 0 ∧ u ≠ 9) ∨
    (u = 1 ∧ v = 9) ∨ (v = 1 ∧ u = 9)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp_all⟩

/-- Decidable adjacency instance for `Papers.arxiv_2606_04178.socialSimTenBurnTwoGraph`. -/
instance instDecidableRelSocialSimTenBurnTwoGraphAdj :
    DecidableRel socialSimTenBurnTwoGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0 ∧ v ≠ 9) ∨ (v = 0 ∧ u ≠ 0 ∧ u ≠ 9) ∨
    (u = 1 ∧ v = 9) ∨ (v = 1 ∧ u = 9)))

/-- `socialSimTenBurnTwoGraph` on `Fin 10` is connected with `radius = 2` and `diam = 3`, yet its
burning number is `2` rather than `3`, showing that `Rad = 2` and `Diam = 3` alone do not force
`b(G) = 3`. -/
theorem socialSimTenBurnTwoGraph_counterexample :
    socialSimTenBurnTwoGraph.Connected ∧
      socialSimTenBurnTwoGraph.radius = 2 ∧
      socialSimTenBurnTwoGraph.diam = 3 ∧
      socialSimTenBurnTwoGraph.burningNumber = 2 := by
  have h0 : ∀ y : Fin 10, socialSimTenBurnTwoGraph.edist 0 y ≤ 2 := fun y ↦ by
    fin_cases y
    · simp
    · exact (edist_le (Adj.toWalk (by decide : socialSimTenBurnTwoGraph.Adj 0 1))).trans (by simp)
    · exact (edist_le (Adj.toWalk (by decide : socialSimTenBurnTwoGraph.Adj 0 2))).trans (by simp)
    · exact (edist_le (Adj.toWalk (by decide : socialSimTenBurnTwoGraph.Adj 0 3))).trans (by simp)
    · exact (edist_le (Adj.toWalk (by decide : socialSimTenBurnTwoGraph.Adj 0 4))).trans (by simp)
    · exact (edist_le (Adj.toWalk (by decide : socialSimTenBurnTwoGraph.Adj 0 5))).trans (by simp)
    · exact (edist_le (Adj.toWalk (by decide : socialSimTenBurnTwoGraph.Adj 0 6))).trans (by simp)
    · exact (edist_le (Adj.toWalk (by decide : socialSimTenBurnTwoGraph.Adj 0 7))).trans (by simp)
    · exact (edist_le (Adj.toWalk (by decide : socialSimTenBurnTwoGraph.Adj 0 8))).trans (by simp)
    · exact (edist_le (Walk.cons (by decide : socialSimTenBurnTwoGraph.Adj 0 1)
        (Adj.toWalk (by decide : socialSimTenBurnTwoGraph.Adj 1 9)))).trans (by simp)
  have h1 : ∀ y : Fin 10, socialSimTenBurnTwoGraph.edist 1 y ≤ 2 := fun y ↦ by
    fin_cases y
    · exact (edist_le (Adj.toWalk (by decide : socialSimTenBurnTwoGraph.Adj 1 0))).trans (by simp)
    · simp
    · exact (edist_le (Walk.cons (by decide : socialSimTenBurnTwoGraph.Adj 1 0)
        (Adj.toWalk (by decide : socialSimTenBurnTwoGraph.Adj 0 2)))).trans (by simp)
    · exact (edist_le (Walk.cons (by decide : socialSimTenBurnTwoGraph.Adj 1 0)
        (Adj.toWalk (by decide : socialSimTenBurnTwoGraph.Adj 0 3)))).trans (by simp)
    · exact (edist_le (Walk.cons (by decide : socialSimTenBurnTwoGraph.Adj 1 0)
        (Adj.toWalk (by decide : socialSimTenBurnTwoGraph.Adj 0 4)))).trans (by simp)
    · exact (edist_le (Walk.cons (by decide : socialSimTenBurnTwoGraph.Adj 1 0)
        (Adj.toWalk (by decide : socialSimTenBurnTwoGraph.Adj 0 5)))).trans (by simp)
    · exact (edist_le (Walk.cons (by decide : socialSimTenBurnTwoGraph.Adj 1 0)
        (Adj.toWalk (by decide : socialSimTenBurnTwoGraph.Adj 0 6)))).trans (by simp)
    · exact (edist_le (Walk.cons (by decide : socialSimTenBurnTwoGraph.Adj 1 0)
        (Adj.toWalk (by decide : socialSimTenBurnTwoGraph.Adj 0 7)))).trans (by simp)
    · exact (edist_le (Walk.cons (by decide : socialSimTenBurnTwoGraph.Adj 1 0)
        (Adj.toWalk (by decide : socialSimTenBurnTwoGraph.Adj 0 8)))).trans (by simp)
    · exact (edist_le (Adj.toWalk (by decide : socialSimTenBurnTwoGraph.Adj 1 9))).trans (by simp)
  have hall : ∀ u v : Fin 10, socialSimTenBurnTwoGraph.edist u v ≤ 3 := fun u v ↦ by
    fin_cases u
    · exact (h0 v).trans (by decide)
    · exact (h1 v).trans (by decide)
    · exact edist_le_three_of_adj_edist_le_two (c := 0) (by decide) (h0 v)
    · exact edist_le_three_of_adj_edist_le_two (c := 0) (by decide) (h0 v)
    · exact edist_le_three_of_adj_edist_le_two (c := 0) (by decide) (h0 v)
    · exact edist_le_three_of_adj_edist_le_two (c := 0) (by decide) (h0 v)
    · exact edist_le_three_of_adj_edist_le_two (c := 0) (by decide) (h0 v)
    · exact edist_le_three_of_adj_edist_le_two (c := 0) (by decide) (h0 v)
    · exact edist_le_three_of_adj_edist_le_two (c := 0) (by decide) (h0 v)
    · exact edist_le_three_of_adj_edist_le_two (c := 1) (by decide) (h1 v)
  have hconn : socialSimTenBurnTwoGraph.Connected :=
    ⟨fun u v ↦ edist_ne_top_iff_reachable.mp ((hall u v).trans_lt (by decide : (3 : ℕ∞) < ⊤)).ne⟩
  have hno_univ : ∀ u : Fin 10, ¬ socialSimTenBurnTwoGraph.IsUniversal u := by
    intro u hu
    fin_cases u
    · exact absurd (hu (by decide : (0 : Fin 10) ≠ 9)) (by decide)
    · exact absurd (hu (by decide : (1 : Fin 10) ≠ 2)) (by decide)
    · exact absurd (hu (by decide : (2 : Fin 10) ≠ 9)) (by decide)
    · exact absurd (hu (by decide : (3 : Fin 10) ≠ 9)) (by decide)
    · exact absurd (hu (by decide : (4 : Fin 10) ≠ 9)) (by decide)
    · exact absurd (hu (by decide : (5 : Fin 10) ≠ 9)) (by decide)
    · exact absurd (hu (by decide : (6 : Fin 10) ≠ 9)) (by decide)
    · exact absurd (hu (by decide : (7 : Fin 10) ≠ 9)) (by decide)
    · exact absurd (hu (by decide : (8 : Fin 10) ≠ 9)) (by decide)
    · exact absurd (hu (by decide : (9 : Fin 10) ≠ 0)) (by decide)
  have hrad : socialSimTenBurnTwoGraph.radius = 2 := by
    refine le_antisymm ((radius_le_eccent (u := 0)).trans (iSup_le h0)) (le_iInf fun u ↦ ?_)
    by_contra! hlt
    have hle1 : socialSimTenBurnTwoGraph.eccent u ≤ 1 := Order.le_of_lt_add_one hlt
    exact hno_univ u fun v huv ↦
      (edist_le_one_iff_adj_or_eq.mp (edist_le_eccent.trans hle1)).resolve_right huv
  have hed29 : socialSimTenBurnTwoGraph.edist 2 9 = 3 :=
    le_antisymm (hall 2 9)
      (three_le_edist_of_no_short_walk (by decide) (by decide) fun z ↦ by fin_cases z <;> decide)
  have hdiam : socialSimTenBurnTwoGraph.diam = 3 := by
    have hediam : socialSimTenBurnTwoGraph.ediam = 3 :=
      le_antisymm (ediam_le_of_edist_le hall)
        (hed29 ▸ edist_le_ediam (G := socialSimTenBurnTwoGraph) (u := 2) (v := 9))
    rw [SimpleGraph.diam, hediam]; rfl
  have hbn : socialSimTenBurnTwoGraph.burningNumber = 2 := by
    rw [burningNumber_eq_two_iff_exists_card_le_degree_add_two]
    exact ⟨0, by decide⟩
  exact ⟨hconn, hrad, hdiam, hbn⟩

end TenUserNetwork

/-! ### 25-User Network (`25Peoplesocialmedia.png`) -/

section TwentyFiveUserNetwork

/-- Adjacency bitmasks for the `25`-vertex, `134`-edge realization `socialSimTwentyFiveGraph`
on `Fin 25`. -/
def socialSimTwentyFiveMasks : Fin 25 → ℕ :=
  ![0x00010a4, 0x0002a20, 0x0514b71, 0x00a79b0, 0x00acfec,
    0x153fd5f, 0x015cdb4, 0x0245859, 0x024da7c, 0x0824d16,
    0x1014a70, 0x02fe7fe, 0x056e1a9, 0x063d82a, 0x07dbffc,
    0x01e7970, 0x0d26c64, 0x16dba38, 0x172d9c0, 0x0f2c818,
    0x0add064, 0x01e6980, 0x10f7024, 0x0190200, 0x0460420]

/-- Explicit `25`-vertex, `134`-edge simple graph on `Fin 25`. -/
def socialSimTwentyFiveGraph : SimpleGraph (Fin 25) where
  Adj u v := (socialSimTwentyFiveMasks u).testBit v.val = true
  symm := ⟨fun u ↦ by fin_cases u <;> decide⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

/-- Decidable adjacency instance for `Papers.arxiv_2606_04178.socialSimTwentyFiveGraph`. -/
instance instDecidableRelSocialSimTwentyFiveGraphAdj :
    DecidableRel socialSimTwentyFiveGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((socialSimTwentyFiveMasks u).testBit v.val = true))

private lemma socialSimTwentyFiveGraph_adj_iff (u v : Fin 25) :
    socialSimTwentyFiveGraph.Adj u v ↔ (socialSimTwentyFiveMasks u).testBit v.val = true :=
  Iff.rfl

private lemma socialSimTwentyFiveMasks_lt :
    ∀ u : Fin 25, socialSimTwentyFiveMasks u < 2 ^ 25 := fun u ↦ by
  fin_cases u <;> decide

/-- Any `25`-vertex simple graph with `maxDegree < 23` has `burningNumber ≥ 3`. -/
theorem three_le_burningNumber_of_maxDegree_lt_twentyThree {G : SimpleGraph (Fin 25)}
    [DecidableRel G.Adj] (hmax : G.maxDegree < 23) : 3 ≤ G.burningNumber := by
  have hge2 := two_le_burningNumber G
  have hne2 : G.burningNumber ≠ 2 := by
    intro h2
    have hge := burningNumber_eq_two_iff_card_sub_two_le_maxDegree.mp h2
    rw [Fintype.card_fin] at hge
    omega
  omega

/-- Complete invariants of `socialSimTwentyFiveGraph`: connected, `|E| = 134`,
`graphDensity = 67 / 150`, `maxDegree = 19`, `radius = 2`, `diam = 3`,
`center = ({0, 7, 19, 23, 24}ᶜ : Set (Fin 25))`, `burningNumber = 3`, and strict `3`-round burning
sequence `![0, 3, 23]`. -/
theorem socialSimTwentyFiveGraph_invariants :
    socialSimTwentyFiveGraph.Connected ∧
      socialSimTwentyFiveGraph.edgeFinset.card = 134 ∧
      graphDensity socialSimTwentyFiveGraph = 67 / 150 ∧
      socialSimTwentyFiveGraph.maxDegree = 19 ∧
      socialSimTwentyFiveGraph.radius = 2 ∧
      socialSimTwentyFiveGraph.diam = 3 ∧
      socialSimTwentyFiveGraph.center = ({0, 7, 19, 23, 24}ᶜ : Set (Fin 25)) ∧
      socialSimTwentyFiveGraph.burningNumber = 3 ∧
      IsStrictBurningSeq socialSimTwentyFiveGraph 3 ![0, 3, 23] := by
  have hedge : socialSimTwentyFiveGraph.edgeFinset.card = 134 := by
    refine card_edgeFinset_of_sum_degrees ?_
    have hdeg : ∀ v : Fin 25, socialSimTwentyFiveGraph.degree v =
        ![4, 4, 11, 10, 13, 18, 12, 9, 12, 9, 8, 18, 12,
          11, 19, 12, 11, 14, 12, 10, 11, 9, 10, 4, 5] v := fun v ↦ by fin_cases v <;> decide
    rw [Finset.sum_congr rfl fun v _ ↦ hdeg v]
    decide
  have hdens : graphDensity socialSimTwentyFiveGraph = 67 / 150 := by
    have hch : (25 : ℕ).choose 2 = 300 := by decide
    rw [graphDensity_def, hedge, Fintype.card_fin, hch]
    norm_num
  have hmax : socialSimTwentyFiveGraph.maxDegree = 19 := by
    refine le_antisymm ?_ ?_
    · exact socialSimTwentyFiveGraph.maxDegree_le_of_forall_degree_le 19 fun v ↦ by
        fin_cases v <;> decide
    · have h14 : socialSimTwentyFiveGraph.degree 14 = 19 := by decide
      exact h14 ▸ socialSimTwentyFiveGraph.degree_le_maxDegree 14
  have hcenter_le : ∀ c ∈ ({0, 7, 19, 23, 24}ᶜ : Set (Fin 25)),
      ∀ v : Fin 25, socialSimTwentyFiveGraph.edist c v ≤ 2 := fun c hc v ↦ by
    have hc' : c ∉ ({0, 7, 19, 23, 24} : Set (Fin 25)) := hc
    have hstep : c = v ∨ socialSimTwentyFiveGraph.Adj c v ∨
        socialSimTwentyFiveMasks c &&& socialSimTwentyFiveMasks v ≠ 0 := by
      fin_cases c
      · exact (hc' (by simp)).elim
      · fin_cases v <;> decide
      · fin_cases v <;> decide
      · fin_cases v <;> decide
      · fin_cases v <;> decide
      · fin_cases v <;> decide
      · fin_cases v <;> decide
      · exact (hc' (by simp)).elim
      · fin_cases v <;> decide
      · fin_cases v <;> decide
      · fin_cases v <;> decide
      · fin_cases v <;> decide
      · fin_cases v <;> decide
      · fin_cases v <;> decide
      · fin_cases v <;> decide
      · fin_cases v <;> decide
      · fin_cases v <;> decide
      · fin_cases v <;> decide
      · fin_cases v <;> decide
      · exact (hc' (by simp)).elim
      · fin_cases v <;> decide
      · fin_cases v <;> decide
      · fin_cases v <;> decide
      · exact (hc' (by simp)).elim
      · exact (hc' (by simp)).elim
    exact edist_le_two_of_mask socialSimTwentyFiveGraph_adj_iff socialSimTwentyFiveMasks_lt hstep
  have hall : ∀ u v : Fin 25, socialSimTwentyFiveGraph.edist u v ≤ 3 :=
    edist_le_three_of_cover hcenter_le fun u ↦ by
      have hdom : socialSimTwentyFiveGraph.Adj u 5 ∨ socialSimTwentyFiveGraph.Adj u 11 ∨
          socialSimTwentyFiveGraph.Adj u 16 := by fin_cases u <;> decide
      rcases hdom with h | h | h
      · exact ⟨5, by simp, h⟩
      · exact ⟨11, by simp, h⟩
      · exact ⟨16, by simp, h⟩
  have hconn : socialSimTwentyFiveGraph.Connected :=
    ⟨fun u v ↦ edist_ne_top_iff_reachable.mp ((hall u v).trans_lt (by decide : (3 : ℕ∞) < ⊤)).ne⟩
  have hrad : socialSimTwentyFiveGraph.radius = 2 :=
    radius_eq_two_of_le_two (hcenter_le 5 (by simp)) (by rw [Fintype.card_fin, hmax]; omega)
  have hctr : socialSimTwentyFiveGraph.center = ({0, 7, 19, 23, 24}ᶜ : Set (Fin 25)) := by
    refine center_eq_of_radius_two hrad hcenter_le ?_
    refine exists_three_le_edist_of_mask_fn socialSimTwentyFiveGraph_adj_iff
      (fun u ↦ if u = 19 ∨ u = 23 then 0 else 23) fun u hu ↦ ?_
    rcases not_not.mp hu with rfl | rfl | rfl | rfl | rfl <;> decide
  have h0_23 : socialSimTwentyFiveGraph.edist 0 23 = 3 :=
    le_antisymm (hall 0 23)
      (three_le_edist_of_mask socialSimTwentyFiveGraph_adj_iff (by decide) (by decide) (by decide))
  have hdiam : socialSimTwentyFiveGraph.diam = 3 := diam_eq_three_of_edist hall h0_23
  have hstrict : IsStrictBurningSeq socialSimTwentyFiveGraph 3 ![0, 3, 23] :=
    isStrictBurningSeq_three_of_masks socialSimTwentyFiveGraph_adj_iff socialSimTwentyFiveMasks_lt
      (by decide) (by decide) (by rw [h0_23]; decide) fun y ↦ by fin_cases y <;> decide
  have hbn_le : socialSimTwentyFiveGraph.burningNumber ≤ 3 :=
    burningNumber_le_of_isBurningSeq hstrict.isBurningSeq
  have hbn_ge : 3 ≤ socialSimTwentyFiveGraph.burningNumber :=
    three_le_burningNumber_of_maxDegree_lt_twentyThree (hmax ▸ by decide)
  exact ⟨hconn, hedge, hdens, hmax, hrad, hdiam, hctr, le_antisymm hbn_le hbn_ge, hstrict⟩

end TwentyFiveUserNetwork

/-! ### 50-User Network (`coneGraph` Realization of Section 4.4 and Density Monotonicity) -/

section FiftyUserNetwork

/-- `24`-regular circulant simple graph on `Fin 49`: two distinct vertices are adjacent when their
cyclic distance modulo `49` is at most `12`. -/
def socialSimFiftyBase : SimpleGraph (Fin 49) where
  Adj u v := u ≠ v ∧ ((v.val + 49 - u.val) % 49 ≤ 12 ∨ (u.val + 49 - v.val) % 49 ≤ 12)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Decidable adjacency instance for `Papers.arxiv_2606_04178.socialSimFiftyBase`. -/
instance instDecidableRelSocialSimFiftyBaseAdj : DecidableRel socialSimFiftyBase.Adj := fun u v ↦
  inferInstanceAs (Decidable
    (u ≠ v ∧ ((v.val + 49 - u.val) % 49 ≤ 12 ∨ (u.val + 49 - v.val) % 49 ≤ 12)))

/-- Equivalence identifying `Option (Fin 49)` with `Fin 50` (`none ↦ 49`, `some i ↦ i.castSucc`).
-/
def equivOptionFinFortyNineFinFifty : Option (Fin 49) ≃ Fin 50 where
  toFun
    | none => 49
    | some i => i.castSucc
  invFun j := if hj : j.val < 49 then some ⟨j.val, hj⟩ else none
  left_inv
    | none => by simp
    | some i => by simp [i.isLt]
  right_inv j := by
    by_cases hj : j.val < 49
    · simp [hj]
    · have hj49 : j = 49 := Fin.ext (by have := j.isLt; omega)
      subst hj49
      simp

/-- High-density `50`-vertex simple graph realizing `(n = 50, radius = 1, diam = 2,
burningNumber = 2)`: the `coneGraph` over the `24`-regular circulant `socialSimFiftyBase` on
`Fin 49` (`|E| = 637`, density `13/25`). -/
def socialSimFiftyGraph : SimpleGraph (Fin 50) :=
  (coneGraph socialSimFiftyBase).comap equivOptionFinFortyNineFinFifty.symm

/-- Decidable adjacency instance for `Papers.arxiv_2606_04178.socialSimFiftyGraph`. -/
instance instDecidableRelSocialSimFiftyGraphAdj : DecidableRel socialSimFiftyGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable
    ((coneGraph socialSimFiftyBase).Adj
      (equivOptionFinFortyNineFinFifty.symm u) (equivOptionFinFortyNineFinFifty.symm v)))

private lemma socialSimFiftyBase_degree_eq (u : Fin 49) : socialSimFiftyBase.degree u = 24 := by
  rw [← card_neighborFinset_eq_degree]
  let S : Finset (Fin 49) :=
    Finset.univ.filter fun d : Fin 49 ↦ 1 ≤ d.val ∧ (d.val ≤ 12 ∨ 37 ≤ d.val)
  have hS : S.card = 24 := by decide
  rw [← hS]
  refine Finset.card_bij (fun v _ ↦ ⟨(v.val + 49 - u.val) % 49, Nat.mod_lt _ (by decide)⟩)
    (fun v hv ↦ ?_) (fun v₁ _ v₂ _ heq ↦ ?_) (fun d hd ↦ ?_)
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hadj := (socialSimFiftyBase.mem_neighborFinset u v).mp hv
    have huv : u.val ≠ v.val := fun h ↦ hadj.1 (Fin.ext h)
    have hu := u.isLt; have hv' := v.isLt
    dsimp only
    rcases hadj.2 with h1 | h2
    · rw [mod_49_cases _ (by omega)] at h1 ⊢
      split_ifs at h1 ⊢ <;> omega
    · rw [mod_49_cases _ (by omega)] at h2
      rw [mod_49_cases _ (by omega)]
      split_ifs at h2 ⊢ <;> omega
  · have h1 := Fin.mk.inj heq
    have hu := u.isLt; have hv₁ := v₁.isLt; have hv₂ := v₂.isLt
    rw [mod_49_cases _ (by omega), mod_49_cases _ (by omega)] at h1
    split_ifs at h1 <;> exact Fin.ext (by omega)
  · rw [Finset.mem_filter] at hd
    let v : Fin 49 := ⟨(u.val + d.val) % 49, Nat.mod_lt _ (by decide)⟩
    have hu := u.isLt; have hd' := d.isLt
    have hv_val : v.val = if u.val + d.val < 49 then u.val + d.val else u.val + d.val - 49 :=
      mod_49_cases _ (by omega)
    refine ⟨v, (socialSimFiftyBase.mem_neighborFinset u v).mpr ⟨?_, ?_⟩, Fin.ext ?_⟩
    · intro heq
      have hveq : v.val = u.val := congrArg Fin.val heq.symm
      split_ifs at hv_val <;> omega
    · rcases hd.2.2 with h1 | h2
      · left
        rw [mod_49_cases _ (by omega)]
        split_ifs at hv_val ⊢ <;> omega
      · right
        rw [mod_49_cases _ (by omega)]
        split_ifs at hv_val ⊢ <;> omega
    · dsimp only
      rw [mod_49_cases _ (by omega)]
      split_ifs at hv_val ⊢ <;> omega

private lemma coneGraph_socialSimFiftyBase_sum_degrees :
    ∑ x : Option (Fin 49), (coneGraph socialSimFiftyBase).degree x = 1274 := by
  rw [Fintype.sum_option]
  have hnone : (coneGraph socialSimFiftyBase).degree none = 49 := by
    rw [← card_neighborFinset_eq_degree]
    have heq : (coneGraph socialSimFiftyBase).neighborFinset none =
        Finset.univ.image some := by
      ext (w | u)
      · simp
      · simp [coneGraph_adj_none_some]
    rw [heq, Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_fin]
  have hsome : ∀ u : Fin 49, (coneGraph socialSimFiftyBase).degree (some u) = 25 := fun u ↦ by
    rw [← card_neighborFinset_eq_degree]
    have heq : (coneGraph socialSimFiftyBase).neighborFinset (some u) =
        insert none (Finset.univ.image some ∩
          (socialSimFiftyBase.neighborFinset u).image some) := by
      ext (w | v)
      · simp [coneGraph_adj_some_none]
      · simp [coneGraph_adj_some_some, mem_neighborFinset]
    rw [heq, Finset.card_insert_of_notMem (by simp)]
    have hinter : (Finset.univ.image some : Finset (Option (Fin 49))) ∩
        (socialSimFiftyBase.neighborFinset u).image some =
        (socialSimFiftyBase.neighborFinset u).image some :=
      Finset.inter_eq_right.mpr (Finset.image_subset_image (Finset.subset_univ _))
    rw [hinter, Finset.card_image_of_injective _ (Option.some_injective _),
      card_neighborFinset_eq_degree, socialSimFiftyBase_degree_eq u]
  simp only [hnone, hsome, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Complete invariants of `socialSimFiftyGraph` on `Fin 50`: connected, `|E| = 637`,
`graphDensity = 13 / 25`, `radius = 1`, `diam = 2`, `center = {49}`, `burningNumber = 2`, and
strict `2`-round burning sequence `![49, 0]`. -/
theorem socialSimFiftyGraph_invariants :
    socialSimFiftyGraph.Connected ∧
      socialSimFiftyGraph.edgeFinset.card = 637 ∧
      graphDensity socialSimFiftyGraph = 13 / 25 ∧
      socialSimFiftyGraph.radius = 1 ∧
      socialSimFiftyGraph.diam = 2 ∧
      socialSimFiftyGraph.center = {49} ∧
      socialSimFiftyGraph.burningNumber = 2 ∧
      IsStrictBurningSeq socialSimFiftyGraph 2 ![49, 0] := by
  let iso : socialSimFiftyGraph ≃g coneGraph socialSimFiftyBase :=
    Iso.comap equivOptionFinFortyNineFinFifty.symm (coneGraph socialSimFiftyBase)
  have hedge : socialSimFiftyGraph.edgeFinset.card = 637 := by
    refine card_edgeFinset_of_sum_degrees ?_
    have hdeg_eq : ∀ v : Fin 50,
        socialSimFiftyGraph.degree v = (coneGraph socialSimFiftyBase).degree (iso v) := by
      intro v
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ ↦ iso w)
        (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ iso.injective h) (fun y hy ↦ ?_)
      · rw [mem_neighborFinset] at hw ⊢
        exact (iso.map_adj_iff).mpr hw
      · refine ⟨iso.symm y, (socialSimFiftyGraph.mem_neighborFinset v (iso.symm y)).mpr ?_,
          iso.apply_symm_apply y⟩
        rw [mem_neighborFinset] at hy
        simpa only [iso.symm_apply_apply] using (iso.symm.map_adj_iff).mpr hy
    have hsum : ∑ v : Fin 50, socialSimFiftyGraph.degree v =
        ∑ x : Option (Fin 49), (coneGraph socialSimFiftyBase).degree x := by
      simp_rw [hdeg_eq]
      exact Fintype.sum_equiv iso.toEquiv _ _ fun _ ↦ rfl
    rw [hsum, coneGraph_socialSimFiftyBase_sum_degrees]
  have hdens : graphDensity socialSimFiftyGraph = 13 / 25 := by
    have hch : (50 : ℕ).choose 2 = 1225 := by decide
    rw [graphDensity_def, hedge, Fintype.card_fin, hch]
    norm_num
  have huniv49 : socialSimFiftyGraph.IsUniversal 49 := fun v hv ↦ by
    have hnone : equivOptionFinFortyNineFinFifty.symm 49 = none := by
      simp [equivOptionFinFortyNineFinFifty]
    rcases hx : equivOptionFinFortyNineFinFifty.symm v with _ | u
    · have hv_eq : v = equivOptionFinFortyNineFinFifty none := by
        calc
          v = equivOptionFinFortyNineFinFifty (equivOptionFinFortyNineFinFifty.symm v) :=
            (equivOptionFinFortyNineFinFifty.apply_symm_apply v).symm
          _ = equivOptionFinFortyNineFinFifty none := congrArg equivOptionFinFortyNineFinFifty hx
      exact absurd hv_eq (by simp [equivOptionFinFortyNineFinFifty, hv.symm])
    · change (coneGraph socialSimFiftyBase).Adj
        (equivOptionFinFortyNineFinFifty.symm 49) (equivOptionFinFortyNineFinFifty.symm v)
      rw [hnone, hx]
      exact coneGraph_adj_none_some _ u
  have hconn : socialSimFiftyGraph.Connected := Connected.of_isUniversal huniv49
  have hall : ∀ u v : Fin 50, socialSimFiftyGraph.edist u v ≤ 2 := fun u v ↦ by
    have hu : socialSimFiftyGraph.edist u 49 ≤ 1 := by
      by_cases h : u = 49
      · subst h; simp
      · exact (edist_le (Adj.toWalk (huniv49 (Ne.symm h)).symm)).trans (by simp)
    have hv : socialSimFiftyGraph.edist 49 v ≤ 1 := by
      by_cases h : 49 = v
      · subst h; simp
      · exact (edist_le (Adj.toWalk (huniv49 h))).trans (by simp)
    exact (@SimpleGraph.edist_triangle _ socialSimFiftyGraph u 49 v).trans
      ((add_le_add hu hv).trans (by decide))
  have hrad : socialSimFiftyGraph.radius = 1 := by
    refine le_antisymm ?_
      (Order.one_le_iff_ne_zero.mpr socialSimFiftyGraph.radius_ne_zero_of_nontrivial)
    refine (radius_le_eccent (u := 49)).trans ?_
    rw [(eccent_eq_one_iff 49).mpr huniv49]
  have hnot_univ : ∀ v : Fin 50, v ≠ 49 → ¬ socialSimFiftyGraph.IsUniversal v := by
    intro v hv49 huniv
    have hvlt : v.val < 49 := by have := v.isLt; have := Fin.val_ne_of_ne hv49; omega
    let u : Fin 49 := ⟨v.val, hvlt⟩
    have hu_eq : u.val = v.val := rfl
    let w49 : Fin 49 := ⟨(u.val + 24) % 49, Nat.mod_lt _ (by decide)⟩
    let w : Fin 50 := equivOptionFinFortyNineFinFifty (some w49)
    have hw_val : w.val = (u.val + 24) % 49 := rfl
    have hvw : v ≠ w := fun h ↦ by
      have h1 : v.val = w.val := congrArg Fin.val h
      rw [hw_val, mod_49_cases _ (by omega)] at h1
      split_ifs at h1 <;> omega
    have hadj : (coneGraph socialSimFiftyBase).Adj
        (equivOptionFinFortyNineFinFifty.symm v) (equivOptionFinFortyNineFinFifty.symm w) :=
      huniv hvw
    have hv_symm : equivOptionFinFortyNineFinFifty.symm v = some u := by
      simp [equivOptionFinFortyNineFinFifty, hvlt, u]
    have hw_symm : equivOptionFinFortyNineFinFifty.symm w = some w49 := by
      simp [w]
    rw [hv_symm, hw_symm, coneGraph_adj_some_some] at hadj
    rcases hadj.2 with h1 | h2
    · rw [mod_49_cases _ (by omega)] at h1
      have hmod := mod_49_cases (u.val + 24) (by omega)
      change w49.val = _ at hmod
      split_ifs at h1 hmod <;> omega
    · rw [mod_49_cases _ (by omega)] at h2
      have hmod := mod_49_cases (u.val + 24) (by omega)
      change w49.val = _ at hmod
      split_ifs at h2 hmod <;> omega
  have hctr : socialSimFiftyGraph.center = {49} := by
    rw [center_eq_setOf_isUniversal ⟨49, huniv49⟩]
    ext v
    refine ⟨fun hv ↦ by_contra fun hne ↦ hnot_univ v hne hv, fun hv ↦ hv ▸ huniv49⟩
  have h0_24 : socialSimFiftyGraph.edist 0 24 = 2 := by
    refine le_antisymm (hall 0 24) ?_
    by_contra! hlt
    have hle1 : socialSimFiftyGraph.edist 0 24 ≤ 1 := Order.le_of_lt_add_one hlt
    rcases edist_le_one_iff_adj_or_eq.mp hle1 with hadj | heq
    · have h0 : equivOptionFinFortyNineFinFifty.symm (0 : Fin 50) = some 0 := by
        simp [equivOptionFinFortyNineFinFifty]
      have h24 : equivOptionFinFortyNineFinFifty.symm (24 : Fin 50) = some 24 := by
        simp [equivOptionFinFortyNineFinFifty]
      change (coneGraph socialSimFiftyBase).Adj
        (equivOptionFinFortyNineFinFifty.symm 0) (equivOptionFinFortyNineFinFifty.symm 24) at hadj
      rw [h0, h24, coneGraph_adj_some_some] at hadj
      exact absurd hadj (by decide)
    · exact absurd heq (by decide)
  have hdiam : socialSimFiftyGraph.diam = 2 := by
    have hediam : socialSimFiftyGraph.ediam = 2 :=
      le_antisymm (ediam_le_of_edist_le hall)
        (h0_24 ▸ edist_le_ediam (G := socialSimFiftyGraph) (u := 0) (v := 24))
    rw [SimpleGraph.diam, hediam]; rfl
  have hbn : socialSimFiftyGraph.burningNumber = 2 :=
    burningNumber_eq_two_of_connected_diam_two_radius_one hconn hdiam hrad
  have hstrict : IsStrictBurningSeq socialSimFiftyGraph 2 ![49, 0] := by
    refine ⟨?_, fun j k hjk ↦ ?_⟩
    · rw [isBurningSeq_iff]
      intro y
      by_cases hy : y = 49
      · subst hy; exact ⟨0, by simp⟩
      · refine ⟨0, ?_⟩
        exact (edist_le (Adj.toWalk (huniv49 (Ne.symm hy)))).trans (by simp)
    · change j.val < k.val at hjk
      fin_cases j <;> fin_cases k
      · exact absurd hjk (by decide)
      · change (0 : ℕ∞) < socialSimFiftyGraph.edist 49 0
        exact pos_iff_ne_zero.mpr fun h ↦ absurd (edist_eq_zero_iff.mp h) (by decide)
      · exact absurd hjk (by decide)
      · exact absurd hjk (by decide)
  exact ⟨hconn, hedge, hdens, hrad, hdiam, hctr, hbn, hstrict⟩

/-- Density comparison across the four concrete realizations (`5`, `10`, `25`, and `50` vertices):
`socialSimTenGraph` equals `pathGraph 5` in density (`2 / 5`), after which density strictly
increases through `67 / 150` (`25` vertices) and `13 / 25` (`50` vertices). -/
theorem socialSim_density_monotonicity :
    graphDensity socialSimTenGraph = graphDensity (pathGraph 5) ∧
      graphDensity socialSimTenGraph < graphDensity socialSimTwentyFiveGraph ∧
      graphDensity socialSimTwentyFiveGraph < graphDensity socialSimFiftyGraph := by
  rw [socialSimTenGraph_invariants.2.2.1, pathGraph_five_social_simulation.2.2.1,
    socialSimTwentyFiveGraph_invariants.2.2.1, socialSimFiftyGraph_invariants.2.2.1]
  norm_num

end FiftyUserNetwork

end Papers.arxiv_2606_04178
