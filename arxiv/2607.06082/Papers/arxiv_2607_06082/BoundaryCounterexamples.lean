module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lale Özkahya and Polat Sarıyerli,
"Star Coloring of Hypergraphs", arXiv:2607.06082 (v1), https://arxiv.org/abs/2607.06082v1.
Original paper copyright (c) 2026 Lale Özkahya and Polat Sarıyerli, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2607_06082.Defs
public import Papers.arxiv_2607_06082.RandomHypergraph

import Papers.arxiv_2607_06082.ExtremalBounds
import Papers.arxiv_2607_06082.RandomColoring

/-!
# Boundary Counterexamples at Uniformity $r = 2$

This module establishes boundary evaluations and counterexamples clarifying the $r \ge 3$
uniformity boundary in Özkahya and Sarıyerli, *"Star Coloring of Hypergraphs"*
(`arXiv:2607.06082v1`):

1. **Uniformity boundary $r = 2$ for balanced-triangle $\mathcal{F}$-colorings**: at $r = 2$,
   `balancedTriangle 2` is $K_3$, which has no proper `2`-coloring. Thus every proper coloring is a
   `{balancedTriangle 2}`-coloring, yielding $\chi_{\{K_3\}}^2(d) = d + 1$ and showing the
   lower bound $\Omega((d^3 / \ln d)^{1 / (3r - 4)})$ fails at $r = 2$.
2. **Uniformity boundary $r = 2$ in $G^2(n, p)$**: at the threshold sequence of Lemma 8
   (`submission_arxiv2026.tex:298-303`), the maximum degree of $G^2(n, p_n)$ is a.a.s. below
   $\lfloor n/2\rfloor$, so a greedy proper $\lfloor n/2\rfloor$-coloring avoids all
   at-most-bicolored balanced triangles with probability tending to `1` rather than `0`.

## Main declarations

- `Papers.arxiv_2607_06082.isFamilyColoring_singleton_balancedTriangle_two_iff`,
  `Papers.arxiv_2607_06082.maxFamilyChromaticNumber_singleton_balancedTriangle_two`,
  `Papers.arxiv_2607_06082.not_isBigO_maxFamilyChromaticNumber_singleton_balancedTriangle_two`:
  exact evaluation $d + 1$ and failure of the $(d^3 / \ln d)^{1 / 2}$ lower bound at $r = 2$.
- `Papers.arxiv_2607_06082.lemmaEightThresholdTwo`,
  `Papers.arxiv_2607_06082.tendsto_binomialRandomUniform_two_exists_coloring_no_balancedTriangle`,
  `Papers.arxiv_2607_06082.tendsto_binomialRandomUniform_two_no_bicolored_balancedTriangle`,
  `Papers.arxiv_2607_06082.not_tendsto_zero_binomialRandomUniform_two_no_balancedTriangle`:
  asymptotic probability `1` at $r = 2$.

## Source correspondence

- Theorem 2 (`submission_arxiv2026.tex:112-115`, Sec. 1):
  `isFamilyColoring_singleton_balancedTriangle_two_iff`,
  `maxFamilyChromaticNumber_singleton_balancedTriangle_two`,
  `not_isBigO_maxFamilyChromaticNumber_singleton_balancedTriangle_two`.
- Lemma 8 (`submission_arxiv2026.tex:298-303`, Sec. 3.2):
  `lemmaEightThresholdTwo`, `tendsto_binomialRandomUniform_two_exists_coloring_no_balancedTriangle`,
  `tendsto_binomialRandomUniform_two_no_bicolored_balancedTriangle`,
  `not_tendsto_zero_binomialRandomUniform_two_no_balancedTriangle`.

## Formalization Notes

In Theorem 2 and Lemma 8 (`submission_arxiv2026.tex:112-115, 298-303`), the uniformity condition is
stated as $r \ge 2$; these results demonstrate that $r \ge 3$ is required because $K_3$
(`balancedTriangle 2`) is not properly `2`-colorable.
-/

public section

namespace Papers.arxiv_2607_06082

open Asymptotics Hypergraph MeasureTheory ProbabilityTheory
open scoped Finset unitInterval Papers.arxiv_2607_06082

/-! ### 1. Uniformity boundary `r = 2` for `{balancedTriangle 2}`-colorings -/

section BalancedTriangleTwo

/-- At uniformity `r = 2`, a vertex coloring `c` of any hypergraph `H` is a
`{balancedTriangle 2}`-coloring if and only if `c` is a proper coloring of `H`. -/
theorem isFamilyColoring_singleton_balancedTriangle_two_iff {V C : Type*} {H : Hypergraph V}
    {c : V → C} :
    IsFamilyColoring H {balancedTriangle 2} c ↔ H.IsProperColoring c := by
  classical
  rw [isFamilyColoring_def]
  refine ⟨fun hc ↦ hc.1, fun hc ↦ ⟨hc, fun H' hsub ⟨F, hF, ⟨φ⟩⟩ hbi ↦ ?_⟩⟩
  rw [Set.mem_singleton_iff] at hF
  subst hF
  obtain ⟨hfin, hcard⟩ := isBicolored_def H' c |>.mp hbi
  have hmemT : ∀ i : Fin ((3 * 2 + 1) / 2), i ∈ V(balancedTriangle 2) := fun i ↦ by
    rw [balancedTriangle_vertexSet]; exact Set.mem_univ i
  let u₀ : V(H') := φ.toEquiv.symm ⟨0, hmemT 0⟩
  let a₀ : C := c u₀.1
  have ha₀_mem : a₀ ∈ c '' V(H') := ⟨u₀.1, u₀.2, rfl⟩
  have hinj : Set.InjOn (fun x : C ↦ decide (x = a₀)) (c '' V(H')) := by
    rintro x hx y hy hxy
    by_contra hne
    by_cases hxa : x = a₀
    · subst hxa
      simp only [decide_true] at hxy
      exact hne (of_decide_eq_true hxy.symm).symm
    · simp only [hxa, decide_false] at hxy
      have hya : y ≠ a₀ := decide_eq_false_iff_not.mp hxy.symm
      have hsub3 : ({a₀, x, y} : Set C) ⊆ c '' V(H') := by
        rintro _ (rfl | rfl | rfl) <;> assumption
      have hcard3 : ({a₀, x, y} : Set C).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [Ne.symm hxa, Ne.symm hya]), Set.ncard_pair hne]
      have hle : 3 ≤ (c '' V(H')).ncard := hcard3 ▸ Set.ncard_le_ncard hsub3 hfin
      omega
  let cBool : Fin ((3 * 2 + 1) / 2) → Bool :=
    fun i ↦ decide (c (φ.toEquiv.symm ⟨i, hmemT i⟩).1 = a₀)
  refine not_exists_isProperColoring_bool_balancedTriangle_two ⟨cBool, ?_⟩
  rw [isProperColoring_def]
  intro e he
  rw [← φ.map_edgeSet] at he
  obtain ⟨e', he', rfl⟩ := he
  have heH : e' ∈ E(H) := (isSubhypergraph_iff.mp hsub).2 he'
  obtain ⟨u, hu, v, hv, huv⟩ := (isProperColoring_def H c).mp hc e' heH
  let u' : V(H') := ⟨u, H'.mem_vertexSet_of_mem_edgeSet he' hu⟩
  let v' : V(H') := ⟨v, H'.mem_vertexSet_of_mem_edgeSet he' hv⟩
  refine ⟨(φ.toEquiv u').1, (val_mem_mapSet_iff φ.toEquiv u').mpr hu,
    (φ.toEquiv v').1, (val_mem_mapSet_iff φ.toEquiv v').mpr hv, ?_⟩
  have hu_eq : (⟨(φ.toEquiv u').1, hmemT _⟩ : V(balancedTriangle 2)) = φ.toEquiv u' :=
    Subtype.ext rfl
  have hv_eq : (⟨(φ.toEquiv v').1, hmemT _⟩ : V(balancedTriangle 2)) = φ.toEquiv v' :=
    Subtype.ext rfl
  have hu_symm : φ.toEquiv.symm ⟨(φ.toEquiv u').1, hmemT _⟩ = u' := by
    rw [hu_eq, Equiv.symm_apply_apply]
  have hv_symm : φ.toEquiv.symm ⟨(φ.toEquiv v').1, hmemT _⟩ = v' := by
    rw [hv_eq, Equiv.symm_apply_apply]
  intro heq
  dsimp only [cBool] at heq
  rw [hu_symm, hv_symm] at heq
  exact huv (hinj ⟨u, u'.2, rfl⟩ ⟨v, v'.2, rfl⟩ heq)

private lemma exists_greedy_nat_coloring_fin {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ)
    (hdeg : ∀ u : Fin n, (G.neighborSet u).ncard ≤ d) :
    ∃ c : Fin n → ℕ, (∀ u : Fin n, c u < d + 1) ∧ ∀ u v : Fin n, G.Adj u v → c u ≠ c v := by
  classical
  suffices hstep : ∀ m : ℕ, m ≤ n → ∃ c : Fin n → ℕ,
      (∀ u : Fin n, u.val < m → c u < d + 1) ∧
      ∀ u v : Fin n, u.val < m → v.val < m → G.Adj u v → c u ≠ c v by
    obtain ⟨c, hlt, hadj⟩ := hstep n le_rfl
    exact ⟨c, fun u ↦ hlt u u.2, fun u v h ↦ hadj u v u.2 v.2 h⟩
  intro m hm
  induction m with
  | zero => exact ⟨fun _ ↦ 0, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨c, hlt, hadj⟩ := ih (Nat.le_of_succ_le hm)
    let a : Fin n := ⟨m, hm⟩
    let prev : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦ w.val < m ∧ G.Adj a w
    let used : Finset ℕ := prev.image c
    have hused_le : #used ≤ d := by
      have hsub : (prev : Set (Fin n)) ⊆ G.neighborSet a := fun w hw ↦
        (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2.2
      calc
        #used ≤ #prev := Finset.card_image_le
        _ = (prev : Set (Fin n)).ncard := (Set.ncard_coe_finset prev).symm
        _ ≤ (G.neighborSet a).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ d := hdeg a
    have hrem_pos : 0 < #(Finset.range (d + 1) \ used) := by
      have h1 := Finset.card_sdiff_add_card_inter (Finset.range (d + 1)) used
      have h2 := Finset.card_range (d + 1)
      have h3 : #(Finset.range (d + 1) ∩ used) ≤ #used :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨col, hcol⟩ := Finset.card_pos.mp hrem_pos
    obtain ⟨hcol_lt, hcol_notMem⟩ := Finset.mem_sdiff.mp hcol
    rw [Finset.mem_range] at hcol_lt
    refine ⟨Function.update c a col, fun u hu ↦ ?_, fun u v hu hv huv ↦ ?_⟩
    · by_cases hua : u = a
      · subst hua; simpa using hcol_lt
      · rw [Function.update_of_ne hua]
        exact hlt u (by have := Fin.val_ne_of_ne hua; dsimp [a] at this; omega)
    · by_cases hua : u = a <;> by_cases hva : v = a
      · subst hua hva; exact (G.loopless.irrefl _ huv).elim
      · subst hua
        have hvm : v.val < m := by have := Fin.val_ne_of_ne hva; dsimp [a] at this; omega
        rw [Function.update_self, Function.update_of_ne hva]
        exact fun heq ↦ hcol_notMem (Finset.mem_image.mpr
          ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvm, huv⟩, heq.symm⟩)
      · subst hva
        have hum : u.val < m := by have := Fin.val_ne_of_ne hua; dsimp [a] at this; omega
        rw [Function.update_of_ne hua, Function.update_self]
        exact fun heq ↦ hcol_notMem (Finset.mem_image.mpr
          ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hum, huv.symm⟩, heq⟩)
      · have hum : u.val < m := by have := Fin.val_ne_of_ne hua; dsimp [a] at this; omega
        have hvm : v.val < m := by have := Fin.val_ne_of_ne hva; dsimp [a] at this; omega
        rw [Function.update_of_ne hua, Function.update_of_ne hva]
        exact hadj u v hum hvm huv

/-- Any `2`-uniform subhypergraph `H ⊆ completeUniform 2 n` of maximum degree at most `d` is
`(d + 1)`-`{balancedTriangle 2}`-colorable. -/
theorem isKFamilyColorable_singleton_balancedTriangle_two_of_maxDegree_le {n d : ℕ}
    {H : Hypergraph (Fin n)} (hsub : H.IsSubhypergraph (completeUniform 2 n))
    (hdeg : H.maxDegree ≤ d) :
    IsKFamilyColorable H {balancedTriangle 2} (d + 1) := by
  classical
  have hu : H.IsUniform 2 := isUniform_of_isSubhypergraph_completeUniform hsub
  have hprimal_deg : ∀ u : Fin n, (H.primalGraph.neighborSet u).ncard ≤ d := fun u ↦ by
    by_cases huV : u ∈ V(H)
    · let inc : Finset (Set (Fin n)) := (Set.toFinite (H.incEdges u)).toFinset
      have hinc : #inc ≤ d := by
        rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), ← degree_def]
        exact (H.degree_le_maxDegree (Set.toFinite _) huV).trans hdeg
      have hcov : H.primalGraph.neighborSet u ⊆
          ((inc.biUnion fun e ↦ ((Set.toFinite e).toFinset).erase u : Finset (Fin n)) :
            Set (Fin n)) := by
        intro w hw
        obtain ⟨hne, e, he, hue, hwe⟩ := primalGraph_adj.mp hw
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨e, (Set.Finite.mem_toFinset _).mpr ⟨he, hue⟩,
            Finset.mem_erase.mpr ⟨hne.symm, (Set.Finite.mem_toFinset _).mpr hwe⟩⟩)
      calc
        (H.primalGraph.neighborSet u).ncard
          ≤ #(inc.biUnion fun e ↦ ((Set.toFinite e).toFinset).erase u) :=
            (Set.ncard_le_ncard hcov (Set.toFinite _)).trans_eq (Set.ncard_coe_finset _)
        _ ≤ ∑ e ∈ inc, #(((Set.toFinite e).toFinset).erase u) := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ inc, 1 := Finset.sum_le_sum fun e he ↦ by
            obtain ⟨heE, hue⟩ := (Set.Finite.mem_toFinset _).mp he
            rw [Finset.card_erase_of_mem ((Set.Finite.mem_toFinset _).mpr hue),
              ← Set.ncard_eq_toFinset_card e (Set.toFinite e), hu.ncard_eq heE]
        _ = #inc := by simp
        _ ≤ d := hinc
    · have hemp : H.primalGraph.neighborSet u = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
          obtain ⟨-, e, he, hue, -⟩ := primalGraph_adj.mp hw
          exact huV (H.mem_vertexSet_of_mem_edgeSet he hue)
      rw [hemp, Set.ncard_empty]
      exact Nat.zero_le d
  obtain ⟨c, hlt, hadj⟩ := exists_greedy_nat_coloring_fin H.primalGraph d hprimal_deg
  rw [isKFamilyColorable_def]
  refine ⟨c, fun v _ ↦ hlt v, isFamilyColoring_singleton_balancedTriangle_two_iff.mpr ?_⟩
  rw [isProperColoring_def]
  intro e he
  obtain ⟨u, hu', v, hv', huv⟩ :=
    (Set.one_lt_ncard (Set.toFinite e)).mp (by rw [hu.ncard_eq he]; decide)
  exact ⟨u, hu', v, hv', hadj u v (primalGraph_adj.mpr ⟨huv, e, he, hu', hv'⟩)⟩

/-- For every maximum degree `d : ℕ`, the extremal `{balancedTriangle 2}`-chromatic number at
uniformity `r = 2` equals `d + 1`. -/
theorem maxFamilyChromaticNumber_singleton_balancedTriangle_two (d : ℕ) :
    maxFamilyChromaticNumber 2 {balancedTriangle 2} d = d + 1 := by
  have hℱ : ∀ F ∈ ({balancedTriangle 2} : Set (Hypergraph (Fin ((3 * 2 + 1) / 2)))),
      F.IsConnected ∧ 3 ≤ F.order := by
    rintro F rfl
    exact ⟨isConnected_balancedTriangle (by decide), by rw [balancedTriangle_order]⟩
  apply le_antisymm
  · obtain ⟨n, H, hsub, hdeg, heq⟩ :=
      exists_maxFamilyChromaticNumber_eq (by decide : 2 ≤ 2) hℱ d
    rw [← heq]
    exact familyChromaticNumber_le
      (isKFamilyColorable_singleton_balancedTriangle_two_of_maxDegree_le hsub hdeg.le)
  · let K := completeUniform 2 (d + 1)
    have hK_deg : K.maxDegree = d := by
      rw [completeUniform_maxDegree (by decide : 1 ≤ 2) (by omega : 1 ≤ d + 1)]
      simp
    have hK_le_max : familyChromaticNumber K {balancedTriangle 2} ≤
        maxFamilyChromaticNumber 2 {balancedTriangle 2} d :=
      (familyChromaticNumber_le_maxFamilyChromaticNumber (by decide : 2 ≤ 2) hℱ
        (IsSubhypergraph.refl K)).trans_eq (by rw [hK_deg])
    have hK_col : ∃ k, IsKFamilyColorable K {balancedTriangle 2} k :=
      ⟨d + 1, isKFamilyColorable_singleton_balancedTriangle_two_of_maxDegree_le
        (IsSubhypergraph.refl K) hK_deg.le⟩
    obtain ⟨c, hlt, hc⟩ :=
      (isKFamilyColorable_def K {balancedTriangle 2} _).mp
        (isKFamilyColorable_familyChromaticNumber hK_col)
    have hc_prop : K.IsProperColoring c :=
      isFamilyColoring_singleton_balancedTriangle_two_iff.mp hc
    have hinj : Function.Injective c := by
      intro u v huv
      by_contra hne
      have he : ({u, v} : Set (Fin (d + 1))) ∈ E(K) :=
        mem_completeUniform_edgeSet_iff.mpr (Set.ncard_pair hne)
      obtain ⟨x, hx, y, hy, hxy⟩ := (isProperColoring_def K c).mp hc_prop _ he
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hxy rfl
      · exact hxy huv
      · exact hxy huv.symm
      · exact hxy rfl
    have himg_sub : Finset.univ.image c ⊆
        Finset.range (familyChromaticNumber K {balancedTriangle 2}) := by
      intro y hy
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_range.mpr (hlt v (completeUniform_vertexSet 2 (d + 1) ▸ Set.mem_univ v))
    have hcard_le : d + 1 ≤ familyChromaticNumber K {balancedTriangle 2} := by
      calc
        d + 1 = #(Finset.univ : Finset (Fin (d + 1))) := by simp
        _ = #(Finset.univ.image c) := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ #(Finset.range (familyChromaticNumber K {balancedTriangle 2})) :=
          Finset.card_le_card himg_sub
        _ = familyChromaticNumber K {balancedTriangle 2} := Finset.card_range _
    exact hcard_le.trans hK_le_max

/-- `balancedTriangle 2` is connected, `2`-uniform, and a balanced triangle of uniformity `2`, yet
`(d ^ 3 / ln d) ^ (1 / (3 * 2 - 4))` is not big-O of
`maxFamilyChromaticNumber 2 {balancedTriangle 2} d` as `d → ∞`. -/
theorem not_isBigO_maxFamilyChromaticNumber_singleton_balancedTriangle_two :
    (balancedTriangle 2).IsConnected ∧
      (balancedTriangle 2).IsUniform 2 ∧
      IsBalancedTriangle (balancedTriangle 2) 2 ∧
      ¬ (fun d : ℕ ↦ (((d : ℝ) ^ 3 / Real.log d) ^ ((1 : ℝ) / (3 * (2 : ℝ) - 4))))
          =O[Filter.atTop]
        (fun d : ℕ ↦ (maxFamilyChromaticNumber 2 {balancedTriangle 2} d : ℝ)) := by
  refine ⟨isConnected_balancedTriangle (by decide), isUniform_balancedTriangle (by decide),
    isBalancedTriangle_balancedTriangle (by decide), ?_⟩
  intro hO
  rw [Asymptotics.isBigO_iff'] at hO
  obtain ⟨c, hc_pos, hc_ev⟩ := hO
  rw [Filter.eventually_atTop] at hc_ev
  obtain ⟨N, hN⟩ := hc_ev
  let m : ℕ := max N (Nat.ceil (4 * c) + 2)
  have hm_ge_two : 2 ≤ m := le_trans (by omega : 2 ≤ Nat.ceil (4 * c) + 2) (le_max_right _ _)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_gt_one : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hm_gt_4c : 4 * c < (m : ℝ) := by
    have hceil : 4 * c ≤ (Nat.ceil (4 * c) : ℝ) := Nat.le_ceil (4 * c)
    have hle : (Nat.ceil (4 * c) + 2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right N _
    linarith
  let d : ℕ := m ^ 4
  have hd_ge_N : N ≤ d := by
    have h1 : N ≤ m := le_max_left _ _
    have h2 : m ≤ m ^ 4 := Nat.le_self_pow (by decide) m
    exact h1.trans h2
  have hbound := hN d hd_ge_N
  rw [maxFamilyChromaticNumber_singleton_balancedTriangle_two] at hbound
  have hd_cast : (d : ℝ) = (m : ℝ) ^ 4 := by simp [d]
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm_gt_one
  have hlog_le : Real.log (m : ℝ) ≤ (m : ℝ) := by
    have := Real.log_le_sub_one_of_pos hm_pos
    linarith
  have hlog_d_pos : 0 < Real.log (d : ℝ) := by
    rw [hd_cast, Real.log_pow]
    positivity
  have hlog_d_le : Real.log (d : ℝ) ≤ 4 * (m : ℝ) := by
    rw [hd_cast, Real.log_pow]
    norm_num
    linarith
  have hquot_ge : ((m : ℝ) ^ 5 / 2) ^ 2 ≤ (d : ℝ) ^ 3 / Real.log (d : ℝ) := by
    have h1 : (d : ℝ) ^ 3 / (4 * (m : ℝ)) ≤ (d : ℝ) ^ 3 / Real.log (d : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hlog_d_pos hlog_d_le
    have h2 : ((m : ℝ) ^ 5 / 2) ^ 2 ≤ (d : ℝ) ^ 3 / (4 * (m : ℝ)) := by
      rw [hd_cast]
      have hrew : ((m : ℝ) ^ 4) ^ 3 / (4 * (m : ℝ)) = ((m : ℝ) ^ 5 / 2) ^ 2 * (m : ℝ) := by
        field_simp [hm_pos.ne']
        ring
      rw [hrew]
      nlinarith [sq_nonneg ((m : ℝ) ^ 5 / 2)]
    exact h2.trans h1
  have hexp_eq : (1 : ℝ) / (3 * (2 : ℝ) - 4) = 1 / 2 := by norm_num
  have hlhs_ge : (m : ℝ) ^ 5 / 2 ≤
      ‖(((d : ℝ) ^ 3 / Real.log (d : ℝ)) ^ ((1 : ℝ) / (3 * (2 : ℝ) - 4)))‖ := by
    rw [hexp_eq, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    calc
      (m : ℝ) ^ 5 / 2 = (((m : ℝ) ^ 5 / 2) ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast ((m : ℝ) ^ 5 / 2) 2, ← Real.rpow_mul (by positivity)]
        norm_num
      _ ≤ ((d : ℝ) ^ 3 / Real.log (d : ℝ)) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) hquot_ge (by norm_num)
  have hrhs_le : c * ‖((d + 1 : ℕ) : ℝ)‖ ≤ 2 * c * (m : ℝ) ^ 4 := by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one, hd_cast]
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 4 := one_le_pow₀ hm_gt_one.le
    nlinarith
  have hineq : (m : ℝ) ^ 5 / 2 ≤ 2 * c * (m : ℝ) ^ 4 := (hlhs_ge.trans hbound).trans hrhs_le
  have hm4_pos : (0 : ℝ) < (m : ℝ) ^ 4 := by positivity
  have hm_le_4c : (m : ℝ) ≤ 4 * c := by
    have hmul : (m : ℝ) * (m : ℝ) ^ 4 ≤ (4 * c) * (m : ℝ) ^ 4 := by linarith
    exact le_of_mul_le_mul_right hmul hm4_pos
  linarith

end BalancedTriangleTwo

/-! ### 2. Uniformity boundary `r = 2` for balanced triangles in `binomialRandomUniform 2 n p` -/

section RandomHypergraphTwo

/-- The random-graph edge-probability threshold
$(((2^2 \ln n / n) \cdot (25 \cdot 2^{2 + 6} / 3^{2 - 1})))^{1 / 3}$ at uniformity $r = 2$. -/
noncomputable def lemmaEightThresholdTwo (n : ℕ) : ℝ :=
  (((2 : ℝ) ^ 2 * Real.log n / n) * (25 * (2 : ℝ) ^ (2 + 6) / (3 : ℝ) ^ (2 - 1))) ^ ((1 : ℝ) / 3)

/-- Definitional unfolding of `lemmaEightThresholdTwo`. -/
lemma lemmaEightThresholdTwo_def (n : ℕ) :
    lemmaEightThresholdTwo n =
      (((2 : ℝ) ^ 2 * Real.log n / n) *
        (25 * (2 : ℝ) ^ (2 + 6) / (3 : ℝ) ^ (2 - 1))) ^ ((1 : ℝ) / 3) := (rfl)

private lemma lemmaEightThresholdTwo_nonneg (n : ℕ) : 0 ≤ lemmaEightThresholdTwo n := by
  rw [lemmaEightThresholdTwo_def]
  have hlog : 0 ≤ Real.log (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Real.log_nonneg (Nat.one_le_cast.mpr hn)
  exact Real.rpow_nonneg (by positivity) _

private lemma lemmaEightThresholdTwo_le_one_eighth {n : ℕ} (hn : 10 ^ 16 ≤ n) :
    lemmaEightThresholdTwo n ≤ 1 / 8 := by
  rw [lemmaEightThresholdTwo_def]
  set x : ℝ := (n : ℝ)
  have hx_ge : (10 : ℝ) ^ 16 ≤ x := by
    have hcast : ((10 ^ 16 : ℕ) : ℝ) ≤ x := Nat.cast_le.mpr hn
    norm_num at hcast ⊢
    exact hcast
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_ge
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hsqrt_ge : (10 : ℝ) ^ 8 ≤ Real.sqrt x := by
    have hsq : ((10 : ℝ) ^ 8) ^ 2 ≤ x := by linarith
    simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 8)] using Real.sqrt_le_sqrt hsq
  have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
    have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx_pos.le
    rw [← hsq, Real.log_pow]
    have hsub := Real.log_le_sub_one_of_pos hsqrt_pos
    norm_num
    linarith
  have hdiv_le : Real.log x / x ≤ 2 / (10 : ℝ) ^ 8 := by
    calc
      Real.log x / x ≤ (2 * Real.sqrt x) / (Real.sqrt x * Real.sqrt x) := by
        rw [Real.mul_self_sqrt hx_pos.le]
        exact div_le_div_of_nonneg_right hlog_le hx_pos.le
      _ = 2 / Real.sqrt x := by field_simp [hsqrt_pos.ne']
      _ ≤ 2 / (10 : ℝ) ^ 8 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_ge
  have hbase_nonneg : 0 ≤ ((2 : ℝ) ^ 2 * Real.log x / x) *
      (25 * (2 : ℝ) ^ (2 + 6) / (3 : ℝ) ^ (2 - 1)) := by
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    positivity
  have hbase_le : ((2 : ℝ) ^ 2 * Real.log x / x) *
      (25 * (2 : ℝ) ^ (2 + 6) / (3 : ℝ) ^ (2 - 1)) ≤ (1 / 8 : ℝ) ^ 3 := by
    have hrew : ((2 : ℝ) ^ 2 * Real.log x / x) *
        (25 * (2 : ℝ) ^ (2 + 6) / (3 : ℝ) ^ (2 - 1)) = (25600 / 3 : ℝ) * (Real.log x / x) := by
      ring
    rw [hrew]
    have hmul : (25600 / 3 : ℝ) * (Real.log x / x) ≤ (25600 / 3 : ℝ) * (2 / (10 : ℝ) ^ 8) :=
      mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
    exact hmul.trans (by norm_num)
  calc
    (((2 : ℝ) ^ 2 * Real.log x / x) *
        (25 * (2 : ℝ) ^ (2 + 6) / (3 : ℝ) ^ (2 - 1))) ^ ((1 : ℝ) / 3)
      ≤ ((1 / 8 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow hbase_nonneg hbase_le (by norm_num)
    _ = 1 / 8 := by
        rw [← Real.rpow_natCast (1 / 8 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
        norm_num

/-- Eventually for large `n`, `lemmaEightThresholdTwo n` lies in `[0, 1]`. -/
theorem eventually_lemmaEightThresholdTwo_mem_Icc :
    ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ lemmaEightThresholdTwo n ∧ lemmaEightThresholdTwo n ≤ 1 := by
  rw [Filter.eventually_atTop]
  refine ⟨10 ^ 16, fun n hn ↦ ⟨lemmaEightThresholdTwo_nonneg n, ?_⟩⟩
  exact (lemmaEightThresholdTwo_le_one_eighth hn).trans (by norm_num)

/-- There exists a `[0, 1]`-valued probability sequence `p : ℕ → unitInterval` eventually equal to
`lemmaEightThresholdTwo`. -/
theorem exists_eventually_eq_lemmaEightThresholdTwo :
    ∃ p : ℕ → unitInterval, ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) = lemmaEightThresholdTwo n := by
  classical
  refine ⟨fun n ↦ if h : 0 ≤ lemmaEightThresholdTwo n ∧ lemmaEightThresholdTwo n ≤ 1
    then ⟨lemmaEightThresholdTwo n, h⟩ else 0, ?_⟩
  filter_upwards [eventually_lemmaEightThresholdTwo_mem_Icc] with n hn
  simp [hn]

private lemma maxDegree_tail_le_of_le_one_eighth {n : ℕ} (hn : 16 ≤ n) {p : unitInterval}
    (hp : (p : ℝ) ≤ 1 / 8) :
    (binomialRandomUniform 2 n p).real {H | n / 2 ≤ H.maxDegree} ≤ (8192 / 9 : ℝ) / (n : ℝ) := by
  set D : ℕ := (n - 1).choose (2 - 1)
  have hD_le_n : (D : ℝ) ≤ (n : ℝ) := by
    have hnat : D ≤ n := by simp [D]
    exact_mod_cast hnat
  set m : ℝ := (D : ℝ) * (p : ℝ)
  set t : ℝ := (n : ℝ) / 8
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_nonneg : 0 ≤ m := mul_nonneg (Nat.cast_nonneg D) (unitInterval.nonneg p)
  have hm_le : m ≤ (n : ℝ) / 8 := by
    calc
      m = (D : ℝ) * (p : ℝ) := rfl
      _ ≤ (n : ℝ) * (1 / 8 : ℝ) :=
        mul_le_mul hD_le_n hp (unitInterval.nonneg p) hn_pos.le
      _ = (n : ℝ) / 8 := by ring
  have ht_pos : 0 < t := by positivity
  have hhalf_ge : (n : ℝ) / 4 ≤ ((n / 2 : ℕ) : ℝ) := by
    have hnat : n ≤ 4 * (n / 2) := by omega
    have hcast : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hsub_max : {H : Hypergraph (Fin n) | n / 2 ≤ H.maxDegree} ⊆
      ⋃ v : Fin n, {H : Hypergraph (Fin n) | m + t ≤ (H.degree v : ℝ)} := by
    intro H hH
    simp only [Set.mem_ofPred_eq, maxDegree_def] at hH
    have hneV : V(H).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, Set.image_empty, csSup_empty,
        Nat.bot_eq_zero] at hH
      omega
    have hnot_lt : ¬ ∀ k ∈ H.degree '' V(H), k ≤ n / 2 - 1 := fun hle ↦ by
      have hsup := csSup_le (hneV.image H.degree) hle
      omega
    push Not at hnot_lt
    obtain ⟨_, ⟨v, -, rfl⟩, hv⟩ := hnot_lt
    have hv_ge : n / 2 ≤ H.degree v := by omega
    have hv_real : ((n / 2 : ℕ) : ℝ) ≤ (H.degree v : ℝ) := Nat.cast_le.mpr hv_ge
    exact Set.mem_iUnion.mpr ⟨v, Set.mem_ofPred_eq.mpr (by dsimp [t]; linarith)⟩
  have hdeg_bound : ∀ v : Fin n,
      (binomialRandomUniform 2 n p).real {H | m + t ≤ (H.degree v : ℝ)} ≤
        Real.exp (-(3 / 64 : ℝ) * (n : ℝ)) := fun v ↦ by
    have hch := measureReal_ge_add_le_exp_of_hasLaw_binomial
      (hasLaw_degree_binomialRandomUniform (by decide : 1 ≤ 2) p v) ht_pos.le
    refine hch.trans (Real.exp_le_exp.mpr ?_)
    have hden_pos : 0 < 2 * (m + t / 3) := by positivity
    have hden_le : 2 * (m + t / 3) ≤ (n : ℝ) / 3 := by dsimp [t]; linarith
    have hquot : t ^ 2 / ((n : ℝ) / 3) ≤ t ^ 2 / (2 * (m + t / 3)) :=
      div_le_div_of_nonneg_left (sq_nonneg t) hden_pos hden_le
    have hq_eq : t ^ 2 / ((n : ℝ) / 3) = (3 / 64 : ℝ) * (n : ℝ) := by
      dsimp [t]
      field_simp [hn_pos.ne']
      ring
    have hneg1 : -t ^ 2 / (2 * (m + t / 3)) = -(t ^ 2 / (2 * (m + t / 3))) := by ring
    linarith
  have hunion : (binomialRandomUniform 2 n p).real {H | n / 2 ≤ H.maxDegree} ≤
      (n : ℝ) * Real.exp (-(3 / 64 : ℝ) * (n : ℝ)) := by
    calc
      (binomialRandomUniform 2 n p).real {H | n / 2 ≤ H.maxDegree}
        ≤ ∑ v : Fin n, (binomialRandomUniform 2 n p).real {H | m + t ≤ (H.degree v : ℝ)} :=
          (measureReal_mono hsub_max).trans (measureReal_iUnion_fintype_le _)
      _ ≤ ∑ _v : Fin n, Real.exp (-(3 / 64 : ℝ) * (n : ℝ)) :=
          Finset.sum_le_sum fun v _ ↦ hdeg_bound v
      _ = (n : ℝ) * Real.exp (-(3 / 64 : ℝ) * (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set u : ℝ := (3 / 64 : ℝ) * (n : ℝ)
  have hu_pos : 0 < u := by positivity
  have hexp_ge : u ^ 2 / 2 ≤ Real.exp u := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (x := u) hu_pos.le 2
  have hexp_neg_le : Real.exp (-(3 / 64 : ℝ) * (n : ℝ)) ≤ 2 / u ^ 2 := by
    have hneg : -(3 / 64 : ℝ) * (n : ℝ) = -u := by dsimp [u]; ring
    rw [hneg, Real.exp_neg, ← one_div]
    exact (one_div_le_one_div (Real.exp_pos u) (by positivity)).mpr hexp_ge
          |>.trans_eq (by field_simp [hu_pos.ne'])
  calc
    (binomialRandomUniform 2 n p).real {H | n / 2 ≤ H.maxDegree}
      ≤ (n : ℝ) * Real.exp (-(3 / 64 : ℝ) * (n : ℝ)) := hunion
    _ ≤ (n : ℝ) * (2 / u ^ 2) := mul_le_mul_of_nonneg_left hexp_neg_le hn_pos.le
    _ = (8192 / 9 : ℝ) / (n : ℝ) := by
        dsimp [u]
        field_simp [hn_pos.ne']
        ring

/-- For any probability sequence `p : ℕ → unitInterval` eventually equal to
`lemmaEightThresholdTwo`, the probability in `binomialRandomUniform 2 n (p n)` that there exists a
coloring `c : Fin n → Fin (n / 2)` with no at-most-bicolored balanced triangle tends to `1` as
`n → ∞`. -/
theorem tendsto_binomialRandomUniform_two_exists_coloring_no_balancedTriangle
    {p : ℕ → unitInterval} (hp : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) = lemmaEightThresholdTwo n) :
    Filter.Tendsto
      (fun n : ℕ ↦ (binomialRandomUniform 2 n (p n)).real
        {H | ∃ c : Fin n → Fin (n / 2), ∀ H' : Hypergraph (Fin n),
          H'.IsSubhypergraph H → IsBalancedTriangle H' 2 → ¬ IsAtMostBicolored H' c})
      Filter.atTop (nhds 1) := by
  let Good : ∀ n : ℕ, Set (Hypergraph (Fin n)) := fun n ↦
    {H | ∃ c : Fin n → Fin (n / 2), ∀ H' : Hypergraph (Fin n),
      H'.IsSubhypergraph H → IsBalancedTriangle H' 2 → ¬ IsAtMostBicolored H' c}
  have hlower : ∀ᶠ n : ℕ in Filter.atTop,
      1 - (8192 / 9 : ℝ) / (n : ℝ) ≤ (binomialRandomUniform 2 n (p n)).real (Good n) := by
    have hlarge : ∀ᶠ n : ℕ in Filter.atTop, 10 ^ 16 ≤ n := Filter.eventually_ge_atTop (10 ^ 16)
    filter_upwards [hp, hlarge] with n hp_eq hn
    have hn16 : 16 ≤ n := le_trans (by norm_num) hn
    have hp_le : (p n : ℝ) ≤ 1 / 8 := hp_eq ▸ lemmaEightThresholdTwo_le_one_eighth hn
    let Supp : Set (Hypergraph (Fin n)) :=
      {H | V(H) = Set.univ ∧
        H.IsSubhypergraph (TauCeti.UniformHypergraph.complete 2 (Fin n)).toHypergraph ∧
        H.IsUniform 2}
    have hcompl_sub : (Good n)ᶜ ⊆ Suppᶜ ∪ {H | n / 2 ≤ H.maxDegree} := by
      intro H hnotGood
      by_contra hnotBad
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not,
        not_le] at hnotBad
      obtain ⟨hSupp, hdeg_lt⟩ := hnotBad
      have hsubK : H.IsSubhypergraph (completeUniform 2 n) := by
        rw [completeUniform_def]
        exact hSupp.2.1
      have hkcol : IsKFamilyColorable H {balancedTriangle 2} (n / 2) :=
        (isKFamilyColorable_singleton_balancedTriangle_two_of_maxDegree_le hsubK le_rfl).mono
          (by omega)
      obtain ⟨c, hc⟩ := (isKFamilyColorable_iff_fin (by omega : 1 ≤ n / 2)).mp hkcol
      obtain ⟨hc_prop, hc_fam⟩ := (isFamilyColoring_def H {balancedTriangle 2} c).mp hc
      refine hnotGood ⟨c, fun H' hsub' hbt hAtMost ↦ ?_⟩
      have hiso : Nonempty (H'.Iso (balancedTriangle 2)) :=
        (isBalancedTriangle_iff_nonempty_iso (by decide : 2 ≤ 2)).mp hbt
      have hnotBi : ¬ IsBicolored H' c :=
        hc_fam hsub' ⟨balancedTriangle 2, Set.mem_singleton _, hiso⟩
      have hneE : E(H').Nonempty :=
        (Set.ncard_pos (Set.toFinite E(H'))).mp (by rw [← size_def, hbt.size_eq]; decide)
      exact hnotBi
        ((IsProperColoring.isBicolored_iff_isAtMostBicolored hc_prop hsub' hneE).mpr hAtMost)
    have hSupp_compl_zero : (binomialRandomUniform 2 n (p n)).real Suppᶜ = 0 := by
      have hm0 : binomialRandomUniform 2 n (p n) Suppᶜ = 0 :=
        ae_iff.mp (ae_binomialRandomUniform 2 n (p n))
      rw [measureReal_def, hm0, ENNReal.toReal_zero]
    have hcompl_le : (binomialRandomUniform 2 n (p n)).real (Good n)ᶜ ≤
        (8192 / 9 : ℝ) / (n : ℝ) := by
      calc
        (binomialRandomUniform 2 n (p n)).real (Good n)ᶜ
          ≤ (binomialRandomUniform 2 n (p n)).real (Suppᶜ ∪ {H | n / 2 ≤ H.maxDegree}) :=
            measureReal_mono hcompl_sub
        _ ≤ (binomialRandomUniform 2 n (p n)).real Suppᶜ +
              (binomialRandomUniform 2 n (p n)).real {H | n / 2 ≤ H.maxDegree} :=
            measureReal_union_le _ _
        _ = (binomialRandomUniform 2 n (p n)).real {H | n / 2 ≤ H.maxDegree} := by
            rw [hSupp_compl_zero, zero_add]
        _ ≤ (8192 / 9 : ℝ) / (n : ℝ) := maxDegree_tail_le_of_le_one_eighth hn16 hp_le
    have hprob_eq := probReal_compl_eq_one_sub (μ := binomialRandomUniform 2 n (p n))
      (s := Good n) MeasurableSet.of_discrete
    linarith
  have hupper : ∀ᶠ n : ℕ in Filter.atTop,
      (binomialRandomUniform 2 n (p n)).real (Good n) ≤ 1 :=
    Filter.Eventually.of_forall fun _ ↦ measureReal_le_one
  have htend_low : Filter.Tendsto (fun n : ℕ ↦ 1 - (8192 / 9 : ℝ) / (n : ℝ))
      Filter.atTop (nhds 1) := by
    have htend0 : Filter.Tendsto (fun n : ℕ ↦ (8192 / 9 : ℝ) / (n : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htend0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low tendsto_const_nhds hlower hupper

/-- For any probability sequence `p : ℕ → unitInterval` eventually equal to
`lemmaEightThresholdTwo`, the probability in `binomialRandomUniform 2 n (p n)` that there exists a
coloring `c : Fin n → Fin (n / 2)` with no bicolored balanced triangle tends to `1` as `n → ∞`. -/
theorem tendsto_binomialRandomUniform_two_no_bicolored_balancedTriangle
    {p : ℕ → unitInterval} (hp : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) = lemmaEightThresholdTwo n) :
    Filter.Tendsto
      (fun n : ℕ ↦ (binomialRandomUniform 2 n (p n)).real
        {H | ∃ c : Fin n → Fin (n / 2), ∀ H' : Hypergraph (Fin n),
          H'.IsSubhypergraph H → IsBalancedTriangle H' 2 → ¬ IsBicolored H' c})
      Filter.atTop (nhds 1) := by
  have hmono : ∀ n : ℕ,
      (binomialRandomUniform 2 n (p n)).real
        {H | ∃ c : Fin n → Fin (n / 2), ∀ H' : Hypergraph (Fin n),
          H'.IsSubhypergraph H → IsBalancedTriangle H' 2 → ¬ IsAtMostBicolored H' c} ≤
      (binomialRandomUniform 2 n (p n)).real
        {H | ∃ c : Fin n → Fin (n / 2), ∀ H' : Hypergraph (Fin n),
          H'.IsSubhypergraph H → IsBalancedTriangle H' 2 → ¬ IsBicolored H' c} := fun n ↦
    measureReal_mono fun H ⟨c, hc⟩ ↦ ⟨c, fun H' hsub hbt hbi ↦ hc H' hsub hbt hbi.isAtMostBicolored⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_binomialRandomUniform_two_exists_coloring_no_balancedTriangle hp)
    tendsto_const_nhds
    (Filter.Eventually.of_forall hmono)
    (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- For any probability sequence `p : ℕ → unitInterval` eventually equal to
`lemmaEightThresholdTwo`, the probability in `binomialRandomUniform 2 n (p n)` that there exists a
coloring `c : Fin n → Fin (n / 2)` avoiding all at-most-bicolored balanced triangles does not tend
to `0` as `n → ∞`. -/
theorem not_tendsto_zero_binomialRandomUniform_two_no_balancedTriangle
    {p : ℕ → unitInterval} (hp : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) = lemmaEightThresholdTwo n) :
    ¬ Filter.Tendsto
      (fun n : ℕ ↦ (binomialRandomUniform 2 n (p n)).real
        {H | ∃ c : Fin n → Fin (n / 2), ∀ H' : Hypergraph (Fin n),
          H'.IsSubhypergraph H → IsBalancedTriangle H' 2 → ¬ IsAtMostBicolored H' c})
      Filter.atTop (nhds 0) := fun h0 ↦
  one_ne_zero (tendsto_nhds_unique
    (tendsto_binomialRandomUniform_two_exists_coloring_no_balancedTriangle hp) h0)

end RandomHypergraphTwo

end Papers.arxiv_2607_06082
