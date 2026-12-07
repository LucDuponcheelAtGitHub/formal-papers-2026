module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshul Majumdar, "Universal NP-Hardness of
   Clustering under General Utilities", arXiv:2603.00210 (v1), https://arxiv.org/abs/2603.00210.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.CliqueCover
public import PaperLib.Computability.Complexity.SparseSubspaceHardness
public import Papers.arxiv_2603_00210.UniversalHardness

import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.CliqueCover
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case Studies in Clustering Paradigms: Complete-Linkage Agglomerative and Subspace Clustering

This module formalizes Sections 4.7 and 4.8 of Angshul Majumdar, *"Universal NP-Hardness of
Clustering under General Utilities"* (`arXiv:2603.00210`), under standard Lean axioms:

- **Section 4.7 — Agglomerative Complete-Linkage Clustering** (`uAgg`, `polyTimeVerifiable_uAgg`,
  `agg_ucp_specialization` for `prop:agg:ucp` at `main.tex:1197`, `CliqueCoverProblem` for
  `def:clique_cover` at `main.tex:1210`, and `ucpDecision_uAgg_npComplete` for `thm:agg:nphard` at
  `main.tex:1215`).
- **Section 4.8 — Subspace Clustering (Ideal SSC)** (`IsBlockSupportedOn`, `IsFeasibleBlockSSC`,
  `uSSC`, `PartitionedSSCDecision`, `partitionedSSCDecision_mem_NP` for `lem:ssc:polyverify` at
  `main.tex:1300`, `partitionedSSCDecision_npComplete`, `SSCUCPDecision`,
  `mem_sscUCPDecision_iff_le_optUCP`, `sscUCPDecision_npComplete`, `ssc_ucp_specialization` for
  `prop:ssc:ucp` at `main.tex:1309`, `l0_minimization_npComplete` for `lem:l0_nphard` at
  `main.tex:1320`, and `ideal_ssc_npComplete` for `thm:ssc:nphard` at `main.tex:1325`).
-/

public section

namespace Papers.arxiv_2603_00210

open Finset PaperLib PaperLib.Statistics.Clustering PaperLib.Computability.Complexity
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private lemma eval_dite_pos {α : Sort*} {P : Prop} {_ : Decidable P} (h : P)
    {t : P → α} {e : ¬P → α} : dite P t e = t h := by split_ifs; rfl

private lemma eval_ite_pos {α : Sort*} {P : Prop} {_ : Decidable P} (h : P) {t e : α} :
    ite P t e = t := by split_ifs; rfl

private lemma eval_ite_neg {α : Sort*} {P : Prop} {_ : Decidable P} (h : ¬P) {t e : α} :
    ite P t e = e := by split_ifs; rfl

/-! ### 1. Section 4.7: Agglomerative Complete-Linkage Clustering (`main.tex:1164–1254`) -/

/-- Fixed complete-linkage threshold utility `U_CL(Π; d)` (`eq:agg:U_cl`, `main.tex:1188`):
equals `0` when the minimax within-cluster diameter `completeLinkageDiam d Π ≤ Δ`, and `- n²`
otherwise. -/
@[expose]
def uAgg (Δ : ℚ) : PartitionUtilityFamily :=
  fun {n} P d ↦
    if hP : P.parts.Nonempty then
      if completeLinkageDiam d P hP ≤ Δ then (0 : ℚ) else - ((n : ℚ) ^ 2)
    else 0

private def uAggEvalCode (Δ : ℚ) (p : UCPInput × List ℕ) : ℚ :=
  let n := p.1.n
  let dist := p.1.dist
  let assign := p.2
  if ((List.range n).all fun u ↦
      (List.range n).all fun v ↦
        !decide (assign.getD u 0 = assign.getD v 0) || decide (distEntry dist u v ≤ Δ))
    then (0 : ℚ)
    else - ((n : ℚ) * (n : ℚ))

/-- `uAgg Δ` satisfies Assumption 3.2 (`PolyTimeVerifiable`, `main.tex:1195`). -/
theorem polyTimeVerifiable_uAgg (Δ : ℚ) : PolyTimeVerifiable (uAgg Δ) := by
  let E := encPair encUCPInput (encList encNat)
  have hx : ComputableInPolyTime (fun p : UCPInput × List ℕ ↦ p.1) E encUCPInput := fst _ _
  have hn := encUCPInput_n_polyTime hx
  have hn_bin := unary_to_binary.comp hn
  have hdist := encUCPInput_dist_polyTime hx
  have hasg : ComputableInPolyTime (fun p : UCPInput × List ℕ ↦ p.2) E (encList encNat) := snd _ _
  have hall : ComputableInPolyTime
      (fun p : UCPInput × List ℕ ↦
        (List.range p.1.n).all fun u ↦
          (List.range p.1.n).all fun v ↦
            !decide (p.2.getD u 0 = p.2.getD v 0) || decide (distEntry p.1.dist u v ≤ Δ))
      E encBool := by
    refine allWithInput (ComputableInPolyTime.range.comp hn) ?_
    refine allWithInput (ComputableInPolyTime.range.comp (hn.comp (fst _ _))) ?_
    let E₂ := encPair (encPair E encUnary) encUnary
    have hp₀ : ComputableInPolyTime (fun q : ((UCPInput × List ℕ) × ℕ) × ℕ ↦ q.1.1) E₂ E :=
      (fst _ _).comp (fst _ _)
    have hu : ComputableInPolyTime (fun q : ((UCPInput × List ℕ) × ℕ) × ℕ ↦ q.1.2) E₂ encUnary :=
      (snd _ _).comp (fst _ _)
    have hv : ComputableInPolyTime (fun q : ((UCPInput × List ℕ) × ℕ) × ℕ ↦ q.2) E₂ encUnary :=
      snd _ _
    have hdiff := bool_not.comp (decide_eq'
      (listGetDWithInput (hasg.comp hp₀) hu 0)
      (listGetDWithInput (hasg.comp hp₀) hv 0))
    have hd := rat_le' (computableInPolyTime_distEntry_unary (hdist.comp hp₀) hu hv) (const Δ)
    exact bool_or' hdiff hd
  have hpoly : ComputableInPolyTime (uAggEvalCode Δ) E encRat := by
    unfold uAggEvalCode
    dsimp only
    exact ite' hall (const 0)
      (rat_neg' (rat_mul' (rat_natCast.comp hn_bin) (rat_natCast.comp hn_bin)))
  refine ⟨uAggEvalCode Δ, hpoly, fun x assign h ↦ ?_⟩
  set P := partitionOfAssign h
  have hPcard : P.parts.card = x.k := mem_kPartitions_iff.mp (partitionOfAssign_mem_kPartitions h)
  have hPne : P.parts.Nonempty := card_pos.mp (by rw [hPcard]; exact h.1)
  have hall_iff :
      (((List.range x.n).all fun u ↦
        (List.range x.n).all fun v ↦
          !decide (assign.getD u 0 = assign.getD v 0) || decide (distEntry x.dist u v ≤ Δ)) =
        true) ↔
      completeLinkageDiam (ucpDist x) P hPne ≤ Δ := by
    rw [completeLinkageDiam_le_iff]
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · intro hall C
      rw [clusterDiam_le_iff]
      intro u hu v hv
      have hCP := C.2
      simp only [P, partitionOfAssign_parts] at hCP
      obtain ⟨a, _, hCa⟩ := mem_image.mp hCP
      rw [← hCa] at hu hv
      have hsame : assign.getD u.1 0 = assign.getD v.1 0 :=
        (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
      exact (hall u.1 u.2 v.1 v.2).resolve_left (not_not.mpr hsame)
    · intro hdiam u hu v hv
      by_cases hsame : assign.getD u 0 = assign.getD v 0
      · right
        let a := assign.getD u 0
        have ha_lt : a < x.k := h.2.2.2.1 u hu
        let C : Finset (Fin x.n) := univ.filter fun i : Fin x.n ↦ assign.getD i.1 0 = a
        have hCP : C ∈ P.parts := by
          simp only [P, partitionOfAssign_parts]
          exact mem_image.mpr ⟨a, mem_range.mpr ha_lt, rfl⟩
        have huC : (⟨u, hu⟩ : Fin x.n) ∈ C := mem_filter.mpr ⟨mem_univ _, rfl⟩
        have hvC : (⟨v, hv⟩ : Fin x.n) ∈ C := mem_filter.mpr ⟨mem_univ _, hsame.symm⟩
        exact (clusterDiam_le_iff (ucpDist x) (P.nonempty_of_mem_parts hCP)).mp
          (hdiam ⟨C, hCP⟩) ⟨u, hu⟩ huC ⟨v, hv⟩ hvC
      · exact Or.inl hsame
  unfold uAggEvalCode uAgg
  dsimp only
  rw [eval_dite_pos hPne]
  by_cases h2 : completeLinkageDiam (ucpDist x) P hPne ≤ Δ
  · rw [hall_iff.mpr h2, eval_ite_pos rfl, eval_ite_pos h2]
  · have h1f : (((List.range x.n).all fun u ↦ (List.range x.n).all fun v ↦
        !decide (assign.getD u 0 = assign.getD v 0) || decide (distEntry x.dist u v ≤ Δ)) =
        false) := Bool.eq_false_iff.mpr (mt hall_iff.mp h2)
    rw [h1f, eval_ite_neg Bool.false_ne_true, eval_ite_neg h2]
    ring

/-- **Proposition 4.17 (`prop:agg:ucp`, `main.tex:1197`) — UCP Specialization for Complete-Linkage
Feasibility**: `uAgg Δ` satisfies Assumption 3.2 and `UCPDecision (uAgg Δ) ∈ NP`. -/
theorem agg_ucp_specialization (Δ : ℚ) :
    PolyTimeVerifiable (uAgg Δ) ∧
    UCPDecision (uAgg Δ) ∈ NP encUCPInput :=
  ⟨polyTimeVerifiable_uAgg Δ, ucpDecision_mem_NP (polyTimeVerifiable_uAgg Δ)⟩

/-- **Definition 4.18 (`def:clique_cover`, `main.tex:1210`) — Clique Cover**:
recalled directly from `Cslib.Complexity.CliqueCover`. -/
abbrev CliqueCoverProblem : Set CliqueCoverInstance :=
  Cslib.Complexity.CliqueCover

private def yesAgg : UCPInput :=
  ⟨1, [[0]], 1, 0⟩

private def noAgg : UCPInput :=
  ⟨2, [[0, 2], [2, 0]], 1, 0⟩

private lemma yesAgg_mem : yesAgg ∈ UCPDecision (uAgg 1) := by
  unfold yesAgg
  rw [mem_ucpDecision_iff]
  dsimp only
  have hmet : IsMetricMatrix 1 [[0]] := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j l ↦ ?_⟩
    · fin_cases i; fin_cases j; simp
    · fin_cases i; fin_cases j; simp
    · fin_cases i; fin_cases j; simp
    · fin_cases i; fin_cases j; fin_cases l; simp
  obtain ⟨P, hPk⟩ := (nonempty_kPartitions_iff (V := Fin 1) (k := 1)).mpr
    (Or.inr ⟨by decide, by decide⟩)
  have hPne : P.parts.Nonempty := card_pos.mp (by rw [mem_kPartitions_iff.mp hPk]; decide)
  refine ⟨hmet, by decide, by decide, P, hPk, ?_⟩
  unfold uAgg
  rw [eval_dite_pos hPne]
  have hdiam : completeLinkageDiam (ucpDist ⟨1, [[0]], 1, 0⟩) P hPne ≤ 1 := by
    rw [completeLinkageDiam_le_iff]
    intro C
    rw [clusterDiam_le_iff]
    intro u _ v _
    fin_cases u; fin_cases v
    simp [ucpDist_eq_distEntry]
  rw [eval_ite_pos hdiam]

private lemma noAgg_notMem : noAgg ∉ UCPDecision (uAgg 1) := by
  unfold noAgg
  rw [mem_ucpDecision_iff]
  dsimp only
  rintro ⟨_, _, _, P, hPk, hge⟩
  have hcard1 : P.parts.card = 1 := mem_kPartitions_iff.mp hPk
  have hPne : P.parts.Nonempty := card_pos.mp (by omega)
  obtain ⟨C, hC_eq⟩ := card_eq_one.mp hcard1
  have hCuniv : C = univ := by
    have hs := P.sup_parts
    simpa [hC_eq] using hs
  have hCP : C ∈ P.parts := hC_eq.symm ▸ mem_singleton_self C
  have h0C : (0 : Fin 2) ∈ C := hCuniv.symm ▸ mem_univ 0
  have h1C : (1 : Fin 2) ∈ C := hCuniv.symm ▸ mem_univ 1
  unfold uAgg at hge
  rw [eval_dite_pos hPne] at hge
  split_ifs at hge with hdiam
  · have hC_le := (completeLinkageDiam_le_iff _ P hPne).mp hdiam ⟨C, hCP⟩
    have h01 := (clusterDiam_le_iff _ (P.nonempty_of_mem_parts hCP)).mp hC_le 0 h0C 1 h1C
    simp [ucpDist_eq_distEntry] at h01
  · norm_num at hge

/-- Polynomial-time reduction `(G, k) ↦ (V, d_G, k, T = 0)` from `CliqueCover` to
`UCPDecision (uAgg 1)` (`main.tex:1221–1249`). -/
def fromCliqueCoverToAgg (x : CliqueCoverInstance) : UCPInput :=
  let n := (distinctNatList x.graph.vertices).length
  if decide (n = 0) then yesAgg
  else if decide (x.cliques = 0) then noAgg
  else if decide (x.cliques ≤ n) then
    ⟨n, graphMetricMatrix x.graph, x.cliques, 0⟩
  else yesAgg

theorem computableInPolyTime_fromCliqueCoverToAgg :
    ComputableInPolyTime fromCliqueCoverToAgg encCliqueCover encUCPInput := by
  have hG : ComputableInPolyTime CliqueCoverInstance.graph encCliqueCover encGraph := by fun_prop
  have hverts : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop
  have hV := computableInPolyTime_distinctNatList.comp (hverts.comp hG)
  have hn := (length_list encNat).comp hV
  have hn_bin := unary_to_binary.comp hn
  have hk : ComputableInPolyTime CliqueCoverInstance.cliques encCliqueCover encNat := by fun_prop
  unfold fromCliqueCoverToAgg
  dsimp only
  exact ite' (decide_eq' hn (const 0)) (const yesAgg)
    (ite' (decide_eq' hk (const 0)) (const noAgg)
      (ite' (binary_le' hk hn_bin)
        (encUCPInput_mk_polyTime hn (computableInPolyTime_graphMetricMatrix.comp hG) hk (const 0))
        (const yesAgg)))

/-- `CliqueCover` reduces in polynomial time to `UCPDecision (uAgg 1)`. -/
theorem polyTimeReducible_CliqueCover_ucpDecision_uAgg :
    PolyTimeReducible encCliqueCover encUCPInput CliqueCover (UCPDecision (uAgg 1)) := by
  refine ⟨fromCliqueCoverToAgg, computableInPolyTime_fromCliqueCoverToAgg, fun x ↦ ?_⟩
  obtain ⟨G, k⟩ := x
  rw [mem_CliqueCover_iff]
  unfold Graph.CoveredByCliques
  rw [SimpleGraph.exists_cliqueCover_iff_colorable_compl]
  unfold fromCliqueCoverToAgg
  dsimp only
  set n := (distinctNatList G.vertices).length
  have hcard_V : Fintype.card {v // v ∈ G.vertices} = n :=
    Fintype.card_congr (graphVertexEquiv G).symm |>.trans (Fintype.card_fin n)
  by_cases hn0 : n = 0
  · simp only [decide_eq_true hn0, ↓reduceIte]
    refine ⟨fun _ ↦ yesAgg_mem, fun _ ↦ ?_⟩
    have hempty : IsEmpty {v // v ∈ G.vertices} := Fintype.card_eq_zero_iff.mp (hcard_V.trans hn0)
    exact ⟨SimpleGraph.Coloring.mk (fun v ↦ hempty.elim v) fun {v _} _ ↦ hempty.elim v⟩
  · simp only [decide_eq_false hn0, Bool.false_eq_true, ↓reduceIte]
    by_cases hk0 : k = 0
    · simp only [decide_eq_true hk0, ↓reduceIte]
      refine ⟨fun ⟨c⟩ ↦ ?_, fun h ↦ (noAgg_notMem h).elim⟩
      have hne_V : Nonempty {v // v ∈ G.vertices} :=
        Fintype.card_pos_iff.mp (by rw [hcard_V]; omega)
      exact Fin.elim0 (hk0 ▸ c hne_V.some)
    · simp only [decide_eq_false hk0, Bool.false_eq_true, ↓reduceIte]
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      by_cases hkle : k ≤ n
      · simp only [decide_eq_true hkle, ↓reduceIte]
        let ucp₀ : UCPInput := ⟨n, graphMetricMatrix G, k, 0⟩
        let Gfin : SimpleGraph (Fin n) := SimpleGraph.comap (graphVertexEquiv G) G.induced
        have hd_eq : ucpDist ucp₀ = graphDist (R := ℚ) Gfin := by
          funext i j
          dsimp only [ucp₀]
          rw [ucpDist_eq_distEntry, distEntry_graphMetricMatrix, graphDist_eq_ite, graphDist_eq_ite]
          by_cases hij : i = j
          · subst hij; simp
          · have heq_v : graphVertexEquiv G i ≠ graphVertexEquiv G j :=
              (graphVertexEquiv G).injective.ne hij
            simp only [hij, heq_v, reduceIte]
            split_ifs with h1 h2 <;> simp_all [Gfin]
        have hcol_equiv : G.inducedᶜ.Colorable k ↔ Gfinᶜ.Colorable k := by
          constructor
          · rintro ⟨c⟩
            refine ⟨SimpleGraph.Coloring.mk (fun i ↦ c (graphVertexEquiv G i)) ?_⟩
            intro i j hadj
            apply c.valid
            rw [SimpleGraph.compl_adj] at hadj ⊢
            exact ⟨(graphVertexEquiv G).injective.ne hadj.1, hadj.2⟩
          · rintro ⟨c⟩
            refine ⟨SimpleGraph.Coloring.mk (fun v ↦ c ((graphVertexEquiv G).symm v)) ?_⟩
            intro u v hadj
            apply c.valid
            rw [SimpleGraph.compl_adj] at hadj ⊢
            refine ⟨(graphVertexEquiv G).symm.injective.ne hadj.1, ?_⟩
            intro hfin
            apply hadj.2
            have h1 : graphVertexEquiv G ((graphVertexEquiv G).symm u) = u :=
              (graphVertexEquiv G).apply_symm_apply u
            have h2 : graphVertexEquiv G ((graphVertexEquiv G).symm v) = v :=
              (graphVertexEquiv G).apply_symm_apply v
            exact h1 ▸ h2 ▸ hfin
        rw [hcol_equiv,
          cliqueCoverable_iff_exists_kPartition_completeLinkageDiam_le_one (R := ℚ) Gfin hk1
            (by simpa [Fintype.card_fin] using hkle),
          mem_ucpDecision_iff]
        dsimp only [ucp₀]
        constructor
        · rintro ⟨P, hPk, hPne, hdiam⟩
          refine ⟨isMetricMatrix_graphMetricMatrix G, hk1, hkle, P, hPk, ?_⟩
          change (0 : ℚ) ≤ uAgg 1 P (ucpDist ucp₀)
          unfold uAgg
          rw [eval_dite_pos hPne, hd_eq, eval_ite_pos hdiam]
        · rintro ⟨_, _, _, P, hPk, hge⟩
          have hPne : P.parts.Nonempty :=
            card_pos.mp (by rw [mem_kPartitions_iff.mp hPk]; exact hk1)
          change (0 : ℚ) ≤ uAgg 1 P (ucpDist ucp₀) at hge
          unfold uAgg at hge
          rw [eval_dite_pos hPne, hd_eq] at hge
          split_ifs at hge with hdiam
          · exact ⟨P, hPk, hPne, hdiam⟩
          · have hpos : (0 : ℚ) < (n : ℚ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (by omega))
            linarith
      · simp only [decide_eq_false hkle, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun _ ↦ yesAgg_mem, fun _ ↦ ?_⟩
        refine ⟨SimpleGraph.Coloring.mk
          (fun v ↦ ⟨((graphVertexEquiv G).symm v).1, lt_trans ((graphVertexEquiv G).symm v).2
            (lt_of_not_ge hkle)⟩) ?_⟩
        intro u v hadj hEq
        apply hadj.ne
        have hval : ((graphVertexEquiv G).symm u).1 = ((graphVertexEquiv G).symm v).1 :=
          Fin.mk.inj hEq
        exact (graphVertexEquiv G).symm.injective (Fin.ext hval)

/-- **Theorem 4.19 (`thm:agg:nphard`, `main.tex:1215`) — NP-Hardness and NP-Completeness of
Optimal Complete-Linkage `k`-Clustering**: `UCPDecision (uAgg 1)` is `NP`-hard and `NP`-complete. -/
theorem ucpDecision_uAgg_npHard : NPHard encUCPInput (UCPDecision (uAgg 1)) :=
  CliqueCover_npHard.trans polyTimeReducible_CliqueCover_ucpDecision_uAgg

theorem ucpDecision_uAgg_npComplete : NPComplete encUCPInput (UCPDecision (uAgg 1)) :=
  ⟨ucpDecision_mem_NP (polyTimeVerifiable_uAgg 1), ucpDecision_uAgg_npHard⟩

/-! ### 2. Section 4.8: Subspace Clustering (SSC/LRR) (`main.tex:1256–1388`) -/

/-- Block-support constraint (`main.tex:1269`): `Z` is block-supported on `P` if for every block
`C ∈ P.parts`, every `i ∈ C`, and every `j ∉ C`, `Z j i = 0`. -/
@[expose]
def IsBlockSupportedOn {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (Z : Fin n → Fin n → ℚ) : Prop :=
  ∀ C ∈ P.parts, ∀ i ∈ C, ∀ j : Fin n, j ∉ C → Z j i = 0

/-- Partition-constrained ideal SSC feasibility (`eq:ssc:pi_opt`, `main.tex:1285–1289`):
`X Z = X`, `diag(Z) = 0`, and `IsBlockSupportedOn P Z`. -/
@[expose]
def IsFeasibleBlockSSC {d n : ℕ} (data : List (List ℚ))
    (P : Finpartition (univ : Finset (Fin n))) (Z : Fin n → Fin n → ℚ) : Prop :=
  (∀ r : Fin d, ∀ j : Fin n,
    ∑ l : Fin n, matEntry data r.1 l.1 * Z l j = matEntry data r.1 j.1) ∧
  (∀ j : Fin n, Z j j = 0) ∧
  IsBlockSupportedOn P Z

/-- `ℓ₀` nonzero count `‖Z‖₀` of an `n × n` rational matrix (`main.tex:1280`). -/
@[expose]
def nnzMat {n : ℕ} (Z : Fin n → Fin n → ℚ) : ℕ :=
  ((univ : Finset (Fin n × Fin n)).filter fun p ↦ Z p.1 p.2 ≠ 0).card

/-- Fixed ideal-SSC partition utility `U_SSC(Π; d) = - OPT_SSC(Π; X)` (`eq:ssc:U_ssc`,
`main.tex:1294–1298`), returning `- n³` when no block-supported zero-diagonal self-representation
exists. -/
@[expose]
noncomputable def uSSC (d n : ℕ) (data : List (List ℚ))
    (P : Finpartition (univ : Finset (Fin n))) (_dist : Fin n → Fin n → ℚ) : ℚ := by
  classical
  exact
    if h : ∃ m : ℕ, ∃ Z : Fin n → Fin n → ℚ, IsFeasibleBlockSSC (d := d) data P Z ∧ nnzMat Z = m
      then - ((Nat.find h : ℕ) : ℚ)
      else - ((n : ℚ) ^ 3)

/-- Exact threshold characterization of `uSSC` (`main.tex:1294–1298`): for any `t < n ^ 3`,
`- (t : ℚ) ≤ uSSC d n data P dist` iff there exists a feasible block-supported `Z` with
`nnzMat Z ≤ t`. -/
theorem neg_nat_le_uSSC_iff {d n : ℕ} (data : List (List ℚ))
    (P : Finpartition (univ : Finset (Fin n))) (dist : Fin n → Fin n → ℚ) {t : ℕ}
    (ht : t < n ^ 3) :
    - (t : ℚ) ≤ uSSC d n data P dist ↔
      ∃ Z : Fin n → Fin n → ℚ, IsFeasibleBlockSSC (d := d) data P Z ∧ nnzMat Z ≤ t := by
  classical
  unfold uSSC
  split_ifs with hex
  · rw [neg_le_neg_iff]
    constructor
    · intro hle
      have hle_nat : Nat.find hex ≤ t := by exact_mod_cast hle
      obtain ⟨Z, hZ, hnnz⟩ := Nat.find_spec hex
      exact ⟨Z, hZ, hnnz ▸ hle_nat⟩
    · rintro ⟨Z, hZ, hnnz⟩
      have hfind_le : Nat.find hex ≤ nnzMat Z := Nat.find_min' hex ⟨Z, hZ, rfl⟩
      exact_mod_cast hfind_le.trans hnnz
  · constructor
    · intro hge
      exfalso
      have hlt_q : (t : ℚ) < (n : ℚ) ^ 3 := by exact_mod_cast ht
      linarith
    · rintro ⟨Z, hZ, _⟩
      exact (hex ⟨nnzMat Z, Z, hZ, rfl⟩).elim

/-- Encoded instance `(ssc, k, assign)` of the partition-constrained SSC decision problem in
Lemma 4.20 (`lem:ssc:polyverify`, `main.tex:1300`). -/
@[ext]
structure PartitionedSSCInstance where
  /-- Underlying `(d, N, data, budget)` SSC instance. -/
  ssc : SSCDecisionInstance
  /-- Number of clusters `k`. -/
  k : ℕ
  /-- Explicit cluster-membership array `assign : List ℕ` representing `Π`. -/
  assign : List ℕ
  deriving DecidableEq, Repr

/-- Encoding of `PartitionedSSCInstance`. -/
enc_structure encPartitionedSSC : PartitionedSSCInstance where
  ssc : encSSCDecision,
  k : encNat,
  assign : (encList encNat)

attribute [local fun_prop] encPartitionedSSC_ssc_polyTime encPartitionedSSC_k_polyTime
  encPartitionedSSC_assign_polyTime encPartitionedSSC_mk_polyTime

/-- **Partition-Constrained SSC Decision (`PartitionedSSCDecision`, `main.tex:1300`)**:
given `(X, Π, t)`, decide whether there exists `Z` feasible for `(eq:ssc:pi_opt)` with `‖Z‖₀ ≤
  t`. -/
@[expose]
def PartitionedSSCDecision : Set PartitionedSSCInstance :=
  {x | ∃ h : IsValidKAssign x.ssc.N x.k x.assign,
    ∃ Z : Fin x.ssc.N → Fin x.ssc.N → ℚ,
      IsFeasibleBlockSSC (d := x.ssc.d) x.ssc.data (partitionOfAssign h) Z ∧
      nnzMat Z ≤ x.ssc.budget}

private def partSSCPairEq (x : SSCDecisionInstance) (r j : ℕ) : List ℚ × ℚ :=
  ((List.range (x.N * x.N)).map (fun idx ↦
    if decide (idx % x.N = j) then matEntry x.data r (idx / x.N) else 0),
   matEntry x.data r j)

private def partSSCMaskEqs (x : SSCDecisionInstance) (mask : List Bool) : List (List ℚ × ℚ) :=
  let M := x.N * x.N
  (((List.range x.d).map fun r ↦
    (List.range x.N).map fun j ↦ partSSCPairEq x r j).flatten) ++
  ((List.range M).map fun idx ↦
    ((List.range M).map (fun idx' ↦
      if !mask.getD idx false && decide (idx' = idx) then (1 : ℚ) else 0), (0 : ℚ)))

private def partSSCMaskGuard (p : PartitionedSSCInstance × List Bool) : Bool :=
  isValidKAssignBool p.1.ssc.N p.1.k p.1.assign &&
  decide (bitsCountTrue p.2 ≤ p.1.ssc.budget) &&
  ((List.range p.1.ssc.N).all fun j ↦ !p.2.getD (j * p.1.ssc.N + j) false) &&
  ((List.range p.1.ssc.N).all fun l ↦
    (List.range p.1.ssc.N).all fun j ↦
      !p.2.getD (l * p.1.ssc.N + j) false ||
        decide (p.1.assign.getD l 0 = p.1.assign.getD j 0))

private theorem computableInPolyTime_partSSCMaskEqs :
    ComputableInPolyTime
      (fun p : PartitionedSSCInstance × List Bool ↦ partSSCMaskEqs p.1.ssc p.2)
      (encPair encPartitionedSSC encBits)
      (encList (encPair (encList encRat) encRat)) := by
  let E := encPair encPartitionedSSC encBits
  have hssc : ComputableInPolyTime
      (fun p : PartitionedSSCInstance × List Bool ↦ p.1.ssc) E encSSCDecision :=
    encPartitionedSSC_ssc_polyTime (fst _ _)
  have hmask : ComputableInPolyTime
      (fun p : PartitionedSSCInstance × List Bool ↦ p.2) E encBits := snd _ _
  have hd := encSSCDecision_d_polyTime hssc
  have hN := encSSCDecision_N_polyTime hssc
  have hN_bin := unary_to_binary.comp hN
  have hM := unary_mul' hN hN
  have hdata := encSSCDecision_data_polyTime hssc
  have hpart1 : ComputableInPolyTime
      (fun p : PartitionedSSCInstance × List Bool ↦
        ((List.range p.1.ssc.d).map fun r ↦
          (List.range p.1.ssc.N).map fun j ↦ partSSCPairEq p.1.ssc r j).flatten)
      E (encList (encPair (encList encRat) encRat)) := by
    unfold partSSCPairEq
    refine (ComputableInPolyTime.flatten (encPair (encList encRat) encRat)).comp
      (mapWithInput (ComputableInPolyTime.range.comp hd) ?_)
    refine mapWithInput (ComputableInPolyTime.range.comp (hN.comp (fst _ _))) ?_
    let E2 := encPair (encPair E encUnary) encUnary
    let E3 := encPair E2 encUnary
    refine (mapWithInput (ComputableInPolyTime.range.comp
        (hM.comp ((fst _ _).comp (fst _ _)))) ?_).prod
      (computableInPolyTime_matEntry_unary
        (hdata.comp ((fst _ _).comp (fst _ _)))
        ((snd _ _).comp (fst _ _)) (snd _ _))
    have hidx_bin : ComputableInPolyTime
        (fun t : (((PartitionedSSCInstance × List Bool) × ℕ) × ℕ) × ℕ ↦ t.2) E3 encNat :=
      unary_to_binary.comp (snd _ _)
    have hN3_bin : ComputableInPolyTime
        (fun t : (((PartitionedSSCInstance × List Bool) × ℕ) × ℕ) × ℕ ↦ t.1.1.1.1.ssc.N)
        E3 encNat :=
      hN_bin.comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
    have hj3_bin : ComputableInPolyTime
        (fun t : (((PartitionedSSCInstance × List Bool) × ℕ) × ℕ) × ℕ ↦ t.1.2) E3 encNat :=
      unary_to_binary.comp ((snd _ _).comp (fst _ _))
    have hmat_div : ComputableInPolyTime
        (fun t : (((PartitionedSSCInstance × List Bool) × ℕ) × ℕ) × ℕ ↦
          matEntry t.1.1.1.1.ssc.data t.1.1.2 (t.2 / t.1.1.1.1.ssc.N)) E3 encRat :=
      listGetD_binary (encA := encRat) (0 : ℚ)
        (listGetDWithInput
          (hdata.comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
          ((snd _ _).comp ((fst _ _).comp (fst _ _))) ([] : List ℚ))
        (binary_div' hidx_bin hN3_bin)
    exact ite' (decide_eq' (binary_mod' hidx_bin hN3_bin) hj3_bin) hmat_div (const (0 : ℚ))
  have hpart2 : ComputableInPolyTime
      (fun p : PartitionedSSCInstance × List Bool ↦
        (List.range (p.1.ssc.N * p.1.ssc.N)).map fun idx ↦
          ((List.range (p.1.ssc.N * p.1.ssc.N)).map (fun idx' ↦
            if !p.2.getD idx false && decide (idx' = idx) then (1 : ℚ) else 0), (0 : ℚ)))
      E (encList (encPair (encList encRat) encRat)) := by
    refine mapWithInput (ComputableInPolyTime.range.comp hM) ?_
    refine (mapWithInput (ComputableInPolyTime.range.comp (hM.comp (fst _ _))) ?_).prod
      (const (0 : ℚ))
    have hbit : ComputableInPolyTime
        (fun q : ((PartitionedSSCInstance × List Bool) × ℕ) × ℕ ↦
          !q.1.1.2.getD q.1.2 false)
        (encPair (encPair E encUnary) encUnary) encBool :=
      bool_not.comp (bitsGetDWithInput (hmask.comp ((fst _ _).comp (fst _ _)))
        ((snd _ _).comp (fst _ _)) false)
    exact ite' (bool_and' hbit (decide_eq' (snd _ _) ((snd _ _).comp (fst _ _))))
      (const (1 : ℚ)) (const (0 : ℚ))
  unfold partSSCMaskEqs
  dsimp only
  exact listAppend' hpart1 hpart2

private theorem computableInPolyTime_partSSCMaskGuard :
    ComputableInPolyTime partSSCMaskGuard (encPair encPartitionedSSC encBits) encBool := by
  let E := encPair encPartitionedSSC encBits
  have hx : ComputableInPolyTime
      (fun p : PartitionedSSCInstance × List Bool ↦ p.1) E encPartitionedSSC := fst _ _
  have hssc := encPartitionedSSC_ssc_polyTime hx
  have hk := encPartitionedSSC_k_polyTime hx
  have hasg := encPartitionedSSC_assign_polyTime hx
  have hmask : ComputableInPolyTime
      (fun p : PartitionedSSCInstance × List Bool ↦ p.2) E encBits := snd _ _
  have hN := encSSCDecision_N_polyTime hssc
  have hval := computableInPolyTime_isValidKAssignBool.comp ((hN.prod hk).prod hasg)
  have hbud := binary_le'
    (unary_to_binary.comp (computableInPolyTime_bitsCountTrue.comp hmask))
    (encSSCDecision_budget_polyTime hssc)
  have hdiag : ComputableInPolyTime
      (fun p : PartitionedSSCInstance × List Bool ↦
        (List.range p.1.ssc.N).all fun j ↦ !p.2.getD (j * p.1.ssc.N + j) false) E encBool := by
    apply allWithInput (ComputableInPolyTime.range.comp hN)
    have hidx : ComputableInPolyTime
        (fun q : (PartitionedSSCInstance × List Bool) × ℕ ↦ q.2 * q.1.1.ssc.N + q.2)
        (encPair E encUnary) encUnary :=
      unary_add' (unary_mul' (snd _ _) (hN.comp (fst _ _))) (snd _ _)
    exact bool_not.comp (bitsGetDWithInput (hmask.comp (fst _ _)) hidx false)
  have hblk : ComputableInPolyTime
      (fun p : PartitionedSSCInstance × List Bool ↦
        (List.range p.1.ssc.N).all fun l ↦
          (List.range p.1.ssc.N).all fun j ↦
            !p.2.getD (l * p.1.ssc.N + j) false ||
              decide (p.1.assign.getD l 0 = p.1.assign.getD j 0)) E encBool := by
    refine allWithInput (ComputableInPolyTime.range.comp hN) ?_
    refine allWithInput (ComputableInPolyTime.range.comp (hN.comp (fst _ _))) ?_
    let E₂ := encPair (encPair E encUnary) encUnary
    have hp₀ : ComputableInPolyTime
        (fun q : ((PartitionedSSCInstance × List Bool) × ℕ) × ℕ ↦ q.1.1) E₂ E :=
      (fst _ _).comp (fst _ _)
    have hl : ComputableInPolyTime
        (fun q : ((PartitionedSSCInstance × List Bool) × ℕ) × ℕ ↦ q.1.2) E₂ encUnary :=
      (snd _ _).comp (fst _ _)
    have hj : ComputableInPolyTime
        (fun q : ((PartitionedSSCInstance × List Bool) × ℕ) × ℕ ↦ q.2) E₂ encUnary := snd _ _
    have hidx := unary_add' (unary_mul' hl (hN.comp hp₀)) hj
    exact bool_or'
      (bool_not.comp (bitsGetDWithInput (hmask.comp hp₀) hidx false))
      (decide_eq'
        (listGetDWithInput (hasg.comp hp₀) hl 0)
        (listGetDWithInput (hasg.comp hp₀) hj 0))
  unfold partSSCMaskGuard
  exact bool_and' (bool_and' (bool_and' hval hbud) hdiag) hblk

private def partSSCSat : Set (PartitionedSSCInstance × List Bool) :=
  {p | partSSCMaskGuard p = true ∧ ratEqSystemToLP (partSSCMaskEqs p.1.ssc p.2) ∈ LPFeasibility}

private theorem partSSCSat_mem_NP : partSSCSat ∈ NP (encPair encPartitionedSSC encBits) := by
  have hLP_pull :
      {p : PartitionedSSCInstance × List Bool |
        ratEqSystemToLP (partSSCMaskEqs p.1.ssc p.2) ∈ LPFeasibility} ∈
      NP (encPair encPartitionedSSC encBits) :=
    PolyTimeReducible.mem_NP
      ⟨fun p ↦ ratEqSystemToLP (partSSCMaskEqs p.1.ssc p.2),
        computableInPolyTime_ratEqSystemToLP.comp computableInPolyTime_partSSCMaskEqs,
        fun _ ↦ Iff.rfl⟩
      LPFeasibility.mem_NP
  exact mem_NP_of_guard computableInPolyTime_partSSCMaskGuard hLP_pull fun _ ↦ Iff.rfl

private lemma partitionedSSCDecision_iff_exists_partSSCSat (y : PartitionedSSCInstance) :
    y ∈ PartitionedSSCDecision ↔
      ∃ m : List Bool, m.length = y.ssc.N * y.ssc.N ∧ (y, m) ∈ partSSCSat := by
  set x := y.ssc
  let M := x.N * x.N
  let pairEquiv : Fin x.N × Fin x.N ≃ Fin M :=
      { toFun := fun p ↦ ⟨p.1.1 * x.N + p.2.1, by dsimp [M]; nlinarith [p.1.2, p.2.2]⟩
        invFun := fun idx ↦
          have hNpos : 0 < x.N := by
            by_contra h0
            have hx0 : x.N = 0 := by omega
            have hM0 : M = 0 := by dsimp [M]; rw [hx0]
            exact Fin.elim0 (hM0 ▸ idx)
          (⟨idx.1 / x.N, (Nat.div_lt_iff_lt_mul hNpos).mpr idx.2⟩,
           ⟨idx.1 % x.N, Nat.mod_lt _ hNpos⟩)
        left_inv := fun ⟨l, j⟩ ↦ by
          have hNpos : 0 < x.N := Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (h ▸ l))
          ext
          · dsimp only
            rw [Nat.mul_comm l.1 x.N, Nat.mul_add_div hNpos, Nat.div_eq_of_lt j.2, Nat.add_zero]
          · dsimp only
            rw [Nat.mul_add_mod', Nat.mod_eq_of_lt j.2]
        right_inv := fun idx ↦ by
          ext
          dsimp only
          rw [Nat.mul_comm (idx.1 / x.N) x.N]
          exact Nat.div_add_mod idx.1 x.N }
  have h_iff : y ∈ PartitionedSSCDecision ↔
      ∃ m : List Bool, m.length = y.ssc.N * y.ssc.N ∧ (y, m) ∈ partSSCSat := by
    simp only [PartitionedSSCDecision, partSSCSat, partSSCMaskGuard, Set.mem_ofPred_eq,
      Bool.and_eq_true, Bool.or_eq_true, isValidKAssignBool_eq_true_iff, decide_eq_true_eq,
      List.all_eq_true, List.mem_range, Bool.not_eq_true', ratEqSystemToLP_mem_LPFeasibility_iff]
    constructor
    · rintro ⟨hval, Z, ⟨hXZ, hdiag, hblk⟩, hcard⟩
      let m : List Bool := List.ofFn fun idx : Fin M ↦
        decide (Z (pairEquiv.symm idx).1 (pairEquiv.symm idx).2 ≠ 0)
      refine ⟨m, List.length_ofFn, ⟨⟨⟨hval, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [bitsCountTrue_eq]
        have hrec : ∀ (k : ℕ) (f : Fin k → Bool),
            ((List.ofFn f).countP (· = true)) = ∑ idx : Fin k, if f idx = true then 1 else 0 := by
          intro k f
          induction k with
          | zero => simp
          | succ k ih =>
            rw [List.ofFn_succ, List.countP_cons, ih, Fin.sum_univ_succ]
            cases f 0 <;> simp [Nat.add_comm]
        have hcnt : m.countP (· = true) = nnzMat Z := by
          dsimp [m, nnzMat]
          rw [hrec]
          simp only [decide_eq_true_eq, sum_boole, Nat.cast_id]
          refine Finset.card_bij (fun idx _ ↦ pairEquiv.symm idx)
            (fun idx hidx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hidx).2⟩)
            (fun _ _ _ _ h ↦ pairEquiv.symm.injective h)
            (fun p hp ↦ ⟨pairEquiv p, mem_filter.mpr ⟨mem_univ _, by
              rw [pairEquiv.symm_apply_apply]; exact (mem_filter.mp hp).2⟩,
              pairEquiv.symm_apply_apply p⟩)
        rw [hcnt]
        exact hcard
      · intro j hj
        let jFin : Fin x.N := ⟨j, hj⟩
        have hlt : j * x.N + j < M := (pairEquiv (jFin, jFin)).2
        have hget : m.getD (j * x.N + j) false =
            decide (Z (pairEquiv.symm ⟨j * x.N + j, hlt⟩).1
              (pairEquiv.symm ⟨j * x.N + j, hlt⟩).2 ≠ 0) := by
          simp [m, List.getD_eq_getElem?_getD, hlt]
        have hp_eq : (⟨j * x.N + j, hlt⟩ : Fin M) = pairEquiv (jFin, jFin) := rfl
        rw [hget, hp_eq, pairEquiv.symm_apply_apply, hdiag jFin]
        simp
      · intro l hl j hj
        let lFin : Fin x.N := ⟨l, hl⟩
        let jFin : Fin x.N := ⟨j, hj⟩
        have hlt : l * x.N + j < M := (pairEquiv (lFin, jFin)).2
        have hget : m.getD (l * x.N + j) false =
            decide (Z (pairEquiv.symm ⟨l * x.N + j, hlt⟩).1
              (pairEquiv.symm ⟨l * x.N + j, hlt⟩).2 ≠ 0) := by
          simp [m, List.getD_eq_getElem?_getD, hlt]
        have hp_eq : (⟨l * x.N + j, hlt⟩ : Fin M) = pairEquiv (lFin, jFin) := rfl
        rw [hget, hp_eq, pairEquiv.symm_apply_apply]
        by_cases hsame : y.assign.getD l 0 = y.assign.getD j 0
        · exact Or.inr hsame
        · left
          have hCmem : (univ.filter fun i : Fin x.N ↦
              y.assign.getD i.1 0 = y.assign.getD j 0) ∈ (partitionOfAssign hval).parts := by
            rw [partitionOfAssign_parts]
            exact mem_image.mpr ⟨y.assign.getD j 0, mem_range.mpr (hval.2.2.2.1 j hj), rfl⟩
          have hjC : jFin ∈ univ.filter (fun i : Fin x.N ↦
              y.assign.getD i.1 0 = y.assign.getD j 0) := mem_filter.mpr ⟨mem_univ _, rfl⟩
          have hlnot : lFin ∉ univ.filter (fun i : Fin x.N ↦
              y.assign.getD i.1 0 = y.assign.getD j 0) := fun hm ↦ hsame (mem_filter.mp hm).2
          rw [hblk _ hCmem jFin hjC lFin hlnot]
          simp
      · refine ⟨fun idx ↦
          if hlt : idx < M then
            Z (pairEquiv.symm ⟨idx, hlt⟩).1 (pairEquiv.symm ⟨idx, hlt⟩).2
          else 0, fun p hp ↦ ?_⟩
        simp only [partSSCMaskEqs, List.mem_append] at hp
        rcases hp with hp1 | hp2
        · obtain ⟨rowList, hrowList, hp_in⟩ := List.mem_flatten.mp hp1
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrowList
          rw [List.mem_range] at hr
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp_in
          rw [List.mem_range] at hj
          unfold partSSCPairEq
          simp only [List.length_map, List.length_range]
          change ∑ idx ∈ Finset.range M,
              ((List.range M).map (fun idx' ↦
                if decide (idx' % x.N = j) then matEntry x.data r (idx' / x.N) else 0)).getD idx 0 *
              (if hlt : idx < M then
                Z (pairEquiv.symm ⟨idx, hlt⟩).1 (pairEquiv.symm ⟨idx, hlt⟩).2
              else 0) = matEntry x.data r j
          rw [← Fin.sum_univ_eq_sum_range (fun idx ↦
            ((List.range M).map (fun idx' ↦
              if decide (idx' % x.N = j) then matEntry x.data r (idx' / x.N) else 0)).getD idx 0 *
            if hlt : idx < M then
              Z (pairEquiv.symm ⟨idx, hlt⟩).1 (pairEquiv.symm ⟨idx, hlt⟩).2
            else 0)]
          rw [← Fintype.sum_equiv pairEquiv
            (fun q : Fin x.N × Fin x.N ↦
              if q.2.1 = j then matEntry x.data r q.1.1 * Z q.1 q.2 else 0)
            _ (fun ⟨l, j'⟩ ↦ by
              have hNpos : 0 < x.N := Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (h ▸ l))
              have hlt : l.1 * x.N + j'.1 < M := (pairEquiv (l, j')).2
              have hmod : (l.1 * x.N + j'.1) % x.N = j'.1 := by
                rw [Nat.mul_add_mod', Nat.mod_eq_of_lt j'.2]
              have hdiv : (l.1 * x.N + j'.1) / x.N = l.1 := by
                rw [Nat.mul_comm l.1 x.N, Nat.mul_add_div hNpos, Nat.div_eq_of_lt j'.2,
                  Nat.add_zero]
              have hsymm : pairEquiv.symm ⟨l.1 * x.N + j'.1, hlt⟩ = (l, j') :=
                pairEquiv.symm_apply_apply (l, j')
              have hval_p : (pairEquiv (l, j')).1 = l.1 * x.N + j'.1 := rfl
              rw [hval_p]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
                Option.map_some, Option.getD_some, hlt, ↓reduceDIte, hmod, hdiv, decide_eq_true_eq,
                hsymm]
              split_ifs <;> ring)]
          rw [Fintype.sum_prod_type]
          let jFin : Fin x.N := ⟨j, hj⟩
          have hinner : ∀ l : Fin x.N,
              ∑ j' : Fin x.N, (if j'.1 = j then matEntry x.data r l.1 * Z l j' else 0) =
              matEntry x.data r l.1 * Z l jFin := by
            intro l
            have heq_ite : ∀ j' : Fin x.N,
                (if j'.1 = j then matEntry x.data r l.1 * Z l j' else 0) =
                (if j' = jFin then matEntry x.data r l.1 * Z l jFin else 0) := by
              intro j'
              by_cases hjj : j' = jFin
              · subst hjj; simp [jFin]
              · have hne : j'.1 ≠ j := fun h ↦ hjj (Fin.ext h)
                simp [hjj, hne]
            rw [sum_congr rfl fun j' _ ↦ heq_ite j']
            simp
          rw [sum_congr rfl fun l _ ↦ hinner l]
          exact hXZ ⟨r, hr⟩ jFin
        · obtain ⟨idx, hidx_mem, rfl⟩ := List.mem_map.mp hp2
          have hidx : idx < M := List.mem_range.mp hidx_mem
          simp only [List.length_map, List.length_range]
          refine sum_eq_zero fun idx' hidx' ↦ ?_
          have hlt' : idx' < M := Finset.mem_range.mp hidx'
          have hlt'' : idx' < x.N * x.N := hlt'
          have hget_row :
              ((List.range (x.N * x.N)).map
                (fun idx'_1 ↦ if !m.getD idx false && decide (idx'_1 =
                  idx) then (1 : ℚ) else 0)).getD idx' 0 =
              if !m.getD idx false && decide (idx' = idx) then (1 : ℚ) else 0 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range hlt'', Option.map_some, Option.getD_some]
          rw [hget_row]
          by_cases heq : idx' = idx
          · subst heq
            have hmget : m.getD idx' false =
                decide (Z (pairEquiv.symm ⟨idx', hlt'⟩).1
                  (pairEquiv.symm ⟨idx', hlt'⟩).2 ≠ 0) := by
              simp [m, List.getD_eq_getElem?_getD, hlt']
            rw [hmget]
            by_cases hznz :
              Z (pairEquiv.symm ⟨idx', hlt'⟩).1 (pairEquiv.symm ⟨idx', hlt'⟩).2 = 0 <;>
              simp [hznz]
          · simp [heq]
    · rintro ⟨m, hmlen, ⟨⟨⟨hval, hbudget⟩, hdiag_m⟩, hblk_m⟩, z, hz⟩
      let Z : Fin x.N → Fin x.N → ℚ := fun l j ↦ z (pairEquiv (l, j)).1
      have hzero_of_false : ∀ idx : Fin M, m.getD idx.1 false = false → z idx.1 = 0 := by
        intro idx hmf
        have hmem :
            ((List.range M).map (fun idx' ↦
              if !m.getD idx.1 false && decide (idx' = idx.1) then (1 : ℚ) else 0), (0 : ℚ)) ∈
            partSSCMaskEqs x m :=
          List.mem_append_right _ (List.mem_map.mpr ⟨idx.1, List.mem_range.mpr idx.2, rfl⟩)
        have hrow := hz _ hmem
        simp only [List.length_map, List.length_range, hmf, Bool.not_false, Bool.true_and] at hrow
        rw [← Fin.sum_univ_eq_sum_range (fun idx' ↦
          ((List.range M).map (fun k ↦ if decide (k = idx.1) then (1 : ℚ) else 0)).getD idx' 0 *
            z idx')] at hrow
        have hterm : ∀ idx' : Fin M,
            ((List.range M).map (fun k ↦ if decide (k = idx.1) then (1 : ℚ) else 0)).getD idx'.1 0 *
              z idx'.1 = if idx' = idx then z idx.1 else 0 := by
          intro idx'
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range idx'.2, Option.map_some, Option.getD_some, decide_eq_true_eq]
          by_cases heq : idx' = idx
          · subst heq; simp
          · have hne : idx'.1 ≠ idx.1 := fun h ↦ heq (Fin.ext h)
            simp [heq, hne]
        rw [sum_congr rfl fun idx' _ ↦ hterm idx'] at hrow
        simpa using hrow
      refine ⟨hval, Z, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro r j
        have hmem : partSSCPairEq x r.1 j.1 ∈ partSSCMaskEqs x m := by
          unfold partSSCMaskEqs
          refine List.mem_append_left _ (List.mem_flatten.mpr ?_)
          exact ⟨(List.range x.N).map (partSSCPairEq x r.1),
            List.mem_map.mpr ⟨r.1, List.mem_range.mpr r.2, rfl⟩,
            List.mem_map.mpr ⟨j.1, List.mem_range.mpr j.2, rfl⟩⟩
        have hrow := hz _ hmem
        unfold partSSCPairEq at hrow
        simp only [List.length_map, List.length_range] at hrow
        rw [← Fin.sum_univ_eq_sum_range (fun idx ↦
          ((List.range (x.N * x.N)).map (fun idx' ↦
            if decide (idx' % x.N = j.1) then matEntry x.data r.1 (idx' / x.N) else 0)).getD idx 0 *
            z idx)] at hrow
        rw [← Fintype.sum_equiv pairEquiv
          (fun q : Fin x.N × Fin x.N ↦
            if q.2 = j then matEntry x.data r.1 q.1.1 * Z q.1 q.2 else 0)
          _ (fun ⟨l, j'⟩ ↦ by
            have hNpos : 0 < x.N := Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (h ▸ l))
            have hlt : l.1 * x.N + j'.1 < x.N * x.N := (pairEquiv (l, j')).2
            have hmod : (l.1 * x.N + j'.1) % x.N = j'.1 := by
              rw [Nat.mul_add_mod', Nat.mod_eq_of_lt j'.2]
            have hdiv : (l.1 * x.N + j'.1) / x.N = l.1 := by
              rw [Nat.mul_comm l.1 x.N, Nat.mul_add_div hNpos, Nat.div_eq_of_lt j'.2, Nat.add_zero]
            have hval_p : (pairEquiv (l, j')).1 = l.1 * x.N + j'.1 := rfl
            dsimp [Z]
            rw [hval_p]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
              Option.map_some, Option.getD_some, hmod, hdiv, decide_eq_true_eq]
            by_cases hjj : j' = j
            · subst hjj; simp
            · have hne : j'.1 ≠ j.1 := Fin.val_ne_of_ne hjj
              simp [hjj, hne])] at hrow
        rw [Fintype.sum_prod_type] at hrow
        have hinner : ∀ l : Fin x.N,
            ∑ j' : Fin x.N, (if j' = j then matEntry x.data r.1 l.1 * Z l j' else 0) =
            matEntry x.data r.1 l.1 * Z l j := fun _ ↦ by simp
        rw [sum_congr rfl fun l _ ↦ hinner l] at hrow
        exact hrow
      · intro j
        exact hzero_of_false (pairEquiv (j, j)) (hdiag_m j.1 j.2)
      · intro C hCP i hiC l hlnot
        rw [partitionOfAssign_parts] at hCP
        obtain ⟨a, _, rfl⟩ := mem_image.mp hCP
        have hia : y.assign.getD i.1 0 = a := (mem_filter.mp hiC).2
        have hdiff : y.assign.getD l.1 0 ≠ y.assign.getD i.1 0 := fun hsame ↦
          hlnot (mem_filter.mpr ⟨mem_univ _, hsame.trans hia⟩)
        rcases hblk_m l.1 l.2 i.1 i.2 with hmf | hsame
        · exact hzero_of_false (pairEquiv (l, i)) hmf
        · exact (hdiff hsame).elim
      · have hle_mask : nnzMat Z ≤ bitsCountTrue m := by
          rw [bitsCountTrue_eq]
          have hrec : ∀ (l : List Bool),
              l.countP (· = true) =
                ((Finset.range l.length).filter fun i ↦ l.getD i false = true).card := by
            intro l
            induction l using List.reverseRecOn with
            | nil => simp
            | append_singleton xs b ih =>
              rw [List.countP_append, List.length_append, List.length_singleton,
                Finset.range_add_one, Finset.filter_insert]
              have hlast : (xs ++ [b]).getD xs.length false = b := by
                simp [List.getD_eq_getElem?_getD]
              have hfilt_eq :
                  ((Finset.range xs.length).filter fun i ↦ (xs ++ [b]).getD i false = true) =
                  ((Finset.range xs.length).filter fun i ↦ xs.getD i false = true) := by
                refine filter_congr fun i hi ↦ ?_
                simp [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (Finset.mem_range.mp hi)]
              have hnot_mem : xs.length ∉
                  ((Finset.range xs.length).filter fun i ↦ xs.getD i false = true) :=
                fun hm ↦ (Finset.mem_range.mp (Finset.mem_filter.mp hm).1).ne rfl
              cases b
              · have hnot_ins : ¬ ((xs ++ [false]).getD xs.length false = true) := by
                  rw [hlast]; decide
                rw [eval_ite_neg hnot_ins, hfilt_eq, ← ih]
                simp
              · have hins : (xs ++ [true]).getD xs.length false = true := hlast
                rw [eval_ite_pos hins, hfilt_eq, card_insert_of_notMem hnot_mem, ← ih]
                simp [Nat.add_comm]
          rw [hrec, hmlen]
          refine Finset.card_le_card_of_injOn (fun p ↦ (pairEquiv p).1)
            (fun p hp ↦ ?_) (fun p₁ _ p₂ _ hEq ↦ pairEquiv.injective (Fin.ext hEq))
          have hzp : Z p.1 p.2 ≠ 0 := (mem_filter.mp hp).2
          refine mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (pairEquiv p).2, ?_⟩)
          by_contra hnot
          exact hzp (hzero_of_false (pairEquiv p) (Bool.eq_false_iff.mpr hnot))
        exact hle_mask.trans hbudget
  exact h_iff

/-- **Lemma 4.20 (`lem:ssc:polyverify`, `main.tex:1300`) — Polynomial-Time Verifiability (`NP`
Membership) for SSC-Decision**: both `SSCDecision` and `PartitionedSSCDecision` belong to `NP`. -/
theorem partitionedSSCDecision_mem_NP :
    SSCDecision ∈ NP encSSCDecision ∧
    PartitionedSSCDecision ∈ NP encPartitionedSSC := by
  refine ⟨SSCDecision.mem_NP, ?_⟩
  have hM_poly : ComputableInPolyTime
      (fun x : PartitionedSSCInstance ↦ x.ssc.N * x.ssc.N) encPartitionedSSC encUnary := by
    have hN := encSSCDecision_N_polyTime (encPartitionedSSC_ssc_polyTime id')
    exact unary_mul' hN hN
  have hExt : PartitionedSSCDecision =
      {x | ∃ m : List Bool, m.length = x.ssc.N * x.ssc.N ∧ (x, m) ∈ partSSCSat} :=
    Set.ext partitionedSSCDecision_iff_exists_partSSCSat
  rw [hExt]
  exact mem_NP_of_boundedBits_NP hM_poly partSSCSat_mem_NP

/-- **Proposition 4.21 (`prop:ssc:ucp`, `main.tex:1309`) — UCP Specialization for Ideal SSC**:
maximizing `uSSC d n data` over `k`-partitions (`optUCP`) decides existence of a `k`-partition
`P ∈ kPartitions (Fin n) k` admitting a block-supported zero-diagonal self-representation `Z` with
`nnzMat Z ≤ t` (for `t < n ^ 3`). Per `main.tex:1267`, `uSSC` depends directly on the explicitly
encoded coordinate matrix `data`. -/
theorem ssc_ucp_specialization {d n k : ℕ} (data : List (List ℚ)) (dist : Fin n → Fin n → ℚ)
    (hk1 : 1 ≤ k) (hkle : k ≤ Fintype.card (Fin n)) {t : ℕ} (ht : t < n ^ 3) :
    - (t : ℚ) ≤ optUCP dist k (uSSC d n data) hk1 hkle ↔
      ∃ P ∈ kPartitions (Fin n) k,
        ∃ Z : Fin n → Fin n → ℚ, IsFeasibleBlockSSC (d := d) data P Z ∧ nnzMat Z ≤ t := by
  rw [le_optUCP_iff]
  exact exists_congr fun P ↦ and_congr_right fun _ ↦ neg_nat_le_uSSC_iff data P dist ht

/-- **Lemma 4.22 (`lem:l0_nphard`, `main.tex:1320`) — `ℓ₀` Minimization is `NP`-Complete**:
recalled directly from `PaperLib.Computability.Complexity.SparseLinearSystem_npComplete`. -/
theorem l0_minimization_npComplete :
    NPComplete encSparseLinearSystem SparseLinearSystem :=
  SparseLinearSystem_npComplete

/-- On the trivial `1`-partition `Π_* = {V}` (`k = 1`, `n ≥ 1`), `IsBlockSupportedOn Π_* Z` holds
vacuously for every matrix `Z`, so `IsFeasibleBlockSSC` reduces identically to global ideal-SSC
feasibility (`SSCDecision`). -/
theorem uSSC_indiscrete_iff_mem_SSCDecision (x : SSCDecisionInstance) (hN : 1 ≤ x.N)
    (hbud : x.budget < x.N ^ 3) (dist : Fin x.N → Fin x.N → ℚ) :
    let hne : (univ : Finset (Fin x.N)) ≠ ⊥ := by
      rw [bot_eq_empty, ← nonempty_iff_ne_empty]
      exact ⟨⟨0, hN⟩, mem_univ _⟩
    let P_star : Finpartition (univ : Finset (Fin x.N)) := Finpartition.indiscrete hne
    (- (x.budget : ℚ) ≤ uSSC x.d x.N x.data P_star dist ↔ x ∈ SSCDecision) := by
  intro hne P_star
  rw [neg_nat_le_uSSC_iff x.data P_star dist hbud, mem_sscDecision_iff]
  unfold IsFeasibleBlockSSC nnzMat
  refine exists_congr fun Z ↦ ?_
  have hblk_true : IsBlockSupportedOn P_star Z := by
    intro C hC _ _ j hjnot
    have hCuniv : C = univ := by simpa [P_star] using hC
    exact (hjnot (hCuniv ▸ mem_univ j)).elim
  exact ⟨fun ⟨⟨h1, h2, _⟩, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2, hblk_true⟩, h3⟩⟩

/-- **Theorem 4.23 (`thm:ssc:nphard`, `main.tex:1325`) — NP-Hardness and NP-Completeness of Ideal
SSC (`k = 1`)**: `SparseLinearSystem ≤_p SSCDecision`, and `SSCDecision` is `NP`-hard and
`NP`-complete. -/
theorem ideal_ssc_npComplete :
    PolyTimeReducible encSparseLinearSystem encSSCDecision SparseLinearSystem SSCDecision ∧
    NPHard encSSCDecision SSCDecision ∧
    NPComplete encSSCDecision SSCDecision :=
  ⟨polyTimeReducible_SparseLinearSystem_SSCDecision, SSCDecision_npHard, SSCDecision_npComplete⟩

private def yesPartSSC : PartitionedSSCInstance :=
  ⟨⟨0, 1, [[]], 0⟩, 1, [0]⟩

private lemma yesPartSSC_mem : yesPartSSC ∈ PartitionedSSCDecision := by
  have hval : IsValidKAssign 1 1 [0] :=
    ⟨le_rfl, le_rfl, rfl, fun i hi ↦ by interval_cases i; simp,
      fun a ha ↦ ⟨0, by omega, by interval_cases a; rfl⟩⟩
  refine ⟨hval, fun _ _ ↦ 0, ⟨fun r ↦ Fin.elim0 r, fun _ ↦ rfl, ?_⟩, by simp [nnzMat]⟩
  intro _ _ _ _ _ _
  rfl

/-- Polynomial-time reduction from `SSCDecision` to `PartitionedSSCDecision` via `k = 1`
(`main.tex:1316–1328`). -/
def fromSSCToPartitioned (x : SSCDecisionInstance) : PartitionedSSCInstance :=
  if decide (x.N = 0) then yesPartSSC else ⟨x, 1, List.replicate x.N 0⟩

theorem computableInPolyTime_fromSSCToPartitioned :
    ComputableInPolyTime fromSSCToPartitioned encSSCDecision encPartitionedSSC := by
  have hN : ComputableInPolyTime SSCDecisionInstance.N encSSCDecision encUnary := by fun_prop
  have hrep : ComputableInPolyTime (fun x : SSCDecisionInstance ↦ List.replicate x.N 0)
      encSSCDecision (encList encNat) :=
    ComputableInPolyTime.replicate hN (const 0)
  unfold fromSSCToPartitioned
  exact ite' (decide_eq' (unary_to_binary.comp hN) (const 0))
    (const yesPartSSC) (encPartitionedSSC_mk_polyTime id' (const 1) hrep)

theorem polyTimeReducible_SSCDecision_PartitionedSSCDecision :
    PolyTimeReducible encSSCDecision encPartitionedSSC SSCDecision PartitionedSSCDecision := by
  refine ⟨fromSSCToPartitioned, computableInPolyTime_fromSSCToPartitioned, fun x ↦ ?_⟩
  unfold fromSSCToPartitioned
  by_cases hx0 : x.N = 0
  · simp only [decide_eq_true hx0, ↓reduceIte]
    refine ⟨fun _ ↦ yesPartSSC_mem, fun _ ↦ ?_⟩
    refine ⟨fun _ _ ↦ 0, fun _ j ↦ Fin.elim0 (hx0 ▸ j), fun j ↦ Fin.elim0 (hx0 ▸ j), ?_⟩
    simp
  · simp only [decide_eq_false hx0, Bool.false_eq_true, ↓reduceIte]
    have hN1 : 1 ≤ x.N := Nat.pos_of_ne_zero hx0
    have hval : IsValidKAssign x.N 1 (List.replicate x.N 0) :=
      ⟨le_rfl, hN1, List.length_replicate,
        fun i hi ↦ by simp [List.getD_eq_getElem?_getD, hi],
        fun a ha ↦ ⟨0, hN1, by
          interval_cases a
          simp [List.getD_eq_getElem?_getD]⟩⟩
    have hP_ind : (partitionOfAssign hval).parts = {univ} := by
      ext C
      simp only [partitionOfAssign_parts, mem_image, mem_range, mem_singleton]
      constructor
      · rintro ⟨a, ha, rfl⟩
        interval_cases a
        ext i
        simp [List.getD_eq_getElem?_getD]
      · intro hC
        refine ⟨0, Nat.zero_lt_one, ?_⟩
        rw [hC]
        ext i
        simp [List.getD_eq_getElem?_getD]
    constructor
    · rintro ⟨Z, hXZ, hdiag, hcard⟩
      refine ⟨hval, Z, ⟨hXZ, hdiag, ?_⟩, hcard⟩
      intro C hC _ _ j hjnot
      rw [hP_ind, mem_singleton] at hC
      exact (hjnot (hC ▸ mem_univ j)).elim
    · rintro ⟨_, Z, ⟨hXZ, hdiag, _⟩, hcard⟩
      exact ⟨Z, hXZ, hdiag, hcard⟩

/-- `PartitionedSSCDecision` is `NP`-complete. -/
theorem partitionedSSCDecision_npComplete :
    NPComplete encPartitionedSSC PartitionedSSCDecision :=
  ⟨partitionedSSCDecision_mem_NP.2,
    SSCDecision_npHard.trans polyTimeReducible_SSCDecision_PartitionedSSCDecision⟩

/-- Encoded instance `(ssc, k)` of the general `k`-partition ideal-SSC UCP decision problem
(`main.tex:1309–1328`). -/
@[ext]
structure SSCUCPInput where
  /-- Underlying `(d, N, data, budget)` SSC instance. -/
  ssc : SSCDecisionInstance
  /-- Target number of clusters `k`. -/
  k : ℕ
  deriving DecidableEq, Repr

/-- Multi-tape Turing-machine encoding of `SSCUCPInput`. -/
enc_structure encSSCUCP : SSCUCPInput where
  ssc : encSSCDecision,
  k : encNat

attribute [local fun_prop] encSSCUCP_ssc_polyTime encSSCUCP_k_polyTime encSSCUCP_mk_polyTime

/-- **General-`k` Ideal-SSC UCP Decision (`SSCUCPDecision`, `main.tex:1309–1328`)**: given
`(d, N, data, budget, k)`, decide whether `1 ≤ k ≤ N` and there exists a `k`-partition
`P ∈ kPartitions (Fin N) k` admitting a block-supported zero-diagonal self-representation `Z` with
`‖Z‖₀ ≤ budget`. -/
@[expose]
def SSCUCPDecision : Set SSCUCPInput :=
  {x | 1 ≤ x.k ∧ x.k ≤ x.ssc.N ∧
    ∃ P ∈ kPartitions (Fin x.ssc.N) x.k,
      ∃ Z : Fin x.ssc.N → Fin x.ssc.N → ℚ,
        IsFeasibleBlockSSC (d := x.ssc.d) x.ssc.data P Z ∧ nnzMat Z ≤ x.ssc.budget}

/-- Exact `optUCP` equivalence for `SSCUCPDecision` (`uSSC`, `main.tex:1309–1328`). -/
theorem mem_sscUCPDecision_iff_le_optUCP (x : SSCUCPInput) (hk1 : 1 ≤ x.k)
    (hkle : x.k ≤ x.ssc.N) (hbud : x.ssc.budget < x.ssc.N ^ 3)
    (dist : Fin x.ssc.N → Fin x.ssc.N → ℚ) :
    x ∈ SSCUCPDecision ↔
      - (x.ssc.budget : ℚ) ≤ optUCP dist x.k (uSSC x.ssc.d x.ssc.N x.ssc.data) hk1
        (by simpa [Fintype.card_fin] using hkle) := by
  rw [ssc_ucp_specialization x.ssc.data dist hk1 (by simpa [Fintype.card_fin] using hkle) hbud]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hk1, hkle, h⟩⟩

private def partBitsToAssign (N : ℕ) (w : List Bool) : List ℕ :=
  (List.range N).map fun i ↦
    ((List.range N).filter fun a ↦ w.getD (i * N + a) false).getD 0 0

private theorem computableInPolyTime_partBitsToAssign :
    ComputableInPolyTime (fun p : ℕ × List Bool ↦ partBitsToAssign p.1 p.2)
      (encPair encUnary encBits) (encList encNat) := by
  let E := encPair encUnary encBits
  have hN : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.1) E encUnary := fst _ _
  have hw : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.2) E encBits := snd _ _
  have hrow : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ℕ ↦
        ((List.range q.1.1).filter fun a ↦ q.1.2.getD (q.2 * q.1.1 + a) false).getD 0 0)
      (encPair E encUnary) encNat := by
    have hfilt : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × ℕ ↦
          (List.range q.1.1).filter fun a ↦ q.1.2.getD (q.2 * q.1.1 + a) false)
        (encPair E encUnary) (encList encUnary) := by
      refine filterWithInput (ComputableInPolyTime.range.comp (hN.comp (fst _ _))) ?_
      have hidx : ComputableInPolyTime
          (fun r : ((ℕ × List Bool) × ℕ) × ℕ ↦ r.1.2 * r.1.1.1 + r.2)
          (encPair (encPair E encUnary) encUnary) encUnary :=
        unary_add' (unary_mul' ((snd _ _).comp (fst _ _))
          (hN.comp ((fst _ _).comp (fst _ _)))) (snd _ _)
      exact bitsGetDWithInput (hw.comp ((fst _ _).comp (fst _ _))) hidx false
    exact unary_to_binary.comp (listGetDWithInput hfilt (const 0) 0)
  unfold partBitsToAssign
  exact mapWithInput (ComputableInPolyTime.range.comp hN) hrow

private lemma filter_range_eq_singleton {n v : ℕ} (hv : v < n) :
    (List.range n).filter (fun a ↦ decide (a = v)) = [v] := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.filter_append]
    by_cases hlt : v < m
    · rw [ih hlt]
      simp [(Nat.ne_of_lt hlt).symm]
    · have heq : v = m := by omega
      subst heq
      have hnone : ((List.range v).filter fun a ↦ decide (a = v)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        rw [List.mem_range] at ha
        simp [Nat.ne_of_lt ha]
      simp [hnone]

/-- `SSCUCPDecision` belongs to `NP`. -/
theorem sscUCPDecision_mem_NP : SSCUCPDecision ∈ NP encSSCUCP := by
  let S_ucp : Set (SSCUCPInput × List Bool) :=
    {p | (⟨p.1.ssc, p.1.k, partBitsToAssign p.1.ssc.N p.2⟩,
      p.2.drop (p.1.ssc.N * p.1.ssc.N)) ∈ partSSCSat}
  have hS_NP : S_ucp ∈ NP (encPair encSSCUCP encBits) := by
    refine PolyTimeReducible.mem_NP ⟨fun p ↦
      (⟨p.1.ssc, p.1.k, partBitsToAssign p.1.ssc.N p.2⟩,
        p.2.drop (p.1.ssc.N * p.1.ssc.N)), ?_, fun _ ↦ Iff.rfl⟩ partSSCSat_mem_NP
    have h1 := encSSCUCP_ssc_polyTime
      (fst _ _ : ComputableInPolyTime _ (encPair encSSCUCP encBits) _)
    have h2 := encSSCUCP_k_polyTime (fst _ _ : ComputableInPolyTime _ (encPair encSSCUCP encBits) _)
    have hN := encSSCDecision_N_polyTime h1
    have hw : ComputableInPolyTime (fun p : SSCUCPInput × List Bool ↦ p.2)
        (encPair encSSCUCP encBits) encBits := snd _ _
    have hasg := computableInPolyTime_partBitsToAssign.comp (hN.prod hw)
    have hdrop : ComputableInPolyTime
        (fun p : SSCUCPInput × List Bool ↦ p.2.drop (p.1.ssc.N * p.1.ssc.N))
        (encPair encSSCUCP encBits) encBits :=
      (dropUnary (encA := encBool)).comp (hw.prod (unary_mul' hN hN))
    exact (encPartitionedSSC_mk_polyTime h1 h2 hasg).prod hdrop
  have hLen_poly : ComputableInPolyTime
      (fun x : SSCUCPInput ↦ x.ssc.N * x.ssc.N + x.ssc.N * x.ssc.N) encSSCUCP encUnary := by
    have hN := encSSCDecision_N_polyTime (encSSCUCP_ssc_polyTime id')
    exact unary_add' (unary_mul' hN hN) (unary_mul' hN hN)
  have hExt : SSCUCPDecision =
      {x | ∃ w : List Bool, w.length = x.ssc.N * x.ssc.N + x.ssc.N * x.ssc.N ∧ (x, w) ∈ S_ucp} := by
    ext x
    set N := x.ssc.N
    constructor
    · rintro ⟨hk1, hkN, P, hPk, Z, hZ, hcard⟩
      obtain ⟨assign, hval, rfl⟩ := exists_assign_of_mem_kPartitions hk1 hPk
      obtain ⟨m, hmlen, hmSat⟩ :=
        (partitionedSSCDecision_iff_exists_partSSCSat ⟨x.ssc, x.k, assign⟩).mp
          ⟨hval, Z, hZ, hcard⟩
      let w_part : List Bool := List.ofFn fun idx : Fin (N * N) ↦
        decide (assign.getD (idx.1 / N) 0 = idx.1 % N)
      have hwpart_len : w_part.length = N * N := List.length_ofFn
      refine ⟨w_part ++ m, by rw [List.length_append, hwpart_len, hmlen], ?_⟩
      have hdrop_eq : (w_part ++ m).drop (N * N) = m := by
        simp [hwpart_len]
      have hassign_eq : partBitsToAssign N (w_part ++ m) = assign := by
        apply List.ext_getElem
        · simp [partBitsToAssign, hval.2.2.1, N]
        · intro i hi1 hi2
          dsimp only [partBitsToAssign] at hi1 ⊢
          have hiN : i < N := by simpa using hi1
          have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le i) hiN
          have hrow_eq : ((List.range N).filter fun a ↦
              (w_part ++ m).getD (i * N + a) false) = [assign.getD i 0] := by
            have hpred : ∀ a ∈ List.range N,
                (w_part ++ m).getD (i * N + a) false = decide (a = assign.getD i 0) := by
              intro a ha
              rw [List.mem_range] at ha
              have hlt : i * N + a < N * N := by nlinarith
              have hdiv : (i * N + a) / N = i := by
                rw [Nat.mul_comm i N, Nat.mul_add_div hNpos, Nat.div_eq_of_lt ha, Nat.add_zero]
              have hmod : (i * N + a) % N = a := by
                rw [Nat.mul_add_mod', Nat.mod_eq_of_lt ha]
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hwpart_len ▸ hlt)]
              simp only [w_part, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some, hdiv, hmod]
              exact decide_eq_decide.mpr eq_comm
            rw [List.filter_congr fun a ha ↦ hpred a ha]
            exact filter_range_eq_singleton ((hval.2.2.2.1 i hiN).trans_le hkN)
          rw [List.getElem_map, List.getElem_range, hrow_eq, List.getD_eq_getElem _ 0 (by simp),
            List.getElem_singleton]
          exact List.getD_eq_getElem assign 0 hi2
      simpa [S_ucp, N, hdrop_eq, hassign_eq] using hmSat
    · rintro ⟨w, hwlen, hSat⟩
      have hmLen : (w.drop (N * N)).length = N * N := by
        rw [List.length_drop, hwlen, Nat.add_sub_cancel_left]
      obtain ⟨hval, Z, hZ, hcard⟩ :=
        (partitionedSSCDecision_iff_exists_partSSCSat
          ⟨x.ssc, x.k, partBitsToAssign N w⟩).mpr ⟨w.drop (N * N), hmLen, hSat⟩
      exact ⟨hval.1, hval.2.1, partitionOfAssign hval, partitionOfAssign_mem_kPartitions hval,
        Z, hZ, hcard⟩
  rw [hExt]
  exact mem_NP_of_boundedBits_NP hLen_poly hS_NP

/-- `SSCUCPDecision` is `NP`-hard and `NP`-complete (`main.tex:1325–1328`). -/
theorem polyTimeReducible_SSCDecision_SSCUCPDecision :
    PolyTimeReducible encSSCDecision encSSCUCP SSCDecision SSCUCPDecision := by
  refine ⟨fun x ↦ if decide (x.N = 0) then ⟨⟨0, 1, [[]], 0⟩, 1⟩ else ⟨x, 1⟩, ?_, fun x ↦ ?_⟩
  · have hN : ComputableInPolyTime SSCDecisionInstance.N encSSCDecision encUnary := by fun_prop
    exact ite' (decide_eq' (unary_to_binary.comp hN) (const 0))
      (const (⟨⟨0, 1, [[]], 0⟩, 1⟩ : SSCUCPInput)) (encSSCUCP_mk_polyTime id' (const 1))
  · by_cases hx0 : x.N = 0
    · simp only [decide_eq_true hx0, ↓reduceIte]
      constructor
      · intro _
        have hne : (univ : Finset (Fin 1)) ≠ ⊥ := by
          rw [bot_eq_empty, ← nonempty_iff_ne_empty]
          exact ⟨0, mem_univ _⟩
        refine ⟨le_rfl, le_rfl, Finpartition.indiscrete hne, ?_, fun _ _ ↦ 0,
          ⟨fun r ↦ Fin.elim0 r, fun _ ↦ rfl, fun C hC _ _ j hj ↦
            (hj ((by simpa using hC : C = univ) ▸ mem_univ j)).elim⟩, by simp [nnzMat]⟩
        simp [kPartitions]
      · intro _
        refine ⟨fun _ _ ↦ 0, fun _ j ↦ Fin.elim0 (hx0 ▸ j), fun j ↦ Fin.elim0 (hx0 ▸ j), ?_⟩
        simp
    · simp only [decide_eq_false hx0, Bool.false_eq_true, ↓reduceIte]
      have hN1 : 1 ≤ x.N := Nat.pos_of_ne_zero hx0
      have hne : (univ : Finset (Fin x.N)) ≠ ⊥ := by
        rw [bot_eq_empty, ← nonempty_iff_ne_empty]
        exact ⟨⟨0, hN1⟩, mem_univ _⟩
      constructor
      · rintro ⟨Z, hXZ, hdiag, hcard⟩
        refine ⟨le_rfl, hN1, Finpartition.indiscrete hne, ?_, Z, ⟨hXZ, hdiag, ?_⟩, hcard⟩
        · simp [kPartitions]
        · intro C hC _ _ j hj
          exact (hj ((by simpa using hC : C = univ) ▸ mem_univ j)).elim
      · rintro ⟨_, _, _, _, Z, ⟨hXZ, hdiag, _⟩, hcard⟩
        exact ⟨Z, hXZ, hdiag, hcard⟩

theorem sscUCPDecision_npHard : NPHard encSSCUCP SSCUCPDecision :=
  SSCDecision_npHard.trans polyTimeReducible_SSCDecision_SSCUCPDecision

theorem sscUCPDecision_npComplete : NPComplete encSSCUCP SSCUCPDecision :=
  ⟨sscUCPDecision_mem_NP, sscUCPDecision_npHard⟩

end Papers.arxiv_2603_00210
