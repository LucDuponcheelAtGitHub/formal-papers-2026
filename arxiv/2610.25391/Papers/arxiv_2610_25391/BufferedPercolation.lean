module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2610_25391.BufferedMarginals

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Sym.Card
import Papers.arxiv_2610_25391.HighDegOccupancy
import Papers.arxiv_2610_25391.RandomGraphLocality

/-!
# Buffered Percolation and High-Probability Size Bounds on `G(n, d/n)`

Formalizes the isolated-vertex size lower bound (`prop:marginal-lower-bound`, Part 1), the joint
`(G, Z)` probability space `bufferedJointMeasure` with independent Bernoulli vertex markings
`vertexMarkMeasure`, the star-contraction lifting certificates, and the buffered percolation lemma
(`lem:buffered-percolation`) from `arXiv:2610.25391v2` (`section/rapid-mixing.tex`, lines 226--432).

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

- `Papers.arxiv_2610_25391.buffered_isolated_card_lower_bound`,
  `Papers.arxiv_2610_25391.buffered_extension_and_marginal_lower_bound`
  (`prop:marginal-lower-bound`).
- `Papers.arxiv_2610_25391.vertexMarkMeasure`,
  `Papers.arxiv_2610_25391.bufferedJointMeasure`.
- `Papers.arxiv_2610_25391.buffered_percolation` (`lem:buffered-percolation`).

## Source correspondence

`section/rapid-mixing.tex`, lines 226--432 (`arXiv:2610.25391v2`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25391

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Isolated-Vertex Lower Bound on `|bufU|` (`prop:marginal-lower-bound`, Part 1) -/

section IsolatedLowerBound

private noncomputable def isolatedVerts {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun v ↦ (G.neighborSet v).ncard = 0) (Classical.decPred _) Finset.univ

private lemma mem_isolatedVerts {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n} :
    v ∈ isolatedVerts G ↔ (G.neighborSet v).ncard = 0 := by
  classical simp [isolatedVerts]

private lemma isolatedVerts_subset_bufU {n D : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : isolatedVerts G ⊆ bufU G D := by
  intro v hv
  have hnc0 : (G.neighborSet v).ncard = 0 := mem_isolatedVerts.mp hv
  have hdeg0 : G.degree v = 0 := by rw [← G.ncard_neighborSet v, hnc0]
  refine mem_bufU.mpr fun hvS ↦ ?_
  rcases mem_bufS.mp hvS with hvHD | ⟨w, _, hadj⟩
  · have hlt := mem_highDegVerts_degree.mp hvHD; omega
  · have hpos : 0 < G.degree v := by
      rw [← G.card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨w, (G.mem_neighborFinset v w).mpr hadj.symm⟩
    omega

private lemma mem_isolatedVerts_iff_disjoint_starGraph {n : ℕ} {G : SimpleGraph (Fin n)}
    {v : Fin n} : v ∈ isolatedVerts G ↔ Disjoint (starGraph v).edgeSet G.edgeSet := by
  rw [mem_isolatedVerts, Set.ncard_eq_zero (Set.toFinite _)]
  constructor
  · intro hemp
    refine Set.disjoint_left.mpr fun e heS heG ↦ ?_
    induction e using Sym2.ind with | _ x y =>
      rw [mem_edgeSet] at heS heG
      obtain ⟨_, rfl | rfl⟩ := starGraph_adj.mp heS
      · exact (Set.eq_empty_iff_forall_notMem.mp hemp y) heG
      · exact (Set.eq_empty_iff_forall_notMem.mp hemp x) heG.symm
  · intro hdisj
    refine Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
    exact Set.disjoint_left.mp hdisj
      (starGraph_adj.mpr ⟨((mem_neighborSet G v w).mp hw).ne, Or.inl rfl⟩)
      ((mem_edgeSet G).mpr hw)

private lemma edgeSet_ncard_starGraph (n : ℕ) (v : Fin n) :
    (starGraph v).edgeSet.ncard = n - 1 := by
  classical
  have h := (isTree_starGraph v).card_edgeFinset
  rw [Fintype.card_fin, edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
  omega

private lemma edgeSet_ncard_starGraph_sup {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} (huv : u ≠ v) :
    (starGraph u ⊔ starGraph v).edgeSet.ncard = 2 * n - 3 := by
  classical
  have hinter : (starGraph u).edgeFinset ∩ (starGraph v).edgeFinset = {s(u, v)} := by
    ext e; induction e using Sym2.ind with | _ x y =>
      simp only [Finset.mem_inter, mem_edgeFinset, mem_edgeSet, starGraph_adj,
        Finset.mem_singleton, Sym2.eq_iff]
      constructor
      · rintro ⟨⟨_, rfl | rfl⟩, ⟨_, h2 | h2⟩⟩
        · exact absurd h2 huv
        · exact Or.inl ⟨rfl, h2⟩
        · exact Or.inr ⟨h2, rfl⟩
        · exact absurd h2 huv
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨huv, Or.inl rfl⟩, ⟨huv, Or.inr rfl⟩⟩
        · exact ⟨⟨huv.symm, Or.inr rfl⟩, ⟨huv.symm, Or.inl rfl⟩⟩
  have hunion : (starGraph u ⊔ starGraph v).edgeFinset =
      (starGraph u).edgeFinset ∪ (starGraph v).edgeFinset := by
    ext e; simp [mem_edgeFinset]
  have hcard := Finset.card_union_add_card_inter (starGraph u).edgeFinset (starGraph v).edgeFinset
  rw [← hunion, hinter, Finset.card_singleton] at hcard
  have hu : (starGraph u).edgeFinset.card = n - 1 := by
    simpa [edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using
      edgeSet_ncard_starGraph n u
  have hv : (starGraph v).edgeFinset.card = n - 1 := by
    simpa [edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using
      edgeSet_ncard_starGraph n v
  have hedge : (starGraph u ⊔ starGraph v).edgeSet.ncard =
      (starGraph u ⊔ starGraph v).edgeFinset.card := by
    rw [edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  omega

private lemma prob_isolated_one {n : ℕ} {d : ℝ} (hd : 0 ≤ d) (hdn : d ≤ n) (v : Fin n) :
    (G(Fin n, erEdgeProb d n)).real {G : SimpleGraph (Fin n) | v ∈ isolatedVerts G} =
      (1 - d / n) ^ (n - 1) := by
  have heq : {G : SimpleGraph (Fin n) | v ∈ isolatedVerts G} =
      {G : SimpleGraph (Fin n) | (⊥ : SimpleGraph (Fin n)) ≤ G ∧
        Disjoint (starGraph v).edgeSet G.edgeSet} := by
    ext G; simp [mem_isolatedVerts_iff_disjoint_starGraph, bot_le]
  rw [heq, binomialRandom_real_le_inter_disjoint (erEdgeProb d n) (Set.toFinite _)
    (Set.toFinite _) (by simp), erEdgeProb_coe_eq_div hd hdn, edgeSet_ncard_starGraph]
  simp

private lemma prob_isolated_two {n : ℕ} {d : ℝ} (hd : 0 ≤ d) (hdn : d ≤ n) (hn : 2 ≤ n)
    {u v : Fin n} (huv : u ≠ v) :
    (G(Fin n, erEdgeProb d n)).real
        {G : SimpleGraph (Fin n) | u ∈ isolatedVerts G ∧ v ∈ isolatedVerts G} =
      (1 - d / n) ^ (2 * n - 3) := by
  have heq : {G : SimpleGraph (Fin n) | u ∈ isolatedVerts G ∧ v ∈ isolatedVerts G} =
      {G : SimpleGraph (Fin n) | (⊥ : SimpleGraph (Fin n)) ≤ G ∧
        Disjoint (starGraph u ⊔ starGraph v).edgeSet G.edgeSet} := by
    ext G
    simp [mem_isolatedVerts_iff_disjoint_starGraph, bot_le, edgeSet_sup]
  rw [heq, binomialRandom_real_le_inter_disjoint (erEdgeProb d n) (Set.toFinite _)
    (Set.toFinite _) (by simp), erEdgeProb_coe_eq_div hd hdn,
    edgeSet_ncard_starGraph_sup hn huv]
  simp

private lemma sum_finset_prob_indicator {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ]
    (P : α → Prop) [DecidablePred P] :
    ∑ x : α, μ.real {x} * (if P x then (1 : ℝ) else 0) = μ.real {x | P x} := by
  have h1 : ∀ x : α, μ.real {x} * (if P x then (1 : ℝ) else 0) =
      if P x then μ.real {x} else 0 := fun x ↦ by split_ifs <;> simp
  simp_rw [h1, ← Finset.sum_filter]
  rw [← measureReal_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
    (fun _ _ ↦ measurableSet_singleton _)]
  congr 1; ext y; simp

private lemma isolated_bad_prob_le {n : ℕ} {d : ℝ} (hd : 0 < d) (hdn : d ≤ n) (hn2 : 2 ≤ n)
    (hq1_lb : 3 / 4 * Real.exp (-d) ≤ (1 - d / n) ^ (n - 1)) :
    (G(Fin n, erEdgeProb d n)).real
        {G : SimpleGraph (Fin n) | ((isolatedVerts G).card : ℝ) < (Real.exp (-d) / 2) * n} ≤
      ((1 + d) / (Real.exp (-d) / 4) ^ 2) / n := by
  classical
  have _ : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let μ := G(Fin n, erEdgeProb d n)
  let q₁ : ℝ := (1 - d / n) ^ (n - 1)
  let q₂ : ℝ := (1 - d / n) ^ (2 * n - 3)
  have h1dn_nn : 0 ≤ 1 - d / n := sub_nonneg.mpr ((div_le_one hn0).mpr hdn)
  have h1dn_le : 1 - d / n ≤ 1 := sub_le_self 1 (div_nonneg hd.le hn0.le)
  have hq₁_le : q₁ ≤ 1 := pow_le_one₀ h1dn_nn h1dn_le
  have hq₂_le : q₂ ≤ 1 := pow_le_one₀ h1dn_nn h1dn_le
  have hq_rel : (1 - d / n) * q₂ = q₁ ^ 2 := by
    dsimp [q₁, q₂]; rw [← pow_succ', ← pow_mul, show 2 * n - 3 + 1 = (n - 1) * 2 by omega]
  let EX : ℝ := (n : ℝ) * q₁
  have h1_id : ∀ G : SimpleGraph (Fin n), ((isolatedVerts G).card : ℝ) =
      ∑ v : Fin n, if v ∈ isolatedVerts G then (1 : ℝ) else 0 := fun G ↦ by
    have hflt : Finset.univ.filter (fun v : Fin n ↦ v ∈ isolatedVerts G) = isolatedVerts G := by
      ext v; simp
    rw [← Finset.sum_filter, hflt, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hEX : ∑ G : SimpleGraph (Fin n), μ.real {G} * ((isolatedVerts G).card : ℝ) = EX := by
    simp_rw [h1_id, Finset.mul_sum]; rw [Finset.sum_comm]
    calc ∑ v : Fin n, ∑ G : SimpleGraph (Fin n),
          μ.real {G} * (if v ∈ isolatedVerts G then (1 : ℝ) else 0)
        = ∑ v : Fin n, μ.real {G : SimpleGraph (Fin n) | v ∈ isolatedVerts G} :=
          Finset.sum_congr rfl fun v _ ↦ sum_finset_prob_indicator μ (fun G ↦ v ∈ isolatedVerts G)
      _ = ∑ _v : Fin n, q₁ := Finset.sum_congr rfl fun v _ ↦ prob_isolated_one hd.le hdn v
      _ = EX := by simp [EX]
  have hEX2 : ∑ G : SimpleGraph (Fin n), μ.real {G} * ((isolatedVerts G).card : ℝ) ^ 2 =
      (n : ℝ) * q₁ + (n : ℝ) * ((n : ℝ) - 1) * q₂ := by
    have h2 : ∀ G : SimpleGraph (Fin n), ((isolatedVerts G).card : ℝ) ^ 2 =
        ∑ u : Fin n, ∑ v : Fin n,
          if u ∈ isolatedVerts G ∧ v ∈ isolatedVerts G then (1 : ℝ) else 0 := fun G ↦ by
      rw [sq, h1_id G, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by
        by_cases hu : u ∈ isolatedVerts G <;> by_cases hv : v ∈ isolatedVerts G <;> simp [hu, hv]
    simp_rw [h2, Finset.mul_sum]; rw [Finset.sum_comm]
    have hswap : ∀ u : Fin n, (∑ G : SimpleGraph (Fin n), ∑ v : Fin n,
        μ.real {G} * (if u ∈ isolatedVerts G ∧ v ∈ isolatedVerts G then (1 : ℝ) else 0)) =
        ∑ v : Fin n, μ.real {G : SimpleGraph (Fin n) |
          u ∈ isolatedVerts G ∧ v ∈ isolatedVerts G} := fun u ↦ by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      exact sum_finset_prob_indicator μ (fun G ↦ u ∈ isolatedVerts G ∧ v ∈ isolatedVerts G)
    simp_rw [hswap]
    have hrow : ∀ u : Fin n, (∑ v : Fin n, μ.real
        {G : SimpleGraph (Fin n) | u ∈ isolatedVerts G ∧ v ∈ isolatedVerts G}) =
        q₁ + ((n : ℝ) - 1) * q₂ := fun u ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have hdiag : μ.real {G : SimpleGraph (Fin n) | u ∈ isolatedVerts G ∧ u ∈ isolatedVerts G} =
          q₁ := by simpa [and_self] using prob_isolated_one hd.le hdn u
      have hoff : ∑ v ∈ Finset.univ.erase u,
          μ.real {G : SimpleGraph (Fin n) | u ∈ isolatedVerts G ∧ v ∈ isolatedVerts G} =
          ((n : ℝ) - 1) * q₂ := by
        rw [Finset.sum_congr rfl fun v hv ↦
          prob_isolated_two hd.le hdn hn2 (Finset.mem_erase.mp hv).1.symm,
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [hdiag, hoff]
    rw [Finset.sum_congr rfl fun u _ ↦ hrow u, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  have hsum1 : ∑ G : SimpleGraph (Fin n), μ.real {G} = 1 := by
    have h := sum_finset_prob_indicator μ (fun _ : SimpleGraph (Fin n) ↦ True)
    rw [Set.ofPred_true, measureReal_def, measure_univ, ENNReal.toReal_one] at h
    simpa only [ite_true, mul_one] using h
  have hvar : ∑ G : SimpleGraph (Fin n), μ.real {G} * (((isolatedVerts G).card : ℝ) - EX) ^ 2 ≤
      (n : ℝ) * (1 + d) := by
    have hexp : ∑ G : SimpleGraph (Fin n), μ.real {G} * (((isolatedVerts G).card : ℝ) - EX) ^ 2 =
        (∑ G, μ.real {G} * ((isolatedVerts G).card : ℝ) ^ 2) -
          2 * EX * (∑ G, μ.real {G} * ((isolatedVerts G).card : ℝ)) +
          EX ^ 2 * (∑ G, μ.real {G}) := by
      simp_rw [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      · congr 1; exact Finset.sum_congr rfl fun G _ ↦ by ring
      · exact Finset.sum_congr rfl fun G _ ↦ by ring
    rw [hexp, hEX2, hEX, hsum1, mul_one]
    have hdiff : q₂ - q₁ ^ 2 ≤ d / n := by
      rw [← hq_rel, show q₂ - (1 - d / n) * q₂ = (d / n) * q₂ by ring]
      exact mul_le_of_le_one_right (div_nonneg hd.le hn0.le) hq₂_le
    have hvar_id : (n : ℝ) * q₁ + (n : ℝ) * ((n : ℝ) - 1) * q₂ - 2 * EX * EX + EX ^ 2 =
        (n : ℝ) * q₁ + (n : ℝ) * ((n : ℝ) - 1) * (q₂ - q₁ ^ 2) - (n : ℝ) * q₁ ^ 2 := by
      dsimp [EX]; ring
    rw [hvar_id]
    have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hterm1 : (n : ℝ) * q₁ ≤ n := mul_le_of_le_one_right hn0.le hq₁_le
    have hterm2 : (n : ℝ) * ((n : ℝ) - 1) * (q₂ - q₁ ^ 2) ≤ (n : ℝ) * d := by
      calc (n : ℝ) * ((n : ℝ) - 1) * (q₂ - q₁ ^ 2)
          ≤ (n : ℝ) * ((n : ℝ) - 1) * (d / n) :=
            mul_le_mul_of_nonneg_left hdiff (mul_nonneg hn0.le hn1_nn)
        _ = ((n : ℝ) - 1) * d := by field_simp [hn0.ne']
        _ ≤ (n : ℝ) * d := by nlinarith
    have hterm3 : 0 ≤ (n : ℝ) * q₁ ^ 2 := by positivity
    linarith
  let Ebad := {G : SimpleGraph (Fin n) | ((isolatedVerts G).card : ℝ) < (Real.exp (-d) / 2) * n}
  have hEbad_eq : μ.real Ebad =
      ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ G ∈ Ebad), μ.real {G} := by
    rw [← measureReal_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
      (fun _ _ ↦ measurableSet_singleton _)]
    congr 1; ext G; simp
  have hmarkov : μ.real Ebad * (Real.exp (-d) / 4 * (n : ℝ)) ^ 2 ≤ (n : ℝ) * (1 + d) := by
    have hsub : ∀ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ G ∈ Ebad),
        μ.real {G} * (Real.exp (-d) / 4 * (n : ℝ)) ^ 2 ≤
          μ.real {G} * (((isolatedVerts G).card : ℝ) - EX) ^ 2 := fun G hG ↦ by
      have hlt : ((isolatedVerts G).card : ℝ) < (Real.exp (-d) / 2) * n :=
        (Finset.mem_filter.mp hG).2
      have hEX_ge : (3 / 4 * Real.exp (-d)) * n ≤ EX :=
        (mul_le_mul_of_nonneg_right hq1_lb hn0.le).trans_eq (mul_comm _ _)
      have hgap : Real.exp (-d) / 4 * n ≤ EX - ((isolatedVerts G).card : ℝ) := by linarith
      have hsq : (Real.exp (-d) / 4 * n) ^ 2 ≤ (((isolatedVerts G).card : ℝ) - EX) ^ 2 := by
        rw [show (((isolatedVerts G).card : ℝ) - EX) ^ 2 =
          (EX - ((isolatedVerts G).card : ℝ)) ^ 2 by ring]
        exact pow_le_pow_left₀ (by positivity) hgap 2
      exact mul_le_mul_of_nonneg_left hsq measureReal_nonneg
    calc μ.real Ebad * (Real.exp (-d) / 4 * (n : ℝ)) ^ 2
        = (∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ G ∈ Ebad),
            μ.real {G}) * (Real.exp (-d) / 4 * (n : ℝ)) ^ 2 := by rw [hEbad_eq]
      _ = ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ G ∈ Ebad),
            μ.real {G} * (Real.exp (-d) / 4 * (n : ℝ)) ^ 2 := Finset.sum_mul _ _ _
      _ ≤ ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ G ∈ Ebad),
            μ.real {G} * (((isolatedVerts G).card : ℝ) - EX) ^ 2 := Finset.sum_le_sum hsub
      _ ≤ ∑ G : SimpleGraph (Fin n),
            μ.real {G} * (((isolatedVerts G).card : ℝ) - EX) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun G ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)
      _ ≤ (n : ℝ) * (1 + d) := hvar
  have hden : 0 < (Real.exp (-d) / 4 * (n : ℝ)) ^ 2 := by positivity
  calc μ.real Ebad ≤ ((n : ℝ) * (1 + d)) / (Real.exp (-d) / 4 * (n : ℝ)) ^ 2 :=
        (le_div_iff₀ hden).mpr hmarkov
    _ = ((1 + d) / (Real.exp (-d) / 4) ^ 2) / n := by field_simp [hn0.ne']

/-- **Isolated-vertex / buffer size lower bound** (`arXiv:2610.25391v2`,
`prop:marginal-lower-bound`, Part 1): for any `d > 0` and cutoff `D`, with probability tending to
`1` as `n → ∞`, `G ~ G(n, d / n)` satisfies `|bufU G D| ≥ (exp (-d) / 2) * n`. -/
theorem buffered_isolated_card_lower_bound {D : ℕ} {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real
      {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
        (Real.exp (-d) / 2) * (n : ℝ) ≤ ((bufU G D).card : ℝ)}) atTop (𝓝 1) := by
  let c : ℝ := Real.exp (-d) / 2
  let C : ℝ := (1 + d) / (Real.exp (-d) / 4) ^ 2
  have ht_q1 : Tendsto (fun n : ℕ ↦ (1 - d / n) ^ (n - 1)) atTop (𝓝 (Real.exp (-d))) := by
    have ht_pow := Real.tendsto_one_add_div_pow_exp (-d)
    have ht_base : Tendsto (fun n : ℕ ↦ 1 + (-d) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at ht_base
    have ht_div := ht_pow.div ht_base one_ne_zero
    rw [div_one] at ht_div
    refine ht_div.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (d + 1)))] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hlt : d < n := by
      have hceil : d + 1 ≤ n :=
        (Nat.le_ceil (d + 1)).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
      linarith
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hne : 1 + (-d) / (n : ℝ) ≠ 0 := by
      have : d / n < 1 := (div_lt_one hn0).mpr hlt
      rw [neg_div]; linarith
    have hp : (1 + (-d) / (n : ℝ)) ^ n =
        (1 + (-d) / (n : ℝ)) ^ (n - 1) * (1 + (-d) / (n : ℝ)) := by
      nth_rw 2 [show n = (n - 1) + 1 by omega]; rw [pow_succ]
    dsimp only [Pi.div_apply]
    rw [show (1 : ℝ) - d / (n : ℝ) = 1 + (-d) / (n : ℝ) by ring, hp, mul_div_cancel_right₀ _ hne]
  have hbad_bound : ∀ᶠ n : ℕ in atTop,
      (G(Fin n, erEdgeProb d n)).real
        {G : SimpleGraph (Fin n) | ((isolatedVerts G).card : ℝ) < c * (n : ℝ)} ≤ C / (n : ℝ) := by
    have hq1_ev : ∀ᶠ n : ℕ in atTop, 3 / 4 * Real.exp (-d) ≤ (1 - d / n) ^ (n - 1) :=
      ht_q1 (Ici_mem_nhds (by linarith [Real.exp_pos (-d)] :
        3 / 4 * Real.exp (-d) < Real.exp (-d)))
    filter_upwards [hq1_ev, eventually_ge_atTop (max 2 (Nat.ceil d))] with n hq1_lb hn_d
    exact isolated_bad_prob_le hd
      ((Nat.le_ceil d).trans (by exact_mod_cast le_trans (le_max_right _ _) hn_d))
      (le_trans (le_max_left _ _) hn_d) hq1_lb
  have ht_zero : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht_bad : Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real
      {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
        c * (n : ℝ) ≤ ((bufU G D).card : ℝ)}ᶜ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_zero
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hbad_bound] with n hn
    refine (measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)).trans hn
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hG
    push Not at hG
    obtain ⟨inst, hlt⟩ := hG
    have hle : ((isolatedVerts G).card : ℝ) ≤ ((@bufU n G inst D).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (@isolatedVerts_subset_bufU n D G inst)
    exact lt_of_le_of_lt hle hlt
  refine (by simpa using tendsto_const_nhds.sub ht_bad : Tendsto (fun n : ℕ ↦ 1 -
    (G(Fin n, erEdgeProb d n)).real {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
      c * (n : ℝ) ≤ ((bufU G D).card : ℝ)}ᶜ) atTop (𝓝 1)).congr fun n ↦ ?_
  rw [probReal_compl_eq_one_sub ((Set.toFinite _).measurableSet)]; ring

/-- **Buffer size lower bound, extension, and marginal boundedness**
(`arXiv:2610.25391v2`, `prop:marginal-lower-bound`): combines the high-probability linear size
lower bound on `bufU G D`, coloring extension from `G[bufU G D]` to `G` under the
tree-or-unicyclic component condition on `G[bufS G D]`, and `q^{-(D + 1)}`-marginal boundedness of
`ν = marginalSpinDist μ (bufU G D)`. -/
theorem buffered_extension_and_marginal_lower_bound {D q : ℕ} {d : ℝ} (hd : 0 < d)
    (hq3 : 3 ≤ q) (hqD : D + 2 ≤ q) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real
      {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
        (Real.exp (-d) / 2) * (n : ℝ) ≤ ((bufU G D).card : ℝ)}) atTop (𝓝 1) ∧
    (∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ R : Finset (Fin n), IsInducedComponent G (bufS G D) R →
        ∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
          IsTreeOrUnicyclic (G.induce (R : Set (Fin n)))) →
      (∀ τ ∈ properListColorings (G.induce (bufU G D : Set (Fin n))) (fun _ ↦ Finset.univ),
        ∃ σ ∈ properListColorings G (fun _ ↦ (Finset.univ : Finset (Fin q))),
          ∀ u : bufU G D, σ u.1 = τ u) ∧
      IsMarginallyBounded
        (marginalSpinDist (uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q))))
          (bufU G D))
        (1 / (q : ℝ) ^ (D + 1))) :=
  ⟨buffered_isolated_card_lower_bound hd, fun {n} G _ hcomp ↦
    ⟨fun τ hτ ↦ exists_properListColoring_extend_bufU G hq3 (by omega) hcomp hτ,
      buffered_marginal_boundedness G hqD⟩⟩

end IsolatedLowerBound

/-! ### 2. Joint `(G, Z)` Probability Space and Conditional Seed Bound -/

section JointMeasure

/-- Product Bernoulli vertex-marking measure `Z ~ Ber(p)^{\otimes n}` on `Fin n → Bool`. -/
noncomputable def vertexMarkMeasure (n : ℕ) (p : unitInterval) : Measure (Fin n → Bool) :=
  Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p

lemma vertexMarkMeasure_def (n : ℕ) (p : unitInterval) :
    vertexMarkMeasure n p = Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p := rfl

instance instIsProbabilityMeasureVertexMarkMeasure (n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (vertexMarkMeasure n p) := by
  rw [vertexMarkMeasure_def]; infer_instance

/-- Joint probability measure of `G ~ G(Fin n, d / n)` and independent i.i.d. vertex marks
`Z ~ Ber(p)^{\otimes n}`. -/
noncomputable def bufferedJointMeasure (n : ℕ) (d : ℝ) (p : unitInterval) :
    Measure (SimpleGraph (Fin n) × (Fin n → Bool)) :=
  (G(Fin n, erEdgeProb d n)).prod (vertexMarkMeasure n p)

lemma bufferedJointMeasure_def (n : ℕ) (d : ℝ) (p : unitInterval) :
    bufferedJointMeasure n d p = (G(Fin n, erEdgeProb d n)).prod (vertexMarkMeasure n p) := rfl

instance instIsProbabilityMeasureBufferedJointMeasure (n : ℕ) (d : ℝ) (p : unitInterval) :
    IsProbabilityMeasure (bufferedJointMeasure n d p) := by
  rw [bufferedJointMeasure_def]; infer_instance

private lemma vertexMarkMeasure_real_subset (n : ℕ) (p : unitInterval) (C : Finset (Fin n)) :
    (vertexMarkMeasure n p).real {Z : Fin n → Bool | ∀ v ∈ C, Z v = true} = (p : ℝ) ^ C.card := by
  have heq : {Z : Fin n → Bool | ∀ v ∈ C, Z v = true} =
      (C : Set (Fin n)).pi (fun _ ↦ ({true} : Set Bool)) := by ext Z; simp
  rw [vertexMarkMeasure_def, measureReal_def, heq, Measure.pi_pi_finset]
  have h1 : ∀ v ∈ C, bernoulliMeasure true false p ({true} : Set Bool) =
      (unitInterval.toNNReal p : ℝ≥0∞) := fun _ _ ↦
    bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl
      (by simp : false ∉ ({true} : Set Bool))
  rw [Finset.prod_congr rfl h1, Finset.prod_const, ENNReal.toReal_pow]
  simp

private lemma add_pow_eq_sum_powerset {n : ℕ} (a b : ℝ) (B : Finset (Fin n)) :
    (a + b) ^ B.card = ∑ C ∈ B.powerset, a ^ C.card * b ^ (B \ C).card := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.card_insert_of_notMem hxs, pow_succ, ih, Finset.powerset_insert,
      Finset.sum_union (Finset.disjoint_left.mpr fun C hC1 hC2 ↦ by
        obtain ⟨C', _, rfl⟩ := Finset.mem_image.mp hC2
        exact hxs (Finset.mem_powerset.mp hC1 (Finset.mem_insert_self x C')))]
    have hleft : ∑ C ∈ s.powerset, a ^ C.card * b ^ (insert x s \ C).card =
        b * ∑ C ∈ s.powerset, a ^ C.card * b ^ (s \ C).card := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun C hC ↦ ?_
      have hxC : x ∉ C := fun h ↦ hxs (Finset.mem_powerset.mp hC h)
      rw [Finset.insert_sdiff_of_notMem _ hxC, Finset.card_insert_of_notMem
        (fun h ↦ hxs (Finset.mem_sdiff.mp h).1), pow_succ]; ring
    have hright : ∑ C ∈ s.powerset.image (insert x), a ^ C.card * b ^ (insert x s \ C).card =
        a * ∑ C ∈ s.powerset, a ^ C.card * b ^ (s \ C).card := by
      rw [Finset.sum_image (fun C₁ hC₁ C₂ hC₂ heq ↦ by
        have h1 : x ∉ C₁ := fun h ↦ hxs (Finset.mem_powerset.mp hC₁ h)
        have h2 : x ∉ C₂ := fun h ↦ hxs (Finset.mem_powerset.mp hC₂ h)
        rw [← Finset.erase_insert h1, heq, Finset.erase_insert h2]), Finset.mul_sum]
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      have hxC : x ∉ C := fun h ↦ hxs (Finset.mem_powerset.mp hC h)
      rw [Finset.card_insert_of_notMem hxC, show insert x s \ insert x C = s \ C by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (fun h ↦ h2 (Or.inl h)), fun h ↦ h2 (Or.inr h)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, fun h ↦ h.elim (fun h' ↦ hxs (h' ▸ h1)) h2⟩⟩,
        pow_succ]; ring
    rw [hleft, hright]; ring

/-- Conditional joint probability bound for `B ⊆ bufSeeds G D Z` and `F ≤ G` under
`bufferedJointMeasure`. -/
lemma joint_bufSeeds_bound {n D : ℕ} {d z : ℝ} (hd : 0 < d) (hdn : d ≤ n) (hz : 0 < z)
    (p : unitInterval) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (B : Finset (Fin n)) :
    (bufferedJointMeasure n d p).real
        {x : SimpleGraph (Fin n) × (Fin n → Bool) | B ⊆ bufSeeds x.1 D x.2 ∧ F ≤ x.1} ≤
      (d / n) ^ F.edgeFinset.card * Real.exp (2 * z * F.edgeFinset.card) *
        (Real.exp (-z * D + (d / 2) * (Real.exp (2 * z) - 1)) + (p : ℝ)) ^ B.card := by
  classical
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hd hdn
  let AG (C : Finset (Fin n)) : Set (SimpleGraph (Fin n)) :=
    {G : SimpleGraph (Fin n) | C ⊆ highDegVerts G D ∧ F ≤ G}
  let AZ (C : Finset (Fin n)) : Set (Fin n → Bool) :=
    {Z : Fin n → Bool | ∀ v ∈ B \ C, Z v = true}
  have hsub : {x : SimpleGraph (Fin n) × (Fin n → Bool) | B ⊆ bufSeeds x.1 D x.2 ∧ F ≤ x.1} ⊆
      ⋃ C ∈ B.powerset, AG C ×ˢ AZ C := by
    rintro ⟨G, Z⟩ ⟨hB, hFG⟩
    let C := B.filter (fun v ↦ Z v ≠ true)
    refine Set.mem_biUnion (Finset.mem_powerset.mpr (Finset.filter_subset (fun v ↦ Z v ≠ true) B))
      ⟨⟨fun v hv ↦ ?_, hFG⟩, fun v hv ↦ ?_⟩
    · have hvm := Finset.mem_filter.mp hv
      exact (mem_bufSeeds.mp (hB hvm.1)).resolve_right hvm.2
    · by_contra hnt; exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hv).1, hnt⟩)
  have hG_bound : ∀ C : Finset (Fin n), (G(Fin n, erEdgeProb d n)).real (AG C) ≤
      (d / n) ^ F.edgeFinset.card * Real.exp (2 * z * F.edgeFinset.card) *
        (Real.exp (-z * D + (d / 2) * (Real.exp (2 * z) - 1))) ^ C.card := fun C ↦ by
    have hmF : MeasurableSet {G : SimpleGraph (Fin n) | F ≤ G} := (Set.toFinite _).measurableSet
    have hFprob : (G(Fin n, erEdgeProb d n) {G | F ≤ G}).toReal =
        (d / n) ^ F.edgeFinset.card := by
      rw [← measureReal_def, binomialRandom_real_le (erEdgeProb d n) (Set.toFinite _),
        erEdgeProb_coe_eq_div hd.le hdn, F.edgeFinset_card, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq]
    have hAG_rw : AG C = {G : SimpleGraph (Fin n) | F ≤ G} ∩
        {G : SimpleGraph (Fin n) | C ⊆ highDegVerts G D} := by ext G; simp [AG, and_comm]
    have hcond : (G(Fin n, erEdgeProb d n)).real (AG C) = (d / n) ^ F.edgeFinset.card *
        ((G(Fin n, erEdgeProb d n))[|{G | F ≤ G}]).real {G | C ⊆ highDegVerts G D} := by
      simp_rw [measureReal_def]
      rw [hAG_rw, ProbabilityTheory.cond_apply hmF, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ← measureReal_def, hFprob]
      field_simp [pow_ne_zero _ (div_pos hd hn0).ne']
    rw [hcond, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (div_nonneg hd.le hn0.le) _)
    refine (cond_joint_highDegVerts_bound hd hdn hz F C).trans_eq ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hprod : ∀ C ∈ B.powerset, (bufferedJointMeasure n d p).real (AG C ×ˢ AZ C) ≤
      (d / n) ^ F.edgeFinset.card * Real.exp (2 * z * F.edgeFinset.card) *
        ((Real.exp (-z * D + (d / 2) * (Real.exp (2 * z) - 1))) ^ C.card *
          (p : ℝ) ^ (B \ C).card) := fun C _ ↦ by
    rw [bufferedJointMeasure_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def, vertexMarkMeasure_real_subset n p (B \ C), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hG_bound C) (pow_nonneg (p.2.1) _)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum hprod).trans_eq ?_
  rw [← Finset.mul_sum, add_pow_eq_sum_powerset]

end JointMeasure

/-! ### 3. Star-Contraction Lifting Certificates -/

section StarContraction

private lemma isTree_exists_leaf {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hV : 2 ≤ Fintype.card V) :
    ∃ u : V, (T.neighborSet u).ncard = 1 := by
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_contra! h
  have hge : ∀ v : V, 1 ≤ (T.neighborSet v).ncard - 1 := fun v ↦ by
    have hp := hT.pos_ncard_neighborSet v
    have hne := h v
    omega
  have hsum : Fintype.card V ≤ ∑ v : V, ((T.neighborSet v).ncard - 1) :=
    (by simp : Fintype.card V = ∑ _v : V, 1).trans_le (Finset.sum_le_sum fun v _ ↦ hge v)
  rw [hT.sum_ncard_neighborSet_sub_one] at hsum; omega

private lemma isTree_of_iso {α β : Type*} [Finite α] [Finite β] {G₁ : SimpleGraph α}
    {G₂ : SimpleGraph β} (φ : G₁ ≃g G₂) (h₁ : G₁.IsTree) : G₂.IsTree := by
  classical
  have _ := Fintype.ofFinite α
  have _ := Fintype.ofFinite β
  rw [isTree_iff_connected_and_card] at h₁ ⊢
  refine ⟨(φ.connected_iff).mp h₁.1, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G₂.edgeFinset_card,
    ← φ.card_edgeFinset_eq, ← Fintype.card_congr φ.toEquiv]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G₁.edgeFinset_card] at h₁
  exact h₁.2

private lemma isTree_exists_induced_subtree :
    ∀ (m : ℕ) {V : Type*} [Fintype V] (T : SimpleGraph V),
      T.IsTree → ∀ {j : ℕ}, 1 ≤ j → j + m = Fintype.card V →
      ∃ B : Finset V, B.card = j ∧ (T.induce (B : Set V)).IsTree
  | 0, V, _, T, hT, j, _, hj => by
    classical
    refine ⟨Finset.univ, by simpa using hj.symm, ?_⟩
    exact isTree_of_iso (G₁ := T)
      { toFun := fun x ↦ ⟨x, Finset.mem_univ x⟩, invFun := fun y ↦ y.1
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := Iff.rfl } hT
  | m + 1, V, _, T, hT, j, hj1, hjm => by
    classical
    have hV2 : 2 ≤ Fintype.card V := by omega
    obtain ⟨u, hu⟩ := isTree_exists_leaf hT hV2
    let T' : SimpleGraph {x : V // x ≠ u} := T.induce {u}ᶜ
    have hT' : T'.IsTree := hT.induce_compl_singleton_of_ncard_neighborSet_eq_one hu
    let _ : Unique {x : V // x = u} := { default := ⟨u, rfl⟩, uniq := fun ⟨_, h⟩ ↦ Subtype.ext h }
    have hcard' : j + m = Fintype.card {x : V // x ≠ u} := by
      have hsub := Fintype.card_subtype_compl (fun x : V ↦ x = u)
      rw [@Fintype.card_unique {x : V // x = u} _ _] at hsub
      change Fintype.card {x : V // x ≠ u} = Fintype.card V - 1 at hsub
      omega
    obtain ⟨B', hB'card, hB'T⟩ := isTree_exists_induced_subtree m T' hT' hj1 hcard'
    let B : Finset V := B'.map ⟨Subtype.val, Subtype.val_injective⟩
    refine ⟨B, (Finset.card_map _).trans hB'card,
      isTree_of_iso (G₁ := T'.induce (B' : Set _)) ?_ hB'T⟩
    exact
      { toFun := fun x ↦ ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨⟨y.1, by
          obtain ⟨z, _, hzy⟩ := Finset.mem_map.mp y.2; exact hzy ▸ z.2⟩, by
          obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp y.2
          exact (Subtype.ext (by simpa using hzy) : z = ⟨y.1, _⟩) ▸ hz⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := Iff.rfl }

/-- Star-contraction lifting certificates for a component `R` of `G[N_G[A]]`:
(1) lifted subtree witnesses on `k ≤ 3j` vertices with `j` seeds, (2) a connected tree `F` whose
degree sum bounds `|R| - |A ∩ R|`, and (3) a two-surplus witness on `k ≤ 3j + 2` vertices with
`j` seeds when `|R| < |E(G[R])|`. -/
lemma star_contraction_certificates {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A R : Finset (Fin n)) (hR : IsInducedComponent G (closedNeighborFinset G A) R) :
    (∀ {j : ℕ}, 1 ≤ j → j ≤ (A ∩ R).card →
      ∃ (k : ℕ) (W : Finset (Fin n)) (F : SimpleGraph (W : Set (Fin n))) (B : Finset (Fin n)),
        j ≤ k ∧ k ≤ 3 * j ∧ W.card = k ∧ F.IsTree ∧
        F.map (Function.Embedding.subtype (· ∈ W)) ≤ G ∧ B ⊆ W ∧ B.card = j ∧ B ⊆ A) ∧
    (∃ (W : Finset (Fin n)) (F : SimpleGraph (W : Set (Fin n))),
      W.Nonempty ∧ W.card ≤ 3 * (A ∩ R).card ∧ F.IsTree ∧
      F.map (Function.Embedding.subtype (· ∈ W)) ≤ G ∧
      R.card ≤ (A ∩ R).card + ∑ v ∈ W, G.degree v) ∧
    (R.card < (G.induce (R : Set (Fin n))).edgeFinset.card →
      ∃ (j k : ℕ) (W : Finset (Fin n)) (F : SimpleGraph (W : Set (Fin n)))
        (e₁ e₂ : Sym2 (W : Set (Fin n))) (B : Finset (Fin n)),
        1 ≤ j ∧ max 3 j ≤ k ∧ k ≤ 3 * j + 2 ∧ W.card = k ∧ F.IsTree ∧
        ¬ e₁.IsDiag ∧ ¬ e₂.IsDiag ∧ e₁ ≠ e₂ ∧ e₁ ∉ F.edgeSet ∧ e₂ ∉ F.edgeSet ∧
        (F ⊔ SimpleGraph.fromEdgeSet ({e₁, e₂} : Set (Sym2 (W : Set (Fin n))))).map
          (Function.Embedding.subtype (· ∈ W)) ≤ G ∧ B ⊆ W ∧ B.card = j ∧ B ⊆ A) := by
  classical
  let S_R : Finset (Fin n) := A ∩ R
  have hSR_R : S_R ⊆ R := Finset.inter_subset_right
  have hSR_A : S_R ⊆ A := Finset.inter_subset_left
  have howner_ex : ∀ x : R, ∃ s : S_R,
      (x.1 ∈ S_R ∧ s.1 = x.1) ∨ (x.1 ∉ S_R ∧ G.Adj x.1 s.1) := fun x ↦ by
    by_cases hx : x.1 ∈ S_R
    · exact ⟨⟨x.1, hx⟩, Or.inl ⟨hx, rfl⟩⟩
    · rcases mem_closedNeighborFinset.mp (hR.1 x.2) with hxA | ⟨w, hwA, hadj⟩
      · exact absurd (Finset.mem_inter.mpr ⟨hxA, x.2⟩) hx
      · have hwR : w ∈ R :=
          hR.2.2.2 x.1 x.2 w (mem_closedNeighborFinset.mpr (Or.inl hwA)) hadj.symm
        exact ⟨⟨w, Finset.mem_inter.mpr ⟨hwA, hwR⟩⟩, Or.inr ⟨hx, hadj.symm⟩⟩
  choose owner howner using howner_ex
  have howner_self : ∀ s : S_R, owner ⟨s.1, hSR_R s.2⟩ = s := fun s ↦ by
    rcases howner ⟨s.1, hSR_R s.2⟩ with ⟨_, heq⟩ | ⟨hnot, _⟩
    · exact Subtype.ext heq
    · exact absurd s.2 hnot
  have howner_adj : ∀ {x : R}, x.1 ∉ S_R → G.Adj x.1 (owner x).1 := fun {x} hx ↦
    (howner x).elim (fun h ↦ absurd h.1 hx) (·.2)
  have hSR_ne : S_R.Nonempty := by
    obtain ⟨r, hr⟩ := hR.2.1; exact ⟨(owner ⟨r, hr⟩).1, (owner ⟨r, hr⟩).2⟩
  let _ : Nonempty S_R := ⟨⟨hSR_ne.choose, hSR_ne.choose_spec⟩⟩
  let Q : SimpleGraph S_R :=
    { Adj := fun s₁ s₂ ↦ s₁ ≠ s₂ ∧ ∃ x y : R, owner x = s₁ ∧ owner y = s₂ ∧ G.Adj x.1 y.1
      symm := ⟨fun _ _ ⟨hne, x, y, hx, hy, hadj⟩ ↦ ⟨hne.symm, y, x, hy, hx, hadj.symm⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  have hQ_conn : Q.Connected := by
    refine Connected.mk fun s₁ s₂ ↦ ?_
    obtain ⟨w⟩ := hR.2.2.1 ⟨s₁.1, hSR_R s₁.2⟩ ⟨s₂.1, hSR_R s₂.2⟩
    have hwalk : ∀ {a b : R}, (G.induce (R : Set (Fin n))).Walk a b →
        Q.Reachable (owner a) (owner b) := fun {a b} p ↦ by
      induction p with
      | nil => exact Reachable.refl _
      | @cons u v _ huv _ ih =>
        by_cases heq : owner u = owner v
        · exact heq ▸ ih
        · exact (SimpleGraph.Adj.reachable (G := Q) ⟨heq, u, v, rfl, rfl, huv⟩).trans ih
    simpa [howner_self s₁, howner_self s₂] using hwalk w
  obtain ⟨T_Q, hTQ_le, hTQ⟩ := hQ_conn.exists_isTree_le
  have hex_cross : ∀ e ∈ T_Q.edgeFinset, ∃ x y : R, G.Adj x.1 y.1 ∧ s(owner x, owner y) = e := by
    intro e he; induction e using Sym2.ind with | _ s₁ s₂ =>
      obtain ⟨_, x, y, hx, hy, hadj⟩ := hTQ_le (mem_edgeFinset.mp he)
      exact ⟨x, y, hadj, by rw [hx, hy]⟩
  choose x_e y_e hxy_adj hxy_owner using hex_cross
  let inFullTree : Sym2 (Fin n) → Prop := fun eG ↦
    (∃ w : R, w.1 ∉ S_R ∧ eG = s(w.1, (owner w).1)) ∨
    (∃ (e : Sym2 S_R) (he : e ∈ T_Q.edgeFinset), eG = s((x_e e he).1, (y_e e he).1))
  let liftSubtree :
      ∀ (B : Finset S_R), B.Nonempty → (T_Q.induce (B : Set S_R)).IsTree →
      ∀ (U_ex : Finset (Fin n)) (hUR : U_ex ⊆ R),
        (∀ u (hu : u ∈ U_ex), owner ⟨u, hUR hu⟩ ∈ B) →
      ∃ (W : Finset (Fin n)) (F : SimpleGraph (W : Set (Fin n))),
        B.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ W ∧ W ⊆ R ∧ U_ex ⊆ W ∧
        W.card ≤ 3 * B.card - 2 + U_ex.card ∧ F.IsTree ∧
        F.map (Function.Embedding.subtype (· ∈ W)) ≤ G ∧
        (∀ eG ∈ (F.map (Function.Embedding.subtype (· ∈ W))).edgeSet, inFullTree eG) ∧
        (B = Finset.univ → ∀ a b : ↥W, a ≠ b → inFullTree s(a.1, b.1) → F.Adj a b) := by
    intro B hBne hBT U_ex hUR hUB
    let B_V : Finset (Fin n) := B.map ⟨Subtype.val, Subtype.val_injective⟩
    let E_B : Finset (Sym2 S_R) := (T_Q.induce (B : Set S_R)).edgeFinset.map
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
    have hEB : ∀ {e}, e ∈ E_B → e ∈ T_Q.edgeFinset := by
      intro e he; obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
      induction e' using Sym2.ind with | _ b₁ b₂ =>
        rw [mem_edgeFinset] at he' ⊢; exact he'
    let crossPair : Sym2 S_R → Finset (Fin n) := fun e ↦
      if he : e ∈ T_Q.edgeFinset then {(x_e e he).1, (y_e e he).1} else ∅
    let W : Finset (Fin n) := B_V ∪ E_B.biUnion crossPair ∪ U_ex
    have hBVW : B_V ⊆ W := Finset.subset_union_left.trans Finset.subset_union_left
    have hUW : U_ex ⊆ W := Finset.subset_union_right
    have hWR : W ⊆ R := by
      intro w hw
      rcases Finset.mem_union.mp hw with h1 | hU
      · rcases Finset.mem_union.mp h1 with hB | hE
        · obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hB; exact hSR_R s.2
        · obtain ⟨e, he, hwcp⟩ := Finset.mem_biUnion.mp hE
          dsimp only [crossPair] at hwcp
          rw [dite_eq_left_of_eq_true (eq_true (hEB he))] at hwcp
          rcases Finset.mem_insert.mp hwcp with rfl | h2
          · exact (x_e e (hEB he)).2
          · rw [Finset.mem_singleton.mp h2]; exact (y_e e (hEB he)).2
      · exact hUR hU
    have hW_own : ∀ {w} (hw : w ∈ W), owner ⟨w, hWR hw⟩ ∈ B := fun {w} hw ↦ by
      rcases Finset.mem_union.mp hw with h1 | hU
      · rcases Finset.mem_union.mp h1 with hB | hE
        · obtain ⟨s, hsB, hsw⟩ := Finset.mem_map.mp hB
          have : (⟨w, hWR hw⟩ : R) = ⟨s.1, hSR_R s.2⟩ := Subtype.ext hsw.symm
          rw [this, howner_self]; exact hsB
        · obtain ⟨e, he, hwcp⟩ := Finset.mem_biUnion.mp hE
          dsimp only [crossPair] at hwcp
          rw [dite_eq_left_of_eq_true (eq_true (hEB he))] at hwcp
          obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he
          induction e' using Sym2.ind with | _ b₁ b₂ =>
            have hsym := hxy_owner (Sym2.map Subtype.val s(b₁, b₂)) (hEB he)
            rcases Finset.mem_insert.mp hwcp with hwx | hwy
            · have : (⟨w, hWR hw⟩ : R) = x_e _ (hEB he) := Subtype.ext hwx
              rw [this]
              have hmem : owner (x_e _ (hEB he)) ∈ s(b₁.1, b₂.1) := by
                have h1 : s(owner (x_e _ (hEB he)), owner (y_e _ (hEB he))) = s(b₁.1, b₂.1) :=
                  hsym
                rw [← h1]; exact Sym2.mem_mk_left _ _
              rcases Sym2.mem_iff.mp hmem with h | h <;> [exact h ▸ b₁.2; exact h ▸ b₂.2]
            · have : (⟨w, hWR hw⟩ : R) = y_e _ (hEB he) := Subtype.ext (Finset.mem_singleton.mp hwy)
              rw [this]
              have hmem : owner (y_e _ (hEB he)) ∈ s(b₁.1, b₂.1) := by
                have h1 : s(owner (x_e _ (hEB he)), owner (y_e _ (hEB he))) = s(b₁.1, b₂.1) :=
                  hsym
                rw [← h1]; exact Sym2.mem_mk_right _ _
              rcases Sym2.mem_iff.mp hmem with h | h <;> [exact h ▸ b₁.2; exact h ▸ b₂.2]
      · exact hUB _ hU
    have hW_mem_BV : ∀ {w} (hw : w ∈ W), w ∈ S_R → w ∈ B_V := fun {w} hw hwSR ↦ by
      refine Finset.mem_map.mpr ⟨owner ⟨w, hWR hw⟩, hW_own hw, ?_⟩
      rcases howner ⟨w, hWR hw⟩ with ⟨_, heq⟩ | ⟨hnot, _⟩
      · exact heq
      · exact absurd hwSR hnot
    have hBV_sub_SR : ∀ {w}, w ∈ B_V → w ∈ S_R := fun hw ↦ by
      obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hw; exact s.2
    have hw_diff_iff : ∀ {w}, w ∈ W \ B_V ↔ w ∈ W ∧ w ∉ S_R := fun {w} ↦
      ⟨fun hw ↦ ⟨(Finset.mem_sdiff.mp hw).1, fun hSR ↦
        (Finset.mem_sdiff.mp hw).2 (hW_mem_BV (Finset.mem_sdiff.mp hw).1 hSR)⟩,
       fun ⟨hwW, hwSR⟩ ↦ Finset.mem_sdiff.mpr ⟨hwW, fun hBV ↦ hwSR (hBV_sub_SR hBV)⟩⟩
    have hW_ownW : ∀ {w} (hw : w ∈ W), (owner ⟨w, hWR hw⟩).1 ∈ W := fun {w} hw ↦
      hBVW (Finset.mem_map.mpr ⟨owner ⟨w, hWR hw⟩, hW_own hw, rfl⟩)
    have hxW : ∀ {e} (he : e ∈ E_B), (x_e e (hEB he)).1 ∈ W := fun {e} he ↦
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, by
        dsimp only [crossPair]; rw [dite_eq_left_of_eq_true (eq_true (hEB he))]
        exact Finset.mem_insert_self _ _⟩))
    have hyW : ∀ {e} (he : e ∈ E_B), (y_e e (hEB he)).1 ∈ W := fun {e} he ↦
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, by
        dsimp only [crossPair]; rw [dite_eq_left_of_eq_true (eq_true (hEB he))]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
    have hBV_card : B_V.card = B.card := Finset.card_map _
    have hEB_card : E_B.card = B.card - 1 := by
      rw [Finset.card_map]
      have ht := hBT.card_edgeFinset
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset] at ht
      omega
    have hW_card : W.card ≤ 3 * B.card - 2 + U_ex.card := by
      have hcp_le : ∀ e ∈ E_B, (crossPair e).card ≤ 2 := fun e he ↦ by
        dsimp only [crossPair]; rw [dite_eq_left_of_eq_true (eq_true (hEB he))]
        exact (Finset.card_insert_le _ _).trans (by simp)
      have hbi : (E_B.biUnion crossPair).card ≤ 2 * (B.card - 1) :=
        Finset.card_biUnion_le.trans ((Finset.sum_le_sum hcp_le).trans_eq
          (by rw [Finset.sum_const, smul_eq_mul, hEB_card]; ring))
      have hu1 := Finset.card_union_le (B_V ∪ E_B.biUnion crossPair) U_ex
      have hu2 := Finset.card_union_le B_V (E_B.biUnion crossPair)
      have hB1 : 1 ≤ B.card := Finset.card_pos.mpr hBne
      have hBm : B.card = (B.card - 1) + 1 := (Nat.sub_add_cancel hB1).symm
      have hWle : W.card ≤ B_V.card + (E_B.biUnion crossPair).card + U_ex.card := by
        dsimp only [W]; exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right hu2 _)
      rw [hBV_card] at hWle
      calc W.card ≤ B.card + (E_B.biUnion crossPair).card + U_ex.card := hWle
        _ ≤ B.card + 2 * (B.card - 1) + U_ex.card := by omega
        _ = 3 * B.card - 2 + U_ex.card := by rw [hBm]; omega
    let F : SimpleGraph (W : Set (Fin n)) :=
      { Adj := fun a b ↦ a ≠ b ∧
          (((a.1 ∉ S_R ∧ b.1 = (owner ⟨a.1, hWR a.2⟩).1) ∨
            (b.1 ∉ S_R ∧ a.1 = (owner ⟨b.1, hWR b.2⟩).1)) ∨
           ∃ (e : Sym2 S_R) (_ : e ∈ E_B),
            s(a.1, b.1) = s((x_e e (hEB ‹_›)).1, (y_e e (hEB ‹_›)).1))
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.imp Or.symm fun ⟨e, he, hs⟩ ↦
          ⟨e, he, Sym2.eq_swap.trans hs⟩⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
    let starArms : Finset (Sym2 (W : Set (Fin n))) :=
      (W \ B_V).attach.image fun w ↦
        s(⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩,
          ⟨(owner ⟨w.1, hWR (Finset.mem_sdiff.mp w.2).1⟩).1,
            hW_ownW (Finset.mem_sdiff.mp w.2).1⟩)
    let crossEdges : Finset (Sym2 (W : Set (Fin n))) :=
      E_B.attach.image fun e ↦
        s(⟨(x_e e.1 (hEB e.2)).1, hxW e.2⟩, ⟨(y_e e.1 (hEB e.2)).1, hyW e.2⟩)
    let ownW : ↥W → S_R := fun v ↦ owner ⟨v.1, hWR v.2⟩
    have hF_edges : F.edgeFinset = starArms ∪ crossEdges := by
      ext eW; induction eW using Sym2.ind with | _ a b =>
        rw [mem_edgeFinset, mem_edgeSet, Finset.mem_union]
        constructor
        · rintro ⟨hne, (⟨ha, hba⟩ | ⟨hb, hab⟩) | ⟨e, he, hs⟩⟩
          · left; refine Finset.mem_image.mpr ⟨⟨a.1, hw_diff_iff.mpr ⟨a.2, ha⟩⟩,
              Finset.mem_attach _ _, ?_⟩
            congr 1; exact Subtype.ext (by simp [hba])
          · left; refine Finset.mem_image.mpr ⟨⟨b.1, hw_diff_iff.mpr ⟨b.2, hb⟩⟩,
              Finset.mem_attach _ _, ?_⟩
            rw [Sym2.eq_swap]; congr 1; exact Subtype.ext (by simp [hab])
          · right; refine Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_attach _ _, ?_⟩
            exact Sym2.map.injective Subtype.val_injective (by simpa using hs.symm)
        · rintro (hsa | hce)
          · obtain ⟨w, _, hwe⟩ := Finset.mem_image.mp hsa
            have hwW := (Finset.mem_sdiff.mp w.2).1
            have hwSR := (hw_diff_iff.mp w.2).2
            have hne_val : w.1 ≠ (owner ⟨w.1, hWR hwW⟩).1 :=
              fun heq ↦ hwSR (heq ▸ (owner ⟨w.1, hWR hwW⟩).2)
            rcases Sym2.eq_iff.mp hwe with ⟨hwa, hwb⟩ | ⟨hwb, hwa⟩
            · have ha1 : a.1 = w.1 := congrArg Subtype.val hwa.symm
              have hb1 : b.1 = (owner ⟨w.1, hWR hwW⟩).1 := congrArg Subtype.val hwb.symm
              refine ⟨fun h ↦ hne_val ?_, Or.inl (Or.inl ⟨?_, ?_⟩)⟩
              · exact ha1.symm.trans ((congrArg Subtype.val h).trans hb1)
              · rwa [ha1]
              · rw [hb1]; exact congrArg (fun x ↦ (owner x).1) (Subtype.ext ha1.symm)
            · have hb1 : b.1 = w.1 := congrArg Subtype.val hwb.symm
              have ha1 : a.1 = (owner ⟨w.1, hWR hwW⟩).1 := congrArg Subtype.val hwa.symm
              refine ⟨fun h ↦ hne_val ?_, Or.inl (Or.inr ⟨?_, ?_⟩)⟩
              · exact hb1.symm.trans ((congrArg Subtype.val h).symm.trans ha1)
              · rwa [hb1]
              · rw [ha1]; exact congrArg (fun x ↦ (owner x).1) (Subtype.ext hb1.symm)
          · obtain ⟨e, _, hee⟩ := Finset.mem_image.mp hce
            have hs_val : s(a.1, b.1) = s((x_e e.1 (hEB e.2)).1, (y_e e.1 (hEB e.2)).1) := by
              simpa using congrArg (Sym2.map Subtype.val) hee.symm
            have hne_e : (x_e e.1 (hEB e.2)).1 ≠ (y_e e.1 (hEB e.2)).1 :=
              (hxy_adj e.1 (hEB e.2)).ne
            have hne_ab : a ≠ b := fun h ↦ by
              subst h
              rcases Sym2.eq_iff.mp hs_val with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                exact hne_e (by first | exact h1.symm.trans h2 | exact h2.symm.trans h1)
            exact ⟨hne_ab, Or.inr ⟨e.1, e.2, hs_val⟩⟩
    have hmap_sa : ∀ eW ∈ starArms, (Sym2.map ownW eW).IsDiag := fun eW heW ↦ by
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp heW
      dsimp only [ownW]; rw [Sym2.map_mk, howner_self]; exact Sym2.mk_isDiag_iff.mpr rfl
    have hdisj_sc : Disjoint starArms crossEdges := Finset.disjoint_left.mpr fun eW hsa hce ↦ by
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hce
      have hd1 := hmap_sa _ hsa
      dsimp only [ownW] at hd1
      rw [Sym2.map_mk, hxy_owner e.1 (hEB e.2)] at hd1
      exact T_Q.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hEB e.2)) hd1
    have hcard_sa : starArms.card = (W \ B_V).card := by
      rw [← Finset.card_attach (s := W \ B_V)]
      refine Finset.card_image_of_injective _ fun w₁ w₂ heq ↦ ?_
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Subtype.ext (congrArg (Subtype.val : ↥W → Fin n) h1)
      · have hSR : w₁.1 ∈ S_R :=
          (congrArg (Subtype.val : ↥W → Fin n) h1).symm ▸ (owner _).2
        exact absurd hSR (hw_diff_iff.mp w₁.2).2
    have hcard_ce : crossEdges.card = E_B.card := by
      rw [← Finset.card_attach (s := E_B)]
      refine Finset.card_image_of_injective _ fun e₁ e₂ heq ↦ Subtype.ext ?_
      have h := congrArg (Sym2.map ownW) heq
      dsimp only [ownW] at h
      rwa [Sym2.map_mk, Sym2.map_mk, hxy_owner e₁.1 (hEB e₁.2), hxy_owner e₂.1 (hEB e₂.2)] at h
    have hF_card : F.edgeFinset.card + 1 = Fintype.card ↥W := by
      have hsdiff := Finset.card_sdiff_add_card_eq_card hBVW
      rw [hF_edges, Finset.card_union_of_disjoint hdisj_sc, hcard_sa, hcard_ce, hEB_card,
        hBV_card] at *
      have hB1 : 1 ≤ B.card := Finset.card_pos.mpr hBne
      rw [Fintype.card_coe]; omega
    have hW_ne : Nonempty ↥W := by
      obtain ⟨s, hs⟩ := hBne
      exact ⟨⟨s.1, hBVW (Finset.mem_map.mpr ⟨s, hs, rfl⟩)⟩⟩
    have hreach_own : ∀ w : ↥W, F.Reachable w ⟨(ownW w).1, hW_ownW w.2⟩ := fun w ↦ by
      by_cases hwSR : w.1 ∈ S_R
      · have heq : (⟨(ownW w).1, hW_ownW w.2⟩ : ↥W) = w := Subtype.ext (by
          dsimp only [ownW]
          have hs : owner ⟨w.1, hWR w.2⟩ = ⟨w.1, hwSR⟩ := howner_self ⟨w.1, hwSR⟩
          exact congrArg Subtype.val hs)
        rw [heq]
      · have hne : w ≠ ⟨(ownW w).1, hW_ownW w.2⟩ :=
          fun h ↦ hwSR (congrArg Subtype.val h ▸ (ownW w).2)
        exact SimpleGraph.Adj.reachable ⟨hne, Or.inl (Or.inl ⟨hwSR, rfl⟩)⟩
    have hB_reach : ∀ b₁ b₂ : ↥(B : Set S_R),
        F.Reachable ⟨b₁.1.1, hBVW (Finset.mem_map.mpr ⟨b₁.1, b₁.2, rfl⟩)⟩
          ⟨b₂.1.1, hBVW (Finset.mem_map.mpr ⟨b₂.1, b₂.2, rfl⟩)⟩ := fun b₁ b₂ ↦ by
      obtain ⟨p⟩ := hBT.connected b₁ b₂
      induction p with
      | nil => exact Reachable.refl _
      | @cons u v _ huv _ ih =>
        refine Reachable.trans ?_ ih
        let e : Sym2 S_R := s(u.1, v.1)
        have heEB : e ∈ E_B := Finset.mem_map.mpr ⟨s(u, v), mem_edgeFinset.mpr huv, rfl⟩
        let x : ↥W := ⟨(x_e e (hEB heEB)).1, hxW heEB⟩
        let y : ↥W := ⟨(y_e e (hEB heEB)).1, hyW heEB⟩
        have hadj_xy : F.Adj x y := F.mem_edgeSet.mp (mem_edgeFinset.mp
          (hF_edges ▸ Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨⟨e, heEB⟩, Finset.mem_attach _ _, rfl⟩)))
        have hown_xy : s(ownW x, ownW y) = s(u.1, v.1) := by
          dsimp only [ownW, x, y]; exact hxy_owner e (hEB heEB)
        have hown_eq : ∀ {w : ↥W} {b : ↥(B : Set S_R)}, ownW w = b.1 →
            F.Reachable ⟨b.1.1, hBVW (Finset.mem_map.mpr ⟨b.1, b.2, rfl⟩)⟩ w := fun {w} {b} hwb ↦ by
          have hsub : (⟨(ownW w).1, hW_ownW w.2⟩ : ↥W) =
              ⟨b.1.1, hBVW (Finset.mem_map.mpr ⟨b.1, b.2, rfl⟩)⟩ :=
            Subtype.ext (congrArg (fun s : S_R ↦ s.1) hwb)
          exact hsub ▸ (hreach_own w).symm
        rcases Sym2.eq_iff.mp hown_xy with ⟨hx_u, hy_v⟩ | ⟨hx_v, hy_u⟩
        · exact (hown_eq hx_u).trans (hadj_xy.reachable.trans (hown_eq hy_v).symm)
        · exact (hown_eq hy_u).trans (hadj_xy.symm.reachable.trans (hown_eq hx_v).symm)
    have hF_conn : F.Connected := Connected.mk fun a b ↦
      (hreach_own a).trans ((hB_reach ⟨ownW a, hW_own a.2⟩ ⟨ownW b, hW_own b.2⟩).trans
        (hreach_own b).symm)
    have hF_tree : F.IsTree := isTree_iff_connected_and_card.mpr ⟨hF_conn, by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← F.edgeFinset_card]; exact hF_card⟩
    have hFG : F.map (Function.Embedding.subtype (· ∈ W)) ≤ G := by
      intro u v huv
      rw [map_adj] at huv
      obtain ⟨a, b, ⟨_, (⟨ha, hba⟩ | ⟨hb, hab⟩) | ⟨e, he, hs⟩⟩, ha', hb'⟩ := huv
      · change a.1 = u at ha'; change b.1 = v at hb'
        rw [← ha', ← hb', hba]; exact howner_adj (x := ⟨a.1, hWR a.2⟩) ha
      · change a.1 = u at ha'; change b.1 = v at hb'
        rw [← ha', ← hb', hab]; exact (howner_adj (x := ⟨b.1, hWR b.2⟩) hb).symm
      · change a.1 = u at ha'; change b.1 = v at hb'
        rcases Sym2.eq_iff.mp hs with ⟨hau, hbv⟩ | ⟨hav, hbu⟩
        · rw [← ha', ← hb', hau, hbv]; exact hxy_adj e (hEB he)
        · rw [← ha', ← hb', hav, hbu]; exact (hxy_adj e (hEB he)).symm
    have hF_inFull : ∀ eG ∈ (F.map (Function.Embedding.subtype (· ∈ W))).edgeSet,
        inFullTree eG := by
      intro eG heG
      induction eG using Sym2.ind with | _ u v =>
        rw [mem_edgeSet, map_adj] at heG
        obtain ⟨a, b, ⟨_, (⟨ha, hba⟩ | ⟨hb, hab⟩) | ⟨e, he, hs⟩⟩, ha', hb'⟩ := heG
        · change a.1 = u at ha'; change b.1 = v at hb'
          exact Or.inl ⟨⟨a.1, hWR a.2⟩, ha, by rw [← ha', ← hb', hba]⟩
        · change a.1 = u at ha'; change b.1 = v at hb'
          exact Or.inl ⟨⟨b.1, hWR b.2⟩, hb, by rw [← ha', ← hb', Sym2.eq_swap, hab]⟩
        · change a.1 = u at ha'; change b.1 = v at hb'
          exact Or.inr ⟨e, hEB he, by rw [← ha', ← hb', hs]⟩
    have hfull : B = Finset.univ → ∀ a b : ↥W, a ≠ b → inFullTree s(a.1, b.1) → F.Adj a b := by
      intro hBuniv a b hne hift
      refine ⟨hne, ?_⟩
      rcases hift with ⟨w, hwSR, hs⟩ | ⟨e, he, hs⟩
      · left; rcases Sym2.eq_iff.mp hs with ⟨haw, hbw⟩ | ⟨hbw, haw⟩
        · left
          have haSR : a.1 ∉ S_R := haw.symm ▸ hwSR
          have hw_eq : (⟨a.1, hWR a.2⟩ : R) = w := Subtype.ext haw
          refine ⟨haSR, ?_⟩; rw [hbw, hw_eq]
        · right
          have hbSR : b.1 ∉ S_R := haw.symm ▸ hwSR
          have hw_eq : (⟨b.1, hWR b.2⟩ : R) = w := Subtype.ext haw
          refine ⟨hbSR, ?_⟩; rw [hbw, hw_eq]
      · right
        have heEB : e ∈ E_B := by
          induction e using Sym2.ind with | _ s₁ s₂ =>
            have heTQ : T_Q.Adj s₁ s₂ := T_Q.mem_edgeSet.mp (mem_edgeFinset.mp he)
            refine Finset.mem_map.mpr ⟨s(⟨s₁, hBuniv ▸ Finset.mem_univ _⟩,
              ⟨s₂, hBuniv ▸ Finset.mem_univ _⟩), mem_edgeFinset.mpr heTQ, rfl⟩
        exact ⟨e, heEB, hs⟩
    exact ⟨W, F, hBVW, hWR, hUW, hW_card, hF_tree, hFG, hF_inFull, hfull⟩
  refine ⟨?_, ?_, ?_⟩
  · intro j hj1 hjSR
    obtain ⟨B, hBcard, hBT⟩ := isTree_exists_induced_subtree (Fintype.card S_R - j) T_Q hTQ hj1
      (by rw [Fintype.card_coe]; dsimp only [S_R]; omega)
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨W, F, hBVW, _, _, hW_card, hF_tree, hFG, _, _⟩ :=
      liftSubtree B hBne hBT ∅ (Finset.empty_subset _)
        (fun _ hu ↦ absurd hu (Finset.notMem_empty _))
    refine ⟨W.card, W, F, B.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_, rfl, hF_tree, hFG,
      hBVW, (Finset.card_map _).trans hBcard, fun x hx ↦ ?_⟩
    · calc j = (B.map ⟨Subtype.val, Subtype.val_injective⟩).card :=
          ((Finset.card_map _).trans hBcard).symm
        _ ≤ W.card := Finset.card_le_card hBVW
    · rw [Finset.card_empty, add_zero, hBcard] at hW_card; omega
    · obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hx; exact hSR_A s.2
  · have hBuniv_ne : (Finset.univ : Finset S_R).Nonempty := Finset.univ_nonempty
    have hBuniv_T : (T_Q.induce ((Finset.univ : Finset S_R) : Set S_R)).IsTree :=
      isTree_of_iso (G₁ := T_Q)
        ({ toFun := fun s ↦ ⟨s, Finset.mem_univ s⟩, invFun := fun s ↦ s.1
           left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Subtype.ext rfl
           map_rel_iff' := Iff.rfl } :
          T_Q ≃g T_Q.induce ((Finset.univ : Finset S_R) : Set S_R)) hTQ
    obtain ⟨W, F, hBVW, _, _, hW_card, hF_tree, hFG, _, _⟩ :=
      liftSubtree Finset.univ hBuniv_ne hBuniv_T ∅ (Finset.empty_subset _)
        (fun _ hu ↦ absurd hu (Finset.notMem_empty _))
    have hSR_W : S_R ⊆ W := fun x hx ↦
      hBVW (Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
    have hW_ne : W.Nonempty := hSR_ne.mono hSR_W
    have hR_sub : R ⊆ S_R ∪ W.biUnion (fun v ↦ G.neighborFinset v) := fun r hr ↦ by
      by_cases hrSR : r ∈ S_R
      · exact Finset.mem_union_left _ hrSR
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(owner ⟨r, hr⟩).1,
          hSR_W (owner ⟨r, hr⟩).2,
          (G.mem_neighborFinset _ _).mpr (howner_adj (x := ⟨r, hr⟩) hrSR).symm⟩)
    have hR_card : R.card ≤ S_R.card + ∑ v ∈ W, G.degree v := by
      refine (Finset.card_le_card hR_sub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_biUnion_le.trans ?_) _))
      exact Finset.sum_le_sum fun v _ ↦ by rw [G.card_neighborFinset_eq_degree]
    rw [Finset.card_univ, Fintype.card_coe, Finset.card_empty, add_zero] at hW_card
    exact ⟨W, F, hW_ne, hW_card.trans (Nat.sub_le _ _), hF_tree, hFG, hR_card⟩
  · intro hR_edges
    have hBuniv_ne : (Finset.univ : Finset S_R).Nonempty := Finset.univ_nonempty
    have hBuniv_T : (T_Q.induce ((Finset.univ : Finset S_R) : Set S_R)).IsTree :=
      isTree_of_iso (G₁ := T_Q)
        ({ toFun := fun s ↦ ⟨s, Finset.mem_univ s⟩, invFun := fun s ↦ s.1
           left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Subtype.ext rfl
           map_rel_iff' := Iff.rfl } :
          T_Q ≃g T_Q.induce ((Finset.univ : Finset S_R) : Set S_R)) hTQ
    obtain ⟨W_R, T_R', _, hWR_sub, hR_sub, _, hTR_tree, hTR_G, _, hTR_full⟩ :=
      liftSubtree Finset.univ hBuniv_ne hBuniv_T R Finset.Subset.rfl (fun _ _ ↦ Finset.mem_univ _)
    have hWR_eq : W_R = R := Finset.Subset.antisymm hWR_sub hR_sub
    subst W_R
    have hTR_le : T_R' ≤ G.induce (R : Set (Fin n)) := fun a b hab ↦
      hTR_G (by rw [map_adj]; exact ⟨a, b, hab, rfl, rfl⟩)
    have hsdiff : 1 < ((G.induce (R : Set (Fin n))).edgeFinset \ T_R'.edgeFinset).card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (edgeFinset_mono hTR_le)
      have h2 := hTR_tree.card_edgeFinset
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h2
      omega
    obtain ⟨f₁, hf₁, f₂, hf₂, hfne⟩ := Finset.one_lt_card.mp hsdiff
    rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset] at hf₁ hf₂
    induction f₁ using Sym2.ind with | _ u₁ v₁ =>
    induction f₂ using Sym2.ind with | _ u₂ v₂ =>
    let s₀ : S_R := owner u₁
    obtain ⟨p₁⟩ := hTQ.connected s₀ (owner v₁)
    obtain ⟨p₂⟩ := hTQ.connected s₀ (owner u₂)
    obtain ⟨p₃⟩ := hTQ.connected s₀ (owner v₂)
    let B : Finset S_R := p₁.support.toFinset ∪ p₂.support.toFinset ∪ p₃.support.toFinset
    have hs₀B : s₀ ∈ B := Finset.mem_union_left _
      (Finset.mem_union_left _ (List.mem_toFinset.mpr p₁.start_mem_support))
    have hBne : B.Nonempty := ⟨s₀, hs₀B⟩
    have hBT_conn : (T_Q.induce (B : Set S_R)).Connected :=
      Connected.mk (nonempty := ⟨⟨s₀, hs₀B⟩⟩) fun x y ↦ by
        have hto : ∀ z : ↥(B : Set S_R),
            (T_Q.induce (B : Set S_R)).Reachable ⟨s₀, hs₀B⟩ z := fun z ↦ by
          have hfrom : ∀ {w : S_R} (q : T_Q.Walk s₀ w), q.support.toFinset ⊆ B →
              z.1 ∈ q.support → (T_Q.induce (B : Set S_R)).Reachable ⟨s₀, hs₀B⟩ z :=
              fun q hqs hzm ↦
            ⟨(q.takeUntil z.1 hzm).induce (B : Set S_R) fun t ht ↦
              hqs (List.mem_toFinset.mpr (Walk.support_takeUntil_subset_support q hzm ht))⟩
          have hzB : z.1 ∈ B := z.2
          simp only [B, Finset.mem_union, List.mem_toFinset] at hzB
          rcases hzB with (h | h) | h <;> exact hfrom _ (fun _ ha ↦ by simp [B, ha]) h
        exact (hto x).symm.trans (hto y)
    have hBT : (T_Q.induce (B : Set S_R)).IsTree := ⟨hBT_conn, hTQ.isAcyclic.induce _⟩
    let U_ex : Finset (Fin n) := {u₁.1, v₁.1, u₂.1, v₂.1}
    have hUR : U_ex ⊆ R := by
      intro x hx
      simp only [U_ex, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact Subtype.coe_prop _
    have hU_card : U_ex.card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
    have hUB : ∀ u (hu : u ∈ U_ex), owner ⟨u, hUR hu⟩ ∈ B := fun u hu ↦ by
      simp only [U_ex, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hs₀B
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (List.mem_toFinset.mpr p₁.end_mem_support))
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (List.mem_toFinset.mpr p₂.end_mem_support))
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr p₃.end_mem_support)
    obtain ⟨W, F, hBVW, _, hUW, hW_card, hF_tree, hFG, hF_in, _⟩ :=
      liftSubtree B hBne hBT U_ex hUR hUB
    have hu₁W : u₁.1 ∈ W := hUW (Finset.mem_insert_self _ _)
    have hv₁W : v₁.1 ∈ W := hUW (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hu₂W : u₂.1 ∈ W :=
      hUW (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have hv₂W : v₂.1 ∈ W := hUW (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    let e₁ : Sym2 (W : Set (Fin n)) := s(⟨u₁.1, hu₁W⟩, ⟨v₁.1, hv₁W⟩)
    let e₂ : Sym2 (W : Set (Fin n)) := s(⟨u₂.1, hu₂W⟩, ⟨v₂.1, hv₂W⟩)
    have he_ne : e₁ ≠ e₂ := fun heq ↦ hfne (by
      have := congrArg (Sym2.map Subtype.val) heq
      dsimp only [e₁, e₂] at this
      rw [Sym2.map_mk, Sym2.map_mk] at this
      exact Sym2.map.injective Subtype.val_injective (by simpa using this))
    have hd₁ : ¬ e₁.IsDiag :=
      (G.induce (W : Set (Fin n))).not_isDiag_of_mem_edgeSet hf₁.1
    have hd₂ : ¬ e₂.IsDiag :=
      (G.induce (W : Set (Fin n))).not_isDiag_of_mem_edgeSet hf₂.1
    have he₁F : e₁ ∉ F.edgeSet := fun he₁ ↦ hf₁.2 (by
      have hmap : s(u₁.1, v₁.1) ∈ (F.map (Function.Embedding.subtype (· ∈ W))).edgeSet := by
        rw [mem_edgeSet, map_adj]; exact ⟨_, _, F.mem_edgeSet.mp he₁, rfl, rfl⟩
      exact hTR_full rfl u₁ v₁ (fun h ↦ hf₁.1.ne (congrArg Subtype.val h)) (hF_in _ hmap))
    have he₂F : e₂ ∉ F.edgeSet := fun he₂ ↦ hf₂.2 (by
      have hmap : s(u₂.1, v₂.1) ∈ (F.map (Function.Embedding.subtype (· ∈ W))).edgeSet := by
        rw [mem_edgeSet, map_adj]; exact ⟨_, _, F.mem_edgeSet.mp he₂, rfl, rfl⟩
      exact hTR_full rfl u₂ v₂ (fun h ↦ hf₂.1.ne (congrArg Subtype.val h)) (hF_in _ hmap))
    let nonDiagW := Finset.univ.filter fun e : Sym2 (W : Set (Fin n)) ↦ ¬ e.IsDiag
    have hnd_card : nonDiagW.card = W.card.choose 2 := by
      rw [← Fintype.card_of_subtype nonDiagW (fun _ ↦ Finset.mem_filter.trans
        (and_iff_right (Finset.mem_univ _))), Sym2.card_subtype_not_diag,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hB_le_W : B.card ≤ W.card := (Finset.card_map _).symm.trans_le (Finset.card_le_card hBVW)
    have hW1 : 1 ≤ W.card := le_trans (Finset.card_pos.mpr hBne) hB_le_W
    have hW3 : 3 ≤ W.card := by
      have hsub : insert e₁ (insert e₂ F.edgeFinset) ⊆ nonDiagW := fun e he ↦ by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact hd₁
        · rcases Finset.mem_insert.mp he' with rfl | heF
          · exact hd₂
          · exact F.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp heF)
      have hcard_ins : (insert e₁ (insert e₂ F.edgeFinset)).card = F.edgeFinset.card + 2 := by
        rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_insert.mp h).elim
          he_ne (fun h' ↦ he₁F (mem_edgeFinset.mp h'))),
          Finset.card_insert_of_notMem (fun h ↦ he₂F (mem_edgeFinset.mp h))]
      have hF_ec : F.edgeFinset.card = W.card - 1 := by
        have ht := hF_tree.card_edgeFinset
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset] at ht
        omega
      have hchoose : W.card - 1 + 2 ≤ W.card.choose 2 := by
        have h1 := Finset.card_le_card hsub
        rw [hcard_ins, hF_ec, hnd_card] at h1
        exact h1
      by_contra! hlt
      have hcases : W.card = 1 ∨ W.card = 2 := by omega
      rcases hcases with h | h <;> simp [h] at hchoose
    have hsup_le : (F ⊔ SimpleGraph.fromEdgeSet ({e₁, e₂} : Set (Sym2 (W : Set (Fin n))))).map
        (Function.Embedding.subtype (· ∈ W)) ≤ G := by
      intro x y hxy
      rw [map_adj] at hxy
      obtain ⟨a, b, hab, ha', hb'⟩ := hxy
      change a.1 = x at ha'; change b.1 = y at hb'
      rcases hab with habF | ⟨hmem, _⟩
      · exact hFG (by rw [map_adj]; exact ⟨a, b, habF, ha', hb'⟩)
      · rcases hmem with h1 | h2
        · rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [← ha', ← hb', congrArg Subtype.val ha, congrArg Subtype.val hb]; exact hf₁.1
          · rw [← ha', ← hb', congrArg Subtype.val ha, congrArg Subtype.val hb]; exact hf₁.1.symm
        · rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h2) with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [← ha', ← hb', congrArg Subtype.val ha, congrArg Subtype.val hb]; exact hf₂.1
          · rw [← ha', ← hb', congrArg Subtype.val ha, congrArg Subtype.val hb]; exact hf₂.1.symm
    let B_V : Finset (Fin n) := B.map ⟨Subtype.val, Subtype.val_injective⟩
    refine ⟨B.card, W.card, W, F, e₁, e₂, B_V, Finset.card_pos.mpr hBne, max_le hW3 hB_le_W,
      ?_, rfl, hF_tree, hd₁, hd₂, he_ne, he₁F, he₂F, hsup_le, hBVW, Finset.card_map _,
      fun x hx ↦ ?_⟩
    · have hB1 : 1 ≤ B.card := Finset.card_pos.mpr hBne; omega
    · obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hx; exact hSR_A s.2

end StarContraction

end Papers.arxiv_2610_25391
