module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxuan Guo, Panos Toulis, Yuhao Wang,
   "Finite-sample Valid Permutation Inference under Multi-way Clustering", arXiv:2601.08610
   (v2), https://arxiv.org/abs/2601.08610. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.SetBernoulli.Janson
public import Papers.arxiv_2601_08610.BicliqueDecomp

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Random Bipartite Design Graphs and Largest Balanced Biclique Concentration

This module formalizes the random bipartite design graph model, Janson lower-tail concentration for
balanced biclique counts, and asymptotic lower bounds on the largest balanced biclique size from
Appendix A.2 and Appendix I.1 of Guo,
Toulis, and Wang (2026), *Finite-sample Valid Permutation Inference under Multi-way Clustering*
(`arXiv:2601.08610v2`), building on `Papers.arxiv_2601_08610.BicliqueDecomp`.

## Main declarations

* `measurableSet_set_finProd`, `measurable_of_set_finProd`: Cylinder measurability on
  `Set (Fin n × Fin n)`.
* `obsOdds`, `bicliqueCandidates`, `bicliqueEdges`, `bicliqueCount`, `bicliqueMean`,
  `bicliqueDeltaBar`, `bicliqueMean_eq`, `bicliqueDeltaBar_eq`, `bicliqueCount_eq_zero_prob_le`,
  `one_sub_exp_le_bicliqueCount_pos_prob`, `bicliqueDeltaBar_div_sq_bicliqueMean`: Biclique count
  and Janson parameters.
* `choose_sub_mul_choose_step_nat`, `choose_sub_mul_choose_div_choose_le`, `bicliqueDecayFactor`,
  `bicliqueDeltaBar_div_sq_bicliqueMean_le`, `bicliqueDecayFactor_le_two_mul_rpow`,
  `tendsto_bicliqueDecayFactor_zero`, `tendsto_bicliqueDeltaBar_div_sq_bicliqueMean_zero`,
  `lemma4_biclique_count_pos_tendsto_one`: Janson ratio decay and balanced biclique existence.
* `prop1BicliqueRate`, `prop1BicliqueSize`, `prop1_biclique_whp`,
  `prop1BicliqueRate_const_eventually`, `prop1BicliqueRate_eq_of_obsOdds_le`,
  `prop1BicliqueRate_eq_of_le_obsOdds`: Balanced biclique rate and missingness regimes (i)–(iii).
* `maxBalancedBicliqueSize`, `le_maxBalancedBicliqueSize_iff`, `chooseMaxBalancedBiclique`,
  `measurable_chooseMaxBalancedBiclique`, `prop1_maxBalancedBicliqueSize_whp`,
  `tendsto_maxBalancedBicliqueSize_ge_const_one`, `tendsto_prop1BicliqueSize_of_eventually_ge`:
  Largest balanced biclique size $s_1(G)$, measurable block selector $(I_1(G), J_1(G))$, and
  divergence in probability.

## Source correspondence

* Appendix A.2, Assumption 6, Proposition 1, rate regimes (i)–(iii), and Theorem 5:
  `obsOdds`, `bicliqueCount`, `prop1BicliqueRate`, `prop1BicliqueSize`, `prop1_biclique_whp`,
  `prop1BicliqueRate_const_eventually`, `prop1BicliqueRate_eq_of_obsOdds_le`,
  `prop1BicliqueRate_eq_of_le_obsOdds`, `maxBalancedBicliqueSize`, `chooseMaxBalancedBiclique`,
  `prop1_maxBalancedBicliqueSize_whp`, `tendsto_maxBalancedBicliqueSize_ge_const_one`.
* Appendix I.1, Lemma 4, Proof of
  Proposition 1, and Proof of Theorem 5: `bicliqueMean`, `bicliqueDeltaBar`, `bicliqueMean_eq`,
  `bicliqueDeltaBar_eq`, `bicliqueCount_eq_zero_prob_le`, `one_sub_exp_le_bicliqueCount_pos_prob`,
  `bicliqueDeltaBar_div_sq_bicliqueMean`, `choose_sub_mul_choose_step_nat`,
  `choose_sub_mul_choose_div_choose_le`, `choose_sub_mul_choose_div_choose_le_pow`,
  `bicliqueDecayFactor`, `bicliqueDeltaBar_div_sq_bicliqueMean_le`,
  `bicliqueDecayFactor_le_two_mul_rpow`, `tendsto_bicliqueDecayFactor_zero`,
  `tendsto_bicliqueDeltaBar_div_sq_bicliqueMean_zero`, `lemma4_biclique_count_pos_tendsto_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_08610

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Finset

/-! ### 1. Cylinder measurability on finite dyadic power sets -/

section FiniteSetMeasurability

private lemma measurableSet_singleton_set_finProd (n : ℕ) (G₀ : Set (Fin n × Fin n)) :
    MeasurableSet ({G₀} : Set (Set (Fin n × Fin n))) := by
  classical
  let B : Finset (Fin n × Fin n) := Finset.univ.filter (· ∈ G₀)
  let C : Finset (Fin n × Fin n) := Finset.univ.filter (· ∉ G₀)
  have heq : ({G₀} : Set (Set (Fin n × Fin n))) =
      {G | (B : Set (Fin n × Fin n)) ⊆ G} ∩ {G | Disjoint (C : Set (Fin n × Fin n)) G} := by
    ext G
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.subset_def,
      Set.disjoint_left, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, B, C]
    refine ⟨?_, fun ⟨hB, hC⟩ ↦ ?_⟩
    · rintro rfl; exact ⟨fun _ hp ↦ hp, fun _ hp hpG ↦ hp hpG⟩
    · ext p; exact ⟨fun hpG ↦ by_contra fun hp0 ↦ hC hp0 hpG, fun hp0 ↦ hB p hp0⟩
  rw [heq]
  exact (measurableSet_subset_finset B).inter (measurableSet_disjoint_finset C)

/-- Every subset $E \subseteq \mathcal{P}(\mathrm{Fin}\;n \times \mathrm{Fin}\;n)$ is measurable
with respect to the cylinder $\sigma$-algebra on `Set (Fin n × Fin n)`. -/
theorem measurableSet_set_finProd (n : ℕ) (E : Set (Set (Fin n × Fin n))) :
    MeasurableSet E := by
  rw [← Set.biUnion_of_singleton E]
  exact E.toFinite.measurableSet_biUnion fun G₀ _ ↦ measurableSet_singleton_set_finProd n G₀

/-- Every map out of `Set (Fin n × Fin n)` into a measurable space is measurable with respect to
the cylinder $\sigma$-algebra on `Set (Fin n × Fin n)`. -/
theorem measurable_of_set_finProd {n : ℕ} {β : Type*} [MeasurableSpace β]
    (f : Set (Fin n × Fin n) → β) : Measurable f :=
  fun _ _ ↦ measurableSet_set_finProd n _

end FiniteSetMeasurability

/-! ### 2. Random bipartite design graph, Janson parameters, and combinatorial identities -/

section RandomBipartiteJanson

/-- Observation odds $r_{\mathrm{odds}}(\rho) \coloneqq \rho / (1 - \rho)$. -/
noncomputable def obsOdds (ρ : ℝ) : ℝ := ρ / (1 - ρ)

theorem obsOdds_def (ρ : ℝ) : obsOdds ρ = ρ / (1 - ρ) := by rfl

/-- For $\rho \in (0, 1)$, `0 < obsOdds ρ`. -/
theorem obsOdds_pos {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) : 0 < obsOdds ρ := by
  rw [obsOdds_def]; exact div_pos h0 (sub_pos.mpr h1)

/-- Reciprocal odds identity $1 + 1 / r_{\mathrm{odds}}(\rho) = 1 / \rho$ for $\rho \ne 0, 1$. -/
theorem one_add_inv_obsOdds {ρ : ℝ} (h0 : ρ ≠ 0) (h1 : ρ ≠ 1) : 1 + (obsOdds ρ)⁻¹ = ρ⁻¹ := by
  have h1m : 1 - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  rw [obsOdds_def, inv_div]; field_simp [h0, h1m]; ring

/-- Logarithmic upper bound $\log(1 / \rho) \le 1 / r_{\mathrm{odds}}(\rho)$ for
$\rho > 0$, $\rho \ne 1$. -/
theorem log_inv_le_inv_obsOdds {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≠ 1) :
    Real.log (ρ⁻¹) ≤ (obsOdds ρ)⁻¹ := by
  linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr h0), one_add_inv_obsOdds h0.ne' h1]

/-- Index finset $\binom{[n]}{s} \times \binom{[n]}{s}$ of all balanced $s \times s$ biclique
candidates $(S, S')$ in an $n \times n$ bipartite design graph. -/
def bicliqueCandidates (n s : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (Finset.univ.powersetCard s) ×ˢ (Finset.univ.powersetCard s)

theorem bicliqueCandidates_def (n s : ℕ) :
    bicliqueCandidates n s =
      (Finset.univ.powersetCard s) ×ˢ (Finset.univ.powersetCard s) := by rfl

@[grind =]
theorem mem_bicliqueCandidates {n s : ℕ} {P : Finset (Fin n) × Finset (Fin n)} :
    P ∈ bicliqueCandidates n s ↔ #P.1 = s ∧ #P.2 = s := by simp [bicliqueCandidates_def]

@[simp, grind =]
theorem card_bicliqueCandidates (n s : ℕ) :
    #(bicliqueCandidates n s) = Nat.choose n s ^ 2 := by simp [bicliqueCandidates_def, sq]

/-- Edge finset $S \times S' \subseteq [n] \times [n]$ required for candidate $P = (S, S')$ to form
a biclique. -/
def bicliqueEdges {n : ℕ} (P : Finset (Fin n) × Finset (Fin n)) : Finset (Fin n × Fin n) :=
  P.1 ×ˢ P.2

theorem bicliqueEdges_def {n : ℕ} (P : Finset (Fin n) × Finset (Fin n)) :
    bicliqueEdges P = P.1 ×ˢ P.2 := by rfl

@[simp, grind =]
theorem card_bicliqueEdges {n : ℕ} (P : Finset (Fin n) × Finset (Fin n)) :
    #(bicliqueEdges P) = #P.1 * #P.2 := by
  rw [bicliqueEdges_def]; exact Finset.card_product P.1 P.2

/-- Every $P \in \mathrm{bicliqueCandidates}(n, s)$ requires $s^2$ edges. -/
theorem card_bicliqueEdges_of_mem {n s : ℕ} {P : Finset (Fin n) × Finset (Fin n)}
    (hP : P ∈ bicliqueCandidates n s) : #(bicliqueEdges P) = s ^ 2 := by
  rcases mem_bicliqueCandidates.mp hP with ⟨h1, h2⟩; simp [h1, h2, sq]

/-- When $1 \le s$, every $P \in \mathrm{bicliqueCandidates}(n, s)$ has a nonempty edge set. -/
theorem bicliqueEdges_nonempty_of_mem {n s : ℕ} {P : Finset (Fin n) × Finset (Fin n)}
    (hs : 1 ≤ s) (hP : P ∈ bicliqueCandidates n s) : (bicliqueEdges P).Nonempty := by
  rw [← Finset.card_pos, card_bicliqueEdges_of_mem hP]; positivity

/-- Balanced $s \times s$ biclique count
$X_s(G) = \sum_{S, S' \in \binom{[n]}{s}} \mathbf{1}_{S \times S' \subseteq G}$. -/
noncomputable def bicliqueCount (n s : ℕ) (G : Set (Fin n × Fin n)) : ℝ := by
  classical
  exact ∑ P ∈ bicliqueCandidates n s,
    if (bicliqueEdges P : Set (Fin n × Fin n)) ⊆ G then (1 : ℝ) else 0

theorem bicliqueCount_def (n s : ℕ) (G : Set (Fin n × Fin n)) :
    bicliqueCount n s G = by
      classical
      exact ∑ P ∈ bicliqueCandidates n s,
        if (bicliqueEdges P : Set (Fin n × Fin n)) ⊆ G then (1 : ℝ) else 0 := by
  classical rfl

/-- `bicliqueCount n s G` is always nonnegative. -/
theorem bicliqueCount_nonneg (n s : ℕ) (G : Set (Fin n × Fin n)) : 0 ≤ bicliqueCount n s G := by
  classical
  rw [bicliqueCount_def]
  exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

@[simp, grind =]
theorem bicliqueCount_zero (n : ℕ) (G : Set (Fin n × Fin n)) : bicliqueCount n 0 G = 1 := by
  classical
  have hc : bicliqueCandidates n 0 = {(∅, ∅)} := by
    ext ⟨S, S'⟩; simp [mem_bicliqueCandidates, Finset.card_eq_zero]
  rw [bicliqueCount_def, hc, Finset.sum_singleton, bicliqueEdges_def, Finset.empty_product]
  simp

/-- `0 < bicliqueCount n s G` if and only if $G$ contains at least one $s \times s$ biclique
$I \times J \subseteq G$. -/
theorem pos_bicliqueCount_iff_exists_biclique {n s : ℕ} {G : Set (Fin n × Fin n)} :
    0 < bicliqueCount n s G ↔
      ∃ I J : Finset (Fin n),
        #I = s ∧ #J = s ∧ ((I ×ˢ J : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) ⊆ G := by
  classical
  have hnn : ∀ P ∈ bicliqueCandidates n s,
      0 ≤ (if (bicliqueEdges P : Set (Fin n × Fin n)) ⊆ G then (1 : ℝ) else 0) :=
    fun _ _ ↦ by split_ifs <;> norm_num
  rw [bicliqueCount_def, lt_iff_le_and_ne.trans (and_iff_right (Finset.sum_nonneg hnn)),
    ne_comm, Ne, Finset.sum_eq_zero_iff_of_nonneg hnn]
  push Not
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨I, J⟩, hIJ, hne⟩
    rcases mem_bicliqueCandidates.mp hIJ with ⟨hI, hJ⟩
    refine ⟨I, J, hI, hJ, ?_⟩
    by_contra hsub
    exact hne (ite_eq_right hsub)
  · rintro ⟨I, J, hI, hJ, hsub⟩
    refine ⟨(I, J), mem_bicliqueCandidates.mpr ⟨hI, hJ⟩, ?_⟩
    rw [bicliqueEdges_def, ite_eq_left hsub]; exact one_ne_zero

/-- Expected number $\mathbb{E} X_s$ of $s \times s$ bicliques under `setBer(Set.univ, ρ)`. -/
noncomputable def bicliqueMean (n s : ℕ) (ρ : unitInterval) : ℝ :=
  jansonMean Set.univ ρ (bicliqueCandidates n s) bicliqueEdges

theorem bicliqueMean_def (n s : ℕ) (ρ : unitInterval) :
    bicliqueMean n s ρ = jansonMean Set.univ ρ (bicliqueCandidates n s) bicliqueEdges := by rfl

/-- Full correlation sum $\bar{\Delta}$ for $s \times s$ bicliques under `setBer(Set.univ, ρ)`. -/
noncomputable def bicliqueDeltaBar (n s : ℕ) (ρ : unitInterval) : ℝ := by
  classical
  exact ∑ P ∈ bicliqueCandidates n s, ∑ Q ∈ bicliqueCandidates n s,
    if ¬ Disjoint (bicliqueEdges P) (bicliqueEdges Q) then
      (setBer((Set.univ : Set (Fin n × Fin n)), ρ)).real
        {S : Set (Fin n × Fin n) |
          (bicliqueEdges P : Set (Fin n × Fin n)) ∪ (bicliqueEdges Q : Set (Fin n × Fin n)) ⊆ S}
    else 0

theorem bicliqueDeltaBar_def (n s : ℕ) (ρ : unitInterval) :
    bicliqueDeltaBar n s ρ = by
      classical
      exact ∑ P ∈ bicliqueCandidates n s, ∑ Q ∈ bicliqueCandidates n s,
        if ¬ Disjoint (bicliqueEdges P) (bicliqueEdges Q) then
          (setBer((Set.univ : Set (Fin n × Fin n)), ρ)).real
            {S : Set (Fin n × Fin n) |
              (bicliqueEdges P : Set (Fin n × Fin n)) ∪
                (bicliqueEdges Q : Set (Fin n × Fin n)) ⊆ S}
        else 0 := by
  classical rfl

private lemma bicliqueDeltaBar_nonneg (n s : ℕ) (ρ : unitInterval) :
    0 ≤ bicliqueDeltaBar n s ρ := by
  classical
  rw [bicliqueDeltaBar_def]
  refine Finset.sum_nonneg fun P _ ↦ Finset.sum_nonneg fun Q _ ↦ ?_
  by_cases hdj : ¬ Disjoint (bicliqueEdges P) (bicliqueEdges Q)
  · rw [ite_eq_left hdj]; exact measureReal_nonneg
  · rw [ite_eq_right hdj]

private lemma bicliqueDeltaBar_eq_add_jansonDelta {n s : ℕ} (hs : 1 ≤ s) (ρ : unitInterval) :
    bicliqueDeltaBar n s ρ =
      jansonMean Set.univ ρ (bicliqueCandidates n s) bicliqueEdges +
        jansonDelta Set.univ ρ (bicliqueCandidates n s) bicliqueEdges := by
  classical
  rw [bicliqueDeltaBar_def, jansonMean_def, jansonDelta_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  have hnd : ¬ Disjoint (bicliqueEdges P) (bicliqueEdges P) := by
    rw [Finset.disjoint_self_iff_empty]
    exact (bicliqueEdges_nonempty_of_mem hs hP).ne_empty
  conv_lhs => rw [← Finset.add_sum_erase (bicliqueCandidates n s) _ hP]
  conv_rhs => rhs; rw [← Finset.add_sum_erase (bicliqueCandidates n s) _ hP]
  rw [ite_eq_left hnd, Set.union_self, ite_eq_right (fun h ↦ h.1 rfl), zero_add]
  congr 1
  refine Finset.sum_congr rfl fun Q hQ ↦ ?_
  have hne : Q ≠ P := (Finset.mem_erase.mp hQ).1
  by_cases hdj : ¬ Disjoint (bicliqueEdges P) (bicliqueEdges Q)
  · rw [ite_eq_left hdj, ite_eq_left ⟨hne, hdj⟩]
  · rw [ite_eq_right hdj, ite_eq_right (fun h ↦ hdj h.2)]

/-- Exact formula for the expected number of $s \times s$ bicliques,
$\mathbb{E} X_s = \binom{n}{s}^2 \rho^{s^2}$. -/
theorem bicliqueMean_eq (n s : ℕ) (ρ : unitInterval) :
    bicliqueMean n s ρ = (Nat.choose n s : ℝ) ^ 2 * (ρ : ℝ) ^ (s ^ 2) := by
  rw [bicliqueMean_def, jansonMean_eq_sum_pow ρ (fun _ _ ↦ Set.subset_univ _)]
  have hsum : (∑ P ∈ bicliqueCandidates n s, (ρ : ℝ) ^ #(bicliqueEdges P)) =
      ∑ _P ∈ bicliqueCandidates n s, (ρ : ℝ) ^ (s ^ 2) :=
    Finset.sum_congr rfl fun P hP ↦ by rw [card_bicliqueEdges_of_mem hP]
  rw [hsum, Finset.sum_const, card_bicliqueCandidates, nsmul_eq_mul]; push_cast; rfl

private lemma card_powersetCard_inter_eq {n s i : ℕ} {S : Finset (Fin n)}
    (hS : #S = s) (hi : i ≤ s) :
    #((Finset.univ.powersetCard s).filter fun T ↦ #(S ∩ T) = i) =
      Nat.choose (n - s) (s - i) * Nat.choose s i := by
  let dom := (Sᶜ.powersetCard (s - i)) ×ˢ (S.powersetCard i)
  have hdom_card : #dom = Nat.choose (n - s) (s - i) * Nat.choose s i := by
    simp [dom, Finset.card_compl, hS]
  have hinter : ∀ A ∈ dom, S ∩ (A.1 ∪ A.2) = A.2 ∧ Sᶜ ∩ (A.1 ∪ A.2) = A.1 := by
    intro A hA
    have hsub1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hA).1).1
    have hsub2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hA).2).1
    refine ⟨by ext x; exact ⟨fun hx ↦ (Finset.mem_union.mp (Finset.mem_inter.mp hx).2).resolve_left
        fun hx1 ↦ (Finset.mem_compl.mp (hsub1 hx1)) (Finset.mem_inter.mp hx).1,
      fun hx2 ↦ Finset.mem_inter.mpr ⟨hsub2 hx2, Finset.mem_union_right _ hx2⟩⟩,
      by ext x; exact ⟨fun hx ↦ (Finset.mem_union.mp (Finset.mem_inter.mp hx).2).resolve_right
        fun hx2 ↦ (Finset.mem_compl.mp (Finset.mem_inter.mp hx).1) (hsub2 hx2),
      fun hx1 ↦ Finset.mem_inter.mpr ⟨hsub1 hx1, Finset.mem_union_left _ hx1⟩⟩⟩
  rw [← hdom_card]; symm
  refine Finset.card_bij (fun A _ ↦ A.1 ∪ A.2) ?_ ?_ ?_
  · intro A hA
    rcases Finset.mem_product.mp hA with ⟨hA1, hA2⟩
    rcases Finset.mem_powersetCard.mp hA1 with ⟨hsub1, hcard1⟩
    rcases Finset.mem_powersetCard.mp hA2 with ⟨hsub2, hcard2⟩
    have hdj : Disjoint A.1 A.2 :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ (Finset.mem_compl.mp (hsub1 hx1)) (hsub2 hx2)
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, by rw [(hinter A hA).1, hcard2]⟩
    rw [Finset.card_union_of_disjoint hdj, hcard1, hcard2, Nat.sub_add_cancel hi]
  · intro A1 hA1 A2 hA2 heq
    exact Prod.ext (by rw [← (hinter A1 hA1).2, heq, (hinter A2 hA2).2])
      (by rw [← (hinter A1 hA1).1, heq, (hinter A2 hA2).1])
  · intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTs, hTi⟩
    have hcardT : #T = s := (Finset.mem_powersetCard.mp hTs).2
    refine ⟨(T \ S, S ∩ T), ?_, by ext x; by_cases hxS : x ∈ S <;> simp [hxS]⟩
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
    refine ⟨⟨fun x hx ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2, ?_⟩,
      ⟨Finset.inter_subset_left, hTi⟩⟩
    have hadd := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm, hTi, hcardT] at hadd; dsimp only; omega

private lemma sum_powersetCard_of_inter_pos {n s : ℕ} {S : Finset (Fin n)}
    (hS : #S = s) (f : ℕ → ℝ) :
    (∑ T ∈ Finset.univ.powersetCard s, if 1 ≤ #(S ∩ T) then f #(S ∩ T) else 0) =
      ∑ i ∈ Finset.Icc 1 s,
        (Nat.choose (n - s) (s - i) : ℝ) * (Nat.choose s i : ℝ) * f i := by
  rw [← Finset.sum_filter]
  have hmaps : ∀ T ∈ (Finset.univ.powersetCard s).filter (fun T ↦ 1 ≤ #(S ∩ T)),
      #(S ∩ T) ∈ Finset.Icc 1 s := fun T hT ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hT).2,
      (Finset.card_le_card Finset.inter_subset_left).trans_eq hS⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rcases Finset.mem_Icc.mp hi with ⟨hi1, his⟩
  have hfib : ((Finset.univ.powersetCard s).filter (fun T ↦ 1 ≤ #(S ∩ T))).filter
        (fun T ↦ #(S ∩ T) = i) =
      (Finset.univ.powersetCard s).filter (fun T ↦ #(S ∩ T) = i) := by
    ext T; simp only [Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ hi1⟩, h.2⟩⟩
  rw [hfib, Finset.sum_congr rfl (fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2] :
      ∀ T ∈ (Finset.univ.powersetCard s).filter (fun T ↦ #(S ∩ T) = i), f #(S ∩ T) = f i),
    Finset.sum_const, card_powersetCard_inter_eq hS his, nsmul_eq_mul]
  push_cast; ring

/-- Exact combinatorial formula for the full correlation sum
$\bar{\Delta} = \binom{n}{s}^2 \rho^{s^2} \sum_{i=1}^s \sum_{j=1}^s
\binom{n-s}{s-i}\binom{s}{i}\binom{n-s}{s-j}\binom{s}{j} \rho^{s^2 - ij}$. -/
theorem bicliqueDeltaBar_eq (n s : ℕ) (ρ : unitInterval) :
    bicliqueDeltaBar n s ρ =
      (Nat.choose n s : ℝ) ^ 2 * (ρ : ℝ) ^ (s ^ 2) *
        ∑ i ∈ Finset.Icc 1 s, ∑ j ∈ Finset.Icc 1 s,
          (Nat.choose (n - s) (s - i) : ℝ) * (Nat.choose s i : ℝ) *
            (Nat.choose (n - s) (s - j) : ℝ) * (Nat.choose s j : ℝ) *
            (ρ : ℝ) ^ (s ^ 2 - i * j) := by
  classical
  rw [bicliqueDeltaBar_def]
  have hpow_eval : (∑ P ∈ bicliqueCandidates n s, ∑ Q ∈ bicliqueCandidates n s,
      if ¬ Disjoint (bicliqueEdges P) (bicliqueEdges Q) then
        (setBer((Set.univ : Set (Fin n × Fin n)), ρ)).real
          {S : Set (Fin n × Fin n) |
            (bicliqueEdges P : Set (Fin n × Fin n)) ∪
              (bicliqueEdges Q : Set (Fin n × Fin n)) ⊆ S}
      else 0) =
      ∑ P ∈ bicliqueCandidates n s, ∑ Q ∈ bicliqueCandidates n s,
        if ¬ Disjoint (bicliqueEdges P) (bicliqueEdges Q) then
          (ρ : ℝ) ^ #(bicliqueEdges P ∪ bicliqueEdges Q)
        else 0 := by
    refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
    by_cases hdj : ¬ Disjoint (bicliqueEdges P) (bicliqueEdges Q)
    · rw [ite_eq_left hdj, ite_eq_left hdj, ← Finset.coe_union]
      exact setBernoulli_real_subset_finset ρ (Set.subset_univ _)
    · rw [ite_eq_right hdj, ite_eq_right hdj]
  rw [hpow_eval]
  have hinter_edges : ∀ P Q : Finset (Fin n) × Finset (Fin n),
      #(bicliqueEdges P ∩ bicliqueEdges Q) = #(P.1 ∩ Q.1) * #(P.2 ∩ Q.2) := fun P Q ↦ by
    have heq : bicliqueEdges P ∩ bicliqueEdges Q = (P.1 ∩ Q.1) ×ˢ (P.2 ∩ Q.2) := by
      ext ⟨a, b⟩; simp only [bicliqueEdges_def, Finset.mem_inter, Finset.mem_product]; tauto
    rw [heq, Finset.card_product]
  have hinner : ∀ P ∈ bicliqueCandidates n s,
      (∑ Q ∈ bicliqueCandidates n s,
          if ¬ Disjoint (bicliqueEdges P) (bicliqueEdges Q) then
            (ρ : ℝ) ^ #(bicliqueEdges P ∪ bicliqueEdges Q) else 0) =
        (ρ : ℝ) ^ (s ^ 2) * ∑ i ∈ Finset.Icc 1 s, ∑ j ∈ Finset.Icc 1 s,
          (Nat.choose (n - s) (s - i) : ℝ) * (Nat.choose s i : ℝ) *
            (Nat.choose (n - s) (s - j) : ℝ) * (Nat.choose s j : ℝ) *
            (ρ : ℝ) ^ (s ^ 2 - i * j) := by
    intro P hP
    rcases mem_bicliqueCandidates.mp hP with ⟨hP1, hP2⟩
    have hpair : ∀ T ∈ Finset.univ.powersetCard s, ∀ T' ∈ Finset.univ.powersetCard s,
        (if ¬ Disjoint (bicliqueEdges P) (bicliqueEdges (T, T')) then
          (ρ : ℝ) ^ #(bicliqueEdges P ∪ bicliqueEdges (T, T')) else 0) =
        if 1 ≤ #(P.1 ∩ T) then if 1 ≤ #(P.2 ∩ T') then
          (ρ : ℝ) ^ (s ^ 2) * (ρ : ℝ) ^ (s ^ 2 - #(P.1 ∩ T) * #(P.2 ∩ T'))
        else 0 else 0 := by
      intro T hT T' hT'
      have hQ : (T, T') ∈ bicliqueCandidates n s := Finset.mem_product.mpr ⟨hT, hT'⟩
      have hnd_iff : ¬ Disjoint (bicliqueEdges P) (bicliqueEdges (T, T')) ↔
          1 ≤ #(P.1 ∩ T) ∧ 1 ≤ #(P.2 ∩ T') := by
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero, hinter_edges,
          Nat.mul_eq_zero, not_or]; dsimp only; omega
      by_cases hnd : ¬ Disjoint (bicliqueEdges P) (bicliqueEdges (T, T'))
      · rcases hnd_iff.mp hnd with ⟨h1, h2⟩
        simp only [hnd, not_false_eq_true, h1, h2, ↓reduceIte]
        have hle1 : #(P.1 ∩ T) ≤ s := (Finset.card_le_card Finset.inter_subset_left).trans_eq hP1
        have hle2 : #(P.2 ∩ T') ≤ s := (Finset.card_le_card Finset.inter_subset_left).trans_eq hP2
        have hmul_le : #(P.1 ∩ T) * #(P.2 ∩ T') ≤ s ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul hle1 hle2
        have hadd := Finset.card_union_add_card_inter (bicliqueEdges P) (bicliqueEdges (T, T'))
        rw [card_bicliqueEdges_of_mem hP, card_bicliqueEdges_of_mem hQ, hinter_edges] at hadd
        dsimp only at hadd
        rw [show #(bicliqueEdges P ∪ bicliqueEdges (T, T')) =
            s ^ 2 + (s ^ 2 - #(P.1 ∩ T) * #(P.2 ∩ T')) by omega, pow_add]
      · have hnot : ¬ (1 ≤ #(P.1 ∩ T) ∧ 1 ≤ #(P.2 ∩ T')) := mt hnd_iff.mpr hnd
        by_cases h1 : 1 ≤ #(P.1 ∩ T) <;> simp_all
    have hstep1 : (∑ T ∈ Finset.univ.powersetCard s, ∑ T' ∈ Finset.univ.powersetCard s,
          if 1 ≤ #(P.1 ∩ T) then if 1 ≤ #(P.2 ∩ T') then
            (ρ : ℝ) ^ (s ^ 2) * (ρ : ℝ) ^ (s ^ 2 - #(P.1 ∩ T) * #(P.2 ∩ T')) else 0 else 0) =
        ∑ T ∈ Finset.univ.powersetCard s, if 1 ≤ #(P.1 ∩ T) then
          ∑ j ∈ Finset.Icc 1 s, (Nat.choose (n - s) (s - j) : ℝ) * (Nat.choose s j : ℝ) *
            ((ρ : ℝ) ^ (s ^ 2) * (ρ : ℝ) ^ (s ^ 2 - #(P.1 ∩ T) * j)) else 0 :=
      Finset.sum_congr rfl fun T _ ↦ by
        by_cases h1 : 1 ≤ #(P.1 ∩ T)
        · simp only [h1, ↓reduceIte]
          exact sum_powersetCard_of_inter_pos hP2 fun j ↦
            (ρ : ℝ) ^ (s ^ 2) * (ρ : ℝ) ^ (s ^ 2 - #(P.1 ∩ T) * j)
        · simp [h1]
    rw [bicliqueCandidates_def, Finset.sum_product,
      Finset.sum_congr rfl fun T hT ↦ Finset.sum_congr rfl fun T' hT' ↦ hpair T hT T' hT',
      hstep1, sum_powersetCard_of_inter_pos hP1 (fun i ↦
        ∑ j ∈ Finset.Icc 1 s, (Nat.choose (n - s) (s - j) : ℝ) * (Nat.choose s j : ℝ) *
          ((ρ : ℝ) ^ (s ^ 2) * (ρ : ℝ) ^ (s ^ 2 - i * j))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_bicliqueCandidates, nsmul_eq_mul]
  push_cast; ring

/-- Janson's inequality for the non-existence of an $s \times s$ biclique ($1 \le s$):
$\mathbb{P}(X_s = 0) \le \exp(-(\mathbb{E} X_s)^2 / (2 \bar{\Delta}))$. -/
theorem bicliqueCount_eq_zero_prob_le {n s : ℕ} (hs : 1 ≤ s) (ρ : unitInterval) :
    (setBer((Set.univ : Set (Fin n × Fin n)), ρ)).real {G | bicliqueCount n s G = 0} ≤
      Real.exp (-(bicliqueMean n s ρ) ^ 2 / (2 * bicliqueDeltaBar n s ρ)) := by
  classical
  have hset : {G : Set (Fin n × Fin n) | bicliqueCount n s G = 0} =
      ⋂ P ∈ bicliqueCandidates n s,
        {G : Set (Fin n × Fin n) | (bicliqueEdges P : Set (Fin n × Fin n)) ⊆ G}ᶜ := by
    ext G
    have hnn : ∀ P ∈ bicliqueCandidates n s,
        0 ≤ (if (bicliqueEdges P : Set (Fin n × Fin n)) ⊆ G then (1 : ℝ) else 0) :=
      fun _ _ ↦ by split_ifs <;> norm_num
    simp only [Set.mem_ofPred_eq, bicliqueCount_def,
      Finset.sum_eq_zero_iff_of_nonneg hnn, Set.mem_iInter, Set.mem_compl_iff]
    exact forall₂_congr fun P _ ↦ by
      by_cases hsub : (bicliqueEdges P : Set (Fin n × Fin n)) ⊆ G <;> simp [hsub]
  rw [hset, bicliqueMean_def, bicliqueDeltaBar_eq_add_jansonDelta hs ρ]
  exact janson_exp_sq_div_le Set.univ ρ (bicliqueCandidates n s) bicliqueEdges

/-- Measurability of `{G | bicliqueCount n s G = 0}`. -/
theorem measurableSet_bicliqueCount_eq_zero (n s : ℕ) :
    MeasurableSet {G : Set (Fin n × Fin n) | bicliqueCount n s G = 0} :=
  measurableSet_set_finProd n _

/-- Lower bound on $\mathbb{P}(X_s > 0)$ via Janson's inequality: for $1 \le s$,
$1 - \exp(-(\mathbb{E} X_s)^2 / (2 \bar{\Delta})) \le \mathbb{P}(X_s > 0)$. -/
theorem one_sub_exp_le_bicliqueCount_pos_prob {n s : ℕ} (hs : 1 ≤ s) (ρ : unitInterval) :
    1 - Real.exp (-(bicliqueMean n s ρ) ^ 2 / (2 * bicliqueDeltaBar n s ρ)) ≤
      (setBer((Set.univ : Set (Fin n × Fin n)), ρ)).real {G | 0 < bicliqueCount n s G} := by
  have hcompl : {G : Set (Fin n × Fin n) | 0 < bicliqueCount n s G} =
      {G : Set (Fin n × Fin n) | bicliqueCount n s G = 0}ᶜ := by
    ext G; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (bicliqueCount_nonneg n s G) (Ne.symm h)⟩
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_bicliqueCount_eq_zero n s)]
  linarith [bicliqueCount_eq_zero_prob_le (n := n) hs ρ]

/-- Exact formula for the Janson ratio $\bar{\Delta} / (\mathbb{E} X_s)^2$ when $s \le n$ and
$0 < \rho$. -/
theorem bicliqueDeltaBar_div_sq_bicliqueMean {n s : ℕ} (hsn : s ≤ n)
    {ρ : unitInterval} (hρ : 0 < (ρ : ℝ)) :
    bicliqueDeltaBar n s ρ / (bicliqueMean n s ρ) ^ 2 =
      ∑ i ∈ Finset.Icc 1 s, ∑ j ∈ Finset.Icc 1 s,
        ((Nat.choose (n - s) (s - i) : ℝ) * (Nat.choose s i : ℝ) *
          (Nat.choose (n - s) (s - j) : ℝ) * (Nat.choose s j : ℝ) / ((Nat.choose n s : ℝ) ^ 2)) *
          ((ρ : ℝ) ^ (i * j))⁻¹ := by
  have hC2_ne : (Nat.choose n s : ℝ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_pos.mpr (Nat.choose_pos hsn)).ne'
  have hρs2_ne : (ρ : ℝ) ^ (s ^ 2) ≠ 0 := pow_ne_zero (s ^ 2) hρ.ne'
  rw [bicliqueDeltaBar_eq, bicliqueMean_eq,
    sq ((Nat.choose n s : ℝ) ^ 2 * (ρ : ℝ) ^ (s ^ 2)),
    mul_div_mul_left _ _ (mul_ne_zero hC2_ne hρs2_ne), Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij_le : i * j ≤ s ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (Finset.mem_Icc.mp hi).2 (Finset.mem_Icc.mp hj).2
  have hpow_split : (ρ : ℝ) ^ (s ^ 2) = (ρ : ℝ) ^ (s ^ 2 - i * j) * (ρ : ℝ) ^ (i * j) := by
    rw [← pow_add, Nat.sub_add_cancel hij_le]
  have hρij_ne : (ρ : ℝ) ^ (i * j) ≠ 0 := pow_ne_zero (i * j) hρ.ne'
  have hρsub_ne : (ρ : ℝ) ^ (s ^ 2 - i * j) ≠ 0 := pow_ne_zero (s ^ 2 - i * j) hρ.ne'
  rw [hpow_split]; field_simp [hC2_ne, hρij_ne, hρsub_ne]

end RandomBipartiteJanson

/-! ### 3. Falling-ratio bounds, Janson decay factor, and asymptotic biclique rates -/

section FallingRatioAndAsymptoticRates

/-- Exact natural-number falling-ratio identity: for $r + 1 \le s$ and $2 s \le n$,
$\binom{n-s}{s-(r+1)} \binom{s}{r+1} (n - 2s + r + 1)(r + 1) =
\binom{n-s}{s-r} \binom{s}{r} (s - r)^2$. -/
theorem choose_sub_mul_choose_step_nat {n s r : ℕ} (h2s : 2 * s ≤ n) (hr : r + 1 ≤ s) :
    Nat.choose (n - s) (s - (r + 1)) * Nat.choose s (r + 1) *
        ((n - 2 * s + (r + 1)) * (r + 1)) =
      Nat.choose (n - s) (s - r) * Nat.choose s r * (s - r) ^ 2 := by
  have h1 := Nat.choose_succ_right_eq s r
  have h2 := Nat.choose_succ_right_eq (n - s) (s - (r + 1))
  rw [show s - (r + 1) + 1 = s - r by omega,
    show n - s - (s - (r + 1)) = n - 2 * s + (r + 1) by omega] at h2
  calc Nat.choose (n - s) (s - (r + 1)) * Nat.choose s (r + 1) * ((n - 2 * s + (r + 1)) * (r + 1))
      = (Nat.choose (n - s) (s - (r + 1)) * (n - 2 * s + (r + 1))) *
          (Nat.choose s (r + 1) * (r + 1)) := by ring
    _ = (Nat.choose (n - s) (s - r) * (s - r)) * (Nat.choose s r * (s - r)) := by rw [← h2, ← h1]
    _ = Nat.choose (n - s) (s - r) * Nat.choose s r * (s - r) ^ 2 := by ring

/-- Binomial falling-ratio upper bound
$\frac{\binom{n-s}{s-i}\binom{s}{i}}{\binom{n}{s}} \le \frac{(s^2 / (n - 2s))^i}{i!}$ for
$2s < n$ and $i \le s$. -/
theorem choose_sub_mul_choose_div_choose_le {n s i : ℕ} (h2s : 2 * s < n) (his : i ≤ s) :
    ((Nat.choose (n - s) (s - i) : ℝ) * (Nat.choose s i : ℝ)) / (Nat.choose n s : ℝ) ≤
      ((s : ℝ) ^ 2 / ((n - 2 * s : ℕ) : ℝ)) ^ i / (Nat.factorial i : ℝ) := by
  have hC_pos : 0 < (Nat.choose n s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hns_pos : 0 < ((n - 2 * s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  induction i with
  | zero =>
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero,
      Nat.factorial_zero, div_one]
    exact (div_le_one hC_pos).mpr (Nat.cast_le.mpr (Nat.choose_le_choose s (Nat.sub_le n s)))
  | succ r ih =>
    have hih := ih (Nat.le_of_succ_le his)
    have hstep_real :
        (Nat.choose (n - s) (s - (r + 1)) : ℝ) * (Nat.choose s (r + 1) : ℝ) *
            (((n - 2 * s : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ)) * ((r + 1 : ℕ) : ℝ) =
          (Nat.choose (n - s) (s - r) : ℝ) * (Nat.choose s r : ℝ) * ((s - r : ℕ) : ℝ) ^ 2 := by
      have h := congrArg (fun k : ℕ ↦ (k : ℝ))
        (choose_sub_mul_choose_step_nat (Nat.le_of_lt h2s) his)
      push_cast at h ⊢; linarith
    have hr1_pos : 0 < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
    have hsr_le : ((s - r : ℕ) : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 := by
      have hle : ((s - r : ℕ) : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr (Nat.sub_le s r)
      nlinarith [Nat.cast_nonneg (α := ℝ) (s - r)]
    have hnum_le :
        (Nat.choose (n - s) (s - (r + 1)) : ℝ) * (Nat.choose s (r + 1) : ℝ) *
            (((n - 2 * s : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) ≤
          (Nat.choose (n - s) (s - r) : ℝ) * (Nat.choose s r : ℝ) * (s : ℝ) ^ 2 := by
      have hden_le : ((n - 2 * s : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) ≤
          (((n - 2 * s : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ)) * ((r + 1 : ℕ) : ℝ) := by nlinarith
      exact (mul_le_mul_of_nonneg_left hden_le (by positivity)).trans
        ((by linarith : _ = _).trans_le (mul_le_mul_of_nonneg_left hsr_le (by positivity)))
    have hstep_div :
        ((Nat.choose (n - s) (s - (r + 1)) : ℝ) * (Nat.choose s (r + 1) : ℝ)) /
            (Nat.choose n s : ℝ) ≤
          (((Nat.choose (n - s) (s - r) : ℝ) * (Nat.choose s r : ℝ)) / (Nat.choose n s : ℝ)) *
            (((s : ℝ) ^ 2 / ((n - 2 * s : ℕ) : ℝ)) / ((r + 1 : ℕ) : ℝ)) := by
      rw [div_div, div_mul_div_comm, div_le_div_iff₀ hC_pos (by positivity)]; nlinarith
    refine hstep_div.trans ((mul_le_mul_of_nonneg_right hih (by positivity)).trans_eq ?_)
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring

/-- Simplified power bound $\frac{\binom{n-s}{s-i}\binom{s}{i}}{\binom{n}{s}} \le
(s^2 / (n - 2s))^i$ for $2s < n$ and $i \le s$. -/
theorem choose_sub_mul_choose_div_choose_le_pow {n s i : ℕ} (h2s : 2 * s < n) (his : i ≤ s) :
    ((Nat.choose (n - s) (s - i) : ℝ) * (Nat.choose s i : ℝ)) / (Nat.choose n s : ℝ) ≤
      ((s : ℝ) ^ 2 / ((n - 2 * s : ℕ) : ℝ)) ^ i :=
  (choose_sub_mul_choose_div_choose_le h2s his).trans
    (div_le_self (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos i)))

/-- Per-index decay factor $\theta(n, s, \rho) = \frac{s^2}{n - 2s} \rho^{-s / 2}$ controlling the
terms of $\bar{\Delta} / (\mathbb{E} X_s)^2$. -/
noncomputable def bicliqueDecayFactor (n s : ℕ) (ρ : ℝ) : ℝ :=
  ((s : ℝ) ^ 2 / ((n - 2 * s : ℕ) : ℝ)) * ρ ^ (-(s : ℝ) / 2)

theorem bicliqueDecayFactor_def (n s : ℕ) (ρ : ℝ) :
    bicliqueDecayFactor n s ρ =
      ((s : ℝ) ^ 2 / ((n - 2 * s : ℕ) : ℝ)) * ρ ^ (-(s : ℝ) / 2) := by rfl

/-- `bicliqueDecayFactor n s ρ` is nonnegative when $0 \le \rho$. -/
theorem bicliqueDecayFactor_nonneg (n s : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ bicliqueDecayFactor n s ρ := by
  rw [bicliqueDecayFactor_def]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hρ _)

/-- Geometric-series upper bound on the Janson ratio $\bar{\Delta} / (\mathbb{E} X_s)^2$:
when $2s < n$, $0 < \rho$, and $\theta = \mathrm{bicliqueDecayFactor}(n, s, \rho) < 1$,
$\bar{\Delta} / (\mathbb{E} X_s)^2 \le (\theta / (1 - \theta))^2$. -/
theorem bicliqueDeltaBar_div_sq_bicliqueMean_le {n s : ℕ} (h2s : 2 * s < n)
    {ρ : unitInterval} (hρ : 0 < (ρ : ℝ))
    (hθ : bicliqueDecayFactor n s (ρ : ℝ) < 1) :
    bicliqueDeltaBar n s ρ / (bicliqueMean n s ρ) ^ 2 ≤
      (bicliqueDecayFactor n s (ρ : ℝ) / (1 - bicliqueDecayFactor n s (ρ : ℝ))) ^ 2 := by
  set θ := bicliqueDecayFactor n s (ρ : ℝ)
  have hθ0 : 0 ≤ θ := bicliqueDecayFactor_nonneg n s hρ.le
  rw [bicliqueDeltaBar_div_sq_bicliqueMean (by omega) hρ]
  have hterm_le : ∀ i ∈ Finset.Icc 1 s, ∀ j ∈ Finset.Icc 1 s,
      ((Nat.choose (n - s) (s - i) : ℝ) * (Nat.choose s i : ℝ) *
        (Nat.choose (n - s) (s - j) : ℝ) * (Nat.choose s j : ℝ) / ((Nat.choose n s : ℝ) ^ 2)) *
        ((ρ : ℝ) ^ (i * j))⁻¹ ≤ θ ^ i * θ ^ j := by
    intro i hi j hj
    have his : i ≤ s := (Finset.mem_Icc.mp hi).2
    have hjs : j ≤ s := (Finset.mem_Icc.mp hj).2
    have hbi := choose_sub_mul_choose_div_choose_le_pow h2s his
    have hbj := choose_sub_mul_choose_div_choose_le_pow h2s hjs
    have hρ_bound : ((ρ : ℝ) ^ (i * j))⁻¹ ≤
        ((ρ : ℝ) ^ (-(s : ℝ) / 2)) ^ i * ((ρ : ℝ) ^ (-(s : ℝ) / 2)) ^ j := by
      have hij_le : ((i * j : ℕ) : ℝ) ≤ (s : ℝ) / 2 * ((i + j : ℕ) : ℝ) := by
        have hi_le : (i : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr his
        have hj_le : (j : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hjs
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
      rw [show ((ρ : ℝ) ^ (i * j))⁻¹ = (ρ : ℝ) ^ (-((i * j : ℕ) : ℝ)) by
            rw [Real.rpow_neg hρ.le, Real.rpow_natCast],
        show ((ρ : ℝ) ^ (-(s : ℝ) / 2)) ^ i * ((ρ : ℝ) ^ (-(s : ℝ) / 2)) ^ j =
            (ρ : ℝ) ^ (-((s : ℝ) / 2 * ((i + j : ℕ) : ℝ))) by
          rw [← pow_add, ← Real.rpow_natCast _ (i + j), ← Real.rpow_mul hρ.le]; congr 1; ring]
      exact Real.rpow_le_rpow_of_exponent_ge hρ ρ.2.2 (by linarith)
    rw [show (Nat.choose (n - s) (s - i) : ℝ) * (Nat.choose s i : ℝ) *
          (Nat.choose (n - s) (s - j) : ℝ) * (Nat.choose s j : ℝ) / ((Nat.choose n s : ℝ) ^ 2) =
        (((Nat.choose (n - s) (s - i) : ℝ) * (Nat.choose s i : ℝ)) / (Nat.choose n s : ℝ)) *
          (((Nat.choose (n - s) (s - j) : ℝ) * (Nat.choose s j : ℝ)) / (Nat.choose n s : ℝ))
        by ring]
    refine (mul_le_mul (mul_le_mul hbi hbj (by positivity) (by positivity))
      hρ_bound (by positivity) (by positivity)).trans_eq ?_
    dsimp only [θ]; rw [bicliqueDecayFactor_def, mul_pow, mul_pow]; ring
  have hgeom : ∑ i ∈ Finset.Icc 1 s, θ ^ i ≤ θ / (1 - θ) := by
    have hbij : (∑ i ∈ Finset.Icc 1 s, θ ^ i) = θ * ∑ k ∈ Finset.range s, θ ^ k := by
      rw [Finset.mul_sum]; symm
      exact Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega),
          by have := Finset.mem_Icc.mp hi; omega⟩)
        (fun k _ ↦ (pow_succ' θ k).symm)
    rw [hbij, le_div_iff₀ (sub_pos.mpr hθ)]
    nlinarith [geom_sum_mul_neg θ s, show 0 ≤ θ * θ ^ s by positivity]
  refine (Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm_le i hi j hj).trans ?_
  rw [show (∑ i ∈ Finset.Icc 1 s, ∑ j ∈ Finset.Icc 1 s, θ ^ i * θ ^ j) =
      (∑ i ∈ Finset.Icc 1 s, θ ^ i) ^ 2 by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hθ0 _) hgeom 2

/-- Explicit power-law upper bound on `bicliqueDecayFactor n s ρ`: when $1 \le n$, $0 < \rho < 1$,
$s \le (2 / 3 - b_0) r_{\mathrm{odds}}(\rho) \log n$, and $s \le n^{1/3}$ with
$2 s \le n / 2$, one has $\mathrm{bicliqueDecayFactor}(n, s, \rho) \le 2 n^{-b_0 / 2}$. -/
theorem bicliqueDecayFactor_le_two_mul_rpow {n s : ℕ} {ρ b₀ : ℝ}
    (hn1 : 1 ≤ n) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hs_odds : (s : ℝ) ≤ (2 / 3 - b₀) * obsOdds ρ * Real.log (n : ℝ))
    (hs_cube : (s : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ))
    (h2s_half : 2 * (s : ℝ) ≤ (n : ℝ) / 2) :
    bicliqueDecayFactor n s ρ ≤ 2 * (n : ℝ) ^ (-b₀ / 2) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have h2s_le : 2 * s ≤ n := by exact_mod_cast (by linarith : (2 * s : ℝ) ≤ (n : ℝ))
  have hns_ge : (n : ℝ) / 2 ≤ ((n - 2 * s : ℕ) : ℝ) := by
    rw [Nat.cast_sub h2s_le, Nat.cast_mul, Nat.cast_ofNat]; linarith
  have hs2_le : (s : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
    calc (s : ℝ) ^ 2 ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg s) hs_cube 2
      _ = (n : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_two, ← Real.rpow_mul hn_pos.le]; norm_num
  have hfrac_le : (s : ℝ) ^ 2 / ((n - 2 * s : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
    calc (s : ℝ) ^ 2 / ((n - 2 * s : ℕ) : ℝ)
        ≤ (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) / 2) :=
          div_le_div₀ (Real.rpow_nonneg hn_pos.le _) hs2_le (by positivity) hns_ge
      _ = 2 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
          rw [show (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) / 2) =
              2 * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-1 : ℝ)) by rw [Real.rpow_neg_one]; ring,
            ← Real.rpow_add hn_pos]
          norm_num
  have hρ_pow_le : ρ ^ (-(s : ℝ) / 2) ≤ (n : ℝ) ^ (1 / 3 - b₀ / 2) := by
    have hodds_pos : 0 < obsOdds ρ := obsOdds_pos hρ0 hρ1
    rw [Real.rpow_def_of_pos hρ0, Real.rpow_def_of_pos hn_pos, Real.exp_le_exp,
      show Real.log ρ * (-(s : ℝ) / 2) = ((s : ℝ) / 2) * Real.log (ρ⁻¹) by rw [Real.log_inv]; ring]
    calc ((s : ℝ) / 2) * Real.log (ρ⁻¹)
        ≤ ((s : ℝ) / 2) * (obsOdds ρ)⁻¹ :=
          mul_le_mul_of_nonneg_left (log_inv_le_inv_obsOdds hρ0 hρ1.ne) (by positivity)
      _ ≤ (((2 / 3 - b₀) * obsOdds ρ * Real.log (n : ℝ)) / 2) * (obsOdds ρ)⁻¹ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs_odds (by norm_num))
            (inv_nonneg.mpr hodds_pos.le)
      _ = Real.log (n : ℝ) * (1 / 3 - b₀ / 2) := by field_simp [hodds_pos.ne']
  rw [bicliqueDecayFactor_def]
  refine (mul_le_mul hfrac_le hρ_pow_le (Real.rpow_nonneg hρ0.le _) (by positivity)).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring

private lemma eventually_biclique_cube_bounds {b₀ : ℝ}
    {ρ : ℕ → unitInterval} {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) {s : ℕ → ℕ}
    (hs : ∀ᶠ n in atTop, (s n : ℝ) ≤
      min ((2 / 3 - b₀) * obsOdds (ρ n : ℝ) * Real.log (n : ℝ)) (a n * (n : ℝ) ^ (1 / 3 : ℝ))) :
    ∀ᶠ n in atTop, 1 ≤ n ∧
      (s n : ℝ) ≤ (2 / 3 - b₀) * obsOdds (ρ n : ℝ) * Real.log (n : ℝ) ∧
      (s n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) ∧
      2 * (s n : ℝ) ≤ (n : ℝ) / 2 ∧ 2 * s n < n ∧ s n ≤ n := by
  have hrpow_two_thirds : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hs,
    (ha.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le,
    hrpow_two_thirds.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
    with n hn1 hsn han hq
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hs_cube : (s n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    (hsn.trans (min_le_right _ _)).trans
      ((mul_le_mul_of_nonneg_right han (Real.rpow_nonneg hn_pos.le _)).trans_eq (one_mul _))
  have hprod : (n : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) = (n : ℝ) ^ (1 / 3 : ℝ) := by
    calc (n : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ))
        = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  have h2s_lt : 2 * s n < n := by exact_mod_cast (by nlinarith : (2 * s n : ℝ) < (n : ℝ))
  exact ⟨hn1, hsn.trans (min_le_left _ _), hs_cube, by nlinarith, h2s_lt, by omega⟩

private lemma tendsto_deltaBar_div_sq_zero_of_decayFactor {ρ : ℕ → unitInterval}
    (hρ0 : ∀ n, 0 < (ρ n : ℝ)) {s : ℕ → ℕ} (h2s : ∀ᶠ n in atTop, 2 * s n < n)
    (hθ_zero : Tendsto (fun n ↦ bicliqueDecayFactor n (s n) (ρ n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ bicliqueDeltaBar n (s n) (ρ n) / (bicliqueMean n (s n) (ρ n)) ^ 2)
      atTop (𝓝 0) := by
  have hupper_zero : Tendsto (fun n ↦ (bicliqueDecayFactor n (s n) (ρ n : ℝ) /
      (1 - bicliqueDecayFactor n (s n) (ρ n : ℝ))) ^ 2) atTop (𝓝 0) := by
    simpa using (hθ_zero.div (tendsto_const_nhds.sub hθ_zero) (by norm_num)).pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_zero
    (Eventually.of_forall fun n ↦
      div_nonneg (bicliqueDeltaBar_nonneg n (s n) (ρ n)) (sq_nonneg _))
    ?_
  filter_upwards [h2s, hθ_zero.eventually (gt_mem_nhds zero_lt_one)] with n h2sn hθ1
  exact bicliqueDeltaBar_div_sq_bicliqueMean_le h2sn (hρ0 n) hθ1

private lemma tendsto_bicliqueCount_pos_one_of_deltaBar_div_sq {ρ : ℕ → unitInterval}
    (hρ0 : ∀ n, 0 < (ρ n : ℝ)) {s : ℕ → ℕ} (hsn_le : ∀ᶠ n in atTop, s n ≤ n)
    (hr_zero : Tendsto (fun n ↦ bicliqueDeltaBar n (s n) (ρ n) / (bicliqueMean n (s n) (ρ n)) ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (setBer((Set.univ : Set (Fin n × Fin n)), ρ n)).real
      {G | 0 < bicliqueCount n (s n) G}) atTop (𝓝 1) := by
  let r : ℕ → ℝ := fun n ↦ bicliqueDeltaBar n (s n) (ρ n) / (bicliqueMean n (s n) (ρ n)) ^ 2
  have hlow_one : Tendsto (fun n ↦ 1 - 2 * r n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hr_zero.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_one tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hsn_le] with n hsn_le_n
  have hr_nn : 0 ≤ r n :=
    div_nonneg (bicliqueDeltaBar_nonneg n (s n) (ρ n)) (sq_nonneg _)
  by_cases hsn0 : s n = 0
  · rw [show {G : Set (Fin n × Fin n) | 0 < bicliqueCount n (s n) G} = Set.univ by
      ext G; simp [hsn0], probReal_univ]; linarith
  · have hsn1 : 1 ≤ s n := Nat.one_le_iff_ne_zero.mpr hsn0
    have hμ_pos : 0 < bicliqueMean n (s n) (ρ n) := by
      rw [bicliqueMean_eq]
      have hC_pos : 0 < (Nat.choose n (s n) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hsn_le_n)
      have hρ_pos : 0 < (ρ n : ℝ) := hρ0 n
      positivity
    have hΔ_pos : 0 < bicliqueDeltaBar n (s n) (ρ n) := by
      refine hμ_pos.trans_le ?_
      rw [bicliqueMean_def, bicliqueDeltaBar_eq_add_jansonDelta hsn1]
      exact le_add_of_nonneg_right (jansonDelta_nonneg _ _ _ _)
    set u := (bicliqueMean n (s n) (ρ n)) ^ 2 / (2 * bicliqueDeltaBar n (s n) (ρ n))
    have hexp_le : Real.exp (-u) ≤ 2 * r n := by
      have hu_inv : u⁻¹ = 2 * r n := by dsimp only [u, r]; field_simp [hμ_pos.ne', hΔ_pos.ne']
      rw [Real.exp_neg, ← hu_inv]
      exact inv_anti₀ (by positivity) ((by linarith : u ≤ u + 1).trans (Real.add_one_le_exp u))
    have hprob := one_sub_exp_le_bicliqueCount_pos_prob (n := n) hsn1 (ρ n)
    rw [neg_div] at hprob; linarith

/-- When $b_0 > 0$, $a_n \to 0$, and
$s_n \le \min\{(2/3 - b_0) r_{\mathrm{odds}}(\rho_n) \log n,\; a_n n^{1/3}\}$, the decay factor
`bicliqueDecayFactor n (s n) (ρ n : ℝ)` converges to $0$ as $n \to \infty$. -/
theorem tendsto_bicliqueDecayFactor_zero {b₀ : ℝ} (hb₀ : 0 < b₀)
    (ρ : ℕ → unitInterval) (hρ : ∀ n, 0 < (ρ n : ℝ) ∧ (ρ n : ℝ) < 1)
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) (s : ℕ → ℕ)
    (hs : ∀ᶠ n in atTop, (s n : ℝ) ≤
      min ((2 / 3 - b₀) * obsOdds (ρ n : ℝ) * Real.log (n : ℝ)) (a n * (n : ℝ) ^ (1 / 3 : ℝ))) :
    Tendsto (fun n ↦ bicliqueDecayFactor n (s n) (ρ n : ℝ)) atTop (𝓝 0) := by
  have hrpow_zero : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-b₀ / 2)) atTop (𝓝 0) := by
    simpa [neg_div] using
      ((tendsto_rpow_neg_atTop (by linarith : 0 < b₀ / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow_zero
    (Eventually.of_forall fun n ↦ bicliqueDecayFactor_nonneg n (s n) (ρ n).2.1) ?_
  filter_upwards [eventually_biclique_cube_bounds ha hs]
    with n ⟨hn1, hs_odds, hs_cube, h2s_half, _, _⟩
  exact bicliqueDecayFactor_le_two_mul_rpow hn1 (hρ n).1 (hρ n).2 hs_odds hs_cube h2s_half

/-- When $b_0 > 0$, $a_n \to 0$, and
$s_n \le \min\{(2/3 - b_0) r_{\mathrm{odds}}(\rho_n) \log n,\; a_n n^{1/3}\}$, the Janson ratio
$\bar{\Delta} / (\mathbb{E} X_{s_n})^2$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_bicliqueDeltaBar_div_sq_bicliqueMean_zero {b₀ : ℝ} (hb₀ : 0 < b₀)
    (ρ : ℕ → unitInterval) (hρ : ∀ n, 0 < (ρ n : ℝ) ∧ (ρ n : ℝ) < 1)
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) (s : ℕ → ℕ)
    (hs : ∀ᶠ n in atTop, (s n : ℝ) ≤
      min ((2 / 3 - b₀) * obsOdds (ρ n : ℝ) * Real.log (n : ℝ)) (a n * (n : ℝ) ^ (1 / 3 : ℝ))) :
    Tendsto (fun n ↦ bicliqueDeltaBar n (s n) (ρ n) / (bicliqueMean n (s n) (ρ n)) ^ 2)
      atTop (𝓝 0) :=
  tendsto_deltaBar_div_sq_zero_of_decayFactor (fun n ↦ (hρ n).1)
    ((eventually_biclique_cube_bounds ha hs).mono fun _ h ↦ h.2.2.2.2.1)
    (tendsto_bicliqueDecayFactor_zero hb₀ ρ hρ a ha s hs)

/-- For any constant $b_0 > 0$, any sequence of observation probabilities $\rho_n \in (0, 1)$, any
diminishing sequence $a_n \to 0$, and any integer sequence
$s_n \le \min\{(2/3 - b_0) r_{\mathrm{odds}}(\rho_n) \log n,\; a_n n^{1/3}\}$, one has
$\lim_{n \to \infty} \mathbb{P}(X_{s_n} > 0) = 1$. -/
theorem lemma4_biclique_count_pos_tendsto_one {b₀ : ℝ} (hb₀ : 0 < b₀)
    (ρ : ℕ → unitInterval) (hρ : ∀ n, 0 < (ρ n : ℝ) ∧ (ρ n : ℝ) < 1)
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) (s : ℕ → ℕ)
    (hs : ∀ᶠ n in atTop, (s n : ℝ) ≤
      min ((2 / 3 - b₀) * obsOdds (ρ n : ℝ) * Real.log (n : ℝ)) (a n * (n : ℝ) ^ (1 / 3 : ℝ))) :
    Tendsto (fun n ↦ (setBer((Set.univ : Set (Fin n × Fin n)), ρ n)).real
      {G | 0 < bicliqueCount n (s n) G}) atTop (𝓝 1) :=
  tendsto_bicliqueCount_pos_one_of_deltaBar_div_sq (fun n ↦ (hρ n).1)
    ((eventually_biclique_cube_bounds ha hs).mono fun _ h ↦ h.2.2.2.2.2)
    (tendsto_bicliqueDeltaBar_div_sq_bicliqueMean_zero hb₀ ρ hρ a ha s hs)

/-- Target biclique size rate
$\min\{\frac{1}{3} r_{\mathrm{odds}}(\rho) \log n,\; \frac{n^{1/3}}{\log n}\}$. -/
noncomputable def prop1BicliqueRate (n : ℕ) (ρ : ℝ) : ℝ :=
  min ((1 / 3 : ℝ) * obsOdds ρ * Real.log (n : ℝ)) ((n : ℝ) ^ (1 / 3 : ℝ) / Real.log (n : ℝ))

theorem prop1BicliqueRate_def (n : ℕ) (ρ : ℝ) :
    prop1BicliqueRate n ρ =
      min ((1 / 3 : ℝ) * obsOdds ρ * Real.log (n : ℝ))
        ((n : ℝ) ^ (1 / 3 : ℝ) / Real.log (n : ℝ)) := by rfl

/-- Integer biclique side length
$s_n = \lfloor \min\{\frac{1}{3} r_{\mathrm{odds}}(\rho) \log n,\;
\frac{n^{1/3}}{\log n}\} \rfloor_+$. -/
noncomputable def prop1BicliqueSize (n : ℕ) (ρ : ℝ) : ℕ := ⌊prop1BicliqueRate n ρ⌋₊

theorem prop1BicliqueSize_def (n : ℕ) (ρ : ℝ) :
    prop1BicliqueSize n ρ = ⌊prop1BicliqueRate n ρ⌋₊ := by rfl

/-- For any sequence of observation probabilities $\rho_n \in (0, 1)$, with probability converging
to $1$ as $n \to \infty$, the random bipartite design graph under `setBer(Set.univ, ρ n)` contains
a balanced biclique of size $s_n \times s_n$ with
$s_n = \lfloor \min\{\frac{1}{3} \frac{\rho_n}{1 - \rho_n} \log n,\;
\frac{n^{1/3}}{\log n}\} \rfloor_+$. -/
theorem prop1_biclique_whp (ρ : ℕ → unitInterval)
    (hρ : ∀ n, 0 < (ρ n : ℝ) ∧ (ρ n : ℝ) < 1) :
    Tendsto (fun n ↦ (setBer((Set.univ : Set (Fin n × Fin n)), ρ n)).real
      {G | 0 < bicliqueCount n (prop1BicliqueSize n (ρ n : ℝ)) G}) atTop (𝓝 1) := by
  let a : ℕ → ℝ := fun n ↦ (Real.log (n : ℝ))⁻¹
  have ha : Tendsto a atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine lemma4_biclique_count_pos_tendsto_one (b₀ := 1 / 3) (by norm_num) ρ hρ a ha
    (fun n ↦ prop1BicliqueSize n (ρ n : ℝ)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn1)
  have hodds_pos : 0 < obsOdds (ρ n : ℝ) := obsOdds_pos (hρ n).1 (hρ n).2
  have hrate_nn : 0 ≤ prop1BicliqueRate n (ρ n : ℝ) := by
    rw [prop1BicliqueRate_def]; exact le_min (by positivity) (by positivity)
  have hfloor : (prop1BicliqueSize n (ρ n : ℝ) : ℝ) ≤ prop1BicliqueRate n (ρ n : ℝ) := by
    rw [prop1BicliqueSize_def]; exact Nat.floor_le hrate_nn
  rwa [show min ((2 / 3 - (1 / 3 : ℝ)) * obsOdds (ρ n : ℝ) * Real.log (n : ℝ))
      (a n * (n : ℝ) ^ (1 / 3 : ℝ)) = prop1BicliqueRate n (ρ n : ℝ) by
    rw [prop1BicliqueRate_def]; dsimp only [a]; congr 1 <;> ring]

private lemma log_le_inv_mul_rpow {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Real.log x ≤ c⁻¹ * x ^ c := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx c)
  rw [Real.log_rpow hx c] at h
  have hmul : c * Real.log x ≤ x ^ c := by linarith
  calc Real.log x = c⁻¹ * (c * Real.log x) := by field_simp [hc.ne']
    _ ≤ c⁻¹ * x ^ c := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc.le)

/-- Constant missingness regime: for any fixed $\rho \in (0, 1)$, for all sufficiently large $n$,
$\mathrm{prop1BicliqueRate}(n, \rho) = \frac{1}{3} r_{\mathrm{odds}}(\rho) \log n$. -/
theorem prop1BicliqueRate_const_eventually {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    ∀ᶠ n : ℕ in atTop,
      prop1BicliqueRate n ρ = (1 / 3 : ℝ) * obsOdds ρ * Real.log (n : ℝ) := by
  have hodds_pos : 0 < obsOdds ρ := obsOdds_pos h0 h1
  have hlim : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 3 : ℝ))
      atTop (𝓝 0) := by
    have hrpow : Tendsto (fun n : ℕ ↦ 81 * (n : ℝ) ^ (-(1 / 9 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 9)).comp
        tendsto_natCast_atTop_atTop).const_mul 81
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow
      (Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn1)
    have hlog_le : Real.log (n : ℝ) ≤ 9 * (n : ℝ) ^ (1 / 9 : ℝ) := by
      simpa using log_le_inv_mul_rpow hn_pos (by norm_num : (0 : ℝ) < 1 / 9)
    have hsq_le : (Real.log (n : ℝ)) ^ 2 ≤ 81 * (n : ℝ) ^ (2 / 9 : ℝ) := by
      calc (Real.log (n : ℝ)) ^ 2 ≤ (9 * (n : ℝ) ^ (1 / 9 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hlog_nn hlog_le 2
        _ = 81 * (n : ℝ) ^ (2 / 9 : ℝ) := by
            rw [mul_pow, ← Real.rpow_two ((n : ℝ) ^ (1 / 9 : ℝ)), ← Real.rpow_mul hn_pos.le]
            norm_num
    calc (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 3 : ℝ)
        ≤ (81 * (n : ℝ) ^ (2 / 9 : ℝ)) / (n : ℝ) ^ (1 / 3 : ℝ) :=
          div_le_div_of_nonneg_right hsq_le (Real.rpow_nonneg hn_pos.le _)
      _ = 81 * (n : ℝ) ^ (-(1 / 9 : ℝ)) := by
          rw [mul_div_assoc, ← Real.rpow_sub hn_pos]; norm_num
  filter_upwards [eventually_gt_atTop 1,
    hlim.eventually (gt_mem_nhds (div_pos (by norm_num : (0 : ℝ) < 3) hodds_pos))] with n hn1 hlt
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_one.trans hn1)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hn1)
  rw [prop1BicliqueRate_def, min_eq_left_iff, le_div_iff₀ hlog_pos]
  rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos hn_pos _) hodds_pos] at hlt; nlinarith

/-- Slow-odds diminishing missingness regime: when $n > 1$ and
$r_{\mathrm{odds}}(\rho) \le \frac{3 n^{1/3}}{(\log n)^2}$, the biclique rate equals
$\frac{1}{3} r_{\mathrm{odds}}(\rho) \log n$. -/
theorem prop1BicliqueRate_eq_of_obsOdds_le {n : ℕ} (hn : 1 < n) {ρ : ℝ}
    (h : obsOdds ρ ≤ 3 * (n : ℝ) ^ (1 / 3 : ℝ) / (Real.log (n : ℝ)) ^ 2) :
    prop1BicliqueRate n ρ = (1 / 3 : ℝ) * obsOdds ρ * Real.log (n : ℝ) := by
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hn)
  rw [prop1BicliqueRate_def, min_eq_left_iff, le_div_iff₀ hlog_pos]
  rw [le_div_iff₀ (sq_pos_of_pos hlog_pos)] at h; nlinarith

/-- Fast-odds diminishing missingness regime: when $n > 1$ and
$r_{\mathrm{odds}}(\rho) \ge \frac{3 n^{1/3}}{(\log n)^2}$, the biclique rate saturates at
$\frac{n^{1/3}}{\log n}$. -/
theorem prop1BicliqueRate_eq_of_le_obsOdds {n : ℕ} (hn : 1 < n) {ρ : ℝ}
    (h : 3 * (n : ℝ) ^ (1 / 3 : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ obsOdds ρ) :
    prop1BicliqueRate n ρ = (n : ℝ) ^ (1 / 3 : ℝ) / Real.log (n : ℝ) := by
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hn)
  rw [prop1BicliqueRate_def, min_eq_right_iff, div_le_iff₀ hlog_pos]
  rw [div_le_iff₀ (sq_pos_of_pos hlog_pos)] at h; nlinarith

end FallingRatioAndAsymptoticRates

/-! ### 4. Largest balanced biclique size, measurable selector, and divergence in probability -/

section MaxBalancedBiclique

private lemma le_of_bicliqueCount_pos {n s : ℕ} {G : Set (Fin n × Fin n)}
    (h : 0 < bicliqueCount n s G) : s ≤ n := by
  obtain ⟨I, _, hI, _, _⟩ := pos_bicliqueCount_iff_exists_biclique.mp h
  simpa [hI] using Finset.card_le_card (Finset.subset_univ I)

/-- Existence of a balanced biclique is downward monotone in the side length: if $s_1 \le s_2$
and $0 < \mathrm{bicliqueCount}(n, s_2, G)$, then $0 < \mathrm{bicliqueCount}(n, s_1, G)$. -/
theorem bicliqueCount_pos_mono {n s₁ s₂ : ℕ} {G : Set (Fin n × Fin n)}
    (hs : s₁ ≤ s₂) (h : 0 < bicliqueCount n s₂ G) :
    0 < bicliqueCount n s₁ G := by
  rw [pos_bicliqueCount_iff_exists_biclique] at h ⊢
  obtain ⟨I₂, J₂, hI₂, hJ₂, hsub⟩ := h
  obtain ⟨I₁, hI₁_sub, hI₁_card⟩ := Finset.exists_subset_card_eq (hI₂ ▸ hs)
  obtain ⟨J₁, hJ₁_sub, hJ₁_card⟩ := Finset.exists_subset_card_eq (hJ₂ ▸ hs)
  refine ⟨I₁, J₁, hI₁_card, hJ₁_card, fun p hp ↦ hsub ?_⟩
  rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
  exact Finset.mem_product.mpr ⟨hI₁_sub hp1, hJ₁_sub hp2⟩

/-- Largest side length $s \le n$ with a balanced $s \times s$ biclique $I \times J \subseteq G$. -/
noncomputable def maxBalancedBicliqueSize {n : ℕ} (G : Set (Fin n × Fin n)) : ℕ :=
  let _ : DecidablePred (fun s ↦ 0 < bicliqueCount n s G) := Classical.decPred _
  ((Finset.range (n + 1)).filter (fun s ↦ 0 < bicliqueCount n s G)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), by simp⟩⟩

/-- The largest balanced biclique side length `maxBalancedBicliqueSize G` is at most $n$. -/
theorem maxBalancedBicliqueSize_le {n : ℕ} (G : Set (Fin n × Fin n)) :
    maxBalancedBicliqueSize G ≤ n := by
  dsimp only [maxBalancedBicliqueSize]
  let _ : DecidablePred (fun s ↦ 0 < bicliqueCount n s G) := Classical.decPred _
  exact Finset.max'_le _ _ _ fun s hs ↦
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)

/-- `G` contains at least one balanced biclique of side length `maxBalancedBicliqueSize G`. -/
theorem bicliqueCount_maxBalancedBicliqueSize_pos {n : ℕ} (G : Set (Fin n × Fin n)) :
    0 < bicliqueCount n (maxBalancedBicliqueSize G) G := by
  dsimp only [maxBalancedBicliqueSize]
  let _ : DecidablePred (fun s ↦ 0 < bicliqueCount n s G) := Classical.decPred _
  have hne : ((Finset.range (n + 1)).filter (fun s ↦ 0 < bicliqueCount n s G)).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), by simp⟩⟩
  exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2

/-- A balanced $s \times s$ biclique exists in `G` iff $s \le
\mathrm{maxBalancedBicliqueSize}(G)$. -/
theorem le_maxBalancedBicliqueSize_iff {n s : ℕ} {G : Set (Fin n × Fin n)} :
    s ≤ maxBalancedBicliqueSize G ↔ 0 < bicliqueCount n s G := by
  refine ⟨fun hs ↦ bicliqueCount_pos_mono hs (bicliqueCount_maxBalancedBicliqueSize_pos G),
    fun hpos ↦ ?_⟩
  have hsn : s < n + 1 := Nat.lt_succ_of_le (le_of_bicliqueCount_pos hpos)
  dsimp only [maxBalancedBicliqueSize]
  let _ : DecidablePred (fun s ↦ 0 < bicliqueCount n s G) := Classical.decPred _
  exact Finset.le_max' _ s (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsn, hpos⟩)

/-- Existence of $(I, J)$ with $|I| = |J| = \mathrm{maxBalancedBicliqueSize}(G)$ and
$I \times J \subseteq G$. -/
theorem exists_maxBalancedBiclique {n : ℕ} (G : Set (Fin n × Fin n)) :
    ∃ P : Finset (Fin n) × Finset (Fin n), #P.1 = maxBalancedBicliqueSize G ∧
      #P.2 = maxBalancedBicliqueSize G ∧
      ((P.1 ×ˢ P.2 : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) ⊆ G := by
  obtain ⟨I, J, hI, hJ, hsub⟩ :=
    pos_bicliqueCount_iff_exists_biclique.mp (bicliqueCount_maxBalancedBicliqueSize_pos G)
  exact ⟨(I, J), hI, hJ, hsub⟩

/-- Selector returning $(I_1(G), J_1(G))$ with $|I_1(G)| = |J_1(G)| =
\mathrm{maxBalancedBicliqueSize}(G)$ and $I_1(G) \times J_1(G) \subseteq G$. -/
noncomputable def chooseMaxBalancedBiclique {n : ℕ} (G : Set (Fin n × Fin n)) :
    Finset (Fin n) × Finset (Fin n) := (exists_maxBalancedBiclique G).choose

@[simp, grind =]
theorem card_fst_chooseMaxBalancedBiclique {n : ℕ} (G : Set (Fin n × Fin n)) :
    #(chooseMaxBalancedBiclique G).1 = maxBalancedBicliqueSize G := by
  exact (exists_maxBalancedBiclique G).choose_spec.1

@[simp, grind =]
theorem card_snd_chooseMaxBalancedBiclique {n : ℕ} (G : Set (Fin n × Fin n)) :
    #(chooseMaxBalancedBiclique G).2 = maxBalancedBicliqueSize G := by
  exact (exists_maxBalancedBiclique G).choose_spec.2.1

/-- Every cell of `(chooseMaxBalancedBiclique G).1 ×ˢ (chooseMaxBalancedBiclique G).2` is in `G`. -/
theorem chooseMaxBalancedBiclique_subset {n : ℕ} (G : Set (Fin n × Fin n)) :
    (((chooseMaxBalancedBiclique G).1 ×ˢ (chooseMaxBalancedBiclique G).2 :
        Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) ⊆ G := by
  exact (exists_maxBalancedBiclique G).choose_spec.2.2

/-- Under `maskOfSet G`, `chooseMaxBalancedBiclique G` forms a fully observed block. -/
theorem isFullyObservedBlock_chooseMaxBalancedBiclique {n : ℕ}
    (G : Set (Fin n × Fin n)) [DecidablePred (· ∈ G)] :
    IsFullyObservedBlock (maskOfSet G)
      (chooseMaxBalancedBiclique G).1 (chooseMaxBalancedBiclique G).2 := by
  rw [isFullyObservedBlock_iff_subset_observedSet, observedSet_maskOfSet]
  exact chooseMaxBalancedBiclique_subset G

/-- `maxBalancedBicliqueSize` is measurable on `Set (Fin n × Fin n)`. -/
@[fun_prop]
theorem measurable_maxBalancedBicliqueSize {n : ℕ} :
    Measurable (maxBalancedBicliqueSize (n := n)) :=
  measurable_of_set_finProd maxBalancedBicliqueSize

/-- `chooseMaxBalancedBiclique` is measurable on `Set (Fin n × Fin n)`. -/
@[fun_prop]
theorem measurable_chooseMaxBalancedBiclique {n : ℕ} :
    Measurable (chooseMaxBalancedBiclique (n := n)) :=
  measurable_of_set_finProd chooseMaxBalancedBiclique

/-- With probability converging to $1$ under `setBer(Set.univ, ρ n)`, `maxBalancedBicliqueSize G`
is at least `prop1BicliqueSize n (ρ n : ℝ)`. -/
theorem prop1_maxBalancedBicliqueSize_whp (ρ : ℕ → unitInterval)
    (hρ : ∀ n, 0 < (ρ n : ℝ) ∧ (ρ n : ℝ) < 1) :
    Tendsto (fun n ↦ (setBer((Set.univ : Set (Fin n × Fin n)), ρ n)).real
      {G | prop1BicliqueSize n (ρ n : ℝ) ≤ maxBalancedBicliqueSize G}) atTop (𝓝 1) := by
  simpa only [le_maxBalancedBicliqueSize_iff] using prop1_biclique_whp ρ hρ

private lemma tendsto_bicliqueDecayFactor_const_zero {ρ : ℕ → unitInterval}
    (hρ : ∀ n, 0 < (ρ n : ℝ) ∧ (ρ n : ℝ) < 1)
    (hs1 : ∀ᶠ n in atTop, 1 ≤ prop1BicliqueSize n (ρ n : ℝ)) {M : ℕ} (hM : 1 ≤ M) :
    Tendsto (fun n ↦ bicliqueDecayFactor n M (ρ n : ℝ)) atTop (𝓝 0) := by
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  let C : ℝ := 2 * (M : ℝ) ^ 2 * (1 + 2 * (M : ℝ) / 3) ^ M
  have hrpow_zero : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow_zero
    (Eventually.of_forall fun n ↦ bicliqueDecayFactor_nonneg n M (ρ n).2.1) ?_
  filter_upwards [eventually_ge_atTop (max 2 (4 * M)), hs1] with n hn hs1n
  have hn2 : 2 ≤ n := (le_max_left 2 (4 * M)).trans hn
  have hn4M : 4 * M ≤ n := (le_max_right 2 (4 * M)).trans hn
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < n))
  have hρ0 : 0 < (ρ n : ℝ) := (hρ n).1
  have hρ1 : (ρ n : ℝ) < 1 := (hρ n).2
  have hodds_pos : 0 < obsOdds (ρ n : ℝ) := obsOdds_pos hρ0 hρ1
  have hrate_nn : 0 ≤ prop1BicliqueRate n (ρ n : ℝ) := by
    rw [prop1BicliqueRate_def]; exact le_min (by positivity) (by positivity)
  have h1_le_odds : (1 : ℝ) ≤ (1 / 3 : ℝ) * obsOdds (ρ n : ℝ) * Real.log (n : ℝ) := by
    refine (Nat.one_le_cast.mpr hs1n).trans ?_
    rw [prop1BicliqueSize_def]; refine (Nat.floor_le hrate_nn).trans ?_
    rw [prop1BicliqueRate_def]; exact min_le_left _ _
  have hinv_odds_le : (obsOdds (ρ n : ℝ))⁻¹ ≤ Real.log (n : ℝ) / 3 := by
    rw [inv_le_iff_one_le_mul₀' hodds_pos]; linarith
  have hinv_ρ_le : (ρ n : ℝ)⁻¹ ≤ 1 + Real.log (n : ℝ) / 3 := by
    linarith [one_add_inv_obsOdds hρ0.ne' hρ1.ne]
  let α : ℝ := 1 / (2 * (M : ℝ))
  have h1_le_rpow : (1 : ℝ) ≤ (n : ℝ) ^ α :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) (by positivity)
  have hlog_le : Real.log (n : ℝ) ≤ 2 * (M : ℝ) * (n : ℝ) ^ α := by
    have h := log_le_inv_mul_rpow hn_pos (show 0 < α by positivity)
    rwa [show α⁻¹ = 2 * (M : ℝ) by dsimp only [α]; field_simp [hM_pos.ne']] at h
  have hbase_le : 1 + Real.log (n : ℝ) / 3 ≤ (1 + 2 * (M : ℝ) / 3) * (n : ℝ) ^ α := by nlinarith
  have hρ_pow_le :
      (ρ n : ℝ) ^ (-(M : ℝ) / 2) ≤ (1 + 2 * (M : ℝ) / 3) ^ M * (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h_exp : (ρ n : ℝ) ^ (-(M : ℝ) / 2) ≤ ((ρ n : ℝ)⁻¹) ^ M := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hρ0.le]
      exact Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le (by linarith)
    have h_rpow_M : ((n : ℝ) ^ α) ^ M = (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ α) M, ← Real.rpow_mul hn_pos.le]
      congr 1; dsimp only [α]; field_simp [hM_pos.ne']
    exact h_exp.trans ((pow_le_pow_left₀ (by positivity) (hinv_ρ_le.trans hbase_le) M).trans_eq
      (by rw [mul_pow, h_rpow_M]))
  have hns_ge : (n : ℝ) / 2 ≤ ((n - 2 * M : ℕ) : ℝ) := by
    have h4M_real : 4 * (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4M
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]; linarith
  have hfrac_le :
      (M : ℝ) ^ 2 / ((n - 2 * M : ℕ) : ℝ) ≤ 2 * (M : ℝ) ^ 2 * (n : ℝ) ^ (-1 : ℝ) := by
    refine (div_le_div₀ (by positivity) le_rfl (by positivity) hns_ge).trans_eq ?_
    rw [Real.rpow_neg_one]; ring
  rw [bicliqueDecayFactor_def]
  refine (mul_le_mul hfrac_le hρ_pow_le (Real.rpow_nonneg hρ0.le _) (by positivity)).trans_eq ?_
  rw [show (2 * (M : ℝ) ^ 2 * (n : ℝ) ^ (-1 : ℝ)) *
      ((1 + 2 * (M : ℝ) / 3) ^ M * (n : ℝ) ^ (1 / 2 : ℝ)) =
    C * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) by dsimp only [C]; ring,
    ← Real.rpow_add hn_pos]
  norm_num

/-- Whenever $\rho_n \in (0, 1)$ satisfies `1 ≤ prop1BicliqueSize n (ρ n : ℝ)` eventually, for every
fixed $M \in \mathbb{N}$ the probability that `maxBalancedBicliqueSize G ≥ M` under
`setBer(Set.univ, ρ n)` converges to $1$ as $n \to \infty$. -/
theorem tendsto_maxBalancedBicliqueSize_ge_const_one (ρ : ℕ → unitInterval)
    (hρ : ∀ n, 0 < (ρ n : ℝ) ∧ (ρ n : ℝ) < 1)
    (hs1 : ∀ᶠ n in atTop, 1 ≤ prop1BicliqueSize n (ρ n : ℝ)) (M : ℕ) :
    Tendsto (fun n ↦ (setBer((Set.univ : Set (Fin n × Fin n)), ρ n)).real
      {G | M ≤ maxBalancedBicliqueSize G}) atTop (𝓝 1) := by
  by_cases hM0 : M = 0
  · subst hM0
    simp only [show ∀ n, {G : Set (Fin n × Fin n) | 0 ≤ maxBalancedBicliqueSize G} = Set.univ from
      fun _ ↦ by ext; simp, probReal_univ]
    exact tendsto_const_nhds
  · simp only [le_maxBalancedBicliqueSize_iff]
    refine tendsto_bicliqueCount_pos_one_of_deltaBar_div_sq (fun n ↦ (hρ n).1)
      ((eventually_ge_atTop M).mono fun _ h ↦ h) ?_
    exact tendsto_deltaBar_div_sq_zero_of_decayFactor (fun n ↦ (hρ n).1)
      ((eventually_gt_atTop (2 * M)).mono fun _ h ↦ h)
      (tendsto_bicliqueDecayFactor_const_zero hρ hs1 (Nat.one_le_iff_ne_zero.mpr hM0))

/-- For any sequence $\rho_n \in (0, 1)$ bounded below eventually by $c > 0$ (covering both
constant $\rho \in (0, 1)$ and diminishing missingness $1 - \rho_n \to 0$ in Scenarios (i)–(iii)),
`prop1BicliqueSize n (ρ n : ℝ)` diverges to $\infty$. -/
theorem tendsto_prop1BicliqueSize_of_eventually_ge (ρ : ℕ → unitInterval)
    (hρ : ∀ n, 0 < (ρ n : ℝ) ∧ (ρ n : ℝ) < 1) {c : ℝ} (hc : 0 < c)
    (hρ_ge : ∀ᶠ n in atTop, c ≤ (ρ n : ℝ)) :
    Tendsto (fun n ↦ prop1BicliqueSize n (ρ n : ℝ)) atTop atTop := by
  let c₀ := min c (1 / 2)
  have hc₀_pos : 0 < c₀ := lt_min hc (by norm_num)
  have hc₀_lt : c₀ < 1 := (min_le_right c (1 / 2)).trans_lt (by norm_num)
  have h1c₀ : 0 < 1 - c₀ := sub_pos.mpr hc₀_lt
  have hmin : Tendsto (fun n : ℕ ↦
      min ((1 / 3 : ℝ) * (c / (1 - c₀)) * Real.log (n : ℝ))
        ((n : ℝ) ^ (1 / 3 : ℝ) / Real.log (n : ℝ))) atTop atTop := by
    have hlog : Tendsto (fun n : ℕ ↦
        (1 / 3 : ℝ) * (c / (1 - c₀)) * Real.log (n : ℝ)) atTop atTop :=
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity))
    have hrpow_ratio : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ) / Real.log (n : ℝ))
        atTop atTop := by
      have hlim : Tendsto (fun n : ℕ ↦ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) atTop atTop :=
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
          tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
      refine tendsto_atTop_mono' atTop ?_ hlim
      filter_upwards [eventually_gt_atTop 1] with n hn1
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans hn1)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hn1)
      have hlog_le : Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ (1 / 6 : ℝ) := by
        simpa using log_le_inv_mul_rpow hn_pos (by norm_num : (0 : ℝ) < 1 / 6)
      rw [le_div_iff₀ hlog_pos]
      calc (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) * Real.log (n : ℝ)
          ≤ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) * (6 * (n : ℝ) ^ (1 / 6 : ℝ)) := by gcongr
        _ = (n : ℝ) ^ (1 / 3 : ℝ) := by
            rw [show (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) * (6 * (n : ℝ) ^ (1 / 6 : ℝ)) =
                (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) by ring,
              ← Real.rpow_add hn_pos]
            norm_num
    refine tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [hlog.eventually_ge_atTop B, hrpow_ratio.eventually_ge_atTop B] with n h1 h2
    exact le_min h1 h2
  have hc₀_le : c₀ ≤ c := min_le_left c (1 / 2)
  have hrate : Tendsto (fun n ↦ prop1BicliqueRate n (ρ n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hmin
    filter_upwards [eventually_ge_atTop 1, hρ_ge] with n hn1 hcn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn1)
    have hρ1 : (ρ n : ℝ) < 1 := (hρ n).2
    have hodds_ge : c / (1 - c₀) ≤ obsOdds (ρ n : ℝ) := by
      rw [obsOdds_def]
      exact div_le_div₀ (hc.le.trans hcn) hcn (sub_pos.mpr hρ1) (by linarith)
    rw [prop1BicliqueRate_def]
    exact min_le_min (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hodds_ge (by positivity)) hlog_nn) le_rfl
  simp_rw [prop1BicliqueSize_def]
  exact tendsto_nat_floor_atTop.comp hrate

end MaxBalancedBiclique

end Papers.arxiv_2601_08610
