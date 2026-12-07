module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guorui Ma, Zhifei Yan, "Sharp threshold for
   Hamilton cycles in randomly perturbed sparse graphs", arXiv:2605.29553 (v2),
   https://arxiv.org/abs/2605.29553. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PosaRotation.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Papers.arxiv_2605_29553.Expansion
public import Papers.arxiv_2605_29553.Sharpness

import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Hamiltonian.BlockMarginals
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Hamiltonian.Sprinkling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sharp Hamiltonicity Threshold for Randomly Perturbed Sparse Graphs

This module formalizes the deterministic union-expander synthesis
(`connected_and_expander_of_union`), the super-logarithmic random-graph regime
(`supercritical_log_regime`), and the main sharp Hamiltonicity threshold theorem (`thm_main`,
`thm_main_of_forall`) for randomly perturbed sparse graphs `G_α ∪ G(n, p)`, together with concrete
intended-domain witnesses (`thm_main_intended_witness`, `thm_main_bounded_alpha_witness`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_29553.connected_and_expander_of_union`: deterministic synthesis showing that
  combining a minimum-degree-`d` graph `G` with a random graph `R₁` satisfying `(E1)`--`(E3)`
  yields a connected graph `G ⊔ R₁` satisfying `#(N(X) \ X) ≥ 2 * #X` for all `1 ≤ #X ≤ |V| / 4`.
* `Papers.arxiv_2605_29553.supercritical_log_regime`: high-probability Hamiltonicity of `G n ⊔ R`
  when `(Real.log n + 2 * Real.log (Real.log n)) / n ≤ p n` eventually.
* `Papers.arxiv_2605_29553.thm_main`, `Papers.arxiv_2605_29553.thm_main_of_forall`: sharp
  Hamiltonicity threshold showing that for `ε > 0`, `α n > 0` eventually, `α n → 0`,
  `δ(G n) ≥ α n * n`, and `p n ≥ (1 + ε) * log(1 / α n) / n`, the perturbed graph `G n ⊔ R` is
  Hamiltonian with probability tending to `1`.
* `Papers.arxiv_2605_29553.thm_main_intended_witness`,
  `Papers.arxiv_2605_29553.thm_main_bounded_alpha_witness`: concrete intended-domain witnesses in
  both the sub-logarithmic (`α n = (Real.log (n + 4))⁻¹`) and bounded-`α n`
  (`α n = (n + 2)⁻¹`) regimes.

## Source correspondence

Corresponds to `HCbbl2.tex`:
* Section 1 & Section 4 (`\label{sec:proof}`, Claim and Proof of Theorem 1):
  `connected_and_expander_of_union`, `thm_main`, `thm_main_of_forall`.
* Section 5 (`\label{sec:sharpness}`, Remark): `supercritical_log_regime`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_29553

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Deterministic Union Expander Synthesis (Section 4 Claim) -/

section UnionExpander

private lemma union_externalNeighborFinset_ge_of_small {V : Type*} [Fintype V]
    (G R₁ : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (hmin : d ≤ G.minDegree) (X : Finset V) (hx1 : 1 ≤ X.card)
    (hx_small : (X.card : ℝ) ≤ (d : ℝ) / 3) :
    2 * X.card ≤ #((G ⊔ R₁).externalNeighborFinset X) := by
  classical
  have h3x : 3 * X.card ≤ d := by
    have hreal : (3 : ℝ) * (X.card : ℝ) ≤ (d : ℝ) := by linarith
    exact_mod_cast hreal
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
  have hsub : G.neighborFinset x₀ \ X ⊆ (G ⊔ R₁).externalNeighborFinset X := by
    intro y hy
    rw [Finset.mem_sdiff, mem_neighborFinset] at hy
    rw [mem_externalNeighborFinset_iff]
    exact ⟨hy.2, x₀, hx₀, (sup_adj G R₁ x₀ y).mpr (Or.inl hy.1)⟩
  have hsdiff_eq : G.neighborFinset x₀ \ X = G.neighborFinset x₀ \ X.erase x₀ := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_erase, ne_eq]
    refine ⟨fun ⟨hyN, hyX⟩ ↦ ⟨hyN, fun h ↦ hyX h.2⟩, fun ⟨hyN, hyE⟩ ↦ ⟨hyN, fun hyX ↦ ?_⟩⟩
    by_cases hyx : y = x₀
    · rw [mem_neighborFinset] at hyN
      exact G.loopless.irrefl x₀ (hyx ▸ hyN)
    · exact hyE ⟨hyx, hyX⟩
  have hcard1 : #(G.neighborFinset x₀ \ X) ≤ #((G ⊔ R₁).externalNeighborFinset X) :=
    Finset.card_le_card hsub
  have hcard2 : G.degree x₀ - (X.card - 1) ≤ #(G.neighborFinset x₀ \ X) := by
    rw [hsdiff_eq, ← card_neighborFinset_eq_degree, ← Finset.card_erase_of_mem hx₀]
    exact tsub_le_iff_right.mpr Finset.card_le_card_sdiff_add_card
  have hdeg_x₀ : d ≤ G.degree x₀ := hmin.trans (G.minDegree_le_degree x₀)
  omega

private lemma union_externalNeighborFinset_ge_all {V : Type*} [Fintype V]
    (G R₁ : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (K lam₁ : ℝ) (hK_pos : 0 < K) (hmin : d ≤ G.minDegree)
    (hE1 : HasExpansionPropE1 R₁ K d lam₁) (hE2 : HasExpansionPropE2 R₁ K lam₁)
    (hKd : K / lam₁ ≤ 1 / 3) (hKlam : 2 * K ≤ lam₁)
    (X : Finset V) (hX_le : (X.card : ℝ) ≤ (Fintype.card V : ℝ) / 4) :
    2 * X.card ≤ #((G ⊔ R₁).externalNeighborFinset X) := by
  rcases Nat.eq_zero_or_pos X.card with hx0 | hx1
  · rw [hx0]
    simp
  · by_cases hx_small : (X.card : ℝ) ≤ (d : ℝ) / 3
    · exact union_externalNeighborFinset_ge_of_small G R₁ d hmin X hx1 hx_small
    · push Not at hx_small
      have hsub_R : R₁.externalNeighborFinset X ⊆ (G ⊔ R₁).externalNeighborFinset X :=
        externalNeighborFinset_mono le_sup_right X
      by_cases hx_med : (X.card : ℝ) ≤ K * (Fintype.card V : ℝ) / (2 * lam₁)
      · have hKd_le : K * (d : ℝ) / lam₁ ≤ (d : ℝ) / 3 := by
          calc K * (d : ℝ) / lam₁
              = (K / lam₁) * (d : ℝ) := by ring
            _ ≤ (1 / 3 : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_right hKd (Nat.cast_nonneg d)
            _ = (d : ℝ) / 3 := by ring
        have hlt := (hasExpansionPropE1_iff_externalNeighborFinset R₁ K d lam₁).mp hE1 X
          (hKd_le.trans hx_small.le) hx_med
        have h2_le : 2 * (X.card : ℝ) ≤ lam₁ * (X.card : ℝ) / K := by
          rw [le_div_iff₀ hK_pos, mul_assoc, mul_comm (X.card : ℝ) K, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hKlam (Nat.cast_nonneg X.card)
        have h2_lt : ((2 * X.card : ℕ) : ℝ) < (#(R₁.externalNeighborFinset X) : ℝ) := by
          push_cast
          linarith
        exact (Nat.cast_lt.mp h2_lt).le.trans (Finset.card_le_card hsub_R)
      · push Not at hx_med
        have hlt := (hasExpansionPropE2_iff_externalNeighborFinset R₁ K lam₁).mp hE2 X hx_med hX_le
        have h2_lt : ((2 * X.card : ℕ) : ℝ) < (#(R₁.externalNeighborFinset X) : ℝ) := by
          push_cast
          linarith
        exact (Nat.cast_lt.mp h2_lt).le.trans (Finset.card_le_card hsub_R)

/-- Deterministic synthesis of connectivity and `|V| / 4`-bounded `2`-expansion for the graph
union `G ⊔ R₁`, combining minimum degree `d ≤ G.minDegree` with `(E1)`--`(E3)` on `R₁`. -/
theorem connected_and_expander_of_union {V : Type*} [Fintype V]
    (hV : 1 ≤ Fintype.card V)
    (G R₁ : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (K lam₁ : ℝ)
    (hK_pos : 0 < K)
    (hmin : d ≤ G.minDegree)
    (hE1 : HasExpansionPropE1 R₁ K d lam₁)
    (hE2 : HasExpansionPropE2 R₁ K lam₁)
    (hE3 : HasExpansionPropE3 R₁)
    (hKd : K / lam₁ ≤ 1 / 3)
    (hKlam : 2 * K ≤ lam₁) :
    (G ⊔ R₁).Connected ∧
      ∀ X : Finset V, 1 ≤ X.card → (X.card : ℝ) ≤ (Fintype.card V : ℝ) / 4 →
        2 * X.card ≤ #((G ⊔ R₁).externalNeighborFinset X) := by
  classical
  have hexp : ∀ X : Finset V, (X.card : ℝ) ≤ (Fintype.card V : ℝ) / 4 →
      2 * X.card ≤ #((G ⊔ R₁).externalNeighborFinset X) :=
    union_externalNeighborFinset_ge_all G R₁ d K lam₁ hK_pos hmin hE1 hE2 hKd hKlam
  refine ⟨?_, fun X _ hX ↦ hexp X hX⟩
  rw [connected_iff_exists_forall_reachable]
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  refine ⟨v₀, fun v ↦ ?_⟩
  by_contra hnot
  let C : Finset V := Finset.univ.filter fun w ↦ (G ⊔ R₁).Reachable v₀ w
  let D : Finset V := Finset.univ.filter fun w ↦ (G ⊔ R₁).Reachable v w
  have hv₀C : v₀ ∈ C := by simp [C]
  have hvD : v ∈ D := by simp [D]
  have hC_pos : 0 < C.card := Finset.card_pos.mpr ⟨v₀, hv₀C⟩
  have hD_pos : 0 < D.card := Finset.card_pos.mpr ⟨v, hvD⟩
  have hdisj : Disjoint C D := by
    rw [Finset.disjoint_left]
    intro w hwC hwD
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hwC
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hwD
    exact hnot (hwC.trans hwD.symm)
  have hC_ext : (G ⊔ R₁).externalNeighborFinset C = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨hyC, x, hxC, hadj⟩ := ((G ⊔ R₁).mem_externalNeighborFinset_iff).mp hy
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hxC hyC
    exact hyC (hxC.trans hadj.reachable)
  have hD_ext : (G ⊔ R₁).externalNeighborFinset D = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨hyD, x, hxD, hadj⟩ := ((G ⊔ R₁).mem_externalNeighborFinset_iff).mp hy
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hxD hyD
    exact hyD (hxD.trans hadj.reachable)
  have hC_gt : (Fintype.card V : ℝ) / 4 < (C.card : ℝ) := by
    by_contra! hle
    have hexpC := hexp C hle
    rw [hC_ext, Finset.card_empty] at hexpC
    omega
  have hD_gt : (Fintype.card V : ℝ) / 4 < (D.card : ℝ) := by
    by_contra! hle
    have hexpD := hexp D hle
    rw [hD_ext, Finset.card_empty] at hexpD
    omega
  obtain ⟨a, haC, b, hbD, hadjR⟩ := hE3 C D hdisj hC_gt.le hD_gt.le
  have hadjH : (G ⊔ R₁).Adj a b := (sup_adj G R₁ a b).mpr (Or.inr hadjR)
  have hbC : b ∈ C := by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at haC ⊢
    exact haC.trans hadjH.reachable
  exact Finset.disjoint_left.mp hdisj hbC hbD

end UnionExpander

/-! ### 2. Super-Logarithmic Regime and Two-Round Sprinkling Helpers -/

section MainHelpers

private noncomputable def clampUnit (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 x), le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩

private lemma clampUnit_le_of_nonneg_of_le {x : ℝ} {q : unitInterval}
    (hxq : x ≤ (q : ℝ)) : clampUnit x ≤ q := by
  change max 0 (min 1 x) ≤ (q : ℝ)
  exact max_le q.2.1 ((min_le_right 1 x).trans hxq)

private lemma coe_clampUnit_of_mem {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((clampUnit x : unitInterval) : ℝ) = x := by
  simp [clampUnit, min_eq_right hx1, max_eq_right hx0]

private lemma clampUnit_mono : Monotone clampUnit := fun _ _ hxy ↦
  max_le_max_left 0 (min_le_min_left 1 hxy)

private lemma one_lt_log_of_three_le {n : ℕ} (hn3 : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  have hexp : Real.exp 1 < (n : ℝ) :=
    lt_of_lt_of_le Real.exp_one_lt_three (by exact_mod_cast hn3)
  have h := Real.log_lt_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at h

/-- **Super-logarithmic regime** (Section 5 Remark): whenever
`(Real.log n + 2 * Real.log (Real.log n)) / n ≤ (p n : ℝ)` eventually, the perturbed graph
`G n ⊔ R` with `R ~ G(V n, p n)` is Hamiltonian with probability tending to `1`. -/
theorem supercritical_log_regime
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (hcard : ∀ n, Fintype.card (V n) = n)
    (G : ∀ n, SimpleGraph (V n))
    (p : ℕ → unitInterval)
    (hp : ∀ᶠ n : ℕ in atTop,
      (Real.log (n : ℝ) + 2 * Real.log (Real.log (n : ℝ))) / (n : ℝ) ≤ (p n : ℝ)) :
    Tendsto
      (fun n ↦ (G(V n, p n)).real {R : SimpleGraph (V n) | (G n ⊔ R).IsHamiltonian})
      atTop (nhds 1) := by
  have hgnp := SimpleGraph.tendsto_binomialRandom_isHamiltonian_of_log hcard p hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hgnp tendsto_const_nhds
    (Eventually.of_forall fun n ↦ measureReal_mono
      (fun _ hR ↦ hR.mono (le_sup_right : _ ≤ G n ⊔ _))
      (measure_ne_top _ _))
    (Eventually.of_forall fun _ ↦ measureReal_le_one)

private lemma tendsto_log_add_two_log_div_zero :
    Tendsto
      (fun n : ℕ ↦ (Real.log (n : ℝ) + 2 * Real.log (Real.log (n : ℝ))) / (n : ℝ))
      atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ))) atTop (nhds 0) := by
    simpa using SimpleGraph.PosaThresholdDetail.tendsto_log_pow_mul_rpow_neg 1 zero_lt_one
  have h2 : Tendsto
      (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) * (n : ℝ) ^ (-(1 : ℝ))) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop 3] with n hn3
      exact mul_nonneg (Real.log_nonneg (one_lt_log_of_three_le hn3).le) (by positivity)
    · filter_upwards [eventually_ge_atTop 3] with n hn3
      have hlog1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn3
      have hle : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
        (Real.log_le_sub_one_of_pos (zero_lt_one.trans hlog1)).trans (by linarith)
      exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hcomb : Tendsto
      (fun n : ℕ ↦
        Real.log (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ)) +
          2 * (Real.log (Real.log (n : ℝ)) * (n : ℝ) ^ (-(1 : ℝ))))
      atTop (nhds (0 + 2 * 0)) := h1.add (tendsto_const_nhds.mul h2)
  rw [mul_zero, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [Real.rpow_neg_one]
  ring

private lemma thresh_identity {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn3 : 3 ≤ n) :
    let thresh : ℝ := (n : ℝ) ^ (-(1 + ε)⁻¹) * (Real.log (n : ℝ)) ^ (-2 * (1 + ε)⁻¹)
    0 < thresh ∧
      (1 + ε) * Real.log (1 / thresh) =
        Real.log (n : ℝ) + 2 * Real.log (Real.log (n : ℝ)) := by
  intro thresh
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le hn3)
  refine ⟨mul_pos (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos hlog_pos _), ?_⟩
  have h1e : (1 : ℝ) + ε ≠ 0 := by linarith
  dsimp [thresh]
  rw [one_div, Real.log_inv, Real.log_mul (Real.rpow_pos_of_pos hn_pos _).ne'
    (Real.rpow_pos_of_pos hlog_pos _).ne', Real.log_rpow hn_pos, Real.log_rpow hlog_pos]
  field_simp [h1e]
  ring

private lemma thresh_tendsto_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 + ε)⁻¹) * (Real.log (n : ℝ)) ^ (-2 * (1 + ε)⁻¹))
      atTop (nhds 0) := by
  have hexp_pos : 0 < (1 + ε)⁻¹ := inv_pos.mpr (by linarith)
  have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 + ε)⁻¹)) atTop (nhds 0) := by
    simpa using SimpleGraph.PosaThresholdDetail.tendsto_log_pow_mul_rpow_neg 0 hexp_pos
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ hbase
  filter_upwards [eventually_ge_atTop 3] with n hn3
  have hlog1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn3
  have hle1 : (Real.log (n : ℝ)) ^ (-2 * (1 + ε)⁻¹) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hlog1.le
      (by linarith [inv_nonneg.mpr (by linarith : 0 ≤ 1 + ε)])
  calc (n : ℝ) ^ (-(1 + ε)⁻¹) * (Real.log (n : ℝ)) ^ (-2 * (1 + ε)⁻¹)
      ≤ (n : ℝ) ^ (-(1 + ε)⁻¹) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
    _ = (n : ℝ) ^ (-(1 + ε)⁻¹) := mul_one _

private lemma alpha_low_asymptotics {ε : ℝ} (hε : 0 < ε) {α : ℕ → ℝ}
    (hα_zero : Tendsto α atTop (nhds 0)) :
    let thresh : ℕ → ℝ := fun n ↦
      (n : ℝ) ^ (-(1 + ε)⁻¹) * (Real.log (n : ℝ)) ^ (-2 * (1 + ε)⁻¹)
    let α_low : ℕ → ℝ := fun n ↦ if n < 3 then 1 / 2 else max (α n) (thresh n)
    Tendsto α_low atTop (nhds 0) ∧
      Tendsto (fun n ↦ (Nat.ceil (α_low n * n) : ℝ) / Real.log n) atTop atTop := by
  intro thresh α_low
  have hthresh_zero := thresh_tendsto_zero hε
  have hmax_zero : Tendsto (fun n ↦ max (α n) (thresh n)) atTop (nhds 0) := by
    convert hα_zero.max hthresh_zero
    simp
  have hα_low_zero : Tendsto α_low atTop (nhds 0) := by
    refine hmax_zero.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn3
    simp [α_low, show ¬ n < 3 by omega]
  refine ⟨hα_low_zero, ?_⟩
  let b : ℝ := ε / (1 + ε)
  have hb_pos : 0 < b := by positivity
  let k : ℕ := Nat.ceil (2 * (1 + ε)⁻¹ + 1)
  have hprod_zero := SimpleGraph.PosaThresholdDetail.tendsto_log_pow_mul_rpow_neg k hb_pos
  have hprod_pos : ∀ᶠ n : ℕ in atTop, 0 < (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-b) := by
    filter_upwards [eventually_ge_atTop 3] with n hn3
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact mul_pos (pow_pos (zero_lt_one.trans (one_lt_log_of_three_le hn3)) k)
      (Real.rpow_pos_of_pos hn_pos (-b))
  have hinv_top :
      Tendsto (fun n : ℕ ↦ ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-b))⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hprod_zero, hprod_pos⟩)
  refine tendsto_atTop_mono' atTop ?_ hinv_top
  filter_upwards [eventually_ge_atTop 3] with n hn3
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn3
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog1
  have h1e : (1 : ℝ) + ε ≠ 0 := by linarith
  have hk_ge : 2 * (1 + ε)⁻¹ + 1 ≤ (k : ℝ) := Nat.le_ceil _
  have hpow_le : (Real.log (n : ℝ)) ^ (2 * (1 + ε)⁻¹ + 1) ≤ (Real.log (n : ℝ)) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlog1.le hk_ge
  have hpow_pos : 0 < (Real.log (n : ℝ)) ^ (2 * (1 + ε)⁻¹ + 1) :=
    Real.rpow_pos_of_pos hlog_pos _
  have hinv_le : ((Real.log (n : ℝ)) ^ k)⁻¹ ≤ ((Real.log (n : ℝ)) ^ (2 * (1 + ε)⁻¹ + 1))⁻¹ :=
    inv_anti₀ hpow_pos hpow_le
  have hn_rpow : (n : ℝ) ^ (-(1 + ε)⁻¹) * (n : ℝ) = (n : ℝ) ^ b := by
    conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]
    congr 1
    dsimp [b]
    field_simp [h1e]
    ring
  have hlog_rpow : (Real.log (n : ℝ)) ^ (-2 * (1 + ε)⁻¹) / Real.log (n : ℝ) =
      ((Real.log (n : ℝ)) ^ (2 * (1 + ε)⁻¹ + 1))⁻¹ := by
    rw [← Real.rpow_neg hlog_pos.le, div_eq_mul_inv, ← Real.rpow_neg_one (Real.log (n : ℝ)),
      ← Real.rpow_add hlog_pos]
    congr 1
    ring
  have hthresh_eq : (thresh n * (n : ℝ)) / Real.log (n : ℝ) =
      ((Real.log (n : ℝ)) ^ (2 * (1 + ε)⁻¹ + 1))⁻¹ * (n : ℝ) ^ b := by
    dsimp [thresh]
    calc ((n : ℝ) ^ (-(1 + ε)⁻¹) * (Real.log (n : ℝ)) ^ (-2 * (1 + ε)⁻¹) * (n : ℝ)) /
          Real.log (n : ℝ)
        = ((Real.log (n : ℝ)) ^ (-2 * (1 + ε)⁻¹) / Real.log (n : ℝ)) *
            ((n : ℝ) ^ (-(1 + ε)⁻¹) * (n : ℝ)) := by ring
      _ = ((Real.log (n : ℝ)) ^ (2 * (1 + ε)⁻¹ + 1))⁻¹ * (n : ℝ) ^ b := by
          rw [hn_rpow, hlog_rpow]
  have hinv_eq : ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-b))⁻¹ =
      ((Real.log (n : ℝ)) ^ k)⁻¹ * (n : ℝ) ^ b := by
    rw [mul_inv, Real.rpow_neg hn_pos.le, inv_inv]
  have hthresh_le : thresh n ≤ α_low n := by
    simp only [α_low, show ¬ n < 3 by omega, ↓reduceIte]
    exact le_max_right _ _
  calc ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-b))⁻¹
      = ((Real.log (n : ℝ)) ^ k)⁻¹ * (n : ℝ) ^ b := hinv_eq
    _ ≤ ((Real.log (n : ℝ)) ^ (2 * (1 + ε)⁻¹ + 1))⁻¹ * (n : ℝ) ^ b :=
        mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg hn_pos.le _)
    _ = (thresh n * (n : ℝ)) / Real.log (n : ℝ) := hthresh_eq.symm
    _ ≤ (α_low n * (n : ℝ)) / Real.log (n : ℝ) := by gcongr
    _ ≤ (Nat.ceil (α_low n * (n : ℝ)) : ℝ) / Real.log (n : ℝ) := by
        gcongr
        exact Nat.le_ceil _

private lemma low_regime_sprinkling {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (hcard : ∀ n, Fintype.card (V n) = n) (ε : ℝ) (hε : 0 < ε)
    (G' : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G' n).Adj]
    (α_low : ℕ → ℝ) (hα_low_zero : Tendsto α_low atTop (nhds 0))
    (hd_low_log : Tendsto (fun n ↦ (Nat.ceil (α_low n * n) : ℝ) / Real.log n) atTop atTop)
    (hmin' : ∀ᶠ n in atTop, Nat.ceil (α_low n * n) ≤ (G' n).minDegree)
    (hlog_bound : ∀ᶠ n : ℕ in atTop, 3 ≤ n →
      (1 + ε) * Real.log (1 / α_low n) ≤ Real.log (n : ℝ) + 2 * Real.log (Real.log (n : ℝ))) :
    let p_low : ℕ → unitInterval := fun n ↦ clampUnit ((1 + ε) * Real.log (1 / α_low n) / n)
    Tendsto
      (fun n ↦ (G(V n, p_low n)).real {R : SimpleGraph (V n) | (G' n ⊔ R).IsHamiltonian})
      atTop (nhds 1) := by
  intro p_low
  let η : ℝ := ε / 2
  have hη : 0 < η := half_pos hε
  let lam₁ : ℕ → ℝ := fun n ↦ (1 + η) * Real.log (1 / α_low n)
  let lam₂ : ℕ → ℝ := fun n ↦ (ε / 4) * Real.log (1 / α_low n)
  let p₁ : ℕ → unitInterval := fun n ↦ clampUnit (lam₁ n / n)
  let p₂ : ℕ → unitInterval := fun n ↦ clampUnit (lam₂ n / n)
  have hα_pos : ∀ᶠ n in atTop, 0 < α_low n := by
    filter_upwards [hd_low_log.eventually (eventually_ge_atTop (4 : ℝ)),
      eventually_ge_atTop 2] with n h4 hn2
    have hl : (1 / 2 : ℝ) ≤ Real.log n := by
      linarith [Real.log_two_gt_d9,
        Real.log_le_log (by norm_num) (by exact_mod_cast hn2 : (2 : ℝ) ≤ n)]
    have hceil2 : (2 : ℝ) ≤ (Nat.ceil (α_low n * n) : ℝ) :=
      (by norm_num : (2 : ℝ) = 4 * (1 / 2 : ℝ)).trans_le
        ((mul_le_mul h4 hl (by norm_num) (by positivity)).trans_eq
          (div_mul_cancel₀ _ (by linarith)))
    have hceil_nat : 2 ≤ Nat.ceil (α_low n * n) := by exact_mod_cast hceil2
    have h1_lt : (1 : ℝ) < α_low n * n := by
      by_contra! hle
      have hceil1 : Nat.ceil (α_low n * n) ≤ 1 := Nat.ceil_le.mpr (by simpa using hle)
      omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  have hlog_top : Tendsto (fun n ↦ Real.log (1 / α_low n)) atTop atTop := by
    refine Real.tendsto_log_atTop.comp ?_
    rw [Filter.tendsto_atTop]
    intro M
    have hM_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    filter_upwards [hα_pos, hα_low_zero.eventually (eventually_lt_nhds (inv_pos.mpr hM_pos))] with
      n hpos hlt
    simpa [one_div] using (le_max_left M 1).trans ((lt_inv_comm₀ hpos hM_pos).mp hlt).le
  have hlam₁_top : Tendsto lam₁ atTop atTop := Tendsto.const_mul_atTop (by linarith) hlog_top
  have hp_eqs : ∀ᶠ n in atTop,
      (p₁ n : ℝ) = lam₁ n / n ∧ (p₂ n : ℝ) = lam₂ n / n ∧
        (p_low n : ℝ) = (1 + ε) * Real.log (1 / α_low n) / n := by
    filter_upwards [eventually_ge_atTop 3, hα_pos,
      hα_low_zero.eventually (gt_mem_nhds one_pos),
      tendsto_log_add_two_log_div_zero.eventually (eventually_le_nhds one_pos),
      hlog_bound] with n hn3 hpos hlt1 hdiv1 hlb
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_nn : 0 ≤ Real.log (1 / α_low n) := Real.log_nonneg ((one_le_div hpos).mpr hlt1.le)
    have hle_log : (1 + ε) * Real.log (1 / α_low n) ≤
        Real.log (n : ℝ) + 2 * Real.log (Real.log (n : ℝ)) := hlb hn3
    have hp_low_le1 : (1 + ε) * Real.log (1 / α_low n) / n ≤ 1 :=
      (div_le_div_of_nonneg_right hle_log hn_pos.le).trans hdiv1
    have hp1_le1 : lam₁ n / n ≤ 1 := by
      have h1 : lam₁ n ≤ (1 + ε) * Real.log (1 / α_low n) := by
        dsimp [lam₁, η]
        nlinarith
      exact (div_le_div_of_nonneg_right h1 hn_pos.le).trans hp_low_le1
    have hp2_le1 : lam₂ n / n ≤ 1 := by
      have h2 : lam₂ n ≤ (1 + ε) * Real.log (1 / α_low n) := by
        dsimp [lam₂]
        nlinarith
      exact (div_le_div_of_nonneg_right h2 hn_pos.le).trans hp_low_le1
    exact ⟨coe_clampUnit_of_mem (by dsimp [lam₁]; positivity) hp1_le1,
      coe_clampUnit_of_mem (by dsimp [lam₂]; positivity) hp2_le1,
      coe_clampUnit_of_mem (by positivity) hp_low_le1⟩
  have hp₁_ev : ∀ᶠ n in atTop, (p₁ n : ℝ) = lam₁ n / n := hp_eqs.mono fun _ h ↦ h.1
  have hp₂_ev : ∀ᶠ n in atTop, (p₂ n : ℝ) = lam₂ n / n := hp_eqs.mono fun _ h ↦ h.2.1
  have hp_low_ev : ∀ᶠ n in atTop, (p_low n : ℝ) = (1 + ε) * Real.log (1 / α_low n) / n :=
    hp_eqs.mono fun _ h ↦ h.2.2
  obtain ⟨K, hK_pos, hExp_all⟩ := lem_expansion η hη
  have hExp := hExp_all hcard α_low hα_low_zero hd_low_log p₁ hp₁_ev
  let Good₁ : ∀ n, Set (SimpleGraph (V n)) := fun n ↦
    {R₁ : SimpleGraph (V n) |
      HasExpansionPropE1 R₁ K (Nat.ceil (α_low n * n)) (lam₁ n) ∧
      HasExpansionPropE2 R₁ K (lam₁ n) ∧
      HasExpansionPropE3 R₁}
  have hGood_compl : Tendsto (fun n ↦ (G(V n, p₁ n)).real (Good₁ n)ᶜ) atTop (nhds 0) := by
    have hcomp : (fun n ↦ (G(V n, p₁ n)).real (Good₁ n)ᶜ) =
        fun n ↦ 1 - (G(V n, p₁ n)).real (Good₁ n) := by
      ext n
      exact probReal_compl_eq_one_sub (Set.toFinite _).measurableSet
    rw [hcomp]
    simpa [Good₁, lam₁] using (tendsto_const_nhds (x := (1 : ℝ))).sub hExp
  let err : ℕ → ℝ := fun n ↦
    (4 * Real.exp (-((p₂ n : unitInterval) : ℝ) * (n : ℝ) / 64)) ^ n
  have hp₂_mul_top : Tendsto (fun n : ℕ ↦ ((p₂ n : unitInterval) : ℝ) * (n : ℝ)) atTop atTop := by
    refine (Tendsto.const_mul_atTop (by positivity : 0 < ε / 4) hlog_top).congr' ?_
    filter_upwards [eventually_ge_atTop 1, hp₂_ev] with n hn1 hp2n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    dsimp [lam₂] at hp2n
    rw [hp2n, div_mul_cancel₀ _ hn_pos.ne']
  have herr_zero : Tendsto err atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    filter_upwards [hp₂_mul_top.eventually_ge_atTop (64 * Real.log 8)] with n hn
    refine pow_le_pow_left₀ (by positivity) ?_ n
    have hexp_le : Real.exp (-((p₂ n : unitInterval) : ℝ) * (n : ℝ) / 64) ≤ 1 / 8 := by
      calc Real.exp (-((p₂ n : unitInterval) : ℝ) * (n : ℝ) / 64)
          ≤ Real.exp (-Real.log 8) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / 8 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    linarith
  have hsup_not_zero : Tendsto
      (fun n ↦ (G(V n, SimpleGraph.unitIntervalSup (p₁ n) (p₂ n))).real
        {R : SimpleGraph (V n) | ¬ (G' n ⊔ R).IsHamiltonian})
      atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa using hGood_compl.add herr_zero)
    filter_upwards [eventually_ge_atTop 3, hmin',
      hlam₁_top.eventually_ge_atTop (max (3 * K) (2 * K))] with n hn3 hminn hlam1
    have hKd_le : K / lam₁ n ≤ 1 / 3 := by
      have h3K : 3 * K ≤ lam₁ n := (le_max_left _ _).trans hlam1
      have hlam_pos : 0 < lam₁ n := by linarith
      rw [div_le_div_iff₀ hlam_pos (by norm_num)]
      linarith
    have h2K_le : 2 * K ≤ lam₁ n := (le_max_right _ _).trans hlam1
    let μ := (G(V n, p₁ n)).prod (G(V n, p₂ n))
    let S_bad : Set (SimpleGraph (V n) × SimpleGraph (V n)) :=
      {x | ¬ (G' n ⊔ (x.1 ⊔ x.2)).IsHamiltonian}
    have hmS : MeasurableSet S_bad := (Set.toFinite S_bad).measurableSet
    have hmeas_sup : Measurable (fun x : SimpleGraph (V n) × SimpleGraph (V n) ↦ x.1 ⊔ x.2) :=
      measurable_of_finite _
    have hmap_eq : (G(V n, SimpleGraph.unitIntervalSup (p₁ n) (p₂ n))).real
        {R : SimpleGraph (V n) | ¬ (G' n ⊔ R).IsHamiltonian} = μ.real S_bad := by
      rw [← SimpleGraph.binomialRandom_map_sup (p₁ n) (p₂ n),
        map_measureReal_apply hmeas_sup (Set.toFinite _).measurableSet]
      rfl
    have hslice : ∀ R₁ : SimpleGraph (V n),
        G(V n, p₂ n) (Prod.mk R₁ ⁻¹' S_bad) ≤
          (Good₁ n)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) R₁ + ENNReal.ofReal (err n) := by
      intro R₁
      by_cases hR₁ : R₁ ∈ Good₁ n
      · obtain ⟨hE1, hE2, hE3⟩ := hR₁
        have hce := connected_and_expander_of_union (by rw [hcard n]; omega) (G' n) R₁
          (Nat.ceil (α_low n * n)) K (lam₁ n) hK_pos hminn hE1 hE2 hE3 hKd_le h2K_le
        have hexp_all : ∀ X : Finset (V n), X.card ≤ Fintype.card (V n) / 4 →
            2 * X.card ≤ #((G' n ⊔ R₁).externalNeighborFinset X) := by
          intro X hX
          rcases Nat.eq_zero_or_pos X.card with hx0 | hx1
          · rw [hx0]
            simp
          · have hX_real : (X.card : ℝ) ≤ (Fintype.card (V n) : ℝ) / 4 := by
              rw [le_div_iff₀ (by norm_num)]
              exact_mod_cast (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).mp hX
            exact hce.2 X hx1 hX_real
        have hspr := SimpleGraph.binomialRandom_real_sup_not_isHamiltonian_le
          (G' n ⊔ R₁) (by rw [hcard n]; omega) hce.1 hexp_all (p₂ n)
        have hspr' : (G(V n, p₂ n)).real (Prod.mk R₁ ⁻¹' S_bad) ≤ err n := by
          simpa [S_bad, err, hcard n, sup_assoc] using hspr
        have henn : G(V n, p₂ n) (Prod.mk R₁ ⁻¹' S_bad) ≤ ENNReal.ofReal (err n) := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top (G(V n, p₂ n)) (Prod.mk R₁ ⁻¹' S_bad))]
          exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def] using hspr')
        exact henn.trans le_add_self
      · rw [Set.indicator_of_mem hR₁ _]
        exact (prob_le_one : G(V n, p₂ n) (Prod.mk R₁ ⁻¹' S_bad) ≤ 1).trans le_self_add
    have hmeas_le : μ S_bad ≤ G(V n, p₁ n) (Good₁ n)ᶜ + ENNReal.ofReal (err n) := by
      rw [Measure.prod_apply hmS]
      calc ∫⁻ R₁, G(V n, p₂ n) (Prod.mk R₁ ⁻¹' S_bad) ∂G(V n, p₁ n)
          ≤ ∫⁻ R₁, ((Good₁ n)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) R₁ + ENNReal.ofReal (err n))
              ∂G(V n, p₁ n) := lintegral_mono hslice
        _ = (∫⁻ R₁, (Good₁ n)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) R₁ ∂G(V n, p₁ n)) +
              ∫⁻ _R₁, ENNReal.ofReal (err n) ∂G(V n, p₁ n) :=
            lintegral_add_right _ measurable_const
        _ = G(V n, p₁ n) (Good₁ n)ᶜ + ENNReal.ofReal (err n) := by
            rw [lintegral_indicator_const (Set.toFinite _).measurableSet, one_mul,
              lintegral_const, measure_univ, mul_one]
    rw [hmap_eq, measureReal_def]
    calc (μ S_bad).toReal
        ≤ (G(V n, p₁ n) (Good₁ n)ᶜ + ENNReal.ofReal (err n)).toReal :=
          ENNReal.toReal_mono (by finiteness) hmeas_le
      _ = (G(V n, p₁ n)).real (Good₁ n)ᶜ + err n := by
          rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (by positivity), measureReal_def]
  have hsup_one : Tendsto
      (fun n ↦ (G(V n, SimpleGraph.unitIntervalSup (p₁ n) (p₂ n))).real
        {R : SimpleGraph (V n) | (G' n ⊔ R).IsHamiltonian})
      atTop (nhds 1) := by
    have hcomp : (fun n ↦ (G(V n, SimpleGraph.unitIntervalSup (p₁ n) (p₂ n))).real
          {R : SimpleGraph (V n) | (G' n ⊔ R).IsHamiltonian}) =
        fun n ↦ 1 - (G(V n, SimpleGraph.unitIntervalSup (p₁ n) (p₂ n))).real
          {R : SimpleGraph (V n) | ¬ (G' n ⊔ R).IsHamiltonian} := by
      ext n
      have hset : {R : SimpleGraph (V n) | (G' n ⊔ R).IsHamiltonian} =
          ({R : SimpleGraph (V n) | ¬ (G' n ⊔ R).IsHamiltonian})ᶜ := by ext R; simp
      rw [hset, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
    rw [hcomp]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsup_not_zero
  have hle_p_low : ∀ᶠ n in atTop,
      (G(V n, SimpleGraph.unitIntervalSup (p₁ n) (p₂ n))).real
        {R : SimpleGraph (V n) | (G' n ⊔ R).IsHamiltonian} ≤
        (G(V n, p_low n)).real {R : SimpleGraph (V n) | (G' n ⊔ R).IsHamiltonian} := by
    filter_upwards [eventually_ge_atTop 1, hp₁_ev, hp₂_ev, hp_low_ev] with
      n hn1 hp1n hp2n hplown
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsup_le : SimpleGraph.unitIntervalSup (p₁ n) (p₂ n) ≤ p_low n := by
      change ((SimpleGraph.unitIntervalSup (p₁ n) (p₂ n) : unitInterval) : ℝ) ≤ (p_low n : ℝ)
      rw [SimpleGraph.coe_unitIntervalSup, hp1n, hp2n, hplown]
      have hprod_nn : 0 ≤ (lam₁ n / n) * (lam₂ n / n) := by
        rw [← hp1n, ← hp2n]
        exact mul_nonneg (p₁ n).2.1 (p₂ n).2.1
      have hlog_nn : 0 ≤ Real.log (1 / α_low n) := by
        have h : 0 ≤ (1 + ε) * Real.log (1 / α_low n) / n := by
          rw [← hplown]
          exact (p_low n).2.1
        rw [div_eq_mul_inv] at h
        exact nonneg_of_mul_nonneg_right
          (nonneg_of_mul_nonneg_left h (inv_pos.mpr hn_pos)) (by positivity)
      have hadd : lam₁ n / n + lam₂ n / n ≤ (1 + ε) * Real.log (1 / α_low n) / n := by
        dsimp [lam₁, lam₂, η]
        rw [← add_div, ← add_mul]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hlog_nn) hn_pos.le
      linarith
    exact SimpleGraph.binomialRandom_real_mono_of_isUpperSet
      (A := {R : SimpleGraph (V n) | (G' n ⊔ R).IsHamiltonian})
      (fun _ _ hle hHam ↦ hHam.mono (sup_le_sup_left hle _)) hsup_le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hsup_one tendsto_const_nhds hle_p_low
    (Eventually.of_forall fun _ ↦ measureReal_le_one)

end MainHelpers

/-! ### 3. Main Sharp Hamiltonicity Threshold Theorem and Intended Witnesses -/

section MainTheorem

/-- **Sharp Hamiltonicity threshold for randomly perturbed sparse graphs**:
fix `ε > 0`, and let `α : ℕ → ℝ` satisfy `0 < α n` eventually and `α n → 0`. Let `G n` be a
sequence of `n`-vertex graphs with minimum degree `δ(G n) ≥ α n * n` eventually. If
`p n ≥ (1 + ε) * log(1 / α n) / n` eventually, then `G n ⊔ R` with `R ~ G(V n, p n)` is
Hamiltonian with probability tending to `1`. -/
theorem thm_main
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (hcard : ∀ n, Fintype.card (V n) = n)
    (ε : ℝ) (hε : 0 < ε)
    (α : ℕ → ℝ) (hα_pos : ∀ᶠ n in atTop, 0 < α n) (hα_zero : Tendsto α atTop (nhds 0))
    (G : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G n).Adj]
    (hdeg : ∀ᶠ n in atTop, α n * n ≤ ((G n).minDegree : ℝ))
    (p : ℕ → unitInterval)
    (hp : ∀ᶠ n : ℕ in atTop, (1 + ε) * Real.log (1 / α n) / n ≤ (p n : ℝ)) :
    Tendsto
      (fun n ↦ (G(V n, p n)).real {R : SimpleGraph (V n) | (G n ⊔ R).IsHamiltonian})
      atTop (nhds 1) := by
  let thresh : ℕ → ℝ := fun n ↦
    (n : ℝ) ^ (-(1 + ε)⁻¹) * (Real.log (n : ℝ)) ^ (-2 * (1 + ε)⁻¹)
  let α_low : ℕ → ℝ := fun n ↦ if n < 3 then 1 / 2 else max (α n) (thresh n)
  obtain ⟨hα_low_zero, hd_low_log⟩ := alpha_low_asymptotics hε hα_zero
  let G' : ∀ n, SimpleGraph (V n) :=
    fun n ↦ @ite _ (thresh n < α n) (Classical.propDecidable _) (G n) ⊤
  let decG' : ∀ n, DecidableRel (G' n).Adj := fun n ↦ Classical.decRel (G' n).Adj
  have hmin' : ∀ᶠ n in atTop,
      Nat.ceil (α_low n * n) ≤ @SimpleGraph.minDegree _ (G' n) _ (decG' n) := by
    filter_upwards [eventually_ge_atTop 3, hdeg,
      hα_low_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
      n hn3 hdegn hlt_half
    have : Nonempty (V n) := Fintype.card_pos_iff.mp (by rw [hcard n]; omega)
    let : DecidableRel (G' n).Adj := decG' n
    change Nat.ceil (α_low n * n) ≤ (G' n).minDegree
    by_cases hcmp : thresh n < α n
    · have hα_eq : α_low n = α n := by
        simp only [α_low, show ¬ n < 3 by omega, ↓reduceIte, max_eq_left hcmp.le]
      rw [hα_eq]
      have hdeg_eq : ∀ w : V n, (G' n).degree w = (G n).degree w := by
        intro w
        simp only [← card_neighborFinset_eq_degree]
        congr 1
        ext u
        simp [G', hcmp]
      refine le_minDegree_of_forall_le_degree (G' n) _ fun w ↦ ?_
      rw [hdeg_eq w]
      exact (Nat.ceil_le.mpr hdegn).trans ((G n).minDegree_le_degree w)
    · have htop_deg : ∀ w : V n, (G' n).neighborFinset w = Finset.univ.erase w := by
        intro w
        ext z
        simp [G', hcmp, ne_comm]
      have hmin_top : n - 1 ≤ (G' n).minDegree :=
        le_minDegree_of_forall_le_degree (G' n) (n - 1) fun w ↦ by
          rw [← card_neighborFinset_eq_degree, htop_deg w,
            Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hcard n]
      have hceil_le : Nat.ceil (α_low n * n) ≤ n - 1 := by
        refine Nat.ceil_le.mpr ?_
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : α_low n * (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hlt_half.le hn_pos.le
        have h2 : (1 / 2 : ℝ) * (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          have hn3' : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn3
          linarith
        exact h1.trans h2
      exact hceil_le.trans hmin_top
  have hlog_bound : ∀ᶠ n : ℕ in atTop, 3 ≤ n →
      (1 + ε) * Real.log (1 / α_low n) ≤ Real.log (n : ℝ) + 2 * Real.log (Real.log (n : ℝ)) := by
    refine Eventually.of_forall fun n hn3 ↦ ?_
    obtain ⟨hth_pos, hth_id⟩ := thresh_identity hε hn3
    have hth_le : thresh n ≤ α_low n := by
      simp only [α_low, show ¬ n < 3 by omega, ↓reduceIte]
      exact le_max_right _ _
    have hlog_le : Real.log (1 / α_low n) ≤ Real.log (1 / thresh n) :=
      Real.log_le_log (one_div_pos.mpr (lt_of_lt_of_le hth_pos hth_le))
        (one_div_le_one_div_of_le hth_pos hth_le)
    calc (1 + ε) * Real.log (1 / α_low n)
        ≤ (1 + ε) * Real.log (1 / thresh n) :=
          mul_le_mul_of_nonneg_left hlog_le (by linarith)
      _ = Real.log (n : ℝ) + 2 * Real.log (Real.log (n : ℝ)) := hth_id
  let p_low : ℕ → unitInterval := fun n ↦ clampUnit ((1 + ε) * Real.log (1 / α_low n) / n)
  have hG'_one := @low_regime_sprinkling V _ _ hcard ε hε G' decG' α_low hα_low_zero hd_low_log
    hmin' hlog_bound
  let p_log : ℕ → unitInterval :=
    fun n ↦ clampUnit ((Real.log (n : ℝ) + 2 * Real.log (Real.log (n : ℝ))) / n)
  have hp_log_ev : ∀ᶠ n : ℕ in atTop,
      (Real.log (n : ℝ) + 2 * Real.log (Real.log (n : ℝ))) / (n : ℝ) ≤ (p_log n : ℝ) := by
    filter_upwards [eventually_ge_atTop 3,
      tendsto_log_add_two_log_div_zero.eventually (eventually_le_nhds one_pos)] with n hn3 hle1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn3
    have hnn : 0 ≤ (Real.log (n : ℝ) + 2 * Real.log (Real.log (n : ℝ))) / (n : ℝ) :=
      div_nonneg (add_nonneg (zero_le_one.trans hlog1.le)
        (mul_nonneg (by norm_num) (Real.log_nonneg hlog1.le))) hn_pos.le
    rw [coe_clampUnit_of_mem hnn hle1]
  have hG_log_one := supercritical_log_regime hcard G p_log hp_log_ev
  have hmin_tend : Tendsto
      (fun n ↦ min
        ((G(V n, p_low n)).real {R : SimpleGraph (V n) | (G' n ⊔ R).IsHamiltonian})
        ((G(V n, p_log n)).real {R : SimpleGraph (V n) | (G n ⊔ R).IsHamiltonian}))
      atTop (nhds 1) := by
    convert hG'_one.min hG_log_one
    simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin_tend tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [eventually_ge_atTop 3, hα_pos,
    hα_zero.eventually (gt_mem_nhds one_pos), hp] with n hn3 hpos hlt1 hpn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let p₀ : unitInterval := clampUnit ((1 + ε) * Real.log (1 / α n) / n)
  have hp₀_le_p : p₀ ≤ p n := clampUnit_le_of_nonneg_of_le hpn
  have hp₀_mono :
      (G(V n, p₀)).real {R : SimpleGraph (V n) | (G n ⊔ R).IsHamiltonian} ≤
        (G(V n, p n)).real {R : SimpleGraph (V n) | (G n ⊔ R).IsHamiltonian} :=
    SimpleGraph.binomialRandom_real_mono_of_isUpperSet
      (A := {R : SimpleGraph (V n) | (G n ⊔ R).IsHamiltonian})
      (fun _ _ hle hHam ↦ hHam.mono (sup_le_sup_left hle _)) hp₀_le_p
  refine le_trans ?_ hp₀_mono
  by_cases hcmp : thresh n < α n
  · have hα_eq : α_low n = α n := by
      simp only [α_low, show ¬ n < 3 by omega, ↓reduceIte, max_eq_left hcmp.le]
    have hG_eq : G' n = G n := by simp only [G', hcmp, ↓reduceIte]
    have hp_eq : p_low n = p₀ := by simp [p_low, p₀, hα_eq]
    rw [hG_eq, hp_eq]
    exact min_le_left _ _
  · push Not at hcmp
    obtain ⟨hth_pos, hth_id⟩ := thresh_identity hε hn3
    have hlog_le : Real.log (1 / thresh n) ≤ Real.log (1 / α n) :=
      Real.log_le_log (one_div_pos.mpr hth_pos) (one_div_le_one_div_of_le hpos hcmp)
    have hp_log_le : p_log n ≤ p₀ := by
      refine clampUnit_mono (div_le_div_of_nonneg_right ?_ hn_pos.le)
      calc Real.log (n : ℝ) + 2 * Real.log (Real.log (n : ℝ))
          = (1 + ε) * Real.log (1 / thresh n) := hth_id.symm
        _ ≤ (1 + ε) * Real.log (1 / α n) := mul_le_mul_of_nonneg_left hlog_le (by linarith)
    have hmono := SimpleGraph.binomialRandom_real_mono_of_isUpperSet
      (A := {R : SimpleGraph (V n) | (G n ⊔ R).IsHamiltonian})
      (fun _ _ hle hHam ↦ hHam.mono (sup_le_sup_left hle _)) hp_log_le
    exact (min_le_right _ _).trans hmono

/-- Everywhere-indexed variant of `thm_main` where `0 < α n`, `α n * n ≤ (G n).minDegree`, and
`(1 + ε) * Real.log (1 / α n) / n ≤ (p n : ℝ)` hold for all `n`. -/
theorem thm_main_of_forall
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (hcard : ∀ n, Fintype.card (V n) = n)
    (ε : ℝ) (hε : 0 < ε)
    (α : ℕ → ℝ) (hα_pos : ∀ n, 0 < α n) (hα_zero : Tendsto α atTop (nhds 0))
    (G : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G n).Adj]
    (hdeg : ∀ n, α n * n ≤ ((G n).minDegree : ℝ))
    (p : ℕ → unitInterval)
    (hp : ∀ n : ℕ, (1 + ε) * Real.log (1 / α n) / n ≤ (p n : ℝ)) :
    Tendsto
      (fun n ↦ (G(V n, p n)).real {R : SimpleGraph (V n) | (G n ⊔ R).IsHamiltonian})
      atTop (nhds 1) :=
  thm_main hcard ε hε α (Eventually.of_forall hα_pos) hα_zero G
    (Eventually.of_forall hdeg) p (Eventually.of_forall hp)

/-- Concrete intended-domain witness for `thm_main` in the growing-degree sparse regime
`α n = (Real.log (n + 4))⁻¹` on `V n = Fin n` with `ε = 1` and the sparse non-Hamiltonian
bipartite cut graph `bipartiteCutGraph A B` (`|A| = min n ⌈α n * n⌉`). -/
theorem thm_main_intended_witness :
    let α : ℕ → ℝ := fun n ↦ (Real.log (n + 4))⁻¹
    let ε : ℝ := 1
    let p : ℕ → unitInterval := fun n ↦
      ⟨max 0 (min 1 ((1 + ε) * Real.log (1 / α n) / n)),
        le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
    let k : ℕ → ℕ := fun n ↦ min n (Nat.ceil (α n * n))
    let A : ∀ n, Finset (Fin n) := fun n ↦ Finset.univ.filter fun u : Fin n ↦ u.val < k n
    let B : ∀ n, Finset (Fin n) := fun n ↦ Finset.univ.filter fun u : Fin n ↦ k n ≤ u.val
    let G : ∀ n, SimpleGraph (Fin n) := fun n ↦ bipartiteCutGraph (A n) (B n)
    (∀ n, 0 < α n) ∧
    Tendsto α atTop (nhds 0) ∧
    (∀ᶠ n in atTop, α n * n ≤ ((G n).minDegree : ℝ)) ∧
    (∀ᶠ n in atTop, ¬ (G n).IsHamiltonian) ∧
    (∀ᶠ n in atTop, (1 + ε) * Real.log (1 / α n) / n ≤ (p n : ℝ)) ∧
    Tendsto
      (fun n ↦ (G(Fin n, p n)).real {R : SimpleGraph (Fin n) | (G n ⊔ R).IsHamiltonian})
      atTop (nhds 1) := by
  intro α ε p k A B G
  have hlog4_gt1 : ∀ n : ℕ, 1 < Real.log ((n : ℝ) + 4) := fun n ↦ by
    have hexp : Real.exp 1 < (n : ℝ) + 4 := by
      linarith [Real.exp_one_lt_three, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hlog := Real.log_lt_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at hlog
  have hα_pos : ∀ n, 0 < α n := fun n ↦ inv_pos.mpr (zero_lt_one.trans (hlog4_gt1 n))
  have hα_zero : Tendsto α atTop (nhds 0) := tendsto_inv_atTop_zero.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hdisj : ∀ n, Disjoint (A n) (B n) := fun n ↦ by
    rw [Finset.disjoint_left]
    intro u huA huB
    have h1 := (Finset.mem_filter.mp huA).2
    have h2 := (Finset.mem_filter.mp huB).2
    omega
  have hunion : ∀ n, A n ∪ B n = Finset.univ := fun n ↦ by
    ext u
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hA_card : ∀ n, (A n).card = k n := fun n ↦ by
    have hbij : (A n).card = (Finset.range (k n)).card := by
      refine Finset.card_bij (fun u _ ↦ u.val)
        (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ?_)
      have hin : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.min_le_left _ _)
      exact ⟨⟨i, hin⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩
    simpa using hbij
  have hB_card : ∀ n, (B n).card = n - k n := fun n ↦ by
    have hsum := Finset.card_union_of_disjoint (hdisj n)
    rw [hunion n, Finset.card_univ, Fintype.card_fin, hA_card n] at hsum
    omega
  have hparts : ∀ᶠ n in atTop,
      4 ≤ n ∧ k n = Nat.ceil (α n * n) ∧ 2 * k n < n ∧ (A n).card < (B n).card := by
    filter_upwards [eventually_ge_atTop 4,
      hα_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn4 hα4
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hα_pos_n : 0 < α n := hα_pos n
    have hmul : α n * n < (1 / 4) * n := mul_lt_mul_of_pos_right hα4 hn_pos
    have hk_le : Nat.ceil (α n * n) ≤ n := Nat.ceil_le.mpr (by linarith)
    have hk_eq : k n = Nat.ceil (α n * n) := Nat.min_eq_right hk_le
    have hk_lt_add : (k n : ℝ) < α n * n + 1 := by
      rw [hk_eq]
      exact Nat.ceil_lt_add_one (mul_nonneg hα_pos_n.le hn_pos.le)
    have hn4' : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn4
    have h2k_lt : 2 * k n < n := (Nat.cast_lt (α := ℝ)).mp (by push_cast; linarith)
    refine ⟨hn4, hk_eq, h2k_lt, ?_⟩
    rw [hA_card n, hB_card n]
    omega
  have hdeg : ∀ᶠ n in atTop, α n * n ≤ ((G n).minDegree : ℝ) := by
    filter_upwards [hparts] with n ⟨_, hk_eq, h2k_lt, _⟩
    have hmin_deg := bipartiteCutGraph_minDegree_ge (hdisj n) (hunion n)
    change min (A n).card (B n).card ≤ (G n).minDegree at hmin_deg
    rw [hA_card n, hB_card n, min_eq_left (by omega)] at hmin_deg
    exact (Nat.le_ceil _).trans (hk_eq ▸ Nat.cast_le.mpr hmin_deg)
  have hnotHam : ∀ᶠ n in atTop, ¬ (G n).IsHamiltonian := by
    filter_upwards [hparts] with n ⟨hn4, _, _, hAB⟩
    refine not_isHamiltonian_of_neighbor_subset (by simp; omega)
      (Finset.card_pos.mp (by omega)) ?_ (Or.inl hAB)
    intro u hu v huv
    change (bipartiteCutGraph (A n) (B n)).Adj u v at huv
    rw [bipartiteCutGraph_adj_of_disjoint (hdisj n)] at huv
    rcases huv with ⟨huA, _⟩ | ⟨_, hvA⟩
    · exact False.elim (Finset.disjoint_left.mp (hdisj n) huA hu)
    · exact hvA
  have hp_ev : ∀ᶠ n in atTop, (1 + ε) * Real.log (1 / α n) / n ≤ (p n : ℝ) := by
    filter_upwards [eventually_ge_atTop 8] with n hn8
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : 1 < Real.log ((n : ℝ) + 4) := hlog4_gt1 n
    have hlog2_pos : 0 < Real.log (Real.log ((n : ℝ) + 4)) := Real.log_pos h1
    have hsqrt_le : Real.sqrt ((n : ℝ) + 4) ≤ (n : ℝ) / 4 + 3 / 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hn8' : (8 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn8
      nlinarith
    have hlog1_le : Real.log ((n : ℝ) + 4) ≤ (n : ℝ) / 2 + 1 := by
      have ha : Real.log ((n : ℝ) + 4) = 2 * Real.log (Real.sqrt ((n : ℝ) + 4)) := by
        rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 4), Real.log_pow]
        norm_num
      have hb : Real.log (Real.sqrt ((n : ℝ) + 4)) ≤ Real.sqrt ((n : ℝ) + 4) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity))
      linarith
    have hlog2_le : Real.log (Real.log ((n : ℝ) + 4)) ≤ (n : ℝ) / 2 :=
      (Real.log_le_sub_one_of_pos (zero_lt_one.trans h1)).trans (by linarith)
    have hval_nonneg : 0 ≤ (1 + ε) * Real.log (1 / α n) / n := by
      dsimp [α, ε]
      simp only [one_div, inv_inv]
      positivity
    have hval_le1 : (1 + ε) * Real.log (1 / α n) / n ≤ 1 := by
      dsimp [α, ε]
      simp only [one_div, inv_inv]
      rw [div_le_one hn_pos]
      linarith
    dsimp [p]
    rw [min_eq_right hval_le1, max_eq_right hval_nonneg]
  exact ⟨hα_pos, hα_zero, hdeg, hnotHam, hp_ev,
    thm_main Fintype.card_fin ε (by norm_num) α (Eventually.of_forall hα_pos) hα_zero G hdeg p
      hp_ev⟩

/-- Concrete intended-domain witness in the bounded-degree regime (`α n = (n + 2)⁻¹`, where
`α n * n ≤ 1`, `(1 + ε) * log(1 / α n) ≥ log n + 2 * log (log n)` eventually, and `G n` is
the sparse non-Hamiltonian star graph `K_{1, n - 1}`, Section 5 Remark). -/
theorem thm_main_bounded_alpha_witness :
    let α : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
    let ε : ℝ := 1
    let p : ℕ → unitInterval := fun n ↦
      ⟨max 0 (min 1 ((1 + ε) * Real.log (1 / α n) / n)),
        le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
    let A : ∀ n, Finset (Fin n) := fun n ↦ Finset.univ.filter fun u : Fin n ↦ u.val = 0
    let B : ∀ n, Finset (Fin n) := fun n ↦ Finset.univ.filter fun u : Fin n ↦ u.val ≠ 0
    let G : ∀ n, SimpleGraph (Fin n) := fun n ↦ bipartiteCutGraph (A n) (B n)
    (∀ n, 0 < α n) ∧
    Tendsto α atTop (nhds 0) ∧
    (∀ n, α n * n ≤ 1) ∧
    (∀ᶠ n in atTop, α n * n ≤ ((G n).minDegree : ℝ)) ∧
    (∀ᶠ n in atTop, ¬ (G n).IsHamiltonian) ∧
    Tendsto
      (fun n ↦ (G(Fin n, p n)).real {R : SimpleGraph (Fin n) | (G n ⊔ R).IsHamiltonian})
      atTop (nhds 1) := by
  intro α ε p A B G
  have hα_pos : ∀ n, 0 < α n := fun n ↦ inv_pos.mpr (by positivity)
  have hα_zero : Tendsto α atTop (nhds 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hbdd : ∀ n, α n * n ≤ 1 := fun n ↦ by
    dsimp [α]
    rw [inv_mul_eq_div, div_le_one (by positivity)]
    linarith
  have hdisj : ∀ n, Disjoint (A n) (B n) := fun n ↦ by
    rw [Finset.disjoint_left]
    intro u huA huB
    exact (Finset.mem_filter.mp huB).2 (Finset.mem_filter.mp huA).2
  have hunion : ∀ n, A n ∪ B n = Finset.univ := fun n ↦ by
    ext u
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact eq_or_ne u.val 0
  have hA_card : ∀ n, 1 ≤ n → (A n).card = 1 := fun n hn ↦ by
    have hEq : A n = {⟨0, hn⟩} := by
      ext u
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    rw [hEq, Finset.card_singleton]
  have hB_card : ∀ n, 1 ≤ n → (B n).card = n - 1 := fun n hn ↦ by
    have hsum := Finset.card_union_of_disjoint (hdisj n)
    rw [hunion n, Finset.card_univ, Fintype.card_fin, hA_card n hn] at hsum
    omega
  have hdeg : ∀ᶠ n in atTop, α n * n ≤ ((G n).minDegree : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hmin_deg := bipartiteCutGraph_minDegree_ge (hdisj n) (hunion n)
    change min (A n).card (B n).card ≤ (G n).minDegree at hmin_deg
    rw [hA_card n (by omega), hB_card n (by omega), min_eq_left (by omega)] at hmin_deg
    exact (hbdd n).trans (by exact_mod_cast hmin_deg)
  have hnotHam : ∀ᶠ n in atTop, ¬ (G n).IsHamiltonian := by
    filter_upwards [eventually_ge_atTop 3] with n hn3
    have hlt : (A n).card < (B n).card := by
      rw [hA_card n (by omega), hB_card n (by omega)]
      omega
    refine not_isHamiltonian_of_neighbor_subset (by simp; omega)
      (Finset.card_pos.mp (by omega)) ?_ (Or.inl hlt)
    intro u hu v huv
    change (bipartiteCutGraph (A n) (B n)).Adj u v at huv
    rw [bipartiteCutGraph_adj_of_disjoint (hdisj n)] at huv
    rcases huv with ⟨huA, _⟩ | ⟨_, hvA⟩
    · exact False.elim (Finset.disjoint_left.mp (hdisj n) huA hu)
    · exact hvA
  have hp_ev : ∀ᶠ n in atTop, (1 + ε) * Real.log (1 / α n) / n ≤ (p n : ℝ) := by
    filter_upwards [eventually_ge_atTop 10] with n hn10
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) / 2 := by
      have h1 : Real.log ((n : ℝ) + 2) = 2 * Real.log (Real.sqrt ((n : ℝ) + 2)) := by
        rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2), Real.log_pow]
        norm_num
      have h2 : Real.log (Real.sqrt ((n : ℝ) + 2)) ≤ Real.sqrt ((n : ℝ) + 2) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity))
      have h3 : Real.sqrt ((n : ℝ) + 2) ≤ (n : ℝ) / 4 + 1 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have hn10' : (10 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn10
        nlinarith
      linarith
    have hval_nonneg : 0 ≤ (1 + ε) * Real.log (1 / α n) / n := by
      dsimp [α, ε]
      simp only [one_div, inv_inv]
      positivity
    have hval_le1 : (1 + ε) * Real.log (1 / α n) / n ≤ 1 := by
      dsimp [α, ε]
      simp only [one_div, inv_inv]
      rw [div_le_one hn_pos]
      linarith
    dsimp [p]
    rw [min_eq_right hval_le1, max_eq_right hval_nonneg]
  exact ⟨hα_pos, hα_zero, hbdd, hdeg, hnotHam,
    thm_main Fintype.card_fin ε (by norm_num) α (Eventually.of_forall hα_pos) hα_zero G hdeg p
      hp_ev⟩

end MainTheorem

end Papers.arxiv_2605_29553
