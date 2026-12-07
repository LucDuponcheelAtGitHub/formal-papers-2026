module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lior Pachter, "Optimal pebbling of the hypercube", arXiv:2606.01685 (v2),
https://arxiv.org/abs/2606.01685v2. Original paper copyright (c) 2026 Lior Pachter, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.Combinatorics.GraphPebbling.Defs
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.arxiv_2606_01685.AnnulusConcentration

/-!
# Near-Optimal High-Demand Pebbling on the Hypercube

This module formalizes the multi-center stack distribution and the near-optimal high-demand
pebbling bound on the binary hypercube `SimpleGraph.hypercubeGraph n` ($Q_n$):

1. **Multi-center stack distributions**: `SimpleGraph.pebblingCentersDist` places `S` pebbles at
   each of `N` chosen hypercube centers `centers : Fin N → (Fin n → Bool)`, adding stacks at
   repeated centers, with exact total size `N * S` (`SimpleGraph.pebblingSize_pebblingCentersDist`)
   and occupied-pile lower bound `S` (`SimpleGraph.le_pebblingCentersDist_of_pos`).
2. **Simultaneous annulus walk transport**: `SimpleGraph.canReachTarget_pebblingCentersDist_annulus`
   transports pebbles along coordinate-updating Hamming walks on `SimpleGraph.hypercubeGraph n` so
   that `pebblingCentersDist (pebblingAnnulusStackSize n δ) centers` delivers at least
   `∑ j, pebblingAnnulusContribution n δ (centers j) t` pebbles to any prescribed target `t`.
3. **Near-optimal high-demand pebbling**: combining finite probabilistic center selection from
   `Papers.arxiv_2606_01685.AnnulusConcentration` with annulus walk transport yields both the
   concrete parameter theorem `SimpleGraph.exists_highDemand_hypercube_dist_concrete` and the
   existential constant formulation `SimpleGraph.exists_nearOptimal_highDemand_hypercubeGraph`
   bounding `(hypercubeGraph n).optimalDemandPebblingNumber T` above by `(1 + δ) * T * (4 / 3) ^ n`
   via a `T`-solvable distribution whose occupied piles each have size at least `2 ^ (n / 3)`,
   together with an explicit intended-domain non-vacuity witness
   `SimpleGraph.exists_highDemand_hypercube_cutoff_witness`.

## Main declarations
* `SimpleGraph.pebblingCentersDist`, `SimpleGraph.pebblingSize_pebblingCentersDist`,
  `SimpleGraph.le_pebblingCentersDist_of_pos`.
* `SimpleGraph.canReachTarget_pebblingCentersDist_annulus`.
* `SimpleGraph.exists_highDemand_hypercube_dist_concrete`,
  `SimpleGraph.exists_nearOptimal_highDemand_hypercubeGraph`,
  `SimpleGraph.exists_highDemand_hypercube_cutoff_witness`.

## Source correspondence
* `main.tex` (`arXiv:2606.01685v2`):
  * `\label{def:demand}`: realized on `SimpleGraph.hypercubeGraph n` via
    `SimpleGraph.optimalDemandPebblingNumber` and `SimpleGraph.IsDemandSolvable`.
  * `\label{lem:high-demand}`: `SimpleGraph.pebblingCentersDist`,
    `SimpleGraph.pebblingCentersDist_def`, `SimpleGraph.pebblingCentersDist_apply`,
    `SimpleGraph.pebblingSize_pebblingCentersDist`, `SimpleGraph.le_pebblingCentersDist_of_pos`,
    `SimpleGraph.canReachTarget_pebblingCentersDist_annulus`,
    `SimpleGraph.exists_highDemand_hypercube_dist_concrete`,
    `SimpleGraph.exists_nearOptimal_highDemand_hypercubeGraph`,
    `SimpleGraph.exists_highDemand_hypercube_cutoff_witness`.

## Formalization Notes
None.
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Multi-center stack distributions on the hypercube -/

section CentersDistribution

/-- Multi-center stack distribution on `Fin n → Bool` placing `S` pebbles at each center
`centers j` (`j : Fin N`), adding piles when centers repeat. -/
noncomputable def pebblingCentersDist {n N : ℕ} (S : ℕ)
    (centers : Fin N → (Fin n → Bool)) : (Fin n → Bool) → ℕ :=
  fun u ↦ ∑ j : Fin N, pebblingSingleStack (centers j) S u

/-- Definitional expansion of `SimpleGraph.pebblingCentersDist`. -/
theorem pebblingCentersDist_def {n N : ℕ} (S : ℕ)
    (centers : Fin N → (Fin n → Bool)) :
    pebblingCentersDist S centers =
      fun u ↦ ∑ j : Fin N, pebblingSingleStack (centers j) S u := rfl

/-- Pointwise evaluation of `SimpleGraph.pebblingCentersDist` at a hypercube vertex `u`. -/
@[simp, grind =]
theorem pebblingCentersDist_apply {n N : ℕ} (S : ℕ)
    (centers : Fin N → (Fin n → Bool)) (u : Fin n → Bool) :
    pebblingCentersDist S centers u = ∑ j : Fin N, pebblingSingleStack (centers j) S u := rfl

/-- The total pebble count of `pebblingCentersDist S centers` across `N` centers is `N * S`. -/
@[simp]
theorem pebblingSize_pebblingCentersDist {n N : ℕ} (S : ℕ)
    (centers : Fin N → (Fin n → Bool)) :
    pebblingSize (pebblingCentersDist S centers) = N * S := by
  rw [pebblingCentersDist_def,
    pebblingSize_finset_sum Finset.univ (fun j ↦ pebblingSingleStack (centers j) S)]
  simp

/-- Every vertex holding at least one pebble in `pebblingCentersDist S centers` holds at least `S`
pebbles. -/
theorem le_pebblingCentersDist_of_pos {n N S : ℕ} {centers : Fin N → (Fin n → Bool)}
    {u : Fin n → Bool} (h : 0 < pebblingCentersDist S centers u) :
    S ≤ pebblingCentersDist S centers u := by
  rw [pebblingCentersDist_apply] at h ⊢
  obtain ⟨j₀, hj₀_mem, hj₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  have hu : u = centers j₀ := by
    by_contra hne
    exact hj₀_ne (pebblingSingleStack_of_ne S hne)
  calc
    S = pebblingSingleStack (centers j₀) S u := by rw [hu, pebblingSingleStack_self]
    _ ≤ ∑ j : Fin N, pebblingSingleStack (centers j) S u :=
        Finset.single_le_sum (f := fun j ↦ pebblingSingleStack (centers j) S u)
          (fun _ _ ↦ Nat.zero_le _) hj₀_mem

end CentersDistribution

/-! ### Delivering annulus contributions via shortest-path pebbling transport -/

section AnnulusTransport

private lemma exists_walk_hypercubeGraph_length_eq_hammingDist {n : ℕ}
    (c t : Fin n → Bool) :
    ∃ w : (hypercubeGraph n).Walk c t, w.length = hammingDist c t := by
  rw [hypercubeGraph_eq_hammingGraph, hammingGraph_eq_piHammingGraph]
  exact exists_walk_piHammingGraph_length_eq_hammingDist c t

private lemma exists_pebblingSteps_singleStack_annulus {n : ℕ} (δ : ℝ)
    (c t : Fin n → Bool) :
    ∃ B : (Fin n → Bool) → ℕ,
      (hypercubeGraph n).PebblingSteps
        (pebblingSingleStack c (pebblingAnnulusStackSize n δ)) B ∧
      pebblingAnnulusContribution n δ c t ≤ B t := by
  obtain ⟨w, hw⟩ := exists_walk_hypercubeGraph_length_eq_hammingDist c t
  have hwalk := w.pebblingSteps_pebblingSingleStack (pebblingAnnulusContribution n δ c t)
  rw [hw] at hwalk
  have hstack_le :
      pebblingSingleStack c (pebblingAnnulusContribution n δ c t * 2 ^ hammingDist c t) ≤
        pebblingSingleStack c (pebblingAnnulusStackSize n δ) := by
    rw [pebblingSingleStack_le_iff, pebblingSingleStack_self]
    exact pebblingAnnulusContribution_mul_two_pow_hammingDist_le n δ c t
  obtain ⟨B, hsteps, hle⟩ := hwalk.exists_le_of_le hstack_le
  exact ⟨B, hsteps, pebblingSingleStack_le_iff.mp hle⟩

/-- From `pebblingCentersDist (pebblingAnnulusStackSize n δ) centers`, legal pebbling moves on
`hypercubeGraph n` deliver at least `∑ j, pebblingAnnulusContribution n δ (centers j) t` pebbles to
any prescribed target vertex `t`. -/
theorem canReachTarget_pebblingCentersDist_annulus {n N : ℕ} (δ : ℝ)
    (centers : Fin N → (Fin n → Bool)) (t : Fin n → Bool) :
    (hypercubeGraph n).CanReachTarget
      (pebblingCentersDist (pebblingAnnulusStackSize n δ) centers) t
      (∑ j : Fin N, pebblingAnnulusContribution n δ (centers j) t) := by
  choose B hsteps hle using fun j : Fin N ↦
    exists_pebblingSteps_singleStack_annulus δ (centers j) t
  refine canReachTarget_iff.mpr ⟨fun v ↦ ∑ j : Fin N, B j v, ?_, Finset.sum_le_sum fun j _ ↦ hle j⟩
  rw [pebblingCentersDist_def]
  exact PebblingSteps.finset_sum Finset.univ fun j _ ↦ hsteps j

end AnnulusTransport

/-! ### Near-optimal high-demand pebbling on the hypercube -/

section HighDemand

/-- Concrete near-optimal high-demand pebbling theorem on `hypercubeGraph n`: for
`pebblingDemandDimCutoff ≤ n`, `(n : ℝ) ^ (-3 : ℤ) ≤ δ ≤ 1 / 2`, and demand `T` above the concrete
threshold with constants `pebblingDemandMultConst = 16384` and `pebblingDemandExpConst = 7`, the
optimal `T`-pebbling number `(hypercubeGraph n).optimalDemandPebblingNumber T` is at most
`(1 + δ) * T * (4 / 3) ^ n`, witnessed by a `T`-solvable distribution whose occupied piles each
have size at least `2 ^ (n / 3)`. -/
theorem exists_highDemand_hypercube_dist_concrete {n T : ℕ} {δ : ℝ}
    (hn : pebblingDemandDimCutoff ≤ n)
    (hδ_lo : (n : ℝ) ^ (-3 : ℤ) ≤ δ) (hδ_hi : δ ≤ 1 / 2)
    (hT : pebblingDemandMultConst * δ ^ (-2 : ℤ) * (n : ℝ) *
      (2 : ℝ) ^ (pebblingDemandExpConst * Real.sqrt ((n : ℝ) * Real.log (2 / δ))) ≤ (T : ℝ)) :
    ((hypercubeGraph n).optimalDemandPebblingNumber T : ℝ) ≤
        (1 + δ) * (T : ℝ) * ((4 : ℝ) / 3) ^ n ∧
      ∃ D : (Fin n → Bool) → ℕ,
        (hypercubeGraph n).IsDemandSolvable T D ∧
        (pebblingSize D : ℝ) ≤ (1 + δ) * (T : ℝ) * ((4 : ℝ) / 3) ^ n ∧
        ∀ u : Fin n → Bool, 0 < D u → 2 ^ (n / 3) ≤ D u := by
  obtain ⟨N, centers, hNS, hdeliv⟩ := exists_annulus_centers_hypercube hn hδ_lo hδ_hi hT
  let D : (Fin n → Bool) → ℕ := pebblingCentersDist (pebblingAnnulusStackSize n δ) centers
  have hsolv : (hypercubeGraph n).IsDemandSolvable T D :=
    isDemandSolvable_iff.mpr fun t ↦
      (canReachTarget_pebblingCentersDist_annulus δ centers t).mono_demand (hdeliv t)
  have hsize : (pebblingSize D : ℝ) ≤ (1 + δ) * (T : ℝ) * ((4 : ℝ) / 3) ^ n := by
    rwa [pebblingSize_pebblingCentersDist]
  have hpile : ∀ u : Fin n → Bool, 0 < D u → 2 ^ (n / 3) ≤ D u := fun u hpos ↦
    (two_pow_div_three_le_pebblingAnnulusStackSize n δ).trans
      (le_pebblingCentersDist_of_pos hpos)
  have hopt : ((hypercubeGraph n).optimalDemandPebblingNumber T : ℝ) ≤
      (1 + δ) * (T : ℝ) * ((4 : ℝ) / 3) ^ n := by
    exact (Nat.cast_le.mpr
      ((hypercubeGraph n).optimalDemandPebblingNumber_le_of_isDemandSolvable hsolv)).trans hsize
  exact ⟨hopt, D, hsolv, hsize, hpile⟩

/-- Near-optimal high-demand pebbling lemma on the hypercube: there exist positive constants
`A_dem > 0`, `C > 0`, and `n₀ > 0` such that whenever `n₀ ≤ n`, `(n : ℝ) ^ (-3 : ℤ) ≤ δ ≤ 1 / 2`,
and `C * δ ^ (-2 : ℤ) * n * 2 ^ (A_dem * √(n * log (2 / δ))) ≤ T`, we have
`(hypercubeGraph n).optimalDemandPebblingNumber T ≤ (1 + δ) * T * (4 / 3) ^ n`, witnessed by a
`T`-solvable distribution whose occupied piles each have size at least `2 ^ (n / 3)`. -/
theorem exists_nearOptimal_highDemand_hypercubeGraph :
    ∃ A_dem > (0 : ℝ), ∃ C > (0 : ℝ), ∃ n₀ > (0 : ℕ),
      ∀ {n T : ℕ} {δ : ℝ},
        n₀ ≤ n →
        (n : ℝ) ^ (-3 : ℤ) ≤ δ →
        δ ≤ 1 / 2 →
        C * δ ^ (-2 : ℤ) * (n : ℝ) *
          (2 : ℝ) ^ (A_dem * Real.sqrt ((n : ℝ) * Real.log (2 / δ))) ≤ (T : ℝ) →
        ((hypercubeGraph n).optimalDemandPebblingNumber T : ℝ) ≤
            (1 + δ) * (T : ℝ) * ((4 : ℝ) / 3) ^ n ∧
          ∃ D : (Fin n → Bool) → ℕ,
            (hypercubeGraph n).IsDemandSolvable T D ∧
            (pebblingSize D : ℝ) ≤ (1 + δ) * (T : ℝ) * ((4 : ℝ) / 3) ^ n ∧
            ∀ u : Fin n → Bool, 0 < D u → 2 ^ (n / 3) ≤ D u :=
  ⟨pebblingDemandExpConst, by rw [pebblingDemandExpConst_def]; norm_num,
    pebblingDemandMultConst, by rw [pebblingDemandMultConst_def]; norm_num,
    pebblingDemandDimCutoff, by rw [pebblingDemandDimCutoff_def]; omega,
    fun hn hδ_lo hδ_hi hT ↦ exists_highDemand_hypercube_dist_concrete hn hδ_lo hδ_hi hT⟩

/-- Joint intended-domain non-vacuity witness for `exists_highDemand_hypercube_dist_concrete`: at
`n = pebblingDemandDimCutoff` (`10 ^ 8`) and `δ = 1 / 2`, there exists a positive integer demand
`T` (`1 ≤ T`) jointly satisfying every hypothesis of `exists_highDemand_hypercube_dist_concrete`. -/
theorem exists_highDemand_hypercube_cutoff_witness :
    ∃ T : ℕ,
      1 ≤ T ∧
      pebblingDemandDimCutoff ≤ pebblingDemandDimCutoff ∧
      (pebblingDemandDimCutoff : ℝ) ^ (-3 : ℤ) ≤ (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ≤ 1 / 2 ∧
      pebblingDemandMultConst * (1 / 2 : ℝ) ^ (-2 : ℤ) * (pebblingDemandDimCutoff : ℝ) *
        (2 : ℝ) ^ (pebblingDemandExpConst *
          Real.sqrt ((pebblingDemandDimCutoff : ℝ) * Real.log (2 / (1 / 2 : ℝ)))) ≤ (T : ℝ) := by
  set B : ℝ := pebblingDemandMultConst * (1 / 2 : ℝ) ^ (-2 : ℤ) * (pebblingDemandDimCutoff : ℝ) *
    (2 : ℝ) ^ (pebblingDemandExpConst *
      Real.sqrt ((pebblingDemandDimCutoff : ℝ) * Real.log (2 / (1 / 2 : ℝ))))
  have hB_pos : 0 < B := by
    dsimp only [B]
    rw [pebblingDemandMultConst_def, pebblingDemandDimCutoff_def]
    positivity
  refine ⟨⌈B⌉₊, Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hB_pos).ne', le_rfl, ?_, le_rfl,
    Nat.le_ceil B⟩
  rw [pebblingDemandDimCutoff_def]
  norm_num

end HighDemand

end SimpleGraph
