module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason P. Smith, Celia Hacker, Jānis
   Lazovskis, Florian Unger, Keith M. Smith, Daniela Egas Santander, "Higher-order rich clubs
   and configuration models on general directed hypergraphs", arXiv:2609.01624 (v2),
   https://arxiv.org/abs/2609.01624v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2609_01624.ConfigurationModel
public import Papers.arxiv_2609_01624.Density
public import Papers.arxiv_2609_01624.PermutationStats
public import Papers.arxiv_2609_01624.RichClub
public import Papers.arxiv_2609_01624.TOHypergraph

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized Rich Club Curves, Edge-Count Ratios, and Hyper-Rich Club Regions

This module formalizes configuration-model normalized rich club curves for directed graphs and
totally ordered hypergraphs (TO-hypergraphs), weighted subedge-count approximations and exact
cancellation theorems, computational support and hyper-rich club region criteria, degree-band
filtrations, ensemble rich club normalization, and normalized combined `I`-hyper-rich club curves
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_01624.digraphOutNormalizedRichClub`,
  `Papers.arxiv_2609_01624.digraphInNormalizedRichClub`,
  `Papers.arxiv_2609_01624.digraphTotalNormalizedRichClub`,
  `Papers.arxiv_2609_01624.digraphOutEdgeCountRatio`,
  `Papers.arxiv_2609_01624.digraphInEdgeCountRatio`,
  `Papers.arxiv_2609_01624.digraphTotalEdgeCountRatio`: normalized out-, in-, and total-degree
  directed-graph rich club curves and arc-count ratio formulas, with exact equality under constant
  filtration cardinality across configuration-model shuffles.
- `Papers.arxiv_2609_01624.normalizedTieredRichClub`,
  `Papers.arxiv_2609_01624.normalizedPosTieredRichClub`,
  `Papers.arxiv_2609_01624.normalizedTieredRichClub_eq_abstractNormalizedRichClubCurve`,
  `Papers.arxiv_2609_01624.normalizedPosTieredRichClub_eq_abstractNormalizedRichClubCurve`,
  `Papers.arxiv_2609_01624.normalizedTieredRichClub_two_ofDigraph`,
  `Papers.arxiv_2609_01624.normalizedPosTieredRichClub_two_one_ofDigraph`,
  `Papers.arxiv_2609_01624.normalizedPosTieredRichClub_two_two_ofDigraph`: normalized tiered and
  positional `k`-hyper-rich club curves, their instantiations of `abstractNormalizedRichClubCurve`,
  and exact `k = 2` recovery of directed-graph normalized rich club curves for all `1 ≤ ℓ`.
- `Papers.arxiv_2609_01624.kDensityNormalizer`,
  `Papers.arxiv_2609_01624.cmWeightedEdgeExpectation`,
  `Papers.arxiv_2609_01624.edgeCountRichClubApprox`,
  `Papers.arxiv_2609_01624.normalizedTieredRichClub_eq_edgeCountRichClubApprox`,
  `Papers.arxiv_2609_01624.normalizedTieredRichClub_sandwich_of_verts_card_bounds`,
  `Papers.arxiv_2609_01624.edgeCountRichClubApprox_strict_eq`: density normalizer factorization,
  exact weighted edge-count cancellation (including automatic satisfaction when no shuffle leaves
  degenerate rows), two-sided sandwich bounds, and strict-mode `k`-edge-count reduction.
- `Papers.arxiv_2609_01624.IsUnderSupported`,
  `Papers.arxiv_2609_01624.underSupportedControlFraction`,
  `Papers.arxiv_2609_01624.IsAdmissibleFiltrationLevel`,
  `Papers.arxiv_2609_01624.InHyperRichClubRegion`,
  `Papers.arxiv_2609_01624.HasKHyperRichClub`,
  `Papers.arxiv_2609_01624.degreeBandSubhypergraph`,
  `Papers.arxiv_2609_01624.ensembleNormalizedRichClub`,
  `Papers.arxiv_2609_01624.exists_expectation_ratio_ne_ratio_expectation`: support thresholds,
  hyper-rich club region and empirical permutation specialization, degree-band subhypergraphs, and
  ensemble ratio normalization versus expectation of ratios.
- `Papers.arxiv_2609_01624.normalizedCombinedRichClub`,
  `Papers.arxiv_2609_01624.normalizedCombinedRichClub_eq_abstractNormalizedRichClubCurve`,
  `Papers.arxiv_2609_01624.combinedEdgeCountRichClubApprox`,
  `Papers.arxiv_2609_01624.normalizedCombinedRichClub_eq_combinedEdgeCountRichClubApprox`:
  normalized combined `I`-hyper-rich club curve, its instantiation of
  `abstractNormalizedRichClubCurve`, and exact edge-count cancellation under `H^{ICM}`.

## Source correspondence

- `arXiv:2609.01624v2`, Section 3 (`preliminaries.tex:322-353`): normalized graph rich club
  curves and edge-count ratio
  approximation.
- `arXiv:2609.01624v2`, Section 4.5 (`to_richclub.tex:349-458`): normalized tiered and
  positional `k`-hyper-rich club curves, `k = 2` digraph recovery, weighted subedge-count ratios,
  under-support filtering, hyper-rich club regions, degree-band filtrations, and ensemble
  normalization.
- `arXiv:2609.01624v2`, Section 4.6 (`to_richclub.tex:489-496`): normalized combined
  `I`-hyper-rich club curve.

In Section 4.5 (`to_richclub.tex:361-362`), the `k = 2`
directed-graph recovery claim is stated on `[m^2]_0` without excluding `ℓ = 0`. Even when `D`
itself has no isolated vertices, loop deletion in a configuration-model draw `D^{CM}` can leave an
isolated vertex omitted from `(H^{CM})^2` while retained in `W_0 = V` (`ℓ = 0`): on `Fin 3` with
arcs `(0, 2)` and `(2, 1)`, `digraphTotalNormalizedRichClub` at `ℓ = 0` equals `4 / 3` whereas
`normalizedTieredRichClub` at `k = 2`, `ℓ = 0` equals `4 / 5` for all modes
(`normalizedTieredRichClub_two_zero_counterexample`). For all `1 ≤ ℓ` (with `2 ≤ |W_ℓ|`), exact
recovery holds across all modes (`normalizedTieredRichClub_two_ofDigraph`).
-/

public section

namespace Papers.arxiv_2609_01624

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-! ### 1. Normalized directed-graph rich club curves and arc-count ratios -/

section DigraphNormalizedRichClub

/-- Number of off-diagonal directed arcs of `D` with both endpoints in `verts`. -/
noncomputable def finsetDigraphArcCount {V : Type*} (verts : Finset V) (D : Digraph V) : ℕ := by
  classical exact (verts.offDiag.filter fun p ↦ D.Adj p.1 p.2).card
/-- Definitional unfolding of `finsetDigraphArcCount` given `[DecidableRel D.Adj]`. -/
theorem finsetDigraphArcCount_def {V : Type*} (verts : Finset V) (D : Digraph V)
    [DecidableRel D.Adj] :
    finsetDigraphArcCount verts D = (verts.offDiag.filter fun p ↦ D.Adj p.1 p.2).card := by
  classical
  obtain rfl := Subsingleton.elim (Classical.decRel D.Adj) ‹DecidableRel D.Adj›
  rfl

/-- `finsetDigraphDensity verts D` factors as `finsetDigraphArcCount verts D` divided by
`2 * choose(|verts|, 2)`. -/
theorem finsetDigraphDensity_eq_arcCount_div {V : Type*} (verts : Finset V) (D : Digraph V) :
    finsetDigraphDensity verts D =
      (finsetDigraphArcCount verts D : ℝ) / (2 * (verts.card.choose 2 : ℝ)) := by
  classical rw [finsetDigraphDensity_def, finsetDigraphArcCount_def]

/-- Normalized out-degree rich club curve `ρ_out(ℓ) = δ(D_ℓ) / E[δ(D^{CM}_ℓ)]` of a finite
directed graph `D`. -/
noncomputable def digraphOutNormalizedRichClub {V : Type*} [Fintype V] (D : Digraph V)
    (ℓ : ℕ) : ℝ :=
  digraphOutRichClubCurve D ℓ /
    digraphCMExpectation D (fun D_cm ↦ digraphOutRichClubCurve D_cm ℓ)
/-- Definitional unfolding of `digraphOutNormalizedRichClub`. -/
theorem digraphOutNormalizedRichClub_def {V : Type*} [Fintype V] (D : Digraph V) (ℓ : ℕ) :
    digraphOutNormalizedRichClub D ℓ =
      digraphOutRichClubCurve D ℓ /
        digraphCMExpectation D (fun D_cm ↦ digraphOutRichClubCurve D_cm ℓ) := by rfl

/-- Normalized in-degree rich club curve `ρ_in(ℓ) = δ(D_ℓ) / E[δ(D^{CM}_ℓ)]` of a finite
directed graph `D`. -/
noncomputable def digraphInNormalizedRichClub {V : Type*} [Fintype V] (D : Digraph V)
    (ℓ : ℕ) : ℝ :=
  digraphInRichClubCurve D ℓ /
    digraphCMExpectation D (fun D_cm ↦ digraphInRichClubCurve D_cm ℓ)
/-- Definitional unfolding of `digraphInNormalizedRichClub`. -/
theorem digraphInNormalizedRichClub_def {V : Type*} [Fintype V] (D : Digraph V) (ℓ : ℕ) :
    digraphInNormalizedRichClub D ℓ =
      digraphInRichClubCurve D ℓ /
        digraphCMExpectation D (fun D_cm ↦ digraphInRichClubCurve D_cm ℓ) := by rfl

/-- Normalized total-degree rich club curve `ρ_tot(ℓ) = δ(D_ℓ) / E[δ(D^{CM}_ℓ)]` of a finite
directed graph `D`. -/
noncomputable def digraphTotalNormalizedRichClub {V : Type*} [Fintype V] (D : Digraph V)
    (ℓ : ℕ) : ℝ :=
  digraphTotalRichClubCurve D ℓ /
    digraphCMExpectation D (fun D_cm ↦ digraphTotalRichClubCurve D_cm ℓ)
/-- Definitional unfolding of `digraphTotalNormalizedRichClub`. -/
theorem digraphTotalNormalizedRichClub_def {V : Type*} [Fintype V] (D : Digraph V) (ℓ : ℕ) :
    digraphTotalNormalizedRichClub D ℓ =
      digraphTotalRichClubCurve D ℓ /
        digraphCMExpectation D (fun D_cm ↦ digraphTotalRichClubCurve D_cm ℓ) := by rfl

/-- Out-degree arc-count ratio `|E_ℓ| / E[|E_ℓ^{CM}|]` of a finite directed graph `D`. -/
noncomputable def digraphOutEdgeCountRatio {V : Type*} [Fintype V] (D : Digraph V) (ℓ : ℕ) : ℝ :=
  (finsetDigraphArcCount (digraphOutFiltration D ℓ) D : ℝ) /
    digraphCMExpectation D
      (fun D_cm ↦ (finsetDigraphArcCount (digraphOutFiltration D_cm ℓ) D_cm : ℝ))
/-- Definitional unfolding of `digraphOutEdgeCountRatio`. -/
theorem digraphOutEdgeCountRatio_def {V : Type*} [Fintype V] (D : Digraph V) (ℓ : ℕ) :
    digraphOutEdgeCountRatio D ℓ =
      (finsetDigraphArcCount (digraphOutFiltration D ℓ) D : ℝ) /
        digraphCMExpectation D
          (fun D_cm ↦ (finsetDigraphArcCount (digraphOutFiltration D_cm ℓ) D_cm : ℝ)) := by rfl

/-- In-degree arc-count ratio `|E_ℓ| / E[|E_ℓ^{CM}|]` of a finite directed graph `D`. -/
noncomputable def digraphInEdgeCountRatio {V : Type*} [Fintype V] (D : Digraph V) (ℓ : ℕ) : ℝ :=
  (finsetDigraphArcCount (digraphInFiltration D ℓ) D : ℝ) /
    digraphCMExpectation D
      (fun D_cm ↦ (finsetDigraphArcCount (digraphInFiltration D_cm ℓ) D_cm : ℝ))
/-- Definitional unfolding of `digraphInEdgeCountRatio`. -/
theorem digraphInEdgeCountRatio_def {V : Type*} [Fintype V] (D : Digraph V) (ℓ : ℕ) :
    digraphInEdgeCountRatio D ℓ =
      (finsetDigraphArcCount (digraphInFiltration D ℓ) D : ℝ) /
        digraphCMExpectation D
          (fun D_cm ↦ (finsetDigraphArcCount (digraphInFiltration D_cm ℓ) D_cm : ℝ)) := by rfl

/-- Total-degree arc-count ratio `|E_ℓ| / E[|E_ℓ^{CM}|]` of a finite directed graph `D`. -/
noncomputable def digraphTotalEdgeCountRatio {V : Type*} [Fintype V] (D : Digraph V)
    (ℓ : ℕ) : ℝ :=
  (finsetDigraphArcCount (digraphTotalFiltration D ℓ) D : ℝ) /
    digraphCMExpectation D
      (fun D_cm ↦ (finsetDigraphArcCount (digraphTotalFiltration D_cm ℓ) D_cm : ℝ))
/-- Definitional unfolding of `digraphTotalEdgeCountRatio`. -/
theorem digraphTotalEdgeCountRatio_def {V : Type*} [Fintype V] (D : Digraph V) (ℓ : ℕ) :
    digraphTotalEdgeCountRatio D ℓ =
      (finsetDigraphArcCount (digraphTotalFiltration D ℓ) D : ℝ) /
        digraphCMExpectation D
          (fun D_cm ↦ (finsetDigraphArcCount (digraphTotalFiltration D_cm ℓ) D_cm : ℝ)) := by rfl

private lemma digraphCMExpectation_congr {V : Type*} [Fintype V] (D : Digraph V)
    {g₁ g₂ : Digraph V → ℝ}
    (h : ∀ ω : DigraphCMShuffleSpace D, g₁ (digraphCMSample D ω) = g₂ (digraphCMSample D ω)) :
    digraphCMExpectation D g₁ = digraphCMExpectation D g₂ := by
  rw [digraphCMExpectation_eq_sum, digraphCMExpectation_eq_sum]
  exact congrArg (· / _) (Finset.sum_congr rfl fun ω _ ↦ h ω)

private lemma digraphCMExpectation_div_const {V : Type*} [Fintype V] (D : Digraph V)
    (g : Digraph V → ℝ) (c : ℝ) :
    digraphCMExpectation D (fun D_cm ↦ g D_cm / c) = digraphCMExpectation D g / c := by
  rw [digraphCMExpectation_eq_sum, digraphCMExpectation_eq_sum, ← Finset.sum_div, div_right_comm]

private lemma two_mul_choose_two_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    (2 * (n.choose 2 : ℝ)) ≠ 0 := by
  have hpos : 0 < n.choose 2 := Nat.choose_pos hn
  positivity

/-- Whenever `2 ≤ (digraphOutFiltration D ℓ).card` and every configuration-model draw preserves
the out-degree filtration cardinality, `digraphOutNormalizedRichClub D ℓ` equals
`digraphOutEdgeCountRatio D ℓ` identically. -/
theorem digraphOutNormalizedRichClub_eq_edgeCountRatio {V : Type*} [Fintype V] (D : Digraph V)
    {ℓ : ℕ} (hcard : 2 ≤ (digraphOutFiltration D ℓ).card)
    (hconst : ∀ ω : DigraphCMShuffleSpace D,
      (digraphOutFiltration (digraphCMSample D ω) ℓ).card = (digraphOutFiltration D ℓ).card) :
    digraphOutNormalizedRichClub D ℓ = digraphOutEdgeCountRatio D ℓ := by
  let c : ℝ := 2 * ((digraphOutFiltration D ℓ).card.choose 2 : ℝ)
  have hc : c ≠ 0 := two_mul_choose_two_ne_zero hcard
  have hexp :
      digraphCMExpectation D (fun D_cm ↦ digraphOutRichClubCurve D_cm ℓ) =
        digraphCMExpectation D
          (fun D_cm ↦ (finsetDigraphArcCount (digraphOutFiltration D_cm ℓ) D_cm : ℝ)) / c := by
    rw [← digraphCMExpectation_div_const]
    refine digraphCMExpectation_congr D fun ω ↦ ?_
    rw [digraphOutRichClubCurve_def, finsetDigraphDensity_eq_arcCount_div, hconst ω]
  rw [digraphOutNormalizedRichClub_def, digraphOutEdgeCountRatio_def, hexp,
    digraphOutRichClubCurve_def, finsetDigraphDensity_eq_arcCount_div]
  exact div_div_div_cancel_right₀ hc _ _

/-- Whenever `2 ≤ (digraphInFiltration D ℓ).card` and every configuration-model draw preserves
the in-degree filtration cardinality, `digraphInNormalizedRichClub D ℓ` equals
`digraphInEdgeCountRatio D ℓ` identically. -/
theorem digraphInNormalizedRichClub_eq_edgeCountRatio {V : Type*} [Fintype V] (D : Digraph V)
    {ℓ : ℕ} (hcard : 2 ≤ (digraphInFiltration D ℓ).card)
    (hconst : ∀ ω : DigraphCMShuffleSpace D,
      (digraphInFiltration (digraphCMSample D ω) ℓ).card = (digraphInFiltration D ℓ).card) :
    digraphInNormalizedRichClub D ℓ = digraphInEdgeCountRatio D ℓ := by
  let c : ℝ := 2 * ((digraphInFiltration D ℓ).card.choose 2 : ℝ)
  have hc : c ≠ 0 := two_mul_choose_two_ne_zero hcard
  have hexp :
      digraphCMExpectation D (fun D_cm ↦ digraphInRichClubCurve D_cm ℓ) =
        digraphCMExpectation D
          (fun D_cm ↦ (finsetDigraphArcCount (digraphInFiltration D_cm ℓ) D_cm : ℝ)) / c := by
    rw [← digraphCMExpectation_div_const]
    refine digraphCMExpectation_congr D fun ω ↦ ?_
    rw [digraphInRichClubCurve_def, finsetDigraphDensity_eq_arcCount_div, hconst ω]
  rw [digraphInNormalizedRichClub_def, digraphInEdgeCountRatio_def, hexp,
    digraphInRichClubCurve_def, finsetDigraphDensity_eq_arcCount_div]
  exact div_div_div_cancel_right₀ hc _ _

/-- Whenever `2 ≤ (digraphTotalFiltration D ℓ).card` and every configuration-model draw preserves
the total-degree filtration cardinality, `digraphTotalNormalizedRichClub D ℓ` equals
`digraphTotalEdgeCountRatio D ℓ` identically. -/
theorem digraphTotalNormalizedRichClub_eq_edgeCountRatio {V : Type*} [Fintype V] (D : Digraph V)
    {ℓ : ℕ} (hcard : 2 ≤ (digraphTotalFiltration D ℓ).card)
    (hconst : ∀ ω : DigraphCMShuffleSpace D,
      (digraphTotalFiltration (digraphCMSample D ω) ℓ).card = (digraphTotalFiltration D ℓ).card) :
    digraphTotalNormalizedRichClub D ℓ = digraphTotalEdgeCountRatio D ℓ := by
  let c : ℝ := 2 * ((digraphTotalFiltration D ℓ).card.choose 2 : ℝ)
  have hc : c ≠ 0 := two_mul_choose_two_ne_zero hcard
  have hexp :
      digraphCMExpectation D (fun D_cm ↦ digraphTotalRichClubCurve D_cm ℓ) =
        digraphCMExpectation D
          (fun D_cm ↦ (finsetDigraphArcCount (digraphTotalFiltration D_cm ℓ) D_cm : ℝ)) / c := by
    rw [← digraphCMExpectation_div_const]
    refine digraphCMExpectation_congr D fun ω ↦ ?_
    rw [digraphTotalRichClubCurve_def, finsetDigraphDensity_eq_arcCount_div, hconst ω]
  rw [digraphTotalNormalizedRichClub_def, digraphTotalEdgeCountRatio_def, hexp,
    digraphTotalRichClubCurve_def, finsetDigraphDensity_eq_arcCount_div]
  exact div_div_div_cancel_right₀ hc _ _

end DigraphNormalizedRichClub

/-! ### 2. Normalized tiered `k`-hyper-rich club curves and `k = 2` digraph recovery -/

section NormalizedTieredRichClub

/-- Normalized tiered `k`-hyper-rich club curve
`ρ^k(ℓ) = δ^k(H^k_ℓ) / E[δ^k((H^{CM})^k_ℓ)]` of `H` with `r` configuration-model rerolls. -/
noncomputable def normalizedTieredRichClub {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (dmode : KDensityMode) (H : TOHypergraph V) (r k ℓ : ℕ) : ℝ :=
  tieredRichClubCurve mode dmode H k ℓ /
    toCMExpectation H r (fun H_cm ↦ tieredRichClubCurve mode dmode H_cm k ℓ)
/-- Definitional unfolding of `normalizedTieredRichClub`. -/
theorem normalizedTieredRichClub_def {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (dmode : KDensityMode) (H : TOHypergraph V) (r k ℓ : ℕ) :
    normalizedTieredRichClub mode dmode H r k ℓ =
      tieredRichClubCurve mode dmode H k ℓ /
        toCMExpectation H r (fun H_cm ↦ tieredRichClubCurve mode dmode H_cm k ℓ) := by rfl
/-- `normalizedTieredRichClub` is always non-negative. -/
theorem normalizedTieredRichClub_nonneg {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (dmode : KDensityMode) (H : TOHypergraph V) (r k ℓ : ℕ) :
    0 ≤ normalizedTieredRichClub mode dmode H r k ℓ := by
  rw [normalizedTieredRichClub_def]
  exact div_nonneg (tieredRichClubCurve_nonneg mode dmode H k ℓ)
    (toCMExpectation_nonneg H r fun ω ↦ tieredRichClubCurve_nonneg mode dmode _ k ℓ)

/-- Normalized positional tiered `k`-hyper-rich club curve
`ρ_i^k(ℓ) = δ^k(H^k_{i,ℓ}) / E[δ^k((H^{CM})^k_{i,ℓ})]` of `H` at `1`-based position `i`. -/
noncomputable def normalizedPosTieredRichClub {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : TOHypergraph V) (r k i ℓ : ℕ) : ℝ :=
  posTieredRichClubCurve mode dmode H k i ℓ /
    toCMExpectation H r (fun H_cm ↦ posTieredRichClubCurve mode dmode H_cm k i ℓ)
/-- Definitional unfolding of `normalizedPosTieredRichClub`. -/
theorem normalizedPosTieredRichClub_def {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (dmode : KDensityMode) (H : TOHypergraph V) (r k i ℓ : ℕ) :
    normalizedPosTieredRichClub mode dmode H r k i ℓ =
      posTieredRichClubCurve mode dmode H k i ℓ /
        toCMExpectation H r (fun H_cm ↦ posTieredRichClubCurve mode dmode H_cm k i ℓ) := by rfl
/-- `normalizedPosTieredRichClub` is always non-negative. -/
theorem normalizedPosTieredRichClub_nonneg {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (dmode : KDensityMode) (H : TOHypergraph V) (r k i ℓ : ℕ) :
    0 ≤ normalizedPosTieredRichClub mode dmode H r k i ℓ := by
  rw [normalizedPosTieredRichClub_def]
  exact div_nonneg (posTieredRichClubCurve_nonneg mode dmode H k i ℓ)
    (toCMExpectation_nonneg H r fun ω ↦ posTieredRichClubCurve_nonneg mode dmode _ k i ℓ)

/-- Instantiation of `abstractNormalizedRichClubCurve` for `normalizedTieredRichClub` via the
pushforward null-model law `(toCMShuffleMeasure H r).map (toCMSample H r)`. -/
theorem normalizedTieredRichClub_eq_abstractNormalizedRichClubCurve {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : TOHypergraph V) (r k ℓ : ℕ) :
    normalizedTieredRichClub mode dmode H r k ℓ =
      @abstractNormalizedRichClubCurve V ⊤ H (fun H' ↦ H'.kDegree k)
        (fun H' W ↦ (H'.kTierSubhypergraph k).induceByMode mode W)
        (fun H' ↦ kDensityByMode dmode H' k)
        (@Measure.map _ _ _ ⊤ (toCMSample H r) (toCMShuffleMeasure H r)) ℓ := by
  let _ : MeasurableSpace (TOHypergraph V) := ⊤
  rw [abstractNormalizedRichClubCurve_map H (fun H' ↦ H'.kDegree k)
    (fun H' W ↦ (H'.kTierSubhypergraph k).induceByMode mode W)
    (fun H' ↦ kDensityByMode dmode H' k) (toCMShuffleMeasure H r) (toCMSample H r) ℓ
    (Measurable.aemeasurable fun _ _ ↦ trivial)
    (Measurable.aestronglyMeasurable fun _ _ ↦ trivial),
    normalizedTieredRichClub_def, toCMExpectation_def]
  simp_rw [← tieredRichClubCurve_eq_abstractRichClubCurve mode dmode _ k ℓ]

/-- Instantiation of `abstractNormalizedRichClubCurve` for `normalizedPosTieredRichClub` via the
pushforward null-model law `(toCMShuffleMeasure H r).map (toCMSample H r)`. -/
theorem normalizedPosTieredRichClub_eq_abstractNormalizedRichClubCurve {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : TOHypergraph V) (r k i ℓ : ℕ) :
    normalizedPosTieredRichClub mode dmode H r k i ℓ =
      @abstractNormalizedRichClubCurve V ⊤ H (fun H' ↦ H'.posDegree k i)
        (fun H' W ↦ (H'.kTierSubhypergraph k).induceByMode mode W)
        (fun H' ↦ kDensityByMode dmode H' k)
        (@Measure.map _ _ _ ⊤ (toCMSample H r) (toCMShuffleMeasure H r)) ℓ := by
  let _ : MeasurableSpace (TOHypergraph V) := ⊤
  rw [abstractNormalizedRichClubCurve_map H (fun H' ↦ H'.posDegree k i)
    (fun H' W ↦ (H'.kTierSubhypergraph k).induceByMode mode W)
    (fun H' ↦ kDensityByMode dmode H' k) (toCMShuffleMeasure H r) (toCMSample H r) ℓ
    (Measurable.aemeasurable fun _ _ ↦ trivial)
    (Measurable.aestronglyMeasurable fun _ _ ↦ trivial),
    normalizedPosTieredRichClub_def, toCMExpectation_def]
  simp_rw [← posTieredRichClubCurve_eq_abstractRichClubCurve mode dmode _ k i ℓ]

/-- **`k = 2` total-degree normalized digraph recovery**: for any finite loopless digraph `D`,
any subhypergraph `mode`, any `2`-density `dmode`, `r = 0` rerolls, and any `1 ≤ ℓ` with at least
`2` vertices in `digraphTotalFiltration` for `D` and every configuration-model draw,
`normalizedTieredRichClub` of `TOHypergraph.ofDigraph Finset.univ D` at `k = 2` recovers
`digraphTotalNormalizedRichClub D ℓ`. -/
theorem normalizedTieredRichClub_two_ofDigraph {V : Type*} [Fintype V] [DecidableEq V]
    (mode : SubhypergraphMode) (dmode : KDensityMode) (D : Digraph V) (hloop : D.IsLoopless)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hcard : 2 ≤ (digraphTotalFiltration D ℓ).card)
    (hcard_cm : ∀ ω : DigraphCMShuffleSpace D,
      2 ≤ (digraphTotalFiltration (digraphCMSample D ω) ℓ).card) :
    normalizedTieredRichClub mode dmode (TOHypergraph.ofDigraph Finset.univ D) 0 2 ℓ =
      digraphTotalNormalizedRichClub D ℓ := by
  rw [normalizedTieredRichClub_def, digraphTotalNormalizedRichClub_def,
    tieredRichClubCurve_two_ofDigraph mode dmode D hloop hℓ hcard,
    ← digraphCMExpectation_ofDigraph_eq_toCMExpectation]
  congr 1
  exact digraphCMExpectation_congr D fun ω ↦
    tieredRichClubCurve_two_ofDigraph mode dmode (digraphCMSample D ω)
      (isLoopless_digraphCMSample D ω) hℓ (hcard_cm ω)

/-- **`k = 2`, `i = 1` out-degree normalized digraph recovery**: for any finite loopless digraph
`D`, any `mode`, any `dmode`, `r = 0` rerolls, and any `1 ≤ ℓ` with at least `2` vertices in
`digraphOutFiltration` for `D` and every configuration-model draw, `normalizedPosTieredRichClub`
at `k = 2`, `i = 1` recovers `digraphOutNormalizedRichClub D ℓ`. -/
theorem normalizedPosTieredRichClub_two_one_ofDigraph {V : Type*} [Fintype V] [DecidableEq V]
    (mode : SubhypergraphMode) (dmode : KDensityMode) (D : Digraph V) (hloop : D.IsLoopless)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hcard : 2 ≤ (digraphOutFiltration D ℓ).card)
    (hcard_cm : ∀ ω : DigraphCMShuffleSpace D,
      2 ≤ (digraphOutFiltration (digraphCMSample D ω) ℓ).card) :
    normalizedPosTieredRichClub mode dmode (TOHypergraph.ofDigraph Finset.univ D) 0 2 1 ℓ =
      digraphOutNormalizedRichClub D ℓ := by
  rw [normalizedPosTieredRichClub_def, digraphOutNormalizedRichClub_def,
    posTieredRichClubCurve_two_one_ofDigraph mode dmode D hloop hℓ hcard,
    ← digraphCMExpectation_ofDigraph_eq_toCMExpectation]
  congr 1
  exact digraphCMExpectation_congr D fun ω ↦
    posTieredRichClubCurve_two_one_ofDigraph mode dmode (digraphCMSample D ω)
      (isLoopless_digraphCMSample D ω) hℓ (hcard_cm ω)

/-- **`k = 2`, `i = 2` in-degree normalized digraph recovery**: for any finite loopless digraph
`D`, any `mode`, any `dmode`, `r = 0` rerolls, and any `1 ≤ ℓ` with at least `2` vertices in
`digraphInFiltration` for `D` and every configuration-model draw, `normalizedPosTieredRichClub`
at `k = 2`, `i = 2` recovers `digraphInNormalizedRichClub D ℓ`. -/
theorem normalizedPosTieredRichClub_two_two_ofDigraph {V : Type*} [Fintype V] [DecidableEq V]
    (mode : SubhypergraphMode) (dmode : KDensityMode) (D : Digraph V) (hloop : D.IsLoopless)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hcard : 2 ≤ (digraphInFiltration D ℓ).card)
    (hcard_cm : ∀ ω : DigraphCMShuffleSpace D,
      2 ≤ (digraphInFiltration (digraphCMSample D ω) ℓ).card) :
    normalizedPosTieredRichClub mode dmode (TOHypergraph.ofDigraph Finset.univ D) 0 2 2 ℓ =
      digraphInNormalizedRichClub D ℓ := by
  rw [normalizedPosTieredRichClub_def, digraphInNormalizedRichClub_def,
    posTieredRichClubCurve_two_two_ofDigraph mode dmode D hloop hℓ hcard,
    ← digraphCMExpectation_ofDigraph_eq_toCMExpectation]
  congr 1
  exact digraphCMExpectation_congr D fun ω ↦
    posTieredRichClubCurve_two_two_ofDigraph mode dmode (digraphCMSample D ω)
      (isLoopless_digraphCMSample D ω) hℓ (hcard_cm ω)

/-- Three-vertex loopless directed path with arcs `(0, 2)` and `(2, 1)` and no isolated vertices.
-/
def twoArcPathDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1)

/-- Adjacency characterization of `twoArcPathDigraph`. -/
@[simp, grind =]
theorem twoArcPathDigraph_adj (u v : Fin 3) :
    twoArcPathDigraph.Adj u v ↔ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by rfl

/-- Decidable adjacency relation on `twoArcPathDigraph`. -/
instance instDecidableRelTwoArcPathDigraphAdj : DecidableRel twoArcPathDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))

private lemma list_eq_pair_of_coe_eq {α : Type*} {L : List α} {a b : α} (hab : a ≠ b)
    (h : (L : Multiset α) = {a, b}) : L = [a, b] ∨ L = [b, a] := by
  have hlen : L.length = 2 := by simpa using congrArg Multiset.card h
  rcases L with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hlen
  have hnod : ([x, y] : List α).Nodup := Multiset.coe_nodup.mp
    (h ▸ Multiset.nodup_cons.mpr ⟨by simp [hab], Multiset.nodup_singleton b⟩)
  have hx : x = a ∨ x = b := by simpa using (eq_iff_iff.mp (congrArg (x ∈ ·) h)).mp (by simp)
  have hy : y = a ∨ y = b := by simpa using (eq_iff_iff.mp (congrArg (y ∈ ·) h)).mp (by simp)
  have hxy : x ≠ y := by simpa using hnod
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp at hxy ⊢

private lemma avg_shuffle_twoArcPath (g : Digraph (Fin 3) → ℝ) (L : List (List (Fin 3)))
    (hreg : ∀ e ∈ L, e.length = 2)
    (hL : L = [[0, 2], [2, 1]] ∨ L = [[2, 1], [0, 2]]) :
    (∑ ω : Fin 2 → Equiv.Perm (Fin L.length),
        g ⟨fun u v ↦ u ≠ v ∧ [u, v] ∈ shuffleColumns L 2 hreg ω⟩) /
      (Fintype.card (Fin 2 → Equiv.Perm (Fin L.length)) : ℝ) =
    (2 * g twoArcPathDigraph + 2 * g isolatedDigraphExample) / 4 := by
  have hsum_ite :
      (∑ ω : Fin 2 → Equiv.Perm (Fin 2),
          g (if ω 0 0 = ω 1 0 then twoArcPathDigraph else isolatedDigraphExample)) =
        2 * g twoArcPathDigraph + 2 * g isolatedDigraphExample := by
    have hc1 : (Finset.univ.filter fun ω : Fin 2 → Equiv.Perm (Fin 2) ↦ ω 0 0 = ω 1 0).card =
        2 := by decide
    have hc2 : (Finset.univ.filter fun ω : Fin 2 → Equiv.Perm (Fin 2) ↦ ¬ ω 0 0 = ω 1 0).card =
        2 := by decide
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω : Fin 2 → Equiv.Perm (Fin 2) ↦
      ω 0 0 = ω 1 0)]
    have hs1 : (∑ ω ∈ Finset.univ.filter (fun ω : Fin 2 → Equiv.Perm (Fin 2) ↦ ω 0 0 = ω 1 0),
        g (if ω 0 0 = ω 1 0 then twoArcPathDigraph else isolatedDigraphExample)) =
        2 * g twoArcPathDigraph := by
      rw [Finset.sum_congr rfl fun ω hω ↦
        congrArg g (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hω).2 h)]
      rw [Finset.sum_const, hc1, nsmul_eq_mul]; norm_num
    have hs2 : (∑ ω ∈ Finset.univ.filter (fun ω : Fin 2 → Equiv.Perm (Fin 2) ↦ ¬ ω 0 0 = ω 1 0),
        g (if ω 0 0 = ω 1 0 then twoArcPathDigraph else isolatedDigraphExample)) =
        2 * g isolatedDigraphExample := by
      rw [Finset.sum_congr rfl fun ω hω ↦
        congrArg g (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hω).2)]
      rw [Finset.sum_const, hc2, nsmul_eq_mul]; norm_num
    rw [hs1, hs2]
  have hcard4 : Fintype.card (Fin 2 → Equiv.Perm (Fin 2)) = 4 := by decide
  rcases hL with rfl | rfl
  · have hcase : ∀ ω : Fin 2 → Equiv.Perm (Fin 2),
        (⟨fun u v ↦ u ≠ v ∧ [u, v] ∈ shuffleColumns [[0, 2], [2, 1]] 2 hreg ω⟩ : Digraph (Fin 3)) =
          if ω 0 0 = ω 1 0 then twoArcPathDigraph else isolatedDigraphExample := by
      intro ω
      have hshuf : shuffleColumns [[0, 2], [2, 1]] 2 hreg ω =
          shuffleColumns [[0, 2], [2, 1]] 2 (by decide) ω := by rfl
      rw [hshuf]; clear hshuf hreg
      split_ifs with hω
      · ext u v; change (u ≠ v ∧ _) ↔ _; decide +revert
      · ext u v; rw [isolatedDigraphExample_adj]; change (u ≠ v ∧ _) ↔ _; decide +revert
    have hsum : (∑ ω : Fin 2 → Equiv.Perm (Fin 2),
        g ⟨fun u v ↦ u ≠ v ∧ [u, v] ∈ shuffleColumns [[0, 2], [2, 1]] 2 hreg ω⟩) =
        2 * g twoArcPathDigraph + 2 * g isolatedDigraphExample :=
      (Finset.sum_congr rfl fun ω _ ↦ congrArg g (hcase ω)).trans hsum_ite
    change (∑ ω : Fin 2 → Equiv.Perm (Fin 2),
        g ⟨fun u v ↦ u ≠ v ∧ [u, v] ∈ shuffleColumns [[0, 2], [2, 1]] 2 hreg ω⟩) /
      (Fintype.card (Fin 2 → Equiv.Perm (Fin 2)) : ℝ) = _
    rw [hsum, hcard4]; norm_num
  · have hcase : ∀ ω : Fin 2 → Equiv.Perm (Fin 2),
        (⟨fun u v ↦ u ≠ v ∧ [u, v] ∈ shuffleColumns [[2, 1], [0, 2]] 2 hreg ω⟩ : Digraph (Fin 3)) =
          if ω 0 0 = ω 1 0 then twoArcPathDigraph else isolatedDigraphExample := by
      intro ω
      have hshuf : shuffleColumns [[2, 1], [0, 2]] 2 hreg ω =
          shuffleColumns [[2, 1], [0, 2]] 2 (by decide) ω := by rfl
      rw [hshuf]; clear hshuf hreg
      split_ifs with hω
      · ext u v; change (u ≠ v ∧ _) ↔ _; decide +revert
      · ext u v; rw [isolatedDigraphExample_adj]; change (u ≠ v ∧ _) ↔ _; decide +revert
    have hsum : (∑ ω : Fin 2 → Equiv.Perm (Fin 2),
        g ⟨fun u v ↦ u ≠ v ∧ [u, v] ∈ shuffleColumns [[2, 1], [0, 2]] 2 hreg ω⟩) =
        2 * g twoArcPathDigraph + 2 * g isolatedDigraphExample :=
      (Finset.sum_congr rfl fun ω _ ↦ congrArg g (hcase ω)).trans hsum_ite
    change (∑ ω : Fin 2 → Equiv.Perm (Fin 2),
        g ⟨fun u v ↦ u ≠ v ∧ [u, v] ∈ shuffleColumns [[2, 1], [0, 2]] 2 hreg ω⟩) /
      (Fintype.card (Fin 2 → Equiv.Perm (Fin 2)) : ℝ) = _
    rw [hsum, hcard4]; norm_num

/-- Counterexample at `ℓ = 0` for `k = 2` normalized digraph recovery: `twoArcPathDigraph` on
`Fin 3` is loopless and has no isolated vertices, yet at `ℓ = 0` loop deletion in configuration
model draws yields `digraphTotalNormalizedRichClub twoArcPathDigraph 0 = 4 / 3` whereas
`normalizedTieredRichClub` at `k = 2`, `ℓ = 0` equals `4 / 5` across all modes. -/
theorem normalizedTieredRichClub_two_zero_counterexample (mode : SubhypergraphMode)
    (dmode : KDensityMode) :
    twoArcPathDigraph.IsLoopless ∧
      (∀ v : Fin 3, 1 ≤ twoArcPathDigraph.outDegree v + twoArcPathDigraph.inDegree v) ∧
      digraphTotalNormalizedRichClub twoArcPathDigraph 0 = 4 / 3 ∧
      normalizedTieredRichClub mode dmode
          (TOHypergraph.ofDigraph Finset.univ twoArcPathDigraph) 0 2 0 = 4 / 5 ∧
      normalizedTieredRichClub mode dmode
          (TOHypergraph.ofDigraph Finset.univ twoArcPathDigraph) 0 2 0 ≠
        digraphTotalNormalizedRichClub twoArcPathDigraph 0 := by
  have hloop : twoArcPathDigraph.IsLoopless := by
    rw [Digraph.isLoopless_iff]; intro v; fin_cases v <;> simp [twoArcPathDigraph]
  have hiso : ∀ v : Fin 3, 1 ≤ twoArcPathDigraph.outDegree v + twoArcPathDigraph.inDegree v := by
    intro v; rw [Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
    fin_cases v <;> decide
  have hk2 : (TOHypergraph.ofDigraph Finset.univ twoArcPathDigraph).kEdges 2 =
      {[0, 2], [2, 1]} := by
    have hnod : ((TOHypergraph.ofDigraph Finset.univ twoArcPathDigraph).kEdges 2).Nodup :=
      (TOHypergraph.isSimple_ofDigraph _ _).filter _
    rw [Multiset.Nodup.ext hnod (by decide)]
    intro e
    simp only [TOHypergraph.mem_kEdges, TOHypergraph.mem_ofDigraph_edges, Finset.mem_univ,
      true_and, twoArcPathDigraph, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton]
    constructor
    · rintro ⟨⟨u, v, _, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨0, 2, by decide, Or.inl ⟨rfl, rfl⟩, rfl⟩, rfl⟩
      · exact ⟨⟨2, 1, by decide, Or.inr ⟨rfl, rfl⟩, rfl⟩, rfl⟩
  have hL : digraphArcList twoArcPathDigraph = [[0, 2], [2, 1]] ∨
      digraphArcList twoArcPathDigraph = [[2, 1], [0, 2]] :=
    list_eq_pair_of_coe_eq (by decide) ((Multiset.coe_toList _).trans hk2)
  have hexp : ∀ g : Digraph (Fin 3) → ℝ,
      digraphCMExpectation twoArcPathDigraph g =
        (2 * g twoArcPathDigraph + 2 * g isolatedDigraphExample) / 4 := fun g ↦
    (digraphCMExpectation_eq_sum twoArcPathDigraph g).trans
      (avg_shuffle_twoArcPath g (digraphArcList twoArcPathDigraph)
        (digraphArcList_regular twoArcPathDigraph) hL)
  have hdig_two : digraphTotalRichClubCurve twoArcPathDigraph 0 = 1 / 3 := by
    rw [digraphTotalRichClubCurve_zero twoArcPathDigraph hloop, digraphDensity_def,
      Digraph.arcCount_eq_card_filter]
    have hc : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
        twoArcPathDigraph.Adj p.1 p.2).card = 2 := by decide
    have hch : (Fintype.card (Fin 3)).choose 2 = 3 := by decide
    rw [hc, hch]; norm_num
  have htier_two : tieredRichClubCurve mode dmode
      (TOHypergraph.ofDigraph Finset.univ twoArcPathDigraph) 2 0 = 1 / 3 :=
    (tieredRichClubCurve_two_zero_ofDigraph_of_noIsolated mode dmode twoArcPathDigraph hloop hiso
      (by decide)).1.trans hdig_two
  rcases tieredRichClubCurve_two_zero_isolated_counterexample mode dmode with
    ⟨hdig_iso, htier_iso, _⟩
  have hnorm_dig : digraphTotalNormalizedRichClub twoArcPathDigraph 0 = 4 / 3 := by
    rw [digraphTotalNormalizedRichClub_def, hdig_two, hexp, hdig_two, hdig_iso]; norm_num
  have hnorm_tier : normalizedTieredRichClub mode dmode
      (TOHypergraph.ofDigraph Finset.univ twoArcPathDigraph) 0 2 0 = 4 / 5 := by
    rw [normalizedTieredRichClub_def, htier_two,
      ← digraphCMExpectation_ofDigraph_eq_toCMExpectation, hexp, htier_two, htier_iso]
    norm_num
  refine ⟨hloop, hiso, hnorm_dig, hnorm_tier, ?_⟩
  rw [hnorm_tier, hnorm_dig]; norm_num

end NormalizedTieredRichClub

/-! ### 3. Weighted edge-count functions, cancellation, and sandwich bounds -/

section WeightedEdgeCountApproximation

/-- Vertex-cardinality-dependent normalizing denominator converting `weightedKEdgeCount` into
`kDensityByMode dmode H k` on a TO-hypergraph with `n = H.verts.card` vertices. -/
def kDensityNormalizer (dmode : KDensityMode) (n k : ℕ) : ℝ :=
  match dmode with
  | .reduced => (subedgeCount k : ℝ) * (maxKEdgesCard n k : ℝ)
  | .simple => ∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * (maxKEdgesCard n i : ℝ)
/-- Definitional unfolding of `kDensityNormalizer`. -/
theorem kDensityNormalizer_def (dmode : KDensityMode) (n k : ℕ) :
    kDensityNormalizer dmode n k =
      match dmode with
      | .reduced => (subedgeCount k : ℝ) * (maxKEdgesCard n k : ℝ)
      | .simple => ∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * (maxKEdgesCard n i : ℝ) := by rfl
/-- In `.reduced` mode, `kDensityNormalizer` equals `β^k * P^k(n)`. -/
@[simp, grind =]
theorem kDensityNormalizer_reduced (n k : ℕ) :
    kDensityNormalizer .reduced n k = (subedgeCount k : ℝ) * (maxKEdgesCard n k : ℝ) := by rfl
/-- In `.simple` mode, `kDensityNormalizer` equals `∑_{i=2}^k β^i * P^i(n)`. -/
@[simp, grind =]
theorem kDensityNormalizer_simple (n k : ℕ) :
    kDensityNormalizer .simple n k =
      ∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * (maxKEdgesCard n i : ℝ) := by rfl
/-- For `2 ≤ k`, `kDensityNormalizer dmode n k` is strictly positive for all `n`. -/
theorem kDensityNormalizer_pos (dmode : KDensityMode) (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    0 < kDensityNormalizer dmode n k := by
  cases dmode with
  | reduced =>
    rw [kDensityNormalizer_reduced]
    exact mul_pos (Nat.cast_pos.mpr (subedgeCount_pos hk))
      (Nat.cast_pos.mpr (maxKEdgesCard_pos n k))
  | simple =>
    rw [kDensityNormalizer_simple]
    exact Finset.sum_pos
      (fun i hi ↦ mul_pos (Nat.cast_pos.mpr (subedgeCount_pos (Finset.mem_Icc.mp hi).1))
        (Nat.cast_pos.mpr (maxKEdgesCard_pos n i)))
      ⟨k, Finset.mem_Icc.mpr ⟨hk, le_rfl⟩⟩

private lemma maxKEdgesCard_mono_verts (k : ℕ) : Monotone (fun n ↦ maxKEdgesCard n k) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  by_cases hkn : k ≤ n
  · rw [maxKEdgesCard_of_le hkn, maxKEdgesCard_of_le (Nat.le_succ_of_le hkn)]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_succ n k)
  · have hnk : n < k := Nat.lt_of_not_ge hkn
    by_cases hkn1 : k ≤ n + 1
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      rw [maxKEdgesCard_of_lt hnk, maxKEdgesCard_of_le le_rfl, Nat.choose_self, mul_one]
      exact Nat.factorial_le (Nat.le_succ n)
    · rw [maxKEdgesCard_of_lt hnk, maxKEdgesCard_of_lt (Nat.lt_of_not_ge hkn1)]
      exact Nat.factorial_le (Nat.le_succ n)

/-- `kDensityNormalizer dmode n k` is monotone in the vertex count `n`. -/
theorem kDensityNormalizer_mono (dmode : KDensityMode) (k : ℕ) :
    Monotone (fun n ↦ kDensityNormalizer dmode n k) := by
  intro n₁ n₂ hn; dsimp only
  cases dmode with
  | reduced =>
    rw [kDensityNormalizer_reduced, kDensityNormalizer_reduced]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (maxKEdgesCard_mono_verts k hn))
      (Nat.cast_nonneg _)
  | simple =>
    rw [kDensityNormalizer_simple, kDensityNormalizer_simple]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (maxKEdgesCard_mono_verts i hn))
        (Nat.cast_nonneg _)

/-- Pointwise factorization of `kDensityByMode dmode H k` as `weightedKEdgeCount H k` divided by
`kDensityNormalizer dmode H.verts.card k`, where the denominator depends only on
`(dmode, H.verts.card, k)`. -/
theorem kDensityByMode_eq_weightedKEdgeCount_div {V : Type*} (dmode : KDensityMode)
    (H : TOHypergraph V) (k : ℕ) :
    kDensityByMode dmode H k =
      weightedKEdgeCount H k / kDensityNormalizer dmode H.verts.card k := by
  cases dmode with
  | reduced =>
    rw [kDensityByMode_reduced, reducedKDensity_eq_weightedKEdgeCount_div,
      kDensityNormalizer_reduced, maxKEdges_def]
  | simple =>
    rw [kDensityByMode_simple, simpleKDensity_eq_weightedKEdgeCount_div,
      kDensityNormalizer_simple]
    simp_rw [maxKEdges_def]

/-- Expected weighted subedge count `Φ^{CM,k}(ℓ) = E[Φ^k(H^{CM})]` under the TO-configuration
model with `r` reroll rounds. -/
noncomputable def cmWeightedEdgeExpectation {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (H : TOHypergraph V) (r k ℓ : ℕ) : ℝ :=
  toCMExpectation H r (fun H_cm ↦ tieredWeightedEdgeCurve mode H_cm k ℓ)
/-- Definitional unfolding of `cmWeightedEdgeExpectation`. -/
theorem cmWeightedEdgeExpectation_def {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (H : TOHypergraph V) (r k ℓ : ℕ) :
    cmWeightedEdgeExpectation mode H r k ℓ =
      toCMExpectation H r (fun H_cm ↦ tieredWeightedEdgeCurve mode H_cm k ℓ) := by rfl
/-- `cmWeightedEdgeExpectation` is always non-negative. -/
theorem cmWeightedEdgeExpectation_nonneg {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (H : TOHypergraph V) (r k ℓ : ℕ) :
    0 ≤ cmWeightedEdgeExpectation mode H r k ℓ := by
  rw [cmWeightedEdgeExpectation_def]
  refine toCMExpectation_nonneg H r fun ω ↦ ?_
  rw [tieredWeightedEdgeCurve_def, weightedKEdgeCount_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Weighted edge-count ratio `Φ^k(ℓ) / Φ^{CM,k}(ℓ)` approximating `normalizedTieredRichClub`. -/
noncomputable def edgeCountRichClubApprox {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (H : TOHypergraph V) (r k ℓ : ℕ) : ℝ :=
  tieredWeightedEdgeCurve mode H k ℓ / cmWeightedEdgeExpectation mode H r k ℓ
/-- Definitional unfolding of `edgeCountRichClubApprox`. -/
theorem edgeCountRichClubApprox_def {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (H : TOHypergraph V) (r k ℓ : ℕ) :
    edgeCountRichClubApprox mode H r k ℓ =
      tieredWeightedEdgeCurve mode H k ℓ / cmWeightedEdgeExpectation mode H r k ℓ := by rfl
/-- `edgeCountRichClubApprox` is always non-negative. -/
theorem edgeCountRichClubApprox_nonneg {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (H : TOHypergraph V) (r k ℓ : ℕ) :
    0 ≤ edgeCountRichClubApprox mode H r k ℓ := by
  rw [edgeCountRichClubApprox_def, tieredWeightedEdgeCurve_def, weightedKEdgeCount_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (cmWeightedEdgeExpectation_nonneg mode H r k ℓ)

/-- Expected positional weighted subedge count under the TO-configuration model with `r` rerolls. -/
noncomputable def posCmWeightedEdgeExpectation {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (H : TOHypergraph V) (r k i ℓ : ℕ) : ℝ :=
  toCMExpectation H r (fun H_cm ↦ posTieredWeightedEdgeCurve mode H_cm k i ℓ)
/-- Definitional unfolding of `posCmWeightedEdgeExpectation`. -/
theorem posCmWeightedEdgeExpectation_def {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (H : TOHypergraph V) (r k i ℓ : ℕ) :
    posCmWeightedEdgeExpectation mode H r k i ℓ =
      toCMExpectation H r (fun H_cm ↦ posTieredWeightedEdgeCurve mode H_cm k i ℓ) := by rfl

/-- Positional weighted edge-count ratio approximating `normalizedPosTieredRichClub`. -/
noncomputable def posEdgeCountRichClubApprox {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (H : TOHypergraph V) (r k i ℓ : ℕ) : ℝ :=
  posTieredWeightedEdgeCurve mode H k i ℓ / posCmWeightedEdgeExpectation mode H r k i ℓ
/-- Definitional unfolding of `posEdgeCountRichClubApprox`. -/
theorem posEdgeCountRichClubApprox_def {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (H : TOHypergraph V) (r k i ℓ : ℕ) :
    posEdgeCountRichClubApprox mode H r k i ℓ =
      posTieredWeightedEdgeCurve mode H k i ℓ /
        posCmWeightedEdgeExpectation mode H r k i ℓ := by rfl

private lemma toCMExpectation_congr {V : Type*} [DecidableEq V] (H : TOHypergraph V) (r : ℕ)
    {f₁ f₂ : TOHypergraph V → ℝ}
    (h : ∀ ω : TOCMShuffleSpace H r, f₁ (toCMSample H r ω) = f₂ (toCMSample H r ω)) :
    toCMExpectation H r f₁ = toCMExpectation H r f₂ := by
  rw [toCMExpectation_eq_sum, toCMExpectation_eq_sum]
  exact congrArg (· / _) (Finset.sum_congr rfl fun ω _ ↦ h ω)

private lemma toCMExpectation_div_const {V : Type*} [DecidableEq V] (H : TOHypergraph V) (r : ℕ)
    (f : TOHypergraph V → ℝ) (c : ℝ) :
    toCMExpectation H r (fun H_cm ↦ f H_cm / c) = toCMExpectation H r f / c := by
  rw [toCMExpectation_eq_sum, toCMExpectation_eq_sum, ← Finset.sum_div, div_right_comm]

private lemma toCMExpectation_mul_const {V : Type*} [DecidableEq V] (H : TOHypergraph V) (r : ℕ)
    (c : ℝ) (f : TOHypergraph V → ℝ) :
    toCMExpectation H r (fun H_cm ↦ c * f H_cm) = c * toCMExpectation H r f := by
  rw [toCMExpectation_eq_sum, toCMExpectation_eq_sum, ← Finset.mul_sum, mul_div_assoc]

private lemma toCMExpectation_mono {V : Type*} [DecidableEq V] (H : TOHypergraph V) (r : ℕ)
    {f₁ f₂ : TOHypergraph V → ℝ}
    (h : ∀ ω : TOCMShuffleSpace H r, f₁ (toCMSample H r ω) ≤ f₂ (toCMSample H r ω)) :
    toCMExpectation H r f₁ ≤ toCMExpectation H r f₂ := by
  rw [toCMExpectation_eq_sum, toCMExpectation_eq_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ ↦ h ω) (Nat.cast_nonneg _)

/-- **Exact edge-count cancellation**: for `2 ≤ k`, whenever every TO-configuration-model sample
preserves the vertex count of `tieredSubhypergraph mode H k ℓ`, `normalizedTieredRichClub` equals
`edgeCountRichClubApprox` with exact equality for both `.reduced` and `.simple` `k`-densities. -/
theorem normalizedTieredRichClub_eq_edgeCountRichClubApprox {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : TOHypergraph V) (r : ℕ) {k : ℕ}
    (hk : 2 ≤ k) (ℓ : ℕ)
    (hconst : ∀ ω : TOCMShuffleSpace H r,
      (tieredSubhypergraph mode (toCMSample H r ω) k ℓ).verts.card =
        (tieredSubhypergraph mode H k ℓ).verts.card) :
    normalizedTieredRichClub mode dmode H r k ℓ = edgeCountRichClubApprox mode H r k ℓ := by
  let c : ℝ := kDensityNormalizer dmode (tieredSubhypergraph mode H k ℓ).verts.card k
  have hc : c ≠ 0 := ne_of_gt (kDensityNormalizer_pos dmode _ hk)
  have hexp :
      toCMExpectation H r (fun H_cm ↦ tieredRichClubCurve mode dmode H_cm k ℓ) =
        cmWeightedEdgeExpectation mode H r k ℓ / c := by
    rw [cmWeightedEdgeExpectation_def, ← toCMExpectation_div_const]
    refine toCMExpectation_congr H r fun ω ↦ ?_
    rw [tieredRichClubCurve_def, kDensityByMode_eq_weightedKEdgeCount_div,
      ← tieredWeightedEdgeCurve_def, hconst ω]
  rw [normalizedTieredRichClub_def, edgeCountRichClubApprox_def, hexp, tieredRichClubCurve_def,
    kDensityByMode_eq_weightedKEdgeCount_div, ← tieredWeightedEdgeCurve_def]
  exact div_div_div_cancel_right₀ hc _ _

/-- Positional exact edge-count cancellation for `normalizedPosTieredRichClub`. -/
theorem normalizedPosTieredRichClub_eq_posEdgeCountRichClubApprox {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : TOHypergraph V) (r : ℕ) {k : ℕ}
    (hk : 2 ≤ k) (i ℓ : ℕ)
    (hconst : ∀ ω : TOCMShuffleSpace H r,
      (posTieredSubhypergraph mode (toCMSample H r ω) k i ℓ).verts.card =
        (posTieredSubhypergraph mode H k i ℓ).verts.card) :
    normalizedPosTieredRichClub mode dmode H r k i ℓ =
      posEdgeCountRichClubApprox mode H r k i ℓ := by
  let c : ℝ := kDensityNormalizer dmode (posTieredSubhypergraph mode H k i ℓ).verts.card k
  have hc : c ≠ 0 := ne_of_gt (kDensityNormalizer_pos dmode _ hk)
  have hexp :
      toCMExpectation H r (fun H_cm ↦ posTieredRichClubCurve mode dmode H_cm k i ℓ) =
        posCmWeightedEdgeExpectation mode H r k i ℓ / c := by
    rw [posCmWeightedEdgeExpectation_def, ← toCMExpectation_div_const]
    refine toCMExpectation_congr H r fun ω ↦ ?_
    rw [posTieredRichClubCurve_def, kDensityByMode_eq_weightedKEdgeCount_div,
      ← posTieredWeightedEdgeCurve_def, hconst ω]
  rw [normalizedPosTieredRichClub_def, posEdgeCountRichClubApprox_def, hexp,
    posTieredRichClubCurve_def, kDensityByMode_eq_weightedKEdgeCount_div,
    ← posTieredWeightedEdgeCurve_def]
  exact div_div_div_cancel_right₀ hc _ _

/-- Predicate asserting that the shuffle sample `ω : TOCMShuffleSpace H r` leaves no degenerate
rows in tier `k` after `r` reroll rounds. -/
def SampleTierNoDegenerates {V : Type*} [DecidableEq V] (H : TOHypergraph V) (r k : ℕ)
    (ω : TOCMShuffleSpace H r) : Prop :=
  TierNoDegenerates (H.kEdges k).toList k r
    (tierTable_regular H k (H.kEdges k).toList (Multiset.coe_toList (H.kEdges k)))
    (if hk : k ∈ Finset.Icc 2 H.smax then ω.initPerms ⟨k, hk⟩ else fun _ ↦ Equiv.refl _)
    (if hk : k ∈ Finset.Icc 2 H.smax then ω.rerollPerms ⟨k, hk⟩ else fun _ _ _ ↦ Equiv.refl _)

/-- Definitional unfolding of `SampleTierNoDegenerates`. -/
theorem sampleTierNoDegenerates_iff {V : Type*} [DecidableEq V] (H : TOHypergraph V) (r k : ℕ)
    (ω : TOCMShuffleSpace H r) :
    SampleTierNoDegenerates H r k ω ↔
      TierNoDegenerates (H.kEdges k).toList k r
        (tierTable_regular H k (H.kEdges k).toList (Multiset.coe_toList (H.kEdges k)))
        (if hk : k ∈ Finset.Icc 2 H.smax then ω.initPerms ⟨k, hk⟩ else fun _ ↦ Equiv.refl _)
        (if hk : k ∈ Finset.Icc 2 H.smax then ω.rerollPerms ⟨k, hk⟩
          else fun _ _ _ ↦ Equiv.refl _) := Iff.rfl

/-- Whenever `SampleTierNoDegenerates H r k ω` holds for `2 ≤ k ≤ H.smax`, `toCMSample H r ω`
preserves all positional `k`-degrees and total `k`-degrees of `H`. -/
theorem kDegree_toCMSample_of_no_degenerates {V : Type*} [DecidableEq V] (H : TOHypergraph V)
    (r : ℕ) {k : ℕ} (hk2 : 2 ≤ k) (hksmax : k ≤ H.smax) {ω : TOCMShuffleSpace H r}
    (hnodeg : SampleTierNoDegenerates H r k ω) (v : V) :
    (∀ i : ℕ, (toCMSample H r ω).posDegree k i v = H.posDegree k i v) ∧
      (toCMSample H r ω).kDegree k v = H.kDegree k v := by
  let initP : (k' : ℕ) → Fin k' → Equiv.Perm (Fin (H.kEdges k').toList.length) :=
    fun k' ↦ if hk : k' ∈ Finset.Icc 2 H.smax then ω.initPerms ⟨k', hk⟩ else fun _ ↦ Equiv.refl _
  let rerollP : (k' : ℕ) → TierRerollPerms r (H.kEdges k').toList.length k' :=
    fun k' ↦ if hk : k' ∈ Finset.Icc 2 H.smax then ω.rerollPerms ⟨k', hk⟩
      else fun _ _ _ ↦ Equiv.refl _
  have hpos : ∀ i : ℕ, (toCMSample H r ω).posDegree k i v = H.posDegree k i v :=
    fun i ↦ posDegree_preserved_when_no_degenerates H r initP rerollP hk2 hksmax hnodeg i v
  refine ⟨hpos, ?_⟩
  rw [TOHypergraph.kDegree_eq_sum_posDegree, TOHypergraph.kDegree_eq_sum_posDegree]
  exact Finset.sum_congr rfl fun i _ ↦ hpos i

private lemma induceByMode_verts {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (H : TOHypergraph V) (W : Finset V) :
    (H.induceByMode mode W).verts = H.verts ∩ W := by
  cases mode with
  | strict => rw [TOHypergraph.induceByMode_strict, TOHypergraph.strictSubhypergraph_verts]
  | cropped => rw [TOHypergraph.induceByMode_cropped, TOHypergraph.croppedSubhypergraph_verts]

private lemma mem_kTierSubhypergraph_verts_iff_kDegree_pos {V : Type*} [DecidableEq V]
    (H : TOHypergraph V) (k : ℕ) (v : V) :
    v ∈ (H.kTierSubhypergraph k).verts ↔ 1 ≤ H.kDegree k v := by
  rw [TOHypergraph.mem_kTierSubhypergraph_verts, TOHypergraph.kDegree_def]
  constructor
  · rintro ⟨e, he, hve⟩
    have hpos : 0 < ((H.kEdges k).filter fun e' ↦ v ∈ e').card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨e, Multiset.mem_filter.mpr ⟨he, hve⟩⟩
    omega
  · intro h
    have hpos : 0 < ((H.kEdges k).filter fun e' ↦ v ∈ e').card := by omega
    obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
    exact ⟨e, (Multiset.mem_filter.mp he).1, (Multiset.mem_filter.mp he).2⟩

/-- For `1 ≤ ℓ`, the vertex set of `tieredSubhypergraph mode H k ℓ` equals
`kDegreeFiltration H k ℓ`. -/
theorem verts_tieredSubhypergraph_of_one_le {V : Type*}
    (mode : SubhypergraphMode) (H : TOHypergraph V) (k : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (tieredSubhypergraph mode H k ℓ).verts = kDegreeFiltration H k ℓ := by
  classical
  rw [tieredSubhypergraph_def, induceByMode_verts, Finset.inter_eq_right]
  intro v hv
  rw [kDegreeFiltration_eq, mem_centralityFiltration] at hv
  exact (mem_kTierSubhypergraph_verts_iff_kDegree_pos H k v).mpr (le_trans hℓ hv.2)

/-- Whenever `SampleTierNoDegenerates H r k ω` holds for `2 ≤ k ≤ H.smax`, the vertex set of
`tieredSubhypergraph mode (toCMSample H r ω) k ℓ` equals that of `tieredSubhypergraph mode H k ℓ`
at every filtration level `ℓ`. -/
theorem verts_tieredSubhypergraph_toCMSample_of_no_degenerates {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (H : TOHypergraph V) (r : ℕ) {k : ℕ} (hk2 : 2 ≤ k)
    (hksmax : k ≤ H.smax) {ω : TOCMShuffleSpace H r} (hnodeg : SampleTierNoDegenerates H r k ω)
    (ℓ : ℕ) :
    (tieredSubhypergraph mode (toCMSample H r ω) k ℓ).verts =
      (tieredSubhypergraph mode H k ℓ).verts := by
  have hkdeg : ∀ v : V, (toCMSample H r ω).kDegree k v = H.kDegree k v :=
    fun v ↦ (kDegree_toCMSample_of_no_degenerates H r hk2 hksmax hnodeg v).2
  have htier_verts :
      ((toCMSample H r ω).kTierSubhypergraph k).verts = (H.kTierSubhypergraph k).verts := by
    ext v
    rw [mem_kTierSubhypergraph_verts_iff_kDegree_pos,
      mem_kTierSubhypergraph_verts_iff_kDegree_pos, hkdeg v]
  have hfilt : kDegreeFiltration (toCMSample H r ω) k ℓ = kDegreeFiltration H k ℓ := by
    rw [kDegreeFiltration_eq, kDegreeFiltration_eq, verts_toCMSample]
    ext v; simp [mem_centralityFiltration, hkdeg v]
  rw [tieredSubhypergraph_def, tieredSubhypergraph_def, induceByMode_verts, induceByMode_verts,
    htier_verts, hfilt]

/-- Automatic exact edge-count cancellation when no shuffle leaves degenerate rows in tier `k`
(`2 ≤ k ≤ H.smax`). -/
theorem normalizedTieredRichClub_eq_edgeCountRichClubApprox_of_no_degenerates {V : Type*}
    [DecidableEq V] (mode : SubhypergraphMode) (dmode : KDensityMode) (H : TOHypergraph V)
    (r : ℕ) {k : ℕ} (hk2 : 2 ≤ k) (hksmax : k ≤ H.smax) (ℓ : ℕ)
    (hnodeg : ∀ ω : TOCMShuffleSpace H r, SampleTierNoDegenerates H r k ω) :
    normalizedTieredRichClub mode dmode H r k ℓ = edgeCountRichClubApprox mode H r k ℓ :=
  normalizedTieredRichClub_eq_edgeCountRichClubApprox mode dmode H r hk2 ℓ fun ω ↦
    congrArg Finset.card
      (verts_tieredSubhypergraph_toCMSample_of_no_degenerates mode H r hk2 hksmax (hnodeg ω) ℓ)

/-- **Two-sided sandwich bound for the edge-count approximation**: if `2 ≤ k`,
`0 < cmWeightedEdgeExpectation mode H r k ℓ`, and the vertex counts of all configuration-model
filtration subhypergraphs lie in `[n_min, n_max]`, then `normalizedTieredRichClub` is sandwiched
between `edgeCountRichClubApprox` rescaled by the normalizer ratios at `n_min` and `n_max`. -/
theorem normalizedTieredRichClub_sandwich_of_verts_card_bounds {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : TOHypergraph V) (r : ℕ) {k : ℕ}
    (hk : 2 ≤ k) (ℓ n_min n_max : ℕ)
    (hbounds : ∀ ω : TOCMShuffleSpace H r,
      n_min ≤ (tieredSubhypergraph mode (toCMSample H r ω) k ℓ).verts.card ∧
        (tieredSubhypergraph mode (toCMSample H r ω) k ℓ).verts.card ≤ n_max)
    (hpos : 0 < cmWeightedEdgeExpectation mode H r k ℓ) :
    let n₀ := (tieredSubhypergraph mode H k ℓ).verts.card
    (kDensityNormalizer dmode n_min k / kDensityNormalizer dmode n₀ k) *
        edgeCountRichClubApprox mode H r k ℓ ≤
      normalizedTieredRichClub mode dmode H r k ℓ ∧
    normalizedTieredRichClub mode dmode H r k ℓ ≤
      (kDensityNormalizer dmode n_max k / kDensityNormalizer dmode n₀ k) *
        edgeCountRichClubApprox mode H r k ℓ := by
  intro n₀
  let N := fun n ↦ kDensityNormalizer dmode n k
  have hN0_pos : 0 < N n₀ := kDensityNormalizer_pos dmode n₀ hk
  have hNmin_pos : 0 < N n_min := kDensityNormalizer_pos dmode n_min hk
  have hNmax_pos : 0 < N n_max := kDensityNormalizer_pos dmode n_max hk
  have hnum_nonneg : 0 ≤ tieredRichClubCurve mode dmode H k ℓ :=
    tieredRichClubCurve_nonneg mode dmode H k ℓ
  have hnum_eq :
      tieredRichClubCurve mode dmode H k ℓ = tieredWeightedEdgeCurve mode H k ℓ / N n₀ := by
    rw [tieredRichClubCurve_def, kDensityByMode_eq_weightedKEdgeCount_div,
      ← tieredWeightedEdgeCurve_def]
  have hexp_lower :
      cmWeightedEdgeExpectation mode H r k ℓ / N n_max ≤
        toCMExpectation H r (fun H_cm ↦ tieredRichClubCurve mode dmode H_cm k ℓ) := by
    rw [cmWeightedEdgeExpectation_def, ← toCMExpectation_div_const]
    refine toCMExpectation_mono H r fun ω ↦ ?_
    rw [tieredRichClubCurve_def, kDensityByMode_eq_weightedKEdgeCount_div,
      ← tieredWeightedEdgeCurve_def]
    have hphi_nonneg : 0 ≤ tieredWeightedEdgeCurve mode (toCMSample H r ω) k ℓ := by
      rw [tieredWeightedEdgeCurve_def, weightedKEdgeCount_def]
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact div_le_div_of_nonneg_left hphi_nonneg
      (kDensityNormalizer_pos dmode _ hk) (kDensityNormalizer_mono dmode k (hbounds ω).2)
  have hexp_upper :
      toCMExpectation H r (fun H_cm ↦ tieredRichClubCurve mode dmode H_cm k ℓ) ≤
        cmWeightedEdgeExpectation mode H r k ℓ / N n_min := by
    rw [cmWeightedEdgeExpectation_def, ← toCMExpectation_div_const]
    refine toCMExpectation_mono H r fun ω ↦ ?_
    rw [tieredRichClubCurve_def, kDensityByMode_eq_weightedKEdgeCount_div,
      ← tieredWeightedEdgeCurve_def]
    have hphi_nonneg : 0 ≤ tieredWeightedEdgeCurve mode (toCMSample H r ω) k ℓ := by
      rw [tieredWeightedEdgeCurve_def, weightedKEdgeCount_def]
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact div_le_div_of_nonneg_left hphi_nonneg hNmin_pos
      (kDensityNormalizer_mono dmode k (hbounds ω).1)
  have hexp_pos :
      0 < toCMExpectation H r (fun H_cm ↦ tieredRichClubCurve mode dmode H_cm k ℓ) :=
    lt_of_lt_of_le (div_pos hpos hNmax_pos) hexp_lower
  refine ⟨?_, ?_⟩
  · have hstep :
        tieredRichClubCurve mode dmode H k ℓ /
            (cmWeightedEdgeExpectation mode H r k ℓ / N n_min) ≤
          normalizedTieredRichClub mode dmode H r k ℓ := by
      rw [normalizedTieredRichClub_def]
      exact div_le_div_of_nonneg_left hnum_nonneg hexp_pos hexp_upper
    refine le_trans (le_of_eq ?_) hstep
    rw [hnum_eq, edgeCountRichClubApprox_def]
    change (N n_min / N n₀) *
        (tieredWeightedEdgeCurve mode H k ℓ / cmWeightedEdgeExpectation mode H r k ℓ) =
      (tieredWeightedEdgeCurve mode H k ℓ / N n₀) /
        (cmWeightedEdgeExpectation mode H r k ℓ / N n_min)
    field_simp [ne_of_gt hN0_pos, ne_of_gt hNmin_pos, ne_of_gt hpos]
  · have hstep :
        normalizedTieredRichClub mode dmode H r k ℓ ≤
          tieredRichClubCurve mode dmode H k ℓ /
            (cmWeightedEdgeExpectation mode H r k ℓ / N n_max) := by
      rw [normalizedTieredRichClub_def]
      exact div_le_div_of_nonneg_left hnum_nonneg (div_pos hpos hNmax_pos) hexp_lower
    refine le_trans hstep (le_of_eq ?_)
    rw [hnum_eq, edgeCountRichClubApprox_def]
    change (tieredWeightedEdgeCurve mode H k ℓ / N n₀) /
        (cmWeightedEdgeExpectation mode H r k ℓ / N n_max) =
      (N n_max / N n₀) *
        (tieredWeightedEdgeCurve mode H k ℓ / cmWeightedEdgeExpectation mode H r k ℓ)
    field_simp [ne_of_gt hN0_pos, ne_of_gt hNmax_pos, ne_of_gt hpos]

/-- **Strict-subhypergraph `k`-regular reduction**: for `mode = .strict` and `2 ≤ k`,
`edgeCountRichClubApprox .strict H r k ℓ` simplifies to the unweighted `k`-edge-count ratio
`|E^{k,k}_ℓ| / E[|E^{CM,k,k}_ℓ|]`. -/
theorem edgeCountRichClubApprox_strict_eq {V : Type*} [DecidableEq V] (H : TOHypergraph V)
    (r : ℕ) {k : ℕ} (hk : 2 ≤ k) (ℓ : ℕ) :
    edgeCountRichClubApprox .strict H r k ℓ =
      (((tieredSubhypergraph .strict H k ℓ).kEdges k).card : ℝ) /
        toCMExpectation H r
          (fun H_cm ↦ (((tieredSubhypergraph .strict H_cm k ℓ).kEdges k).card : ℝ)) := by
  have hbeta : (subedgeCount k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (subedgeCount_pos hk))
  have hexp :
      cmWeightedEdgeExpectation .strict H r k ℓ =
        (subedgeCount k : ℝ) *
          toCMExpectation H r
            (fun H_cm ↦ (((tieredSubhypergraph .strict H_cm k ℓ).kEdges k).card : ℝ)) := by
    rw [cmWeightedEdgeExpectation_def, ← toCMExpectation_mul_const]
    exact toCMExpectation_congr H r fun ω ↦
      tieredWeightedEdgeCurve_strict_eq (toCMSample H r ω) hk ℓ
  rw [edgeCountRichClubApprox_def, tieredWeightedEdgeCurve_strict_eq H hk ℓ, hexp]
  exact mul_div_mul_left _ _ hbeta

end WeightedEdgeCountApproximation

/-! ### 4. Computational robustness, hyper-rich club regions, degree bands, and ensembles -/

section ComputationalRobustnessAndRegions

/-- A TO-hypergraph `H` is *under-supported* at vertex support threshold `η` if it has fewer than
`η` vertices (`H.verts.card < η`). -/
def IsUnderSupported {V : Type*} (η : ℕ) (H : TOHypergraph V) : Prop := H.verts.card < η
/-- Characterization of `IsUnderSupported`. -/
@[simp, grind =]
theorem isUnderSupported_iff {V : Type*} (η : ℕ) (H : TOHypergraph V) :
    IsUnderSupported η H ↔ H.verts.card < η := Iff.rfl

/-- Default minimum vertex support threshold `η = 2` for hypergraph densities. -/
def defaultMinSupportVerts : ℕ := 2
/-- Definitional unfolding of `defaultMinSupportVerts`. -/
theorem defaultMinSupportVerts_def : defaultMinSupportVerts = 2 := by rfl
/-- Default maximum fraction `θ = 1 / 5` (`20%`) of under-supported null-model controls. -/
noncomputable def defaultMaxUnderSupportedFrac : ℝ := 1 / 5
/-- Definitional unfolding of `defaultMaxUnderSupportedFrac`. -/
theorem defaultMaxUnderSupportedFrac_def : defaultMaxUnderSupportedFrac = 1 / 5 := by rfl
/-- Default normalized rich club threshold `τ = 6 / 5` (`1.2`). -/
noncomputable def defaultRichClubThreshold : ℝ := 6 / 5
/-- Definitional unfolding of `defaultRichClubThreshold`. -/
theorem defaultRichClubThreshold_def : defaultRichClubThreshold = 6 / 5 := by rfl
/-- Default statistical significance level `α = 1 / 20` (`0.05`). -/
noncomputable def defaultAlphaThreshold : ℝ := 1 / 20
/-- Definitional unfolding of `defaultAlphaThreshold`. -/
theorem defaultAlphaThreshold_def : defaultAlphaThreshold = 1 / 20 := by rfl

/-- Fraction of TO-configuration-model controls whose filtration subhypergraph at `(k, ℓ)` has
fewer than `η` vertices. -/
noncomputable def underSupportedControlFraction {V : Type*} [DecidableEq V] (η : ℕ)
    (mode : SubhypergraphMode) (H : TOHypergraph V) (r k ℓ : ℕ) : ℝ :=
  toCMExpectation H r
    (fun H_cm ↦ if (tieredSubhypergraph mode H_cm k ℓ).verts.card < η then 1 else 0)
/-- Definitional unfolding of `underSupportedControlFraction`. -/
theorem underSupportedControlFraction_def {V : Type*} [DecidableEq V] (η : ℕ)
    (mode : SubhypergraphMode) (H : TOHypergraph V) (r k ℓ : ℕ) :
    underSupportedControlFraction η mode H r k ℓ =
      toCMExpectation H r
        (fun H_cm ↦ if (tieredSubhypergraph mode H_cm k ℓ).verts.card < η then 1 else 0) := by rfl
/-- `underSupportedControlFraction` always lies in `[0, 1]`. -/
theorem underSupportedControlFraction_mem_Icc {V : Type*} [DecidableEq V] (η : ℕ)
    (mode : SubhypergraphMode) (H : TOHypergraph V) (r k ℓ : ℕ) :
    0 ≤ underSupportedControlFraction η mode H r k ℓ ∧
      underSupportedControlFraction η mode H r k ℓ ≤ 1 := by
  rw [underSupportedControlFraction_def]
  refine ⟨toCMExpectation_nonneg H r fun ω ↦ by split_ifs <;> norm_num, ?_⟩
  calc
    toCMExpectation H r
        (fun H_cm ↦ if (tieredSubhypergraph mode H_cm k ℓ).verts.card < η then (1 : ℝ) else 0)
      ≤ toCMExpectation H r (fun _ ↦ (1 : ℝ)) :=
        toCMExpectation_mono H r fun ω ↦ by split_ifs <;> norm_num
    _ = 1 := toCMExpectation_const H r 1

/-- Filtration level `ℓ` is admissible under support threshold `η` and control-fraction bound `θ`
if `tieredSubhypergraph mode H k ℓ` is not under-supported and at most a fraction `θ` of
configuration-model controls are under-supported. -/
def IsAdmissibleFiltrationLevel {V : Type*} [DecidableEq V] (η : ℕ) (θ : ℝ)
    (mode : SubhypergraphMode) (H : TOHypergraph V) (r k ℓ : ℕ) : Prop :=
  ¬ IsUnderSupported η (tieredSubhypergraph mode H k ℓ) ∧
    underSupportedControlFraction η mode H r k ℓ ≤ θ
/-- Characterization of `IsAdmissibleFiltrationLevel`. -/
@[simp, grind =]
theorem isAdmissibleFiltrationLevel_iff {V : Type*} [DecidableEq V] (η : ℕ) (θ : ℝ)
    (mode : SubhypergraphMode) (H : TOHypergraph V) (r k ℓ : ℕ) :
    IsAdmissibleFiltrationLevel η θ mode H r k ℓ ↔
      η ≤ (tieredSubhypergraph mode H k ℓ).verts.card ∧
        underSupportedControlFraction η mode H r k ℓ ≤ θ := by
  simp [IsAdmissibleFiltrationLevel]

/-- Filtration level `ℓ` lies in the `k`-hyper-rich club region for thresholds `(τ, α, θ, η)` and
associated `p`-value `pVal` if `τ < ρ^k(ℓ)`, `pVal < α`, and
`underSupportedControlFraction η mode H r k ℓ ≤ θ`. -/
def InHyperRichClubRegion {V : Type*} [DecidableEq V] (τ α θ : ℝ) (η : ℕ)
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : TOHypergraph V) (r k ℓ : ℕ)
    (pVal : ℝ) : Prop :=
  τ < normalizedTieredRichClub mode dmode H r k ℓ ∧ pVal < α ∧
    underSupportedControlFraction η mode H r k ℓ ≤ θ
/-- Characterization of `InHyperRichClubRegion`. -/
@[simp, grind =]
theorem inHyperRichClubRegion_iff {V : Type*} [DecidableEq V] (τ α θ : ℝ) (η : ℕ)
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : TOHypergraph V) (r k ℓ : ℕ)
    (pVal : ℝ) :
    InHyperRichClubRegion τ α θ η mode dmode H r k ℓ pVal ↔
      τ < normalizedTieredRichClub mode dmode H r k ℓ ∧ pVal < α ∧
        underSupportedControlFraction η mode H r k ℓ ≤ θ := Iff.rfl

/-- Empirical one-sample `p`-value comparing `tieredRichClubCurve mode dmode H k ℓ` against a
finite sample `draws : Fin n → TOCMShuffleSpace H r` of configuration-model controls via
`oneSamplePValue`. -/
noncomputable def tieredControlOneSamplePValue {V : Type*} [DecidableEq V] {n : ℕ}
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : TOHypergraph V) (r k ℓ : ℕ)
    (draws : Fin n → TOCMShuffleSpace H r) : ℝ :=
  oneSamplePValue (tieredRichClubCurve mode dmode H k ℓ)
    (fun j ↦ tieredRichClubCurve mode dmode (toCMSample H r (draws j)) k ℓ)
/-- Definitional unfolding of `tieredControlOneSamplePValue`. -/
theorem tieredControlOneSamplePValue_def {V : Type*} [DecidableEq V] {n : ℕ}
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : TOHypergraph V) (r k ℓ : ℕ)
    (draws : Fin n → TOCMShuffleSpace H r) :
    tieredControlOneSamplePValue mode dmode H r k ℓ draws =
      oneSamplePValue (tieredRichClubCurve mode dmode H k ℓ)
        (fun j ↦ tieredRichClubCurve mode dmode (toCMSample H r (draws j)) k ℓ) := by rfl

/-- Concrete specialization of `InHyperRichClubRegion` using `oneSamplePValue` on a finite sample
`draws : Fin n → TOCMShuffleSpace H r` of configuration-model controls. -/
def InOneSampleHyperRichClubRegion {V : Type*} [DecidableEq V] {n : ℕ} (τ α θ : ℝ) (η : ℕ)
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : TOHypergraph V) (r k ℓ : ℕ)
    (draws : Fin n → TOCMShuffleSpace H r) : Prop :=
  InHyperRichClubRegion τ α θ η mode dmode H r k ℓ
    (tieredControlOneSamplePValue mode dmode H r k ℓ draws)
/-- Characterization of `InOneSampleHyperRichClubRegion`. -/
@[simp, grind =]
theorem inOneSampleHyperRichClubRegion_iff {V : Type*} [DecidableEq V] {n : ℕ} (τ α θ : ℝ)
    (η : ℕ) (mode : SubhypergraphMode) (dmode : KDensityMode) (H : TOHypergraph V) (r k ℓ : ℕ)
    (draws : Fin n → TOCMShuffleSpace H r) :
    InOneSampleHyperRichClubRegion τ α θ η mode dmode H r k ℓ draws ↔
      τ < normalizedTieredRichClub mode dmode H r k ℓ ∧
        oneSamplePValue (tieredRichClubCurve mode dmode H k ℓ)
          (fun j ↦ tieredRichClubCurve mode dmode (toCMSample H r (draws j)) k ℓ) < α ∧
        underSupportedControlFraction η mode H r k ℓ ≤ θ := Iff.rfl

/-- A TO-hypergraph `H` exhibits a `k`-hyper-rich club relative to thresholds `(τ, α, θ, η)` and
filtration `p`-value curve `pCurve` if some filtration level `ℓ ≤ maxKDegree H k` lies in
`InHyperRichClubRegion`. -/
def HasKHyperRichClub {V : Type*} [DecidableEq V] (τ α θ : ℝ) (η : ℕ)
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : TOHypergraph V) (r k : ℕ)
    (pCurve : ℕ → ℝ) : Prop :=
  ∃ ℓ ≤ maxKDegree H k, InHyperRichClubRegion τ α θ η mode dmode H r k ℓ (pCurve ℓ)
/-- Characterization of `HasKHyperRichClub`. -/
@[simp, grind =]
theorem hasKHyperRichClub_iff {V : Type*} [DecidableEq V] (τ α θ : ℝ) (η : ℕ)
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : TOHypergraph V) (r k : ℕ)
    (pCurve : ℕ → ℝ) :
    HasKHyperRichClub τ α θ η mode dmode H r k pCurve ↔
      ∃ ℓ ≤ maxKDegree H k, InHyperRichClubRegion τ α θ η mode dmode H r k ℓ (pCurve ℓ) := Iff.rfl

/-- Vertex subset `{v ∈ H.verts | ℓ₁ ≤ d^k(v) ≤ ℓ₂}` of vertices whose `k`-degree lies in the
band `[ℓ₁, ℓ₂]`. -/
noncomputable def kDegreeBand {V : Type*} (H : TOHypergraph V) (k ℓ₁ ℓ₂ : ℕ) : Finset V := by
  classical exact H.verts.filter fun v ↦ ℓ₁ ≤ H.kDegree k v ∧ H.kDegree k v ≤ ℓ₂
/-- Characterization of `kDegreeBand` given `[DecidableEq V]`. -/
theorem kDegreeBand_eq {V : Type*} [DecidableEq V] (H : TOHypergraph V) (k ℓ₁ ℓ₂ : ℕ) :
    kDegreeBand H k ℓ₁ ℓ₂ =
      H.verts.filter fun v ↦ ℓ₁ ≤ H.kDegree k v ∧ H.kDegree k v ≤ ℓ₂ := by
  classical
  obtain rfl := Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›
  rfl
/-- Membership characterization for `kDegreeBand`. -/
@[simp, grind =]
theorem mem_kDegreeBand {V : Type*} [DecidableEq V] {H : TOHypergraph V} {k ℓ₁ ℓ₂ : ℕ} {v : V} :
    v ∈ kDegreeBand H k ℓ₁ ℓ₂ ↔
      v ∈ H.verts ∧ ℓ₁ ≤ H.kDegree k v ∧ H.kDegree k v ≤ ℓ₂ := by
  rw [kDegreeBand_eq, Finset.mem_filter]
/-- Nested degree intervals `[ℓ₁', ℓ₂'] ⊆ [ℓ₁, ℓ₂]` induce nested vertex subsets
`kDegreeBand H k ℓ₁' ℓ₂' ⊆ kDegreeBand H k ℓ₁ ℓ₂`. -/
theorem kDegreeBand_mono {V : Type*} (H : TOHypergraph V) (k : ℕ) {ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℕ}
    (h₁ : ℓ₁ ≤ ℓ₁') (h₂ : ℓ₂' ≤ ℓ₂) :
    kDegreeBand H k ℓ₁' ℓ₂' ⊆ kDegreeBand H k ℓ₁ ℓ₂ := by
  classical intro v hv; rw [mem_kDegreeBand] at hv ⊢
  exact ⟨hv.1, le_trans h₁ hv.2.1, le_trans hv.2.2 h₂⟩
/-- Choosing upper bound `maxKDegree H k` recovers `kDegreeFiltration H k ℓ`. -/
@[simp]
theorem kDegreeBand_maxKDegree_eq_kDegreeFiltration {V : Type*} (H : TOHypergraph V) (k ℓ : ℕ) :
    kDegreeBand H k ℓ (maxKDegree H k) = kDegreeFiltration H k ℓ := by
  let _ : DecidableEq V := Classical.decEq V
  ext v
  rw [mem_kDegreeBand, kDegreeFiltration_eq, mem_centralityFiltration, maxKDegree_eq]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, le_maxCentrality h.1⟩⟩

/-- Subhypergraph of `H.kTierSubhypergraph k` induced under `mode` on vertices whose `k`-degree
lies in the band `[ℓ₁, ℓ₂]`. -/
noncomputable def degreeBandSubhypergraph {V : Type*} (mode : SubhypergraphMode)
    (H : TOHypergraph V) (k ℓ₁ ℓ₂ : ℕ) : TOHypergraph V :=
  (H.kTierSubhypergraph k).induceByMode mode (kDegreeBand H k ℓ₁ ℓ₂)
/-- Definitional unfolding of `degreeBandSubhypergraph`. -/
theorem degreeBandSubhypergraph_def {V : Type*} (mode : SubhypergraphMode) (H : TOHypergraph V)
    (k ℓ₁ ℓ₂ : ℕ) :
    degreeBandSubhypergraph mode H k ℓ₁ ℓ₂ =
      (H.kTierSubhypergraph k).induceByMode mode (kDegreeBand H k ℓ₁ ℓ₂) := by rfl
/-- At upper bound `ℓ₂ = maxKDegree H k`, `degreeBandSubhypergraph` recovers
`tieredSubhypergraph mode H k ℓ`. -/
@[simp]
theorem degreeBandSubhypergraph_maxKDegree {V : Type*} (mode : SubhypergraphMode)
    (H : TOHypergraph V) (k ℓ : ℕ) :
    degreeBandSubhypergraph mode H k ℓ (maxKDegree H k) = tieredSubhypergraph mode H k ℓ := by
  rw [degreeBandSubhypergraph_def, kDegreeBand_maxKDegree_eq_kDegreeFiltration,
    tieredSubhypergraph_def]

/-- Inclusion monotonicity of `degreeBandSubhypergraph` for nested degree bands
`[ℓ₁', ℓ₂'] ⊆ [ℓ₁, ℓ₂]`: vertex sets and edge counts are monotone in both `.strict` and
`.cropped` modes, and full subhypergraph inclusion `≤` holds in `.strict` mode. -/
theorem degreeBandSubhypergraph_mono {V : Type*} (H : TOHypergraph V) (k : ℕ)
    {ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℕ} (h₁ : ℓ₁ ≤ ℓ₁') (h₂ : ℓ₂' ≤ ℓ₂) :
    (∀ mode : SubhypergraphMode,
        (degreeBandSubhypergraph mode H k ℓ₁' ℓ₂').verts ⊆
          (degreeBandSubhypergraph mode H k ℓ₁ ℓ₂).verts) ∧
      degreeBandSubhypergraph .strict H k ℓ₁' ℓ₂' ≤
        degreeBandSubhypergraph .strict H k ℓ₁ ℓ₂ ∧
      (∀ mode : SubhypergraphMode,
        (degreeBandSubhypergraph mode H k ℓ₁' ℓ₂').edges.card ≤
          (degreeBandSubhypergraph mode H k ℓ₁ ℓ₂).edges.card) := by
  classical
  have hband : kDegreeBand H k ℓ₁' ℓ₂' ⊆ kDegreeBand H k ℓ₁ ℓ₂ := kDegreeBand_mono H k h₁ h₂
  have hverts : ∀ mode : SubhypergraphMode,
      (degreeBandSubhypergraph mode H k ℓ₁' ℓ₂').verts ⊆
        (degreeBandSubhypergraph mode H k ℓ₁ ℓ₂).verts := fun mode ↦ by
    rw [degreeBandSubhypergraph_def, degreeBandSubhypergraph_def, induceByMode_verts,
      induceByMode_verts]
    exact Finset.inter_subset_inter_left hband
  have hstrict :
      degreeBandSubhypergraph .strict H k ℓ₁' ℓ₂' ≤
        degreeBandSubhypergraph .strict H k ℓ₁ ℓ₂ := by
    rw [TOHypergraph.le_iff]
    refine ⟨hverts .strict, Multiset.le_iff_count.mpr fun e ↦ ?_⟩
    rw [degreeBandSubhypergraph_def, degreeBandSubhypergraph_def, TOHypergraph.induceByMode_strict,
      TOHypergraph.induceByMode_strict]
    change (((H.kTierSubhypergraph k).edges.filter fun e' ↦
        ∀ v ∈ e', v ∈ kDegreeBand H k ℓ₁' ℓ₂').count e) ≤
      (((H.kTierSubhypergraph k).edges.filter fun e' ↦
        ∀ v ∈ e', v ∈ kDegreeBand H k ℓ₁ ℓ₂).count e)
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with hp₁ hp₂
    · exact le_rfl
    · exact absurd (fun v hv ↦ hband (hp₁ v hv)) hp₂
    · exact Nat.zero_le _
    · exact le_rfl
  refine ⟨hverts, hstrict, fun mode ↦ ?_⟩
  cases mode with
  | strict => exact Multiset.card_le_card hstrict.2
  | cropped =>
    rw [degreeBandSubhypergraph_def, degreeBandSubhypergraph_def,
      TOHypergraph.induceByMode_cropped, TOHypergraph.induceByMode_cropped,
      TOHypergraph.croppedSubhypergraph_edges, TOHypergraph.croppedSubhypergraph_edges]
    let W' := kDegreeBand H k ℓ₁' ℓ₂'
    let W := kDegreeBand H k ℓ₁ ℓ₂
    have hlen_le : ∀ e : List V, (e.filter (· ∈ W')).length ≤ (e.filter (· ∈ W)).length := by
      intro e; induction e with
      | nil => simp
      | cons a l ih =>
        by_cases ha' : a ∈ W'
        · have ha : a ∈ W := hband ha'
          simp [ha', ha, ih]
        · by_cases ha : a ∈ W <;> simp [ha', ha] <;> omega
    have hcard_filter : ∀ E : Multiset (List V),
        ((E.map fun e ↦ e.filter (· ∈ W')).filter fun e ↦ 2 ≤ e.length).card ≤
          ((E.map fun e ↦ e.filter (· ∈ W)).filter fun e ↦ 2 ≤ e.length).card := by
      intro E; induction E using Multiset.induction_on with
      | empty => simp
      | @cons e s ih =>
        simp only [Multiset.map_cons, Multiset.filter_cons]
        have hle := hlen_le e
        split_ifs with h1 h2
        · simp [ih]
        · omega
        · simp; omega
        · simpa using ih
    exact hcard_filter _

/-- Ensemble normalized `k`-hyper-rich club curve `E_P[φ^k(H_ℓ)] / E_P[E_{CM}[φ^k(H^{CM}_ℓ)]]`
for a probability law `P` over TO-hypergraphs. -/
noncomputable def ensembleNormalizedRichClub {V : Type*} [DecidableEq V]
    [MeasurableSpace (TOHypergraph V)] (mode : SubhypergraphMode) (dmode : KDensityMode)
    (P : Measure (TOHypergraph V)) (r k ℓ : ℕ) : ℝ :=
  (∫ H, tieredRichClubCurve mode dmode H k ℓ ∂P) /
    (∫ H, toCMExpectation H r (fun H_cm ↦ tieredRichClubCurve mode dmode H_cm k ℓ) ∂P)
/-- Definitional unfolding of `ensembleNormalizedRichClub`. -/
theorem ensembleNormalizedRichClub_def {V : Type*} [DecidableEq V]
    [MeasurableSpace (TOHypergraph V)] (mode : SubhypergraphMode) (dmode : KDensityMode)
    (P : Measure (TOHypergraph V)) (r k ℓ : ℕ) :
    ensembleNormalizedRichClub mode dmode P r k ℓ =
      (∫ H, tieredRichClubCurve mode dmode H k ℓ ∂P) /
        (∫ H, toCMExpectation H r (fun H_cm ↦ tieredRichClubCurve mode dmode H_cm k ℓ) ∂P) := by rfl
/-- `ensembleNormalizedRichClub` is always non-negative. -/
theorem ensembleNormalizedRichClub_nonneg {V : Type*} [DecidableEq V]
    [MeasurableSpace (TOHypergraph V)] (mode : SubhypergraphMode) (dmode : KDensityMode)
    (P : Measure (TOHypergraph V)) (r k ℓ : ℕ) :
    0 ≤ ensembleNormalizedRichClub mode dmode P r k ℓ := by
  rw [ensembleNormalizedRichClub_def]
  exact div_nonneg (integral_nonneg fun H ↦ tieredRichClubCurve_nonneg mode dmode H k ℓ)
    (integral_nonneg fun H ↦
      toCMExpectation_nonneg H r fun _ ↦ tieredRichClubCurve_nonneg mode dmode _ k ℓ)

/-- Concrete separation on the uniform probability space `uniformOn Set.univ` over `Bool` showing
that `E[X / Y] ≠ E[X] / E[Y]` for strictly positive random variables `X, Y : Bool → ℝ`. -/
theorem exists_expectation_ratio_ne_ratio_expectation :
    ∃ X Y : Bool → ℝ,
      (∀ b : Bool, 0 < X b) ∧ (∀ b : Bool, 0 < Y b) ∧
      (∫ b, X b / Y b ∂(uniformOn (Set.univ : Set Bool))) ≠
        (∫ b, X b ∂(uniformOn (Set.univ : Set Bool))) /
          (∫ b, Y b ∂(uniformOn (Set.univ : Set Bool))) := by
  let X : Bool → ℝ := fun b ↦ if b then 2 else 4
  let Y : Bool → ℝ := fun b ↦ if b then 1 else 4
  refine ⟨X, Y, fun b ↦ by cases b <;> norm_num [X], fun b ↦ by cases b <;> norm_num [Y], ?_⟩
  rw [integral_uniformOn_univ_eq_sum, integral_uniformOn_univ_eq_sum,
    integral_uniformOn_univ_eq_sum]
  simp [X, Y]; norm_num

end ComputationalRobustnessAndRegions

/-! ### 5. Normalized combined `I`-hyper-rich club curves -/

section NormalizedCombinedRichClub

/-- Normalized combined `I`-hyper-rich club curve
`ρ^I(ℓ) = δ^I(H^I_ℓ) / E[δ^I(H^{ICM}_ℓ)]` under the `I`-combined configuration model `H^{ICM}`. -/
noncomputable def normalizedCombinedRichClub {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (H : TOHypergraph V) (I : Finset ℕ) (ℓ : ℕ) : ℝ :=
  combinedRichClubCurve mode H I ℓ /
    iCMExpectation H I (fun H_icm ↦ combinedRichClubCurve mode H_icm I ℓ)
/-- Definitional unfolding of `normalizedCombinedRichClub`. -/
theorem normalizedCombinedRichClub_def {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (H : TOHypergraph V) (I : Finset ℕ) (ℓ : ℕ) :
    normalizedCombinedRichClub mode H I ℓ =
      combinedRichClubCurve mode H I ℓ /
        iCMExpectation H I (fun H_icm ↦ combinedRichClubCurve mode H_icm I ℓ) := by rfl
/-- `normalizedCombinedRichClub` is always non-negative. -/
theorem normalizedCombinedRichClub_nonneg {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (H : TOHypergraph V) (I : Finset ℕ) (ℓ : ℕ) :
    0 ≤ normalizedCombinedRichClub mode H I ℓ := by
  rw [normalizedCombinedRichClub_def]
  exact div_nonneg (combinedRichClubCurve_nonneg mode H I ℓ)
    (iCMExpectation_nonneg H I fun _ ↦ combinedRichClubCurve_nonneg mode _ I ℓ)

/-- Instantiation of `abstractNormalizedRichClubCurve` for `normalizedCombinedRichClub` via the
pushforward null-model law `(iCMShuffleMeasure H I).map (iCMSample H I)`. -/
theorem normalizedCombinedRichClub_eq_abstractNormalizedRichClubCurve {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (H : TOHypergraph V) (I : Finset ℕ) (ℓ : ℕ) :
    normalizedCombinedRichClub mode H I ℓ =
      @abstractNormalizedRichClubCurve V ⊤ H (fun H' ↦ H'.iDegree I)
        (fun H' W ↦ (H'.iTierSubhypergraph I).induceByMode mode W)
        (fun H' ↦ iDensity H' I)
        (@Measure.map _ _ _ ⊤ (iCMSample H I) (iCMShuffleMeasure H I)) ℓ := by
  let _ : MeasurableSpace (TOHypergraph V) := ⊤
  rw [abstractNormalizedRichClubCurve_map H (fun H' ↦ H'.iDegree I)
    (fun H' W ↦ (H'.iTierSubhypergraph I).induceByMode mode W)
    (fun H' ↦ iDensity H' I) (iCMShuffleMeasure H I) (iCMSample H I) ℓ
    (Measurable.aemeasurable fun _ _ ↦ trivial)
    (Measurable.aestronglyMeasurable fun _ _ ↦ trivial),
    normalizedCombinedRichClub_def, iCMExpectation_def]
  simp_rw [← combinedRichClubCurve_eq_abstractRichClubCurve mode _ I ℓ]

/-- Vertex-cardinality-dependent normalizing denominator `∑_{i ∈ I} P^i(n)` of `iDensity`. -/
def iDensityNormalizer (n : ℕ) (I : Finset ℕ) : ℝ := ∑ i ∈ I, (maxKEdgesCard n i : ℝ)
/-- Definitional unfolding of `iDensityNormalizer`. -/
theorem iDensityNormalizer_def (n : ℕ) (I : Finset ℕ) :
    iDensityNormalizer n I = ∑ i ∈ I, (maxKEdgesCard n i : ℝ) := by rfl
/-- Whenever `I` is nonempty, `iDensityNormalizer n I` is strictly positive. -/
theorem iDensityNormalizer_pos (n : ℕ) {I : Finset ℕ} (hI : I.Nonempty) :
    0 < iDensityNormalizer n I := by
  rw [iDensityNormalizer_def]
  exact Finset.sum_pos (fun i _ ↦ Nat.cast_pos.mpr (maxKEdgesCard_pos n i)) hI

/-- Combined `I`-edge count `∑_{i ∈ I} |E^i(H^I_ℓ)|` along `combinedSubhypergraph mode H I ℓ`. -/
noncomputable def combinedEdgeCountCurve {V : Type*} (mode : SubhypergraphMode)
    (H : TOHypergraph V) (I : Finset ℕ) (ℓ : ℕ) : ℝ :=
  ∑ i ∈ I, (((combinedSubhypergraph mode H I ℓ).kEdges i).card : ℝ)
/-- Definitional unfolding of `combinedEdgeCountCurve`. -/
theorem combinedEdgeCountCurve_def {V : Type*} (mode : SubhypergraphMode) (H : TOHypergraph V)
    (I : Finset ℕ) (ℓ : ℕ) :
    combinedEdgeCountCurve mode H I ℓ =
      ∑ i ∈ I, (((combinedSubhypergraph mode H I ℓ).kEdges i).card : ℝ) := by rfl

/-- Expected combined `I`-edge count under `H^{ICM}`. -/
noncomputable def icmCombinedEdgeExpectation {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (H : TOHypergraph V) (I : Finset ℕ) (ℓ : ℕ) : ℝ :=
  iCMExpectation H I (fun H_icm ↦ combinedEdgeCountCurve mode H_icm I ℓ)
/-- Definitional unfolding of `icmCombinedEdgeExpectation`. -/
theorem icmCombinedEdgeExpectation_def {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (H : TOHypergraph V) (I : Finset ℕ) (ℓ : ℕ) :
    icmCombinedEdgeExpectation mode H I ℓ =
      iCMExpectation H I (fun H_icm ↦ combinedEdgeCountCurve mode H_icm I ℓ) := by rfl

/-- Combined edge-count ratio approximating `normalizedCombinedRichClub`. -/
noncomputable def combinedEdgeCountRichClubApprox {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (H : TOHypergraph V) (I : Finset ℕ) (ℓ : ℕ) : ℝ :=
  combinedEdgeCountCurve mode H I ℓ / icmCombinedEdgeExpectation mode H I ℓ
/-- Definitional unfolding of `combinedEdgeCountRichClubApprox`. -/
theorem combinedEdgeCountRichClubApprox_def {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (H : TOHypergraph V) (I : Finset ℕ) (ℓ : ℕ) :
    combinedEdgeCountRichClubApprox mode H I ℓ =
      combinedEdgeCountCurve mode H I ℓ / icmCombinedEdgeExpectation mode H I ℓ := by rfl

private lemma iCMExpectation_congr {V : Type*} [DecidableEq V] (H : TOHypergraph V)
    (I : Finset ℕ) {f₁ f₂ : TOHypergraph V → ℝ}
    (h : ∀ ω : ICMShuffleSpace H I, f₁ (iCMSample H I ω) = f₂ (iCMSample H I ω)) :
    iCMExpectation H I f₁ = iCMExpectation H I f₂ := by
  rw [iCMExpectation_eq_sum, iCMExpectation_eq_sum]
  exact congrArg (· / _) (Finset.sum_congr rfl fun ω _ ↦ h ω)

private lemma iCMExpectation_div_const {V : Type*} [DecidableEq V] (H : TOHypergraph V)
    (I : Finset ℕ) (f : TOHypergraph V → ℝ) (c : ℝ) :
    iCMExpectation H I (fun H_icm ↦ f H_icm / c) = iCMExpectation H I f / c := by
  rw [iCMExpectation_eq_sum, iCMExpectation_eq_sum, ← Finset.sum_div, div_right_comm]

/-- **Exact combined edge-count cancellation**: for any nonempty set of edge sizes `I`, whenever
every `I`-combined configuration-model draw preserves the vertex count of
`combinedSubhypergraph mode H I ℓ`, `normalizedCombinedRichClub` equals
`combinedEdgeCountRichClubApprox` identically. -/
theorem normalizedCombinedRichClub_eq_combinedEdgeCountRichClubApprox {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (H : TOHypergraph V) {I : Finset ℕ} (hI : I.Nonempty) (ℓ : ℕ)
    (hconst : ∀ ω : ICMShuffleSpace H I,
      (combinedSubhypergraph mode (iCMSample H I ω) I ℓ).verts.card =
        (combinedSubhypergraph mode H I ℓ).verts.card) :
    normalizedCombinedRichClub mode H I ℓ = combinedEdgeCountRichClubApprox mode H I ℓ := by
  let c : ℝ := iDensityNormalizer (combinedSubhypergraph mode H I ℓ).verts.card I
  have hc : c ≠ 0 := ne_of_gt (iDensityNormalizer_pos _ hI)
  have hpoint : ∀ H' : TOHypergraph V,
      combinedRichClubCurve mode H' I ℓ =
        combinedEdgeCountCurve mode H' I ℓ /
          iDensityNormalizer (combinedSubhypergraph mode H' I ℓ).verts.card I := fun H' ↦ by
    rw [combinedRichClubCurve_def, iDensity_def, combinedEdgeCountCurve_def,
      iDensityNormalizer_def]
    simp_rw [maxKEdges_def]
  have hexp :
      iCMExpectation H I (fun H_icm ↦ combinedRichClubCurve mode H_icm I ℓ) =
        icmCombinedEdgeExpectation mode H I ℓ / c := by
    rw [icmCombinedEdgeExpectation_def, ← iCMExpectation_div_const]
    refine iCMExpectation_congr H I fun ω ↦ ?_
    rw [hpoint, hconst ω]
  rw [normalizedCombinedRichClub_def, combinedEdgeCountRichClubApprox_def, hexp, hpoint]
  exact div_div_div_cancel_right₀ hc _ _

end NormalizedCombinedRichClub

end Papers.arxiv_2609_01624
