# Constant-Probability Witness Isolation Implies $\mathrm{NP}\subseteq\mathrm{P/poly}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Sebastian Ben Daniel,
*"Constant-Probability Witness Isolation Implies $\mathrm{NP}\subseteq\mathrm{P/poly}$"*
(`arXiv:2609.29302`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `namespace Papers.arxiv_2609_29302`.

## Source & Attribution

- **Title**: *Constant-Probability Witness Isolation Implies $\mathrm{NP}\subseteq\mathrm{P/poly}$*
- **Author(s)**: Sebastian Ben Daniel
- **Copyright**: Copyright © 2026 Sebastian Ben Daniel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.29302 (`arXiv:2609.29302v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The Valiant–Vazirani isolation lemma (`1986`) prunes any satisfiable `n`-variable Boolean circuit to
a unique satisfying assignment with probability `Ω(1 / n)`. Dell, Kabanets, van Melkebeek, and
Watanabe (`2013`) proved that no randomized nonuniform polynomial-size transformation can isolate
every satisfiable circuit with probability exceeding `2 / 3` unless `NP ⊆ P/poly`.

Ben Daniel (`arXiv:2609.29302`) introduces **tagged regional gadgets** built from families
`ℱ = (K_1, …, K_m)` of nonempty affine subspaces of `𝔽_2^d`, together with a nonuniform regional
domination compiler, establishing that:

1. **Constant-probability collapse (`Theorem 1.1`, `Theorem 3.13`, `Corollary 3.14`)**: For every
   fixed `0 < ε ≤ 1` (`d = ⌊2 / ε⌋ + 1`), any randomized nonuniform polynomial-size pruning
   transformation isolating nonempty affine circuits with at most `2^{d - 1}` satisfying
   assignments with probability at least `ε` implies `NP ⊆ P/poly`. Consequently, a constant-success
   affine pruning transformation exists if and only if `NP ⊆ P/poly`.
2. **Inverse-logarithmic collapse (`Theorem 1.2`, `Theorem 3.15`)**: Sampled polynomial-size
   multiscale affine-flat families push the nonuniform collapse threshold down to `10 / log₂ L` on
   affine circuits of description length `L` with at most `L^{1/3}` witnesses (and to
   `10 / log₂ n` in input arity `n`), matching the `1 / (4(d + 1))` affine-hashing benchmark up to a
   constant factor in `log₂ |Sol(H)|`.
3. **Low-witness thresholds and sharpness (`Propositions 2.2, 3.10, 3.11`, `Proposition 4.1`,
   `Corollary 4.2`, `Lemma 4.3`)**: Explicit region families on affine lines (`𝔽_2^d`) and points
   and lines (`𝔽_2^2`) yield collapse thresholds `ρ_N = N² / (3N² - 6N + 4) ≤ 1/3 + 4/(3N)` on
   `{2, N}`-witness inputs, `3 / 5` on `{1, 2}`-witness inputs, and `1 / 2` on `{1, 2, 4}`-witness
   inputs, while tag-restriction transformations and affine-hashing lower bounds establish exact
   gadget-level sharpness and a `Ω(1 / s_max)` regional counting floor.

## Module Structure

### Shared `PaperLib` Foundation (`namespace PaperLib`)

- `PaperLib/LinearAlgebra/AffineSpace/BinaryAffineIsolation.lean`: Binary vector space and
  affine-flat combinatorics over `ZMod 2`, invertible binary matrix density `≥ 1 / 4`, conditional
  `1 / 4` and dimension-free `1 / (4(d + 1))` random linear-hash isolation lower bounds on affine
  subspaces, uniform `s`-flat incidence probabilities, and the multiscale affine-flag sum bound
  `∑_{0 ≤ s < d} p_s(T) ≤ 2 - 2^{1 - d} ≤ 2`.

### Paper Modules (`namespace Papers.arxiv_2609_29302`)

- `Papers/arxiv_2609_29302/Defs.lean`: Padded De Morgan circuit descriptions (`CircuitDesc`,
  `encCircuitDesc`, `descLength`, `padTo`), total polynomial-time decoders, logarithmic circuit-code
  encoding bounds, binary affine circuits (`IsAffineCircuit`, `IsAffineCircuitOfDim`),
  `PruningTransformation` (`Definition 2.1`), `PromiseCircuitUSAT`, and `RegionFamily` with regional
  counting parameters `f_ℱ`, `g`, `c'`, `c`, and `ρ(ℱ)` (`Definition 3.2`).
- `Papers/arxiv_2609_29302/TaggedGadgets.lean`: Witness-arity normalization (`normWitness`),
  constructive guarded affine-block circuits, compiled tagged regional gadgets (`Definition 3.3`),
  polynomial size/description-length bounds, and affine satisfying-set characterization on all-YES
  and one-NO tuples (`Lemma 3.4`).
- `Papers/arxiv_2609_29302/UniqueSatTransfer.lean`: Multi-output `P/poly` synthesis from
  polynomial-time functions with advice, polynomial-time raw circuit evaluation, distinct-variable
  witness-preserving CNF-to-circuit reduction, nonuniform Valiant–Vazirani collapse,
  `CircuitUSAT`-to-`NP ⊆ P/poly` transfer (`Lemma 2.3`), affine-hashing benchmark (`Lemma 2.4`), and
  prefix self-reduction pruning (`Corollary 3.14` converse).
- `Papers/arxiv_2609_29302/RegionalDomination.lean`: Fixed seed-list concentration (`Lemma 3.1`),
  regional acceptance statistics and tester soundness (`Lemma 3.5`), regional average bounds
  (`Lemma 3.6`), and existence of dominating `(m - 1)`-YES pools (`Lemma 3.7`).
- `Papers/arxiv_2609_29302/AdviceSerializer.lean`: Bit-level advice records (`AdviceData`),
  polynomial-time decoders, raw padded gadget serialization, parity-checked designated-region
  membership, and polynomial-time verification of regional advice (`verifyRegionalAdvice`).
- `Papers/arxiv_2609_29302/RegionalCollapse.lean`: Full nonuniform regional collapse compiler
  (`Theorem 3.8`, both symmetric and asymmetric one-NO forms) and the disjoint-region recoverability
  bound `(m + 1) / (2 m)` (`Remark 3.9`).
- `Papers/arxiv_2609_29302/ExplicitFamilies.lean`: List-based `RegionFamily` constructor, quadratic
  gadget-padding bounds, all affine lines of `𝔽_2^d` (`Proposition 3.10`), points and lines of
  `𝔽_2^2` (`Proposition 3.11`), and the `2 / 3 + ε` DKMW affine corollary (`Proposition 2.2`).
- `Papers/arxiv_2609_29302/MultiscaleThreshold.lean`: Multiscale affine-flag sum (`Lemma 3.12`),
  exact uniform multiscale family `ℱ_d`, constant-probability collapse and equivalence
  (`Theorem 3.13`, `Corollary 3.14`, `Theorem 1.1`), Hoeffding-sampled polynomial-size multiscale
  families, and the `10 / log₂ L` / `10 / log₂ n` collapse theorems (`Theorem 3.15`, `Theorem 1.2`,
  `cor_logarithmic_witness_length`).
- `Papers/arxiv_2609_29302/TagRestrictions.lean`: Truth-table tag samplers and tag-restriction
  `PruningTransformation`s (`Proposition 4.1`), hyperplane-line double counting, and ideal subset
  sharpness laws (`Corollary 4.2(i)–(ii)`).
- `Papers/arxiv_2609_29302/Sharpness.lean`: Exact 3-fair-coin and bounded-fair-coin sharpness
  implementations (`Corollary 4.2(i)–(iii)`), disjoint-region sharpness law, regional counting floor
  (`Lemma 4.3`), and unconditional joint non-vacuity witness (`nonvacuity_pruning_and_tagged_gadget`).
- `Papers/arxiv_2609_29302.lean`: Root export module re-exporting all ten paper modules.

## Source-to-Lean Correspondence

| Source Item | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 1.1 (`thm:constantintro`) | `Papers.arxiv_2609_29302.thm_constantintro` | `MultiscaleThreshold.lean` |
| Theorem 1.2 (`thm:logintro`) | `Papers.arxiv_2609_29302.thm_logintro`, `cor_logarithmic_witness_length` | `MultiscaleThreshold.lean` |
| Definition 2.1 (`def:pruning`) | `Papers.arxiv_2609_29302.PruningTransformation`, `HasAffineIsolationGuarantee`, `HasBoundedAffineIsolationGuarantee`, `HasWitnessSetAffineIsolationGuarantee`, `HasWitnessLengthAffineIsolationGuarantee` | `Defs.lean` |
| Proposition 2.2 (`prop:dkmwaffine`) | `Papers.arxiv_2609_29302.prop_dkmwaffine`, `prop_dkmwaffine_one_two` | `ExplicitFamilies.lean` |
| Lemma 2.3 (`lem:usatransfer`) | `Papers.arxiv_2609_29302.lem_usatransfer`, `lem_usatransfer_randomized` | `UniqueSatTransfer.lean` |
| Lemma 2.4 (`lem:zerohash`) | `Papers.arxiv_2609_29302.lem_zerohash_conditional`, `lem_zerohash` | `UniqueSatTransfer.lean` |
| Lemma 3.1 (`lem:poollists`) | `Papers.arxiv_2609_29302.lem_poollists`, `exists_fixed_seed_list` | `RegionalDomination.lean` |
| Definition 3.2 (`def:regionfamily`) | `Papers.arxiv_2609_29302.RegionFamily` (`singletonFreq`, `g`, `c'`, `c`, `symmetricThreshold`) | `Defs.lean` |
| Definition 3.3 (`def:taggedgadget`) | `Papers.arxiv_2609_29302.taggedGadgetOfTuple`, `taggedGadget` | `TaggedGadgets.lean` |
| Lemma 3.4 (`lem:tagsets`) | `Papers.arxiv_2609_29302.lem_tagsets_all_yes_tuple`, `lem_tagsets_one_no_tuple`, `lem_tagsets_all_yes` | `TaggedGadgets.lean` |
| Lemma 3.5 (`lem:poolsound`) | `Papers.arxiv_2609_29302.lem_poolsound` | `RegionalDomination.lean` |
| Lemma 3.6 (`lem:regionalaverage`) | `Papers.arxiv_2609_29302.lem_regionalaverage` | `RegionalDomination.lean` |
| Lemma 3.7 (`lem:pooldom`) | `Papers.arxiv_2609_29302.lem_pooldom` | `RegionalDomination.lean` |
| Theorem 3.8 (`thm:regional`) | `Papers.arxiv_2609_29302.thm_regional`, `thm_regional_one_no` | `RegionalCollapse.lean` |
| Remark 3.9 (`rem:disjoint`) | `Papers.arxiv_2609_29302.rem_disjoint` | `RegionalCollapse.lean` |
| Proposition 3.10 (`prop:lines`) | `Papers.arxiv_2609_29302.allLinesFamily`, `prop_lines_params`, `prop_lines_asymmetric`, `prop_lines` | `ExplicitFamilies.lean` |
| Proposition 3.11 (`prop:pointsandlines`) | `Papers.arxiv_2609_29302.pointsAndLinesF2Sq`, `prop_pointsandlines_params`, `prop_pointsandlines_one_no`, `prop_pointsandlines_symmetric` | `ExplicitFamilies.lean` |
| Lemma 3.12 (`lem:scalesum`) | `Papers.arxiv_2609_29302.lem_scalesum` (`PaperLib.BinaryAffine.sum_prob_inter_affineFlatsOfDim_eq_one_le`) | `MultiscaleThreshold.lean` |
| Theorem 3.13 (`thm:constants`) | `Papers.arxiv_2609_29302.thm_constants` | `MultiscaleThreshold.lean` |
| Corollary 3.14 (`cor:constants`) | `Papers.arxiv_2609_29302.cor_constants` | `MultiscaleThreshold.lean` |
| Theorem 3.15 (`thm:logarithmic`) | `Papers.arxiv_2609_29302.exists_sampled_multiscale_family`, `thm_logarithmic` | `MultiscaleThreshold.lean` |
| Proposition 4.1 (`prop:tagrestrictions`) | `Papers.arxiv_2609_29302.prop_tagrestrictions` | `TagRestrictions.lean` |
| Corollary 4.2 (`cor:tagsharpness`) | `Papers.arxiv_2609_29302.cor_tagsharpness_ideal_i`, `cor_tagsharpness_ideal_ii`, `cor_tagsharpness_iii_exact`, `cor_tagsharpness_bounded_coins_i`, `cor_tagsharpness_bounded_coins_ii`, `disjoint_region_sharpness_law` | `TagRestrictions.lean`, `Sharpness.lean` |
| Lemma 4.3 (`lem:regionalfloor`) | `Papers.arxiv_2609_29302.lem_regionalfloor` | `Sharpness.lean` |
