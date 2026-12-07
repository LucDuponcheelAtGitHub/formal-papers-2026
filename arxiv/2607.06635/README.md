# Formalization of `arXiv:2607.06635`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Cyrille Chenavier, Thomas Cluzeau, and Adya Musson-Leymarie,
*"Schreyer resolution of modules over formal power series"* (`arXiv:2607.06635`).

## Formalization Notes

Source formalized: Cyrille Chenavier, Thomas Cluzeau, and Adya Musson-Leymarie,
*"Schreyer resolution of modules over formal power series"* (`arXiv:2607.06635`,
`source.tex`).

None.

## Source & Attribution

- **Title**: *Schreyer resolution of modules over formal power series*
- **Author(s)**: Cyrille Chenavier, Thomas Cluzeau, Adya Musson-Leymarie
- **Copyright**: Copyright © 2026 Cyrille Chenavier, Thomas Cluzeau, Adya Musson-Leymarie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.06635 (`arXiv:2607.06635v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in this formalization are proved completely without `sorry` under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or unproven hypotheses.

Formalized results cover Sections 2, 3, and 4 of `source.tex`
(staged from `arXiv:2607.06635`, submitted 2026-07-07) on `MvPowerSeries σ k` and free finite-rank
modules `ι → MvPowerSeries σ k`:

- **Generality**: Whereas the paper fixes $\mathbb{k}[[x_1,\dots,x_d]]$ ($d \ge 1$) and ranks
  $r, p, q \ge 1$, the formalization states results over an arbitrary field `k` (`[Field k]`, or
  `[Semiring k]` / `[CommRing k] [IsDomain k]` for basic definitions and Dickson's-lemma existence)
  and arbitrary finite index types `[Finite σ]` and `[Finite ι]` (reducing to `Fin p` and `Fin q` in
  the inductive resolution), strictly generalizing the paper's setup.
- **`isStandardBasis_schreyerFamily`**: Generalizes Theorem `thm:std_bases_syz` by omitting the
  ambient submodule $L$ and the standard-basis hypothesis on $S$, because `IsSchreyerFamily` already
  packages a standard representation of every overlapping $S$-series; existence of a Schreyer family
  from a standard basis of `Submodule.span (MvPowerSeries σ k) (Set.range s)` is proved separately in
  `exists_schreyerFamily`.
- **Non-vacuity witness**: `exists_concrete_schreyerResolution_witness` constructs an explicit
  overlapping standard basis `{ (x, x), (y, y) }` in `(Fin 2 → MvPowerSeries (Fin 2) ℚ)` under
  `potLT MonomialOrder.lex.toLT` whose inductive Schreyer resolution has ranks `(2, 2, 1, 0)`.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2607_06635` and are re-exported by
[`Papers.arxiv_2607_06635`](Papers/arxiv_2607_06635/):

| Module | Source section | Key declarations |
|:--- |:--- |:--- |
| [`MonomialOrders.lean`](Papers/arxiv_2607_06635/MonomialOrders.lean) | Section 2 (`sec:conv_not`) | `IsCompatibleModuleOrder`, `IsCompatibleModuleOrder.wellFounded`, `potLT`, `modCoeff`, `modSupport`, `modLM`, `modLC`, `monoidOrbit`, `leadingMonomialSet`, `IsStandardBasis`, `exists_finite_nonzero_standardBasis`, `exists_finite_standardBasis` |
| [`DiamondLemma.lean`](Papers/arxiv_2607_06635/DiamondLemma.lean) | Section 3 (`sec:diamond_lemma`) | `exists_normalForm_coeffs`, `IsStandardRep`, `HasStandardRep`, `diamond_lemma_tfae`, `isStandardBasis_iff_unique_remainder`, `isStandardBasis_iff_forall_hasStandardRep`, `unique_remainder_iff_forall_hasStandardRep`, `hasStandardRep_of_isStandardBasis` |
| [`SchreyerResolution.lean`](Papers/arxiv_2607_06635/SchreyerResolution.lean) | Section 4 (`sec:std_basis_syz`) | `syzygyModule`, `lcmExp`, `IsOverlapping`, `schreyerLT`, `isCompatibleModuleOrder_schreyerLT`, `sSeries`, `IsSchreyerSyz`, `exists_schreyerSyzygy`, `IsSchreyerFamily`, `exists_schreyerFamily`, `isStandardBasis_schreyerFamily`, `schreyerResRank`, `schreyerResOrder`, `schreyerResGens`, `schreyerResDiff`, `schreyerResAugment`, `schreyerResExact_zero`, `schreyerResExact`, `schreyerChainComplex`, `schreyerChainComplex_exactAt`, `exists_schreyerResolution`, `exists_concrete_schreyerResolution_witness` |
