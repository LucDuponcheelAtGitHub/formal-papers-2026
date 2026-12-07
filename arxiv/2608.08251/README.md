# Formalization of `arXiv:2608.08251v1` — *The Algebra of compact-open subsets in the spectrum of the ring $C(T)$ for an infinite compact Hausdorff space $T$*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system)
formalization of Evgeny Kuznetsov's paper *The Algebra of compact-open subsets in the spectrum of
the ring $C(T)$ for an infinite compact Hausdorff space $T$* (`arXiv:2608.08251v1`), exported via
`Papers.arxiv_2608_08251` (`Papers/arxiv_2608_08251.lean`), with all paper declarations scoped
inside `namespace Papers.arxiv_2608_08251`.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *The Algebra of compact-open subsets in the spectrum of the ring $C(T)$ for an infinite compact Hausdorff space $T$*
- **Author**: Evgeny Kuznetsov (Razmadze Mathematical Institute, Tbilisi, Georgia)
- **Source**: https://arxiv.org/abs/2608.08251v1 (`arXiv:2608.08251v1`; manuscript dated July 2026, submitted 2026-08-08, updated 2026-08-11)
- **Copyright**: Copyright © 2026 Evgeny Kuznetsov (retained under the source license).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source work is licensed "as-is" without warranties or conditions of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0.
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2608_08251.lean` and `Papers/arxiv_2608_08251/*.lean`, together with `README.md`, are an AI-generated formal mathematical adaptation of the source preprint into Lean 4.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies endorsement, sponsorship, or approval by Evgeny Kuznetsov.

## Mathematical Scope

Every definition, lemma, proposition, theorem, corollary, and worked example in
`arXiv:2608.08251v1` (Sections 1–7) is formalized unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero open-conjecture
hypotheses, and zero custom axioms. This includes full proofs under standard Lean axioms of all
cited topological and order-theoretic prerequisites invoked in the paper:

- **Esakia duality on spectral spaces** (`PaperLib.Topology.Spectral.Esakia`): the Priestley
  dual `TopologicalSpace.PriestleyDual X` of a spectral space $X$ and the equivalence between
  `EsakiaSpace (PriestleyDual X)` and `IsHeytingLattice (CompactOpens X)`
  (`SpectralSpace.esakiaSpace_priestleyDual_iff_isHeytingLattice_compactOpens`).
- **Basically disconnected spaces, Stone $\sigma$-completeness, and Nakano's theorem**
  (`PaperLib.Topology.Separation.BasicallyDisconnected`): `TopologicalSpace.IsBasicallyDisconnected`,
  Stone duality with $\sigma$-complete Boolean algebras, finite and vanishing-at-infinity clopen
  gluing, and Dedekind $\sigma$-completeness of $C(X, \mathbb{R})$.
- **$F$-spaces and the Bezhanishvili–Tressl PC-spectrum characterization**
  (`PaperLib.Topology.ContinuousMap.FSpace`): `TopologicalSpace.IsFSpace` (`IsBezout C(X, ℝ)`),
  the proof that every compact Hausdorff basically disconnected space is an $F$-space, and the
  equivalence between basic disconnectedness of a compact Hausdorff space $X$ and
  pseudocomplementation of `CompactOpens (PrimeSpectrum C(X, ℝ))`
  (`TopologicalSpace.isBasicallyDisconnected_iff_isPseudocomplemented_compactOpens_primeSpectrum`).
- **Countable grids in $\sigma$-complete Boolean algebras**
  (`PaperLib.Order.BooleanAlgebra.SigmaComplete`): `BooleanAlgebra.IsSigmaComplete`,
  `BooleanAlgebra.CountablePartition`, `BooleanAlgebra.CountableGrid`, the grid existence theorem
  `BooleanAlgebra.exists_countableGrid`, and the finite-cofinite sharpness counterexample
  `BooleanAlgebra.FiniteCofiniteNat`.

## Section-to-Module Mapping

All paper-specific declarations below live inside `namespace Papers.arxiv_2608_08251`.

| Paper Section | Module | Main Formalized Results |
|:--- |:--- |:--- |
| Sections 2–3: Algebraic model, compact opens, and general Bézout criterion | `Papers/arxiv_2608_08251/BezoutCriterion.lean` | Zariski basic-open and ideal-open calculus (`PrimeSpectrum.basicOpen_inter_eq_mul`, `PrimeSpectrum.basicOpen_subset_iff_mem_radical_span`, `PrimeSpectrum.specOpenOfIdeal_eq_iff_radical_eq`), $\ell^\infty(D, \mathbb{R})$ (`BoundedContinuousFunction.LinftyReal`), Stone–Čech restriction isomorphisms (`ContinuousMap.betaNatRestrictionRingEquiv`, `ContinuousMap.betaDiscreteRestrictionRingEquiv`), finite-tuple ideal principality `(a₁, …, aₙ) = (\|a₁\| + ⋯ + \|aₙ\|)` (`BoundedContinuousFunction.LinftyReal.span_range_eq_span_sum_abs`), `IsBezout` instances, coincidence of Heyting implications (`TopologicalSpace.CompactOpens.heytingImp_eq_opens_himp`), frame implication formula $D(f) \Rightarrow D(g) = D((\sqrt{(g)} : f))$ (`PrimeSpectrum.basicOpen_himp_opens_eq_specOpenOfIdeal_colon`), and the Bézout Heyting criterion (`PrimeSpectrum.isHeytingLattice_compactOpens_iff_exists_radical_colon_eq`). |
| Section 4: Proposed counterexample ($\beta\mathbb{N}$ and $\beta D$) | `Papers/arxiv_2608_08251/BetaNatCounterexample.lean` | Grid functions `gridF` ($e^{-t}$) and `gridG` ($e^{-jt}$), colon ideal `gridColonIdeal`, row idempotents (`gridRowIdempotent_mem_gridColonIdeal`), uniform row lower bounds (`gridRowLowerBound_pos`), diagonal membership (`gridDiagElement_mem_span`), diagonal growth obstruction (`gridDiagElement_notMem_radical_gridColonIdeal`), and negative answers for $\beta\mathbb{N}$ (`PrimeSpectrum.not_isHeytingLattice_compactOpens_stoneCech_nat`, `PrimeSpectrum.not_esakiaSpace_priestleyDual_stoneCech_nat`) and every infinite discrete $D$ (`PrimeSpectrum.not_isHeytingLattice_compactOpens_stoneCech_of_discrete`). |
| Section 5: Beyond $\beta D$: basically disconnected spaces | `Papers/arxiv_2608_08251/BasicallyDisconnected.lean` | Clopen gluing lemmas (`ContinuousMap.exists_gluing_fin`, `ContinuousMap.exists_gluing_of_tendsto_norm`, `ContinuousMap.exists_gluing_of_countablePartition`), density of countable partitions in Stone spaces (`StoneSpectrum.basicSet_subset_closure_iUnion_of_countablePartition`), the cell-based diagonal obstruction (`StoneSpectrum.not_isHeytingLattice_compactOpens_primeSpectrum_of_countableGrid`), and the hyperstonean Lebesgue measure algebra corollary on $[0, 1]$ (`MeasureTheory.MeasureAlgebra.dyadicCountableGridIcc`, `MeasureTheory.MeasureAlgebra.not_isHeytingLattice_compactOpens_primeSpectrum_lebesgueIcc`). |
| Sections 6–7: Full negative resolution and $R = \mathbb{Z}$ example | `Papers/arxiv_2608_08251/FullResolution.lean` | Unconditional Stone-spectrum obstruction (`StoneSpectrum.not_isHeytingLattice_compactOpens_primeSpectrum`), infinitude of clopen algebras (`TopologicalSpace.Clopens.infinite_of_isBasicallyDisconnected`), full negative resolution for every infinite compact Hausdorff space $T$ (`PrimeSpectrum.not_isHeytingLattice_compactOpens_continuousMap`, `PrimeSpectrum.not_esakiaSpace_priestleyDual_continuousMap`), exact finiteness equivalence (`PrimeSpectrum.isHeytingLattice_compactOpens_continuousMap_iff_finite`), and the non-Hausdorff Bézout example $R = \mathbb{Z}$ (`Int.radical_span_singleton_eq_span_squarefreePart`, `PrimeSpectrum.isHeytingLattice_compactOpens_int`, `PrimeSpectrum.zeroIdealInt_mem_of_isOpen_nonempty`, `PrimeSpectrum.not_t2Space_int`). |
