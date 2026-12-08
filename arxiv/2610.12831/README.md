# Reasonable bounds for Restricted Polynomial Progressions in $\mathbb{F}_p^n$ (`arXiv:2610.12831`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alex Burgin, Anastasios Fragkos, David Kruzel, Michael Lacey, and Amelia
Stokolosa, *"Reasonable bounds for Restricted Polynomial Progressions in $\mathbb F^n_p$"*
(`arXiv:2610.12831`, 2026-11-06).

## Source & Attribution

- **Title**: *Reasonable bounds for Restricted Polynomial Progressions in $\mathbb F^n_p$*
- **Author(s)**: Alex Burgin, Anastasios Fragkos, David Kruzel, Michael Lacey, Amelia Stokolosa
- **Copyright**: Copyright © 2026 Alex Burgin, Anastasios Fragkos, David Kruzel, Michael Lacey, Amelia Stokolosa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.12831 (`arXiv:2610.12831v3`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, lemma, proposition, remark, and theorem of
`final_draft_with_quantitative_bounds.tex` is formalized in Lean 4
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Explicit preprint hypothesis**: The main density increment and final bound (`Theorem \ref{main thm}`,
  `Papers.arxiv_2610_12831.restrictedPolyProg_density_bound`,
  `Papers.arxiv_2610_12831.density_increment`, and
  `Papers.arxiv_2610_12831.noiseStability_gt_of_allDimensions`) take the unrefereed preprint
  inverse theorem of Bhangale--Khot--Liu--Minzer (*On Approximability of Satisfiable $k$-CSPs: VII*,
  `arXiv:2411.15136`, Theorem 1) explicitly as the named `Prop` hypothesis
  `Additive.BKLMAbelianEmbeddingInverseHypothesis.{0}`.
- **Unconditional quantitative torsion-rank proof**: In Section 5.3, Proposition
  `\ref{prop:uniformTorsionRank}` (`Lemma \ref{thm:quantitativeRankDeficiency}`) is proved
  unconditionally under standard Lean axioms using the effective Blanksby--Montgomery Kronecker gap
  theorem (`PaperLib.NumberTheory.KroneckerPolynomial.BlanksbyMontgomery`), avoiding any external
  assumption for Dimitrov's theorem (`Theorem \ref{thm:dimitrov}`, `arXiv:1912.12545`).
- **Formalization notes**: `None.` (see `## Formalization Notes`).

## Module Map

### Paper Modules (`Papers.arxiv_2610_12831`)

- `Papers/arxiv_2610_12831.lean`: Root umbrella exporting all seven modules below.
- `Papers/arxiv_2610_12831/Defs.lean`: Restricted step alphabets (`stepAlphabetNat`, `stepAlphabet`,
  `restrictedStepSet`), polynomial steps (`polyStep`, `HasRestrictedPolyProg`,
  `distinct_points_of_restrictedPolyProg`), counting distribution (`tupleOfStep`, `progSupport`,
  `progDist`, `IsValidKTuple`), and torsion-rank matrices (`transOpLinear`, `rankMatrix`,
  `infRankMatrix`, `minorMatrix`, `minorPoly`).
- `Papers/arxiv_2610_12831/SameChar.lean`: Sharpness remark (`r;sharpM`:
  `exists_nontrivial_embedding_of_card_lt`, `exists_nontrivial_sameChar_embedding_of_le`) and
  equal-characteristic elimination (`lem:sameChar`: `sameChar_constant`, via
  $\mathbb{F}_p[T]/(T^p - 1)$ and Vandermonde determinants).
- `Papers/arxiv_2610_12831/QualitativeRank.lean`: Qualitative torsion-rank proof
  (`lem:kronecker`, Hilbert basis theorem, `lem:defRankImpliesUnity`, `lem:minorsMonic`,
  `lem:finitelyManyRowsSuffice`, `lem:fintiteDefRankImpliesUnity`, `lem:goodCharacteristics`,
  `lem:exceptionalCharacteristics`, `uniformTorsionRank_qualitative`).
- `Papers/arxiv_2610_12831/QuantitativeRank.lean`: Quantitative torsion-rank proof
  (`lem:smallMinors`, unconditional `thm:quantitativeRankDeficiency` via Blanksby--Montgomery and
  Hadamard's determinant inequality, `lem:quantitativeGoodCharacteristics`,
  `lem:quantitativeExceptionalCharacteristics`, `uniformTorsionRank_quantitative` with
  $M(\ell) = \exp(O(\ell \log \ell))$ and $P(\ell) = \exp(\exp(O(\ell^2 \log \ell)))$).
- `Papers/arxiv_2610_12831/Reduction.lean`: Cyclic reduction (`lem:cyclicReduction`:
  `exists_prime_zmod_abelianEmbedding_of_admits`), distinct-characteristic eigenspace reduction
  (`lem:diffChar`: `diffChar_constant_of_torsionRank`, `diffChar_constant_qualitative`,
  `diffChar_constant_quantitative`, `exists_diffChar_constant_quantitative`), and elimination of
  abelian embeddings (`prop:noAbelianEmbeddings`: `noAbelianEmbeddings_of_progSupport`,
  `noAbelianEmbeddings_progDist`, `noAbelianEmbeddings_progDist_of_two_le`).
- `Papers/arxiv_2610_12831/DensityBase.lean`: Stability-to-low-weight conversion (`l;stability`:
  `lowWeight_ge_of_noiseStability_gt`), random coordinate restriction (`p;restriction`:
  `exists_coordRestriction_expect_ge` via Hoeffding's inequality), balanced correlation
  (`l;large exp`: `diagonal_prob_progDist`, `exists_balanced_correlation_of_no_validKTuple`), and
  fiber preservation (`l;fiber`: `fiberA`, `fiberFin`, `no_validKTuple_fiber`,
  `no_restrictedPolyProg_fiber`).
- `Papers/arxiv_2610_12831/DensityIncrement.lean`: Dimension-free padding (`p;allDimensions`:
  `noiseStability_gt_of_allDimensions`), parameter bounds (`paramM`, `paramP`, `epsZero`,
  `deltaZero`, `paramD`, `paramN`), density increment (`l;increment`: `density_increment`), main
  theorem (`main thm`: `restrictedPolyProg_density_bound_params`,
  `restrictedPolyProg_density_bound`), and joint non-vacuity checks
  (`exists_nonvacuous_restrictedPolyProg_density_bound`).

### Reusable Library Modules (`PaperLib`)

- `Papers.arxiv_2610_12831.Prerequisites.Probability.Concentration.EfronSteinNoise`: Noise operator (`noiseOp`), $\rho$-noise
  stability (`noiseStability`), coordinate conditional expectation (`coordCondExp`), Efron--Stein
  decomposition (`efronSteinProj`), degree-$\le d$ weight (`efronSteinLowWeight`), stability
  contrapositive bound (`efronSteinLowWeight_ge_of_noiseStability`), and coordinate-padding
  invariance (`noiseStability_comp_emb`, `noiseStability_castLE`).
- `Papers.arxiv_2610_12831.Prerequisites.Combinatorics.Additive.AbelianEmbedding`: Universe-polymorphic abelian embeddings
  (`IsAbelianEmbedding`, `IsTrivialAbelianEmbedding`, `AdmitsNontrivialAbelianEmbedding`),
  `FreeAbelianGroup` quotient transfer (`admitsNontrivialAbelianEmbedding_of_exists`), reindexing
  invariance, iterated-exponential parameter (`bklmDelta`), and the explicit inverse hypothesis
  `Additive.BKLMAbelianEmbeddingInverseHypothesis` together with concrete witnesses.

## Related formalizations

- **Companion Lean formalization (Alex Burgin, Anastasios Fragkos, David Kruzel et al.)** ([https://github.com/lacey-gatech/restricted-polynomials-lean/](https://github.com/lacey-gatech/restricted-polynomials-lean/)) — Original Lean formalization referenced in arXiv:2610.12831; this Lean 4 package is an independent AI-generated formalization from the paper.
