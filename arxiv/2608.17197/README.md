# `arxiv-2608.17197`: Sufficient Conditions for Strong Natural Boundaries involving Lacunary Sequences

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rafael Reno S. Cantuba, *Sufficient Conditions for Strong Natural
Boundaries involving Lacunary Sequences* (`arXiv:2608.17197`, `main.tex`),
compiled strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with
zero `sorry`s and zero custom axioms or external megatheorems.

**Formalization outcome**: All sound definitions, preliminary implications, coefficient identities
and bounds, the zero-harmonic-density weak-regularity transfer lemma, the symmetric zero-density
characterization, the sound zero-harmonic-density main theorem, and both sharpness examples are
formalized in full. Corollary 3.2 is repaired after accounting for the
missing `r^{n_k}` denominator factor prior to taking `r → 1⁻`, while the literal statements of
Lemma 4.1, Lemma 4.2, Lemma 5.2,
and the zero-density disjunct of Theorem 6.1 (`main.tex:298-299`) are refuted under all standing
hypotheses (see `## Formalization Notes`).

## Formalization Notes

Notes on statement discrepancies encountered when formalizing Rafael Reno S. Cantuba,
*Sufficient Conditions for Strong Natural Boundaries involving Lacunary Sequences*
(`arXiv:2608.17197`), based on `main.tex`. All refutations and
counterexamples below retain every standing hypothesis of the paper (`StrictMono n`, `∀ k, 0 < n k`,
`HasUnitDiscConvergence a n`, and nonvanishing `∀ k, a k ≠ 0`) and are proved using only standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Standing-hypothesis joint
satisfiability is witnessed by `Papers.arxiv_2608_17197.standingHypotheses_nonempty`.

### Repaired Statement Discrepancy

#### Corollary 3.2 (`main.tex:133-138`, `arXiv:2608.17197`)

- **Literal statement**:
  $$|a_k| \le \frac{2\pi}{b-a} \sup_{e^{ix} \in \mathbb{T}} \|\iota_x\|_{M(\mathbb{T})} = \frac{2\pi}{b-a} \sup_{e^{ix} \in \mathbb{T}} \int_{a+x}^{b+x} |f(r e^{i\vartheta})| \frac{d\vartheta}{2\pi}.$$
- **Note**: The right-hand side depends on a fixed radius `r ∈ (0, 1)`, whereas the factor `r^{n_k}` from Proposition 3.1 was dropped from the denominator before taking `r → 1⁻`. For any fixed `r ∈ (0, 1)`, the literal bound fails: e.g., for `f(z) = z` (`a_0 = 1`, `n_0 = 1`), `r = 1/2`, and `(a, b) = (-π/2, π/2)` (or `(-1, 1)`), the left-hand side is `1` while the right-hand side is `1/2`.
- **Lean witnesses & repairs**:
  - Counterexamples and literal refutation: `Papers.arxiv_2608_17197.coeffCor_fixed_r_counterexample` (`BoundedCoeffs.lean`), `Papers.arxiv_2608_17197.coeffCor_literal_counterexample`, and `Papers.arxiv_2608_17197.coeffCor_literal_refuted` (`Counterexample.lean`).
  - Repaired fixed-`r` bound (retaining `r ^ n k` in the denominator): `Papers.arxiv_2608_17197.coeff_norm_le_sup_iotaMeasure` (`BoundedCoeffs.lean`).
  - Repaired radius-uniform bound (taking the supremum over `(r, t) ∈ (0, 1) × ℝ`): `Papers.arxiv_2608_17197.coeff_norm_le_sup_arc` (`BoundedCoeffs.lean`).
  - All downstream Section 3 results (including Lemma 3.3) remain intact and are proved in full.

### Refuted Literal Statements Under Standing Hypotheses

#### Lemma 4.1 / Nazarov–Turán Lemma (`main.tex:184-188`, `arXiv:2608.17197`)

- **Literal statement**: For `δ > 0`, there exists `A > 0` such that for all `K ≥ 1` and `r ∈ (0, 1)`,
  $$\int_{-\pi}^{\pi} |T_K(r e^{i\theta})| \frac{d\theta}{2\pi} \le \left(\frac{A\pi}{\delta}\right)^{K-1} \int_{-\delta}^{\delta} |T_K(r e^{i\theta})| \frac{d\theta}{2\pi}.$$
- **Note**: Because both sides integrate against normalized Lebesgue measure `dθ / (2π)` rather than normalizing the right-hand side by `δ / π` (or using exponent `K`), at `K = 1` the factor `(Aπ / δ)^0 = 1` leaves `|a_1| r^{n_1} ≤ (δ / π) |a_1| r^{n_1}`, which fails whenever `0 < δ < π` and `a_1 ≠ 0`.
- **Counterexample and formalization**: `Papers.arxiv_2608_17197.turanLem_refuted` (`Counterexample.lean`), proved under all standing hypotheses (including `∀ k, a k ≠ 0`) using `a k = (1 / 2) ^ k`, `n k = k + 1`, `δ = π / 2`, `K = 1`, and `r = 1 / 2`.

#### Lemma 4.2 (`main.tex:192-196`, `arXiv:2608.17197`)

- **Literal statement**: For `e^{it} ∈ \mathbb{T}`, `t ∈ (-λ, λ) ⊆ [-π, π)`, and `δ > 0`, there exists `A > 0` such that for every `Γ > 0` there exists `K_0 ≥ 1` such that for all `K ≥ K_0` and *all* `r ∈ (0, 1)`,
  $$\int_{t-\lambda}^{t+\lambda} |f(r e^{i\theta})| \frac{d\theta}{2\pi} \le 1 + \left(\frac{A\pi}{\delta}\right)^{\lfloor \Gamma K \rfloor} \left(1 + \int_{-\delta}^{\delta} |f(r e^{i\theta})| \frac{d\theta}{2\pi}\right).$$
- **Note**: `K_0` is chosen independently of `r ∈ (0, 1)` (the proof at `main.tex:198` invokes tail convergence `|f - T_{\lfloor ΓK \rfloor + 1}| < 1` uniformly in `r`). For `f(z) = z / (1 + i z)^2 = ∑_{k=1}^\infty k (-i)^{k-1} z^k` with `t = π/2`, `λ = 3π/4`, `δ = π/4`, `Γ = 1`, and `K = K_0`, the right-hand side is uniformly bounded in `r ∈ (0, 1)` while the left-hand side grows at least as `1 / (4π (1 - r)) → ∞` as `r → 1⁻`.
- **Counterexample and formalization**: `Papers.arxiv_2608_17197.nTuranLem_refuted` (`Counterexample.lean`), proved under all standing hypotheses (including `∀ k, a k ≠ 0`).

#### Lemma 5.2 (`main.tex:285-286`, `arXiv:2608.17197`)

- **Literal statement**: If `(n_k)` has zero density and `1` is a weak regular point of `f`, then every element of `\mathbb{T}` is a weak regular point of `f`.
- **Note**: Zero density of `(n_k)` does not force weak regularity at `1` to propagate around `\mathbb{T}`. Consider the block power series
  $$f(z) = \sum_{m=1}^{\infty} \left(\frac{3}{2}\right)^m z^{10 m^3} (1 - z)^{2m} = \sum_{m=1}^{\infty} \sum_{j=0}^{2m} \left(\frac{3}{2}\right)^m (-1)^j \binom{2m}{j} z^{10m^3 + j}.$$
  Its exponents `n_k = 10m^3 + j` are strictly increasing positive integers with zero density (`k / n_k = O(1/m) → 0`), every coefficient is nonzero and `sup_k |a_k| = ∞`, the series converges absolutely on `B(0, 1)`, and for `0 < r < 1` and `|θ| < 1/4` we have `r^5 |1 - r e^{iθ}| ≤ 1/2`, giving `|f(r e^{iθ})| ≤ 3/5`, so `1` is a weak regular point of `f`. By Lemma 3.3, not every point of `\mathbb{T}` can be a weak regular point of `f`.
- **Counterexample and formalization**: `Papers.arxiv_2608_17197.zdLem_refuted` (`ZeroDensityCounterexample.lean`), proved under all standing hypotheses (including `∀ k, a k ≠ 0`).

#### Theorem 6.1 (zero-density disjunct of main theorem, `main.tex:298-299`, `arXiv:2608.17197`)

- **Literal statement**: If `(n_k)` has *either* zero harmonic density *or* zero density and `sup_k |a_k| = ∞`, then `\mathbb{T}` is a strong natural boundary of `f`.
- **Note**: The zero-density branch fails for the same block series `f(z) = ∑_{m=1}^\infty (3/2)^m z^{10m^3} (1 - z)^{2m}`: `(n_k)` has zero density and `sup_k |a_k| = ∞`, yet `1 ∈ \mathbb{T}` is a weak regular point (`zd_isWeakRegularPoint_one`), so `\mathbb{T}` is not a strong natural boundary of `f`.
- **Counterexample and formalization**: `Papers.arxiv_2608_17197.mainTheorem_literal_refuted` (`ZeroDensityCounterexample.lean`), proved under all standing hypotheses (including `∀ k, a k ≠ 0`).
- **Sound counterpart**: The zero-harmonic-density branch of Theorem 6.1 holds without qualification and is formalized in full as `Papers.arxiv_2608_17197.hasStrongNaturalBoundary_of_hasZeroHarmonicDensity` (`MainTheorem.lean`).

- **Downstream results not formalized (depend on refuted Lemmas 4.1, 4.2, and 5.2)**: positive proofs of Lemmas 4.1, 4.2, and 5.2, and the zero-density disjunct of Theorem 6.1 (`main.tex:298-299`) are omitted because those statements are false under the standing hypotheses; the sound zero-harmonic-density branch of Theorem 6.1 is proved in full as `Papers.arxiv_2608_17197.hasStrongNaturalBoundary_of_hasZeroHarmonicDensity`.

## Source & Attribution

- **Title**: *Sufficient Conditions for Strong Natural Boundaries involving Lacunary Sequences*
- **Author(s)**: Rafael Reno S. Cantuba
- **Copyright**: Copyright © 2026 Rafael Reno S. Cantuba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.17197 (`arXiv:2608.17197v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- [`Papers/arxiv_2608_17197.lean`](Papers/arxiv_2608_17197/): top-level umbrella module exporting
  all eight formalization modules below.
- [`CircleMeasure.lean`](Papers/arxiv_2608_17197/CircleMeasure.lean): circle Haar probability measure (`TauCeti.haarProb Circle`),
  arc integrals, identification of Euclidean neighborhoods with `Circle.centeredArc`, and
  character orthogonality on `[-π, π]`.
- [`Defs.lean`](Papers/arxiv_2608_17197/Defs.lean): unit-disc convergence (`HasUnitDiscConvergence`), `seriesEval`,
  `partialSum`, bridge `lacunaryPowerSeries` to `PowerSeries.HasAnalyticContinuationAt`,
  `circleArc`, `IsWeakRegularPoint`, `IsRegularPoint`, `HasStrongNaturalBoundary`,
  `HasClassicalNaturalBoundary`, `HasZeroHarmonicDensity`, `HasZeroDensity`, `HasZeroSetDensity`,
  `pointMassMeasure`, and `iotaMeasure`.
- [`BoundedCoeffs.lean`](Papers/arxiv_2608_17197/BoundedCoeffs.lean): rotation invariance, Proposition 2.1
  (`isWeakRegularPoint_of_isRegularPoint`, `hasClassicalNaturalBoundary_of_hasStrongNaturalBoundary`),
  Proposition 3.1, amended Corollary 3.2, and Lemma 3.3
  (`bddAbove_norm_coeff_of_forall_isWeakRegularPoint`).
- [`HarmonicGap.lean`](Papers/arxiv_2608_17197/HarmonicGap.lean): Lemma 5.1
  (`forall_isWeakRegularPoint_of_hasZeroHarmonicDensity`) and the zero-density equivalence
  (`hasZeroSetDensity_iff_hasZeroDensity`).
- [`FactorialHarmonicDensity.lean`](Papers/arxiv_2608_17197/FactorialHarmonicDensity.lean): proof via Vandermonde matrix
  inversion, nested trigonometric intervals, and Hahn–Banach extension that `k ↦ (k + 1)!` is
  Hadamard lacunary and has zero harmonic density (`factorial_hasZeroHarmonicDensity`).
- [`Counterexample.lean`](Papers/arxiv_2608_17197/Counterexample.lean): `standingHypotheses_nonempty` and formal
  counterexamples/refutations for literal Corollary 3.2, Lemma 4.1, and Lemma 4.2.
- [`ZeroDensityCounterexample.lean`](Papers/arxiv_2608_17197/ZeroDensityCounterexample.lean): block-series construction
  `f(z) = ∑_{m=1}^∞ (3/2)^m z^{10m^3} (1 - z)^{2m}` and formal refutations `zdLem_refuted` and
  `mainTheorem_literal_refuted`.
- [`MainTheorem.lean`](Papers/arxiv_2608_17197/MainTheorem.lean): sound zero-harmonic-density strong and classical
  natural boundary theorems (`hasStrongNaturalBoundary_of_hasZeroHarmonicDensity`,
  `hasClassicalNaturalBoundary_of_hasZeroHarmonicDensity`), `hasZeroSetDensity_iff_limsup_eq_zero`,
  and both Section 6 sharpness examples (`linearSeq_*` and `breuerSimon_*`).
- `## Formalization Notes`: detailed mathematical notes on the repaired and refuted statements.
