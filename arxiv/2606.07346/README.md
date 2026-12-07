# Geometric Factorization of Sufficient Harmonic Representations (`arXiv:2606.07346v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kennon Stewart, *Geometric Factorization of Sufficient Harmonic
Representations* (`arXiv:2606.07346v1`, June 2026), built on `Mathlib`, `TauCeti`, and
`PaperLib` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

## Source & Attribution

- **Title**: *Geometric Factorization of Sufficient Harmonic Representations*
- **Author(s)**: Kennon Stewart
- **Copyright**: Copyright © 2026 Kennon Stewart (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.07346 (`arXiv:2606.07346v1`); arXiv math.RT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Natural Generality

- **Natural generality**:
  - Orbit-quotient sufficiency (`sufficiency_of_orbitQuotient`) holds for any group acting on a
    measurable space, strictly generalizing compact measurable group actions.
  - Finite-band harmonic sufficiency, Clebsch–Gordan partition normalization, and Peter–Weyl
    recovery hold for every compact topological group equipped with normalized Haar probability
    measure (`TauCeti.haarProb G`), strictly generalizing compact Lie groups.
- **Technical scope**: While the preprint's abstract and introductory prose qualitatively
  mention homogeneous spaces and $K$-spherical Fourier coefficients, all formal definitions and
  theorems in Section 3 are stated and proved on compact groups $G$ (and $G$-spaces for orbit
  quotients), and all Section 3 definitions and theorems are formalized here.

## Formalization Notes

- **Measure-theoretic minimal sufficiency of the orbit quotient**
  (`main.tex:120`, `arXiv:2606.07346v1`, Section 3.1,
  *Theorem (Minimal Sufficient Orbit Quotient)*):
  - The paper assumes that $\{P_\theta : \theta \in \Theta\}$ is a dominated statistical family on
    $\mathcal{X}$ with $G$-invariant densities $p_\theta$ under a compact measurable action
    $G \curvearrowright \mathcal{X}$ and that distinct orbits are pointwise statistically
    distinguishable ($\pi(x) \neq \pi(x') \implies \theta \mapsto p_\theta(x)/p_\theta(x')$ is
    not constant in $\theta$), concluding that $\pi(X)$ is minimal sufficient for $\theta$.
  - Under the exact pointwise Casella–Berger likelihood-ratio factorization condition
    (`Papers.arxiv_2606_07346.minimalSufficiency_pointwise_of_orbitQuotient` and
    `Papers.arxiv_2606_07346.minimalSufficiency_pointwise_of_orbitQuotient_pos` in
    [`OrbitQuotient.lean`](Papers/arxiv_2606_07346/OrbitQuotient.lean)), this conclusion holds as stated.
  - Under standard measure-theoretic minimal sufficiency (`IsMinimalCondExpSufficient` /
    `IsMinimalSufficientSigma`), however, any competing sufficient statistic $U$ admits a
    Fisher–Neyman factorization $p_\theta(x) = g_\theta(U(x)) h(x)$ only $\mu$-almost everywhere
    for each individual $\theta$, with an exceptional $\mu$-null set $N_\theta$ that may depend on
    $\theta$. When $\Theta$ is uncountable without a countable separating subfamily, separability
    plus continuity in $\theta$, or a discrete counting-measure sample space, modifying $p_\theta$
    on a $\theta$-dependent $\mu$-null set leaves $P_\theta$ unchanged while making pointwise
    likelihood ratios non-constant across distinct orbits.
  - **Counterexample**:
    `Papers.arxiv_2606_07346.orbitQuotient_not_minimalSufficient_counterexample` in
    [`OrbitQuotient.lean`](Papers/arxiv_2606_07346/OrbitQuotient.lean) proves a counterexample satisfying every standing and
    local hypothesis of Section 3.1 on the compact Lie group `Circle` acting continuously and
    measurably by rotation on $\mathbb{C}$ with normalized Lebesgue probability measure
    `circleDiskProbMeasure` on the open unit disk, parameter space $\Theta = \mathbb{R}$, and
    strictly positive `Circle`-invariant measurable densities `circleCounterexampleDensity θ z`
    (equal to $2$ when $\lVert z \rVert = \theta$ and $1$ otherwise): every $P_\theta$ equals
    `circleDiskProbMeasure` identically, distinct orbits have non-constant likelihood ratios, yet
    the constant statistic `fun _ : ℂ ↦ ()` is sufficient and `orbitQuotientMap Circle ℂ` is
    neither minimal sufficient nor generates a minimal sufficient $\sigma$-algebra.
  - **Sharp measure-theoretic resolutions formalized in [`OrbitQuotient.lean`](Papers/arxiv_2606_07346/OrbitQuotient.lean)**:
    1. `minimalSufficiency_of_orbitQuotient_countable_subfamily`: when a countable subfamily
       $\Theta_0 \subseteq \Theta$ separates orbits.
    2. `minimalSufficiency_of_orbitQuotient_countable`: when $\Theta$ is countable.
    3. `minimalSufficiency_of_orbitQuotient_separable`: when $\Theta$ is separable and
       $\theta \mapsto p_\theta(x)$ is continuous for every $x \in \mathcal{X}$.
    4. `minimalSufficiency_of_orbitQuotient_count`: on any countable sample space dominated by
       counting measure (with no countability or continuity restriction on $\Theta$).
    Non-vacuity is verified on two exchangeable Bernoulli trials in `orbitQuotient_witness_bool`.

## Module Map

- [`Papers/arxiv_2606_07346.lean`](Papers/arxiv_2606_07346/): root export module for all five
  paper modules.
- [`HarmonicDefs.lean`](Papers/arxiv_2606_07346/HarmonicDefs.lean): unitary representation matrices `irrepMatrix`,
  conjugate irreducible model `conjIrrepModel`, trivial class `trivialIrrepClass`, generalized
  Fourier coefficients `fourierCoeff` and `empiricalFourierCoeff`, finite-band Peter–Weyl
  projections `peterWeylProj` / `peterWeylProjLp`, and finite-band harmonic exponential family
  definitions (`HarmonicParam`, `harmonicEnergy`, `partitionFunction`, `logPartition`,
  `harmonicDensity`, `harmonicMeasure`, `harmonicJointDensity`, `harmonicJointMeasure`,
  `harmonicSufficientStat`).
- [`OrbitQuotient.lean`](Papers/arxiv_2606_07346/OrbitQuotient.lean): orbit quotient map `orbitQuotientMap`, invariant
  density descent `orbitFactorDensity`, *Sufficiency of the Orbit Quotient*
  (`sufficiency_of_orbitQuotient`), pointwise and measure-theoretic versions of *Minimal
  Sufficient Orbit Quotient*, the `Circle ↷ ℂ` counterexample, and a non-vacuous exchangeable
  Bernoulli witness.
- [`HarmonicSufficiency.lean`](Papers/arxiv_2606_07346/HarmonicSufficiency.lean): weighted real Frobenius pairing
  `harmonicPairing`, likelihood factorization, *Minimal Sufficiency of Harmonic Statistics* for
  `harmonicSufficientStat` and `empiricalFourierCoeff` (both statistic and $\sigma$-algebra
  minimal sufficiency), and a two-mode circle witness.
- [`ClebschGordan.lean`](Papers/arxiv_2606_07346/ClebschGordan.lean): trivial-representation coefficient `trivialCoeffCont`,
  iterated Hilbert tensor products `tensorListRep`, Clebsch–Gordan decomposition
  (`clebschGordan_decomposition`), *Clebsch–Gordan Normalization* (`clebschGordan_normalization`,
  `clebschGordan_normalization_real`), and a fundamental-mode circle witness.
- [`HarmonicRecovery.lean`](Papers/arxiv_2606_07346/HarmonicRecovery.lean): density of irreducible unitary matrix
  coefficients (`dense_span_irrepMatrixCoeffLp`), finite-band Parseval identities, *Harmonic
  Recovery* (`harmonic_recovery`, `tendsto_norm_sub_peterWeylProjLp`), and an explicit
  Fourier-band circle witness.
- [`PaperLib/Statistics/Sufficiency/HalmosSavage.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/Sufficiency/HalmosSavage.lean):
  paper-independent measure-theoretic sufficiency theory (`IsSufficientSigma`,
  `IsCondExpSufficient`, `IsMinimalSufficientSigma`, `IsMinimalCondExpSufficient`,
  Halmos–Savage dominance, forward and converse Fisher–Neyman factorization, and Lehmann–Scheffé
  likelihood-ratio criteria).

## Theorem Correspondence

| Paper Result (`main.tex`) | Lean Declaration(s) | Notes |
| :--- | :--- | :--- |
| §3.1, Theorem (Sufficiency of the Orbit Quotient) (`L84–92`) | `sufficiency_of_orbitQuotient` | Generalizes compact measurable actions to arbitrary group actions on measurable spaces |
| §3.1, Theorem (Minimal Sufficient Orbit Quotient) (`L120–129`) | `orbitQuotient_eq_iff_likelihoodProportional`, `orbitQuotient_eq_iff_likelihoodRatio_const`, `minimalSufficiency_pointwise_of_orbitQuotient`, `minimalSufficiency_of_orbitQuotient_countable_subfamily`, `minimalSufficiency_of_orbitQuotient_countable`, `minimalSufficiency_of_orbitQuotient_separable`, `minimalSufficiency_of_orbitQuotient_count` | Pointwise equivalence + 4 sharp measure-theoretic criteria; unguarded measure-theoretic version refuted by `orbitQuotient_not_minimalSufficient_counterexample` (see `## Formalization Notes`) |
| §3.2, Generalized Fourier & Peter–Weyl Operators (`L179–210`) | `irrepMatrix`, `fourierCoeff`, `empiricalFourierCoeff`, `peterWeylProj`, `peterWeylProjLp` | `peterWeylProjLp_eq_sum_peterWeylFamily` aligns with `TauCeti.peterWeylFamily` |
| §3.3, Theorem (Minimal Sufficiency of Harmonic Statistics) (`L236–246`) | `sufficiency_harmonicStat`, `minimalSufficiency_harmonicStat`, `minimalSufficiencySigma_harmonicStat`, `sufficiency_empiricalFourierStat`, `minimalSufficiency_empiricalFourierStat`, `minimalSufficiencySigma_empiricalFourierStat` | Proved on arbitrary compact topological groups; non-degeneracy of `harmonicPairing` on `HarmonicParam S` avoids needing extra affine-independence assumptions; `empiricalFourierCoeff` guards `0 < n` |
| §3.4, Theorem (Clebsch–Gordan Normalization) (`L384–395`) | `clebschGordan_decomposition`, `clebschGordan_decomposition_tensorList`, `clebschGordan_matrixCoeff_expansion`, `clebschGordan_normalization`, `clebschGordan_normalization_hasSum`, `clebschGordan_normalization_real` | Full tensor-product irreducible decomposition with exact intertwining multiplicities and dominated-convergence interchange |
| §3.5, Theorem (Harmonic Recovery) (`L459–467`) | `dense_span_irrepMatrixCoeffLp`, `tendsto_norm_sub_peterWeylProjLp`, `harmonic_recovery`, `tendsto_norm_sub_peterWeylProjLp_of_monotone` | Density of matrix coefficients and `L²` convergence along arbitrary exhausting sequences in the unitary dual |
