# Formalization of `arXiv:2610.37630v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Qiang Wu, *Approximate Counting for Mixed $p$-Spin Glasses in Weak
External Fields via Cluster Expansion* (`arXiv:2610.37630v1`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero axioms outside Lean's
standard kernel axioms, and zero unproved hypotheses.

## Source & Attribution

- **Title**: *Approximate Counting for Mixed $p$-Spin Glasses in Weak External Fields via Cluster Expansion*
- **Author(s)**: Qiang Wu
- **Copyright**: Copyright © 2026 Qiang Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.37630 (`arXiv:2610.37630v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope & Non-Vacuity

- All definitions, constructions, algorithms, lemmas, propositions, and theorems from Sections 1–5
  of `main.tex` (`arXiv:2610.37630v1`) are formalized under standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across the Sherrington–Kirkpatrick (SK)
  model ($\mathcal P = \{2\}$, $a_2 = 1$) and finite higher-order mixed Ising $p$-spin models
  ($\mathcal P \subseteq \{3, 4, \ldots\}$, $a_p > 0$).
- Computational complexity bounds are proved with respect to the step-counted exact real-arithmetic
  and elementary-function model `RealAlg` (`Papers/arxiv_2610_37630/RealComp.lean`), matching the
  paper's exact-arithmetic operation model (Section 1.2; roundoff / bit complexity is outside the
  paper's scope).
- Non-vacuity witnesses instantiate the main statements jointly on concrete Gaussian SK (`skOrders`)
  and pure $3$-spin (`threeSpinOrders`) models with i.i.d. `gaussianReal 0 1` disorder.

## Module Map

### Supporting Reusable Library Modules (`PaperLib/`)

- `PaperLib/Analysis/BooleanFunction/ProductMarkov.lean`: finite product Markov semigroups
  $T_t = \prod_i (e^{-t} \mathrm{Id} + (1 - e^{-t}) \mathbb E_i)$, power norms, and tensorization.
- `PaperLib/Analysis/BooleanFunction/ReverseHypercontractivity.lean`: two-point hypercontractive
  and reverse hypercontractive inequalities and Mossel–Oleszkiewicz–Sen product reverse
  hypercontractivity (`mos_reverse_hypercontractivity`).
- `PaperLib/Analysis/BooleanFunction/BooleanReverseHypercontractivity.lean`: hypercube noise
  operator $\mathsf N_\vartheta = T_{\log(1/\vartheta)}$, Walsh monomial eigenfunctions, and
  negative-moment reverse hypercontractivity $\mathbb E[(\mathsf N_\vartheta f)^{-s}] \le
  \mathbb E[f^2]$.

### Paper Modules (`Papers/arxiv_2610_37630/`)

- `Defs.lean`: mixed $p$-spin interaction orders `MixedSpinOrders`, hypergraph interactions
  `Interaction M N`, Hamiltonian, partition function $Z_N$, normalized partition function
  $\widehat Z_N$, sign entropy $I(x)$, structure function $\xi(x)$, threshold $\beta_{\mathrm f}^2$,
  `InWeakFieldRegime`, `IsIIDDisorder`, and disorder tail $\tau_N$.
- `Threshold.lean`: quadratic entropy lower bound, subcritical comparison $\beta_+^2 \xi(x) \le
  \lambda_+ I(x)$, exact SK threshold $\beta_{\mathrm f}^2 = 1$, elementary hyperbolic/log bounds,
  and Gaussian `skOrders` / `threeSpinOrders` witnesses.
- `RealComp.lean`: step-counted exact real-arithmetic and elementary-function computation model
  `RealAlg`, memoized registers/tables, branching, loops, and subset enumeration.
- `ClusterExpansion.lean`: hyperbolic-tangent cluster expansion, disorder orthogonality
  (`lem:orthogonality`), truncation isometry, and second-moment mass bound (`prop:mass`).
- `HigherSupport.lean`: support-size truncation ($|V(\Gamma)| \le k$) and exponential second-moment
  decay for $p_m \ge 3$ (`lem:higher-support-mass`, `prop:higher-truncation`).
- `HigherEvaluation.lean`: inclusion–exclusion algorithm `alg:support-sum` and exact deterministic
  evaluation (`prop:pure-evaluation`).
- `SKTruncation.lean`: SK branching-vertex and edge-count truncation (`lem:sk-branching-mass`,
  `prop:sk-truncation`).
- `SKDecomposition.lean`: auxiliary-vertex boundary augmentation and decomposition into
  vertex-disjoint paths and cycles (`lem:sk-decomposition`).
- `SKPathTables.lean`: color-coding DP tables (`eq:sk-path-recurrence`, `eq:sk-cycle-recurrence`).
- `SKColorCoding.lean`: piece-closing sums (`eq:sk-path-close`–`eq:sk-cycle-close`).
- `SKPieceAssembly.lean`: piece polynomial assembly and degree-2 accepting coefficient
  (`eq:sk-piece-polynomial`–`eq:sk-accepting-coefficient`).
- `SKPathTablesAlg.lean`, `SKColorfulAlg.lean`: step-counted `RealAlg` DP and colorful polynomial
  evaluator (`prop:sk-colorful`).
- `SKColorProb.lean`, `SKEstimator.lean`: color-inclusion probability (`eq:color-inclusion`),
  product coloring measure, unbiased estimator (`alg:sk-sum`), and MSE bound (`prop:sk-estimator`).
- `CutoffSelection.lean`: vertex cutoff selection (`lem:cutoff-selection`) and parameter subroutines.
- `LowerTail.lean`: bounded-coupling event $\mathcal B_N$ and lower tail
  $\mathbb P(\widehat Z_N < z) \le C_+ z^s + \tau_N$ (`lem:MOS`, `lem:reverse-hypercontractivity`,
  `prop:lower-tail`).
- `MomentConsequences.lean`: Markov tail-integral vanishing, fourth-moment $o(1)$ tail, relative
  accuracy conversion, and higher-moment $o(N^{-b})$ tail estimates (`rem:moment-consequences`).
- `GraphApprox.lean`: unified algorithm `alg:graph-approx` and mean-square guarantee
  (`prop:mean-square`).
- `LogApprox.lean`: main algorithm `alg:log-approx`, finite-size guarantee `thm:finite-size`,
  relative counting (`thm:relative-counting`), polynomial confidence (`cor:polynomial-confidence`),
  and concrete Gaussian witnesses.
