# On the Two-Weight Problem for One-Sided Maximal Operators in Higher Dimensions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dinghuai Wang, *On the Two-Weight Problem for One-Sided Maximal Operators in Higher Dimensions* (`arXiv:2609.08975`).

## Source & Attribution

- **Title**: *On the Two-Weight Problem for One-Sided Maximal Operators in Higher Dimensions*
- **Author(s)**: Dinghuai Wang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.08975 (`arXiv:2609.08975v1`); arXiv math.CA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, and main theorems in `Papers.arxiv_2609_08975` (together with the underlying `PaperLib.Analysis.HarmonicAnalysis.OneSidedMaximal` library modules) are formalized in Lean 4.

## Module Map

### Supporting `PaperLib` Modules
- `PaperLib/Analysis/HarmonicAnalysis/OneSidedMaximal/Continuous.lean` — Continuous one-sided cubes $Q^\mp(a, h)$, forward one-sided Hardy–Littlewood maximal operator $M_d^+$, scale truncations, dual weights $\sigma = v^{-1/(p-1)}$, two-weight $A_{p,d}^+(w,v)$ characteristic, and weak-type $(p,p)$ operator norm.
- `PaperLib/Analysis/HarmonicAnalysis/OneSidedMaximal/Cylindrical.lean` — Coordinate prefix projections, cylindrical tensor lifts, local integrability preservation, exact $A_{p,d}^+$ cylindrical invariance, weak-type $(p,p)$ tensor norm comparison, and finite-measure weak-$L^p$ distribution integral inequality.
- `PaperLib/Analysis/HarmonicAnalysis/OneSidedMaximal/Discrete.lean` — Discrete one-sided cubes $Q_{\mathbb{Z}}^\mp(a, r)$, forward lattice maximal operator $M_{\mathbb{Z}^d}^+$, discrete two-weight $A_{p,\mathbb{Z}^d}^+(w,v)$ characteristic, and discrete weak-type $(p,p)$ operator norm.
- `PaperLib/Analysis/HarmonicAnalysis/OneSidedMaximal/DiscreteNecessity.lean` — Necessity of the discrete two-weight $A_{p,\mathbb{Z}^d}^+(w,v)$ condition for weak-type $(p,p)$ boundedness of $M_{\mathbb{Z}^d}^+$.

### Paper Formalization (`namespace Papers.arxiv_2609_08975`)
- `Papers/arxiv_2609_08975/FiniteHardy.lean` — Finite two-parameter grid $\Lambda_N$, weights $\mu_{ij}, \nu_{ij}$, partial sums $A_{ij}, S_{ij}$, the $N = 6$ explicit example (`Example 2.2`), and the exact $A_{ij} S_{ij}^{p-1} = 1$ identity and $\sum_{\Lambda_N} \mu_{ij} \sim N \log N$ asymptotics (`Proposition 2.3`).
- `Papers/arxiv_2609_08975/FiniteHardyOp.lean` — Finite two-parameter Hardy operator $H_N$, discrete weak-type integration lemma (`Lemma 2.4`), Fubini dual identity, and the lower bound $\|H_N\|_{\ell^p(\nu) \to \ell^{p,\infty}(\mu)} \ge c_p (\log N)^{1/p'}$.
- `Papers/arxiv_2609_08975/LatticeCounterexample.lean` — Three-dimensional lattice slice localization (`Lemma 2.5`), embedding of $H_N$ into $M_{\mathbb{Z}^3}^+$ (`Lemma 2.6`), horizontal block separation (`Lemma 2.7`), and the discrete two-weight necessity and failure theorem on $\mathbb{Z}^3$ (`Theorem 2.1`).
- `Papers/arxiv_2609_08975/ContinuousBlock.lean` — Continuous finite block weights $\widetilde W_N, \widetilde \Sigma_N$ on $\mathbb{R}^3$, continuous cube localization (`Lemma 3.1`), uniform $A_{p,3}^+$ block bound and $(\log N)^{1/p'}$ weak-type lower bound (`Proposition 3.2`), and conjugate scaling invariance.
- `Papers/arxiv_2609_08975/MainCounterexample.lean` — Global three-dimensional counterexample $(w_3, v_3)$ on $\mathbb{R}^3$, cylindrical tensor extension to arbitrary dimension $d \ge 3$ (`Proposition 4.1`), and the main two-weight counterexample theorem (`Theorem 1.1`).
- `Papers/arxiv_2609_08975.lean` — Root export module re-exporting the full formalization.
