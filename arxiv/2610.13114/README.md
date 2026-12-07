# Formalization of `arXiv:2610.13114`: Degree–Adjacency–Diametrical Matrix of Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Degree–Adjacency–Diametrical Matrix of Graphs: Spectral Properties and Energy Bounds* (`arXiv:2610.13114v1`).

## Formalization Notes

The notes below record two boundary omissions identified while formalizing S. Celine Prabha and Dhivviyanandam I, *Degree–Adjacency–Diametrical Matrix of Graphs: Spectral Properties and Energy Bounds* (`arXiv:2610.13114v1`, `main.tex`). Both discrepancies are local boundary cases repaired in the Lean formalization, and each is accompanied by a machine-checked counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Odd Cycle Graph Formula at $n = 3$ (Theorem 2.2)

- **Source location**: `main.tex:347-385` (`arXiv:2610.13114v1`, Theorem 2.2).
- **Compiled claim**: For odd $n \ge 3$, the DAD spectrum of $C_n$ is stated as
  $$\left\{ 2 + 2\cos\frac{2\pi k}{n} + (n - 1)\cos\frac{(n - 1)\pi k}{n} : k = 0, \dots, n - 1 \right\},$$
  with the corresponding monic product characteristic polynomial.
- **Note**: At $n = 3$, the graph $C_3 \cong K_3$ has $\mathrm{diam}(C_3) = 1$, so every pair of distinct vertices is simultaneously adjacent and at distance $1 = \mathrm{diam}(C_3)$. By definition (`main.tex:159-167`), the adjacency branch precedes the diametrical branch, giving
  $$DAD(C_3) = \begin{pmatrix} 2 & 1 & 1 \\ 1 & 2 & 1 \\ 1 & 1 & 2 \end{pmatrix} = I_3 + J_3,$$
  whose characteristic polynomial is $(x - 4)(x - 1)^2$ and whose spectrum is $\{4, 1, 1\}$. The proof's first-row representation $(2, 1, 0, \dots, 0, m, m, 0, \dots, 0, 1)$ (`main.tex:376`) assumes $m = (n - 1)/2 \ge 2$ ($n \ge 5$) so that the two antipodal positions $m$ and $m + 1$ do not coincide with the neighbor positions $1$ and $n - 1$; at $n = 3$ ($m = 1$) it evaluates $2 + 2\cos(2\pi k / 3) + 2\cos(2\pi k / 3)$, predicting $\{6, 0, 0\}$.
- **Formalization & repair** ([CycleGraph.lean](Papers/arxiv_2610_13114/CycleGraph.lean)):
  - **Counterexamples**: `Papers.arxiv_2610_13114.not_forall_three_le_odd_cycleGraph_charpoly` and `Papers.arxiv_2610_13114.not_forall_three_le_odd_cycleGraph_roots` disprove the literal `3 ≤ n` odd claim at $n = 3$ (while retaining `(SimpleGraph.cycleGraph n).Connected`).
  - **Exact $n = 3$ result**: `Papers.arxiv_2610_13114.charpoly_dadMatrix_cycleGraph_three` and `Papers.arxiv_2610_13114.roots_charpoly_dadMatrix_cycleGraph_three` prove $(X - 4)(X - 1)^2$ and $\{4, 1, 1\}$.
  - **Amended theorems**: `Papers.arxiv_2610_13114.charpoly_dadMatrix_cycleGraph_even` (`4 ≤ n`, `Even n`), `Papers.arxiv_2610_13114.charpoly_dadMatrix_cycleGraph_odd` (`5 ≤ n`, `Odd n`), `Papers.arxiv_2610_13114.charpoly_dadMatrix_cycleGraph` (`4 ≤ n`), and their `roots_charpoly_*` counterparts.

---

### 2. DAD Energy Lower Bound at Diameter $D = 1$ (Corollary 2.9)

- **Source location**: `main.tex:716-794` (`arXiv:2610.13114v1`, Corollary 2.9).
- **Compiled claim**: For every connected graph $G$ with $n$ vertices, $m$ edges, and diameter $D$,
  $$E_{DAD}(G) \ge \sqrt{\sum_{v \in V(G)} d(v)^2 + 2m + D^2 \hat{d}(G)}.$$
- **Note**: The proof (`main.tex:762-771`) invokes the second-moment equality from Theorem 2.8 (`main.tex:658`), which requires $D \ge 2$ so that adjacent pairs and diametrical pairs are disjoint. Corollary 2.9 omits $D \ge 2$. When $D = 1$ (specifically $G = K_2$, where $n = 2$, $m = 1$, $d(0) = d(1) = 1$, $D = 1$, and $\hat{d}(K_2) = 2$), all distinct vertex pairs are already adjacent, so $DAD(K_2) = \bigl(\begin{smallmatrix} 1 & 1 \\ 1 & 1 \end{smallmatrix}\bigr)$ has eigenvalues $\{2, 0\}$ and $E_{DAD}(K_2) = 2$, whereas the radicand evaluates to $1^2 + 1^2 + 2(1) + 1^2(2) = 6$, yielding $E_{DAD}(K_2) = 2 < \sqrt{6}$.
- **Formalization & repair** ([SpectralBounds.lean](Papers/arxiv_2610_13114/SpectralBounds.lean)):
  - **Counterexamples**: `Papers.arxiv_2610_13114.exists_connected_dadEnergy_lt_sqrt` exhibits `(⊤ : SimpleGraph (Fin 2))` as a connected counterexample, and `Papers.arxiv_2610_13114.not_forall_connected_dadEnergy_ge_sqrt` provides a counterexample to the literal $D$-unconstrained inequality.
  - **Formalized statement**: `Papers.arxiv_2610_13114.dadEnergy_ge_sqrt_of_two_le_diam` establishes the lower bound for every finite connected graph with `2 ≤ G.diam`.

## Source & Attribution

- **Title**: *Degree–Adjacency–Diametrical Matrix of Graphs: Spectral Properties and Energy Bounds*
- **Author(s)**: S. Celine Prabha, Dhivviyanandam I
- **Copyright**: Copyright © 2026 S. Celine Prabha, Dhivviyanandam I (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.13114 (`arXiv:2610.13114v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Discrepancies

- Every definition, lemma, theorem, and corollary in `main.tex` is formalized inside `namespace Papers.arxiv_2610_13114` in `Papers/arxiv_2610_13114/` with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Two compiled statements contain local boundary omissions (see `## Formalization Notes`) and are formalized with adjusted formulations alongside explicit counterexamples under standard Lean axioms:
  1. **Theorem 2.2 (`main.tex:347-385`)**: the odd-cycle formula fails at $n = 3$ (`charpoly_dadMatrix_cycleGraph_three` gives $(x - 4)(x - 1)^2$ with eigenvalues $\{4, 1, 1\}$, whereas the formula yields $\{6, 0, 0\}$). The theorem is proved for all $n \ge 4$ ($n \ge 5$ in the odd case) and paired with formal disproofs (`not_forall_three_le_odd_cycleGraph_charpoly`, `not_forall_three_le_odd_cycleGraph_roots`).
  2. **Corollary 2.9 (`main.tex:716-794`)**: the DAD energy lower bound omits the $D \ge 2$ hypothesis from Theorem 2.8 and fails on $K_2$ (`dadEnergy K₂ = 2 < √6`). The repaired lower bound is proved for all connected graphs with `2 ≤ G.diam` (`dadEnergy_ge_sqrt_of_two_le_diam`), paired with the `K₂` counterexample (`exists_connected_dadEnergy_lt_sqrt`, `not_forall_connected_dadEnergy_ge_sqrt`).
- Note on Theorem 2.10 (`main.tex:797-861`): although its proof invokes the second-moment equality from Theorem 2.8 without separately treating $D = 1$, the stated upper bound on $\mu_1$ holds unconditionally for all finite connected graphs ($n \ge 1$, any $D \ge 0$) because $\sum_i \mu_i^2 \le \sum_v d(v)^2 + 2m + D^2 \hat{d}(G)$ always holds (`sum_dadEigenvalues_sq_le`).

## Module & Declaration Map

| Module | Source Section / Results | Key Declarations (`Papers.arxiv_2610_13114.*`) |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2610_13114/Defs.lean) | §1–§2 Definitions, symmetry, isomorphism invariance, traces (`main.tex:153-207`) | `dadMatrix`, `isSymm_dadMatrix`, `isHermitian_dadMatrix_real`, `trace_dadMatrix`, `charpoly_dadMatrix_eq_of_iso`, `dadEigenvalues`, `dadEnergy`, `diamPairCount`, `sum_dadEigenvalues_eq_two_mul_card_edgeFinset`, `sum_dadEigenvalues_sq_eq_sum_entries_sq` |
| [PathGraph.lean](Papers/arxiv_2610_13114/PathGraph.lean) | §2 Theorem 2.1: Path graphs $P_n$ ($n \ge 2$) (`main.tex:211-343`) | `charpoly_adjMatrix_pathGraph_eq_prod_trig`, `charpoly_adjMatrix_pathGraph_zero`, `charpoly_dadMatrix_pathGraph_two`, `charpoly_dadMatrix_pathGraph_of_three_le`, `charpoly_dadMatrix_pathGraph`, `charpoly_dadMatrix_pathGraph_three` |
| [CycleGraph.lean](Papers/arxiv_2610_13114/CycleGraph.lean) | §2 Theorem 2.2: Cycle graphs $C_n$ ($n \ge 4$ repaired + $n = 3$ exact & counterexample) (`main.tex:347-385`) | `cycleDadEvenEigenvalue`, `cycleDadOddEigenvalue`, `charpoly_dadMatrix_cycleGraph_even`, `roots_charpoly_dadMatrix_cycleGraph_even`, `charpoly_dadMatrix_cycleGraph_odd`, `roots_charpoly_dadMatrix_cycleGraph_odd`, `charpoly_dadMatrix_cycleGraph`, `roots_charpoly_dadMatrix_cycleGraph`, `charpoly_dadMatrix_cycleGraph_three`, `roots_charpoly_dadMatrix_cycleGraph_three`, `not_forall_three_le_odd_cycleGraph_charpoly`, `not_forall_three_le_odd_cycleGraph_roots` |
| [CompleteMultipartite.lean](Papers/arxiv_2610_13114/CompleteMultipartite.lean) | §2 Theorem 2.3 ($K_n$), Theorem 2.4 ($K_{n_1,\dots,n_m}$), Corollary 2.5 ($K_{m,n}$), Corollary 2.6 ($S_n$) (`main.tex:389-602`) | `charpoly_dadMatrix_completeGraph`, `roots_charpoly_dadMatrix_completeGraph`, `dadEigenvalues_completeGraph`, `dadEnergy_completeGraph`, `charpoly_dadMatrix_completeMultipartiteGraphFin`, `roots_charpoly_dadMatrix_completeMultipartiteGraphFin`, `charpoly_dadMatrix_completeMultipartiteGraph`, `roots_charpoly_dadMatrix_completeMultipartiteGraph`, `charpoly_dadMatrix_completeBipartiteGraph`, `roots_charpoly_dadMatrix_completeBipartiteGraph`, `charpoly_dadMatrix_starGraph`, `roots_charpoly_dadMatrix_starGraph`, `dadEigenvalues_starGraph`, `dadEnergy_starGraph` |
| [SpectralBounds.lean](Papers/arxiv_2610_13114/SpectralBounds.lean) | §2 Theorem 2.7 ($W(G)$), Theorem 2.8 (moments), Corollary 2.9 (energy lower bound + $K_2$ disproof), Theorem 2.10 ($\mu_1$ upper bound) (`main.tex:604-861`) | `sum_dadEigenvalues_sq_le`, `sum_dadEigenvalues_sq_eq_of_two_le_diam`, `spectral_moments_of_two_le_diam`, `wienerIndex_eq_of_diam_eq_two`, `dadEnergy_ge_sqrt_of_two_le_diam`, `exists_connected_dadEnergy_lt_sqrt`, `not_forall_connected_dadEnergy_ge_sqrt`, `dadEigenvalues_zero_le`, joint non-vacuity witnesses |
| [../arxiv_2610_13114.lean](Papers/arxiv_2610_13114/) | Top-level umbrella module | Re-exports all five modules above |

## Build Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2610_13114
```
