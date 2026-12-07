# Faber-Krahn Inequalities for First Dirichlet Eigenvalues of Combinatorial $p$-Laplacian on Graphs with Boundary (`arXiv:2603.20814`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of the mathematical definitions, lemmas, and theorems in Wankai He and Chengjie Yu, *Faber-Krahn inequalities for first Dirichlet eigenvalues of combinatorial $p$-Laplacian on graphs with boundary* (`arXiv:2603.20814`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Faber-Krahn inequalities for first Dirichlet eigenvalues of combinatorial $p$-Laplacian on graphs with boundary*
- **Author(s)**: Wankai He, Chengjie Yu
- **Copyright**: Copyright © 2026 Wankai He, Chengjie Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.20814 (`arXiv:2603.20814v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, spectral properties, graph-surgery comparison lemmas, and main Faber-Krahn theorems from the compiled LaTeX source (`Faber-Krahn-Dirichlet-combinatorial-graph-260326.tex`, `arXiv:2603.20814`) are formalized in `namespace Papers.arxiv_2603_20814` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, together with general paper-independent Dirichlet $p$-Laplacian theory in `PaperLib`.

See [Formalization Notes](#formalization-notes) for the statement and proof discrepancies identified in `arXiv:2603.20814`:
- `Theorem \ref{thm-FK-1}` omits the nonempty-boundary hypothesis (`B(G) \neq \emptyset`) required by its proof and satisfied by `thm-KU`, `thm-FK-V`, and `thm-FK-E`. Without `B(G) \neq \emptyset`, the $n$-cycle $C_n$ ($n \ge 4$) is a connected graph with $n$ edges satisfying $\lambda_{1,1}(C_n) = 0 < \frac{1}{n-1}$ (`thm_FK_1_counterexample`); under the sharp repaired condition `G.dirichletBoundary.Nonempty`, both the edge-count theorem (`thm_FK_1`) and vertex-count theorem (`thm_FK_1_vertices`) hold as stated.
- In the proof of `Theorem \ref{thm-FK-1}`, the Dirichlet Cheeger constant of the path graph $P_{n+1}$ is written as $h_D(P_{n+1}) = \frac{2}{n-2}$ instead of $\frac{2}{n-1}$ (`dirichletCheeger_pathGraph`, which still satisfies $\frac{2}{n-1} > \frac{1}{n-1}$ for $n \ge 4$).

## Module Map

- [Papers/arxiv_2603_20814.lean](Papers/arxiv_2603_20814/): Root export importing all paper modules.
- [Tadpole.lean](Papers/arxiv_2603_20814/Tadpole.lean): Tadpole graphs `tadpoleGraph n i` ($T_{n,i}$), graph isomorphism to `SimpleGraph.attachTadpole`, connectedness (`tadpoleGraph_connected`), edge count (`card_edgeFinset_tadpoleGraph`), exact degree formulas (`degree_tadpoleGraph`, `degree_pathGraph`), pendant vertices (`isPendant_tadpoleGraph_iff`, `isPendant_pathGraph_iff`), head-flip symmetry `tadpoleHeadFlip`, and edge-sum identities.
- [TadpoleSpectrum.lean](Papers/arxiv_2603_20814/TadpoleSpectrum.lean): Dirichlet boundary/interior and Cheeger constants for $P_n$ and $T_{n,i}$ (`dirichletCheeger_pathGraph`, `dirichletCheeger_tadpoleGraph`), maximum-in-head theorem (`Lemma \ref{lem-max-in-head}`: `exists_lt_of_le_tail_tadpole`, `exists_lt_of_le_tail_tadpole_unweighted`, `exists_lt_of_le_tail_tadpole_norm`), eigenfunction symmetries (`tadpoleGraph_four_eigenfunction_zero_eq_two`, `pathGraph_eigenfunction_rev`), and strict comparison inequalities (`Lemma \ref{lem-comparison-tadpole}` and `Lemma \ref{lem-comparison-path}` for both unweighted $p > 1$ and normalized Laplacians).
- [OneLaplacian.lean](Papers/arxiv_2603_20814/OneLaplacian.lean): $p = 1$ cycle counterexample (`thm_FK_1_counterexample`), vertex-count $p = 1$ Faber-Krahn inequality and rigidity $|B(G)| = 1$ (`thm_FK_1_vertices`), and sharp repaired edge-count $p = 1$ Faber-Krahn inequality and rigidity $G \simeq_g T_{n,i}$ (`Theorem \ref{thm-FK-1}`: `thm_FK_1`).
- [FaberKrahn.lean](Papers/arxiv_2603_20814/FaberKrahn.lean): Main Faber-Krahn inequalities and tadpole rigidity for vertex count (`Theorem \ref{thm-FK-V}`: `thm_FK_V`), edge count (`Theorem \ref{thm-FK-E}`: `thm_FK_E`), and Katsuda–Urakawa normalized Laplacian (`Theorem \ref{thm-KU}`: `thm_KU`), plus joint non-vacuity witness `nonvacuity_tadpoleGraph_four_three`.

### Shared `PaperLib` Foundations

- `PaperLib.Combinatorics.SpectralGraph.DirichletPLaplacian`: Dirichlet boundary $B(G)$, interior $\Omega(G)$, subspace $C_B(G)$, weighted $p$-Rayleigh quotient $R_{p,G,\mu}$, combinatorial $p$-Laplacian $\Delta_{p,G}$, Green's formulas, normalized Laplacian matrix bridge, and discrete Cheeger bound $\lambda_{1,p}(G) \le h_D(G)$.
- `PaperLib.Combinatorics.SpectralGraph.DirichletPSpectrum`: Interior connectivity, compactness attainment and positivity of $\lambda_{1,p}(G,\mu)$, Euler–Lagrange eigenpair characterization, strict sign and simplicity for $p > 1$ via discrete Picone inequality, $\lambda_{1,1}(G) = h_D(G)$, and $\lim_{p \to 1^+} \lambda_{1,p}(G) = h_D(G)$.

## Formalization Notes

This document records the mathematical statement and proof discrepancies identified while formalizing Wankai He and Chengjie Yu, *"Faber-Krahn inequalities for first Dirichlet eigenvalues of combinatorial $p$-Laplacian on graphs with boundary"*, `arXiv:2603.20814` (`Faber-Krahn-Dirichlet-combinatorial-graph-260326.tex`), together with compiling Lean 4 counterexamples and repaired statements in `namespace Papers.arxiv_2603_20814`.

---

### 1. Missing Nonempty-Boundary Hypothesis in `Theorem \ref{thm-FK-1}` (`Faber-Krahn-Dirichlet-combinatorial-graph-260326.tex`, Section 1, lines 175–179)

- **Source statement**: `Theorem \ref{thm-FK-1}` (lines 175–179) states:
  > Let $G$ be a connected graph consisting of $n \ge 4$ edges. Then, $\lambda_{1,1}(G) \ge \frac{1}{n-1}$ with equality if and only if $G = T_{n,i}$ for some $3 \le i < n$.
- **Discrepancy**: Unlike `Theorem \ref{thm-KU}`, `Theorem \ref{thm-FK-V}`, `Theorem \ref{thm-FK-E}`, and the preceding paragraph at line 174 (which all assume that $G$ is a connected graph *with boundary*, i.e., $B(G) \neq \emptyset$), `Theorem \ref{thm-FK-1}` omits the nonempty-boundary assumption, even though its proof immediately invokes $1 \le |B(G)|$ at line 529 (`1 \le |B(G)|`). When $B(G) = \emptyset$, the $n$-vertex cycle graph $C_n$ ($n \ge 4$) is connected with $n$ edges and $\Omega(C_n) = V(C_n)$, so taking $U = V(C_n)$ gives $E(U, U^c) = \emptyset$ and $\lambda_{1,1}(C_n) = h_D(C_n) = 0 < \frac{1}{n-1}$.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2603_20814.dirichletPEigenvalue_one_cycleGraph` (`OneLaplacian.lean`) proves `(cycleGraph n).dirichletPEigenvalue 1 = 0` for all `3 ≤ n`.
  - `Papers.arxiv_2603_20814.thm_FK_1_counterexample` (`OneLaplacian.lean`) proves that for every `n ≥ 4`, `cycleGraph n` is connected and has `n` edges while `(cycleGraph n).dirichletPEigenvalue 1 < 1 / ((n : ℝ) - 1)`.
- **Formalized repair**: `Papers.arxiv_2603_20814.thm_FK_1` (`OneLaplacian.lean`) formalizes the sharp repaired theorem under the explicit hypothesis `(hB : (G.dirichletBoundary).Nonempty)`, establishing `1 / ((n : ℝ) - 1) ≤ G.dirichletPEigenvalue 1` and the exact rigidity equivalence `G.dirichletPEigenvalue 1 = 1 / ((n : ℝ) - 1) ↔ ∃ i : ℕ, 3 ≤ i ∧ i < n ∧ Nonempty (G ≃g tadpoleGraph n i)` (alongside the fixed-vertex-count characterization `Papers.arxiv_2603_20814.thm_FK_1_vertices`).

---

### 2. Cheeger Constant of $P_{n+1}$ in the Proof of `Theorem \ref{thm-FK-1}` (`Faber-Krahn-Dirichlet-combinatorial-graph-260326.tex`, Section 3, line 538)

- **Source statement**: In the case $|B(G)| = 2$ of the proof of `Theorem \ref{thm-FK-1}` (lines 537–538), where $G$ has $n$ edges and $n + 1$ vertices and is isomorphic to the path graph $P_{n+1}$, the text writes:
  $$h_D(P_{n+1}) = \frac{2}{n-2} > \frac{1}{n-1}.$$
- **Discrepancy**: $P_{n+1}$ has $n + 1$ vertices, $2$ boundary vertices (its two endpoints), and $n - 1$ interior vertices, so $|\Omega(P_{n+1})| = n - 1$ rather than $n - 2$, and every nonempty subset $U \subseteq \Omega(P_{n+1})$ has $|E(U, U^c)| \ge 2$ with equality at $U = \Omega(P_{n+1})$. Hence $h_D(P_{n+1}) = \frac{2}{n-1}$ (which is still strictly greater than $\frac{1}{n-1}$ for all $n \ge 4$, so the deduction $|B(G)| \neq 2$ remains valid).
- **Formalized value**: `Papers.arxiv_2603_20814.dirichletCheeger_pathGraph` (`TadpoleSpectrum.lean`) proves `(pathGraph n).dirichletCheeger = 2 / ((n : ℝ) - 2)` for `3 ≤ n` (so for `P_{n+1}`, `(pathGraph (n + 1)).dirichletCheeger = 2 / (((n + 1 : ℕ) : ℝ) - 2) = 2 / ((n : ℝ) - 1)`), and `Papers.arxiv_2603_20814.thm_FK_1` (`OneLaplacian.lean`) rules out $|B(G)| = 2$ using this exact value.
