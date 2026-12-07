# A Dynamic Mechanism for Prevalence of Triangles in Competitive Networks (`arXiv:2603.17584v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two mathematical statement discrepancies identified in the compiled LaTeX source of M. N. Mooij, M. Baudena, A. S. von der Heydt, L. Miele, and I. Kryven, *"A dynamic mechanism for prevalence of triangles in competitive networks"* ([`arXiv:2603.17584v2`](https://arxiv.org/abs/2603.17584), `main.tex`, lines 73–808). Both items are verified by compiling Lean 4 counterexamples on finite simple graphs satisfying all standing assumptions of the paper and are paired with sharp amended theorems.

---

### 1. Disconnected equality characterization and non-edgeless condition in Lemma 3

- **Source location**: Section 2.1 ("Universal bounds for critical coupling"), Lemma 3, lines 325–332 of `main.tex` (`arXiv:2603.17584v2`).
- **Source statement**:
  > *Let $G$ be a simple graph on $n$ vertices, and let $\tau_{\mathrm c}(G)$ denote the critical coupling. Then $\tau_{\mathrm c}(G) \le 1$. If $G$ is connected, the equality is attained if and only if $G \cong K_n$. If $G$ is not connected, the equality is attained if and only if every connected component of $G$ is a complete graph $K_{n_i}$ with $n_i \ge 2$.*
- **Discrepancies**:
  1. **Singleton components ($n_i = 1$) in disconnected graphs**: For any isolated vertex $v$ of $G$, the equilibrium equation reads $x_v^*(\tau) = 1 > 0$ for all $\tau \ge 0$, and its $1 \times 1$ principal submatrix in $I + \tau A$ is $(1) \succ 0$. Consequently, adding isolated vertices $K_1$ does not lower $\tau_{\mathrm{c}}$: a disconnected graph $G$ with $|E| > 0$ attains $\tau_{\mathrm{c}}(G) = 1$ if and only if every connected component of $G$ is a complete graph $K_{n_i}$ with $n_i \ge 1$ (allowing $n_i = 1$). In particular, $G = K_2 \sqcup K_1$ on $3$ vertices has $|E| = 1 > 0$, $\Delta = 1 > 0$, is disconnected, and satisfies $\tau_{\mathrm{c}}(K_2 \sqcup K_1) = \tau_{\mathrm{c}}(K_2) = 1$, even though its second connected component is $K_1$ of cardinality $1 < 2$.
  2. **Edgeless graphs ($|E| = 0$, including $K_1$ and $\overline{K_n}$)**: When $G$ has no edges ($|E| = 0$), $A = 0$, so $I + \tau A = I \succ 0$ and $\mathbf{x}^*(\tau) = \mathbf{1} > 0$ for all $\tau \ge 0$. Coexistence never fails, so the extinction set $\{\tau > 0 \mid \neg\,\mathrm{Coex}(G, \tau)\}$ is empty ($\tau_{\mathrm{c}}(G) = +\infty$ in $[0, \infty]$). Whereas Theorem 1 (lines 172 and 178) explicitly restricts to graphs with $|E| > 0$ (or $\Delta > 0$), Lemma 3 omits $|E| > 0$ (which also affects the connected case $G \cong K_1$).
- **Lean counterexamples** ([`Methods.lean`](Papers/arxiv_2603_17584/Methods.lean), [`LotkaVolterra.lean`](Papers/arxiv_2603_17584/LotkaVolterra.lean)):
  - `k2DisjointK1 : SimpleGraph (Fin 3)` (single edge `0 ~ 1` and isolated vertex `2`):
    - `k2DisjointK1_edgeFinset_nonempty : k2DisjointK1.edgeFinset.Nonempty`
    - `k2DisjointK1_maxDegree : k2DisjointK1.maxDegree = 1`
    - `not_connected_k2DisjointK1 : ¬ k2DisjointK1.Connected`
    - `criticalCoupling_k2DisjointK1 : criticalCoupling k2DisjointK1 = 1`
    - `exists_component_card_lt_two_k2DisjointK1 : ∃ c : k2DisjointK1.ConnectedComponent, Fintype.card c.supp < 2`
  - Edgeless persistence: `isCoexistenceCoupling_of_edgeFinset_eq_empty` (`G.edgeFinset = ∅ → ∀ τ : ℝ, IsCoexistenceCoupling G τ`).
- **Amended theorems** ([`UniversalBounds.lean`](Papers/arxiv_2603_17584/UniversalBounds.lean)):
  - `criticalCoupling_le_one`: for any finite simple graph `G` with `G.edgeFinset.Nonempty`, `criticalCoupling G ≤ 1` (and `criticalCouplingENN_le_one` in `ℝ≥0∞`).
  - `criticalCoupling_eq_one_iff_of_connected`: for connected `G` with `G.edgeFinset.Nonempty`, `criticalCoupling G = 1 ↔ G = ⊤`.
  - `criticalCoupling_eq_one_iff`: for any `G` with `G.edgeFinset.Nonempty`, `criticalCoupling G = 1 ↔ ∀ c : G.ConnectedComponent, G.induce c.supp = ⊤` (permitting `Fintype.card c.supp = 1`).
  - `criticalCouplingENN_eq_one_iff`: removes even the `G.edgeFinset.Nonempty` hypothesis in `ℝ≥0∞`, proving `criticalCouplingENN G = 1 ↔ G.edgeFinset.Nonempty ∧ ∀ c : G.ConnectedComponent, G.induce c.supp = ⊤`.

---

### 2. Critical coupling infimum set and pitchfork/spectral loss of feasibility in Equation (5)

- **Source location**: Section 2, Equation (5), lines 150–153 of `main.tex` (`arXiv:2603.17584v2`).
- **Source statement**:
  > *We define the critical coupling $\tau_{\text{c}}$ as the smallest value of $\tau > 0$ for which at least one component of the fixed point $x_i^*(\tau)$ is zero, which corresponds to at least one extinction.*
  > $$\tau_{\text{c}} = \inf_{\tau > 0} \{ x_i^*(\tau) = 0,\; i \in \{1, \dots, n\} \}.$$
- **Note**: As the text immediately preceding Equation (5) notes (items `(1)` and `(2)`, lines 141–146, and again in the proof of Lemma 1, lines 198–204), a feasible equilibrium branch $\mathbf{x}^*(\tau) = (I + \tau A)^{-1}\mathbf{1}$ loses coexistence either via a boundary transcritical bifurcation (some coordinate $x_i^*(\tau)$ reaches $0$) or via a saddle-node/pitchfork bifurcation where $I + \tau A$ ceases to be positive definite ($\tau = -\lambda_{\min}(A)^{-1}$) while $\mathbf{x}^*(\tau)$ lies strictly in the positive orthant. When the pitchfork bifurcation occurs first, no coordinate $x_i^*(\tau)$ vanishes at any $\tau > 0$ where $I + \tau A$ is invertible, so the literal set in Equation (5) is empty on the invertible domain even though $\tau_{\mathrm{c}}(G) = -\lambda_{\min}(A)^{-1}$ is finite.
- **Lean counterexamples** ([`Methods.lean`](Papers/arxiv_2603_17584/Methods.lean)):
  - On the triangle $K_3$ (`⊤ : SimpleGraph (Fin 3)`):
    - `lvEquilibrium_top_fin_three_pos`: for every `τ ≥ 0` with `IsUnit (1 + τ • (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ)`, every coordinate satisfies `0 < lvEquilibrium (⊤ : SimpleGraph (Fin 3)) τ i` (explicitly `x_i*(τ) = (1 + 2τ)⁻¹ > 0`).
    - `empty_zero_set_top_fin_three`: `{τ : ℝ | 0 < τ ∧ IsUnit (1 + τ • (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) ∧ ∃ i : Fin 3, lvEquilibrium (⊤ : SimpleGraph (Fin 3)) τ i = 0} = ∅`.
    - `criticalCoupling_top_fin_three : criticalCoupling (⊤ : SimpleGraph (Fin 3)) = 1`.
- **Amended definition and theorem** ([`LotkaVolterra.lean`](Papers/arxiv_2603_17584/LotkaVolterra.lean)):
  - `IsCoexistenceCoupling G τ` requires both `(1 + τ • G.adjMatrix ℝ).PosDef` and `∀ i : V, 0 < lvEquilibrium G τ i`, and `criticalCoupling G` is defined as `sInf {τ : ℝ | 0 < τ ∧ ¬ IsCoexistenceCoupling G τ}`.
  - `criticalCoupling_eq_sInf_zero_or_not_posDef` proves that for any graph `G` with `G.edgeFinset.Nonempty`,
    `criticalCoupling G = sInf {τ : ℝ | 0 < τ ∧ (¬ (1 + τ • G.adjMatrix ℝ).PosDef ∨ ∃ i, lvEquilibrium G τ i = 0)}`,
    while `exists_zero_of_criticalCoupling_lt` proves that coordinate vanishing $x_i^*(\tau_{\mathrm{c}}) = 0$ is guaranteed whenever $\tau_{\mathrm{c}}(G) < -\lambda_{\min}(A)^{-1}$, and `det_lvJacobian_eq_zero_at_neg_inv_minEigenvalue` establishes Jacobian singularity at $\tau = -\lambda_{\min}(A)^{-1}$.

## Source & Attribution

- **Title**: *A dynamic mechanism for prevalence of triangles in competitive networks*
- **Author(s)**: M. N. Mooij, M. Baudena, A. S. von der Heydt, L. Miele, I. Kryven
- **Copyright**: Copyright © 2026 M. N. Mooij, M. Baudena, A. S. von der Heydt, L. Miele, I. Kryven (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.17584 (`arXiv:2603.17584v2`); arXiv physics.soc-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Formalization Overview

This directory contains a formalization in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical framework and theorems in M. N. Mooij, M. Baudena, A. S. von der Heydt, L. Miele, and I. Kryven, *"A dynamic mechanism for prevalence of triangles in competitive networks"* ([`arXiv:2603.17584v2`](https://arxiv.org/abs/2603.17584); compiled LaTeX source `main.tex`, lines 73–808). All paper-specific definitions, lemmas, theorems, and local instances live inside `namespace Papers.arxiv_2603_17584`.

### Formalized Scope vs. Empirical / Numerical Sections

- **Formally proved under standard Lean axioms**:
  - **Competitive Lotka–Volterra system and critical coupling (Section 2, Equations (1)–(5))**: vector field, equilibrium and feasibility characterizations, exact Fréchet derivative and Jacobian linearization $J(\mathbf{x}^*) = -\mathrm{diag}(\mathbf{x}^*)(I + \tau A)$, equilibrium branch $\mathbf{x}^*(\tau) = (I + \tau A)^{-1}\mathbf{1}$ and continuity on the positive-definite locus, diagonal square-root similarity and Hurwitz stability equivalence, zero Jacobian determinant at $\tau = -\lambda_{\min}(A)^{-1}$, coexistence regime, critical coupling $\tau_{\mathrm{c}}(G)$ (in $\mathbb{R}$ and $\mathbb{R}_{\ge 0}^\infty$), graph-isomorphism invariance, and connected-component decomposition.
  - **Universal bounds and extremal graph characterizations (Section 2.1, Theorem 1, Lemmas 1–3, Corollary 1, Remark 1)**: universal lower bound $\Delta^{-1} \le \tau_{\mathrm{c}}(G)$ and spectral upper bound $\tau_{\mathrm{c}}(G) \le -\lambda_{\min}(A)^{-1}$, exact equilibrium branch and $\tau_{\mathrm{c}}(S_n) = (n - 1)^{-1}$ for star graphs with connected uniqueness and $\Delta$-star component attainment, explicit 7-vertex double-star counterexample to necessity (Figure 3), and universal upper bound $\tau_{\mathrm{c}}(G) \le 1$ with sharp connected and disconnected complete-graph characterizations.
  - **Clustering optimization and double-edge-swap irreducibility (Section 2.2, Equations (6)–(7), Figure 4)**: compatibility of local and average clustering coefficients $C_i$ and $C(G)$, finiteness of the degree-constrained ensemble and existence of global minimizers and maximizers for both $C$ and $\tau_{\mathrm{c}}$, perpendicular and crosswise double-edge-swap rewirings, exact neighborhood and degree preservation, involution and step symmetry, and a full constructive proof of switch-graph irreducibility (`PerpRewireReachable G₁ G₂ ↔ ∀ v, G₁.degree v = G₂.degree v`, Greenhill 2015).
  - **Null-model excess statistics and computational methods (Sections 2.3 & 4, Equations (8)–(9))**: sample ensemble mean, clustering excess $\Delta C$, critical-coupling excess $\Delta \tau_{\mathrm{c}}$, Metropolis–Hastings acceptance probability and monotonicity/range properties, Newton iteration step for $\prod_i x_i^*(\tau)$ and exact matrix-inverse derivative, Pianka $L^2$ niche overlap index (symmetry, unit self-overlap, nonnegativity, Cauchy–Schwarz bound $\le 1$) and antitone thresholded interaction graphs, the 14-vertex 20-edge disjoint-clique network $K_2 \sqcup K_3 \sqcup K_4 \sqcup K_5$ (Figure 5), and a concrete 5-species degree-matched ecological witness (`ecologicalClusteredGraph` vs. triangle-free `ecologicalNullGraph`) showing strictly higher clustering ($7/15 > 0$) and strictly larger critical coupling ($1/2 > \tau_{\mathrm{c},\mathrm{null}}$) at fixed degree sequence.
- **Empirical / numerical studies not formalized as theorems**:
  - Section 2.2 (Figure 5) reports numerical simulated-annealing trajectories across 100-vertex random graph ensembles (regular, Erdős–Rényi, geometric, Watts–Strogatz, and Barabási–Albert; 100 realizations each), and Sections 2.3 and 4.4 (Table 1, Figures 6–7) report empirical measurements across 872 grassland vegetation plots in 7 EUNIS habitats from Scheifes et al. (2024). As empirical dataset analyses and Monte Carlo experiments, these plots/tables are not deductive mathematical statements; the formalization captures their exact mathematical definitions, optimization problems, irreducibility guarantees, and concrete network witnesses.

---

## Module & Source Correspondence

| Module | Source Location (`main.tex`) | Mathematical Content & Key Declarations |
|:--- |:--- |:--- |
| [`LotkaVolterra.lean`](Papers/arxiv_2603_17584/LotkaVolterra.lean) | Sec. 2 (Eqs. (1)–(5)), Sec. 2.1 setup | Competitive LV vector field (`lvVectorField`), equilibria (`IsLVEquilibrium`, `IsFeasibleEquilibrium`), Jacobian and Fréchet derivative (`lvJacobian`, `hasFDerivAt_lvVectorField`, `lvJacobian_eq_neg_diagonal_mul`), equilibrium branch (`lvEquilibrium`, `continuousOn_lvEquilibrium`), Hurwitz and spectral bridges (`lvJacobian_hurwitz_of_posDef`, `det_lvJacobian_eq_zero_at_neg_inv_minEigenvalue`), critical coupling and component decomposition (`IsCoexistenceCoupling`, `criticalCoupling`, `criticalCouplingENN`, `criticalCoupling_eq_sInf_zero_or_not_posDef`, `isCoexistenceCoupling_iff_forall_connectedComponent`, `criticalCouplingENN_eq_iInf_component`) |
| [`UniversalBounds.lean`](Papers/arxiv_2603_17584/UniversalBounds.lean) | Sec. 2.1, Theorem 1, Lemmas 1–3, Cor. 1, Rem. 1, Figure 3 | Coordinate and universal bounds (`criticalCoupling_ge_inv_maxDegree`, `criticalCoupling_le_neg_inv_minEigenvalue`), star-graph formula and uniqueness (`criticalCoupling_starGraph`, `criticalCoupling_eq_inv_card_sub_one_iff_starGraph`, `criticalCoupling_eq_inv_maxDegree_of_starGraph_component`), double-star remark (`doubleStarGraph`, `criticalCoupling_doubleStarGraph`, `not_exists_component_iso_starGraph_doubleStarGraph`), complete-graph upper bound and characterization (`criticalCoupling_top`, `criticalCoupling_le_one`, `criticalCoupling_eq_one_iff_of_connected`, `criticalCoupling_eq_one_iff`), Theorem 1 (`theorem1_connected_bounds_and_extremals`, `theorem1_maxDegree_bounds_and_extremals`) |
| [`NetworkOptimization.lean`](Papers/arxiv_2603_17584/NetworkOptimization.lean) | Sec. 2.2 (Eqs. (6)–(7), Figure 4), Sec. 2.3 (Figure 7) | Clustering formulas (`vertexClusteringCoeff_eq_paper_formula`, `localClusteringCoeff_eq_avg`), degree-constrained optimization (`degreeConstrainedEnsemble`, `exists_min_localClusteringCoeff_degreeConstrained`, `exists_max_localClusteringCoeff_degreeConstrained`, `exists_min_criticalCoupling_degreeConstrained`, `exists_max_criticalCoupling_degreeConstrained`), perpendicular/crosswise rewirings (`IsValidPerpRewire`, `IsValidCrossRewire`, `perpRewire`, `crossRewire`, `degree_perpRewire`, `degree_crossRewire`), switch-graph irreducibility (`PerpRewireReachable`, `perpRewireReachable_of_degree_eq`), excess statistics (`ensembleMean`, `clusteringExcess`, `criticalCouplingExcess`) |
| [`Methods.lean`](Papers/arxiv_2603_17584/Methods.lean) | Sec. 4 (Eqs. (8)–(9)), Sec. 2.2 (Figure 5), Sec. 2.3 ecological witness, Formalization notes witnesses | Metropolis–Hastings acceptance (`mhAcceptProb`), Newton critical-coupling step (`newtonCriticalCouplingStep`, `hasDerivAt_inv_one_add_smul`, `newtonCriticalCouplingStep_eq_sub_div`), Pianka `L²` niche overlap (`piankaOverlap`, `piankaOverlap_le_one`) and thresholded graph (`thresholdInteractionGraph`, `thresholdInteractionGraph_anti`), 14-vertex disjoint-clique witness (`schematicCliqueGraph`), 5-species ecological witness (`ecologicalClusteredGraph`, `ecologicalNullGraph`), and counterexamples (`k2DisjointK1`, `empty_zero_set_top_fin_three`) |
| [`../arxiv-2603.17584.lean`](Papers/arxiv_2603_17584/) | Full compiled manuscript | Root umbrella module re-exporting all four formalization modules |

---

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2603_17584'
```
