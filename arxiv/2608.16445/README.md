# Formalization of `arXiv:2608.16445`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Joanna Horbaczewska, Radosław Opoka, and Łukasz Pawelec, *"Dimension of the accumulation set of any hair for the exponential map"* (`arXiv:2608.16445`).

## Formalization Notes

### Exposition Discrepancies and Formalization Repairs (`arXiv:2608.16445`)

This file documents three local exposition discrepancies found while formalizing Joanna Horbaczewska, Radosław Opoka, and Łukasz Pawelec, *"Dimension of the accumulation set of any hair for the exponential map"* (`final.tex`, `arXiv:2608.16445`). Each literal statement discrepancy has a compiling counterexample proved strictly under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2608_16445/Errata.lean), paired with a repaired construction that preserves all downstream theorems and the main Hausdorff-dimension theorem and corollary.

### 1. Connected-Component Sign Partition of Escape Blocks (Definition 3, `final.tex:291-303`)

- **Source passage (`final.tex:291-303`)**: Definition 3 defines $E_k^{a_0,\ldots,a_{k-1}}(+)$ (resp. $(-)$) as the union of all connected components $C$ of $E_k^{a_0,\ldots,a_{k-1}}$ whose image $f^p(C)$ lies in $\{w \in \mathbb{C} : \mathrm{Im}(w) \ge 0\}$ (resp. $\{w \in \mathbb{C} : \mathrm{Im}(w) < 0\}$), where $p \in \{0, \ldots, k-1\}$ is the unique index with $f^p(E_k^{a_0,\ldots,a_{k-1}}) \cap \mathbb{R}_- \neq \emptyset$, and states that $E_k^{a_0,\ldots,a_{k-1}}(+) \cup E_k^{a_0,\ldots,a_{k-1}}(-) = E_k^{a_0,\ldots,a_{k-1}}$.
- **Note**: By Lemma `\label{lem:inter}`, when $f^p(E_k^{a_0,\ldots,a_{k-1}}) \cap \mathbb{R}_- \neq \emptyset$, non-endpoint points of $E_k^{a_0,\ldots,a_{k-1}} \cap (f^p)^{-1}(\mathbb{R}_-)$ lie in the interior of $E_k^{a_0,\ldots,a_{k-1}}$. Thus their connected component $C$ contains an open ball crossing the preimage of $\mathbb{R}_-$, so $f^p(C)$ intersects both $\{\mathrm{Im}(w) > 0\}$ and $\{\mathrm{Im}(w) < 0\}$ and $C$ belongs to neither component union.
- **Counterexample (`Errata.lean`, standard Lean axioms)**: `Papers.arxiv_2608_16445.escapeBlockSignConnected_union_ne` proves that for $M = \exp^{[4]}(0)$, $k = 5$, and $\mathbf{a} = \mathbf{0}$, $-1 \in \mathrm{interior}(E_5^{0,0,0,0,0}(M))$ (`neg_one_mem_escapeBlockSet_five`, `neg_one_mem_interior_escapeBlockSet_five`), so $-1$ lies in neither `escapeBlockSignConnected ... true` nor `escapeBlockSignConnected ... false` (`neg_one_not_mem_escapeBlockSignConnected`).
- **Repair (`EscapeSets.lean`)**: `escapeBlockSign` partitions points directly according to the sign of $\mathrm{Im}(\exp^{[p]}(z))$ ($\ge 0$ vs. $< 0$) at the unique negative-real-intersecting index $p < k$, restoring both `escapeBlockSign_disjoint` and `escapeBlockSign_union`. Downstream middle covering constructions instead use `diskPiece` (`BranchAndStayZeroDim.lean`), which splits disks along $\mathrm{Im}(w) = 0$ directly.

### 2. Principal-Logarithm Inverse Branch on Unbisected Rectangles $R_l^0$ (`final.tex:96, 155, 797`)

- **Source passage (`final.tex:96, 155, 797`)**: The strip $P_0 = \{z \in \mathbb{C} : -\pi < \mathrm{Im}(z) \le \pi\}$ contains $(-\infty, 0)$ in its interior, and rectangles are defined as $R_l^p = \{z \in P_p : \mathrm{Re}(z) \in [l, l+1)\}$. In `\eqref{eq:R_diam_estimate}` (`final.tex:797`), the diameter of $S = R_k^{c_0} \cap f_{c_0}^{-1}(R_l^{c_1}) \in \mathcal{R}_{\mathbf{c}}^1$ is bounded by $\mathrm{diam}(R_l^{c_1}) \cdot \sup |(f_{c_0}^{-1})'|$ using the unbisected rectangle $R_l^{c_1}$.
- **Note**: When $c_1 = 0$ and $l < 0$, the unbisected rectangle $R_l^0$ crosses the branch cut $(-\infty, 0)$ of the principal inverse branch `expBranch 0`, where $\mathrm{Im}(\mathrm{Log}\,w)$ jumps by $2\pi$. Hence `expBranch 0` is neither continuous nor Lipschitz on $R_l^0$, so $\mathrm{diam}(f_0^{-1}(R_l^0 \cap f(R_k^{c_0})))$ cannot be controlled directly by $\mathrm{diam}(R_l^0) \cdot \sup |f_0'^{-1}|$ without splitting across $\mathrm{Im}(w) = 0$. (The same cut occurs in the upper/lower-inverse branches whenever $R_l^0$ is pulled back without bisecting at $\mathrm{Im}(w) = 0$.)
- **Counterexample (`Errata.lean`, standard Lean axioms)**: `Papers.arxiv_2608_16445.branch_cut_jump_on_stripRect_neg_one` and `Papers.arxiv_2608_16445.not_lipschitz_expBranch_zero_on_stripRect_neg_one` prove that for every $L \in \mathbb{R}$, choosing $w_{\pm} = -1/2 \pm (\pi - \varepsilon)i \in R_{-1}^0$ with small $\varepsilon \in (0, \pi)$ yields $L \|w_+ - w_-\| < \|\mathrm{expBranch}\,0\,w_+ - \mathrm{expBranch}\,0\,w_-\|$.
- **Repair (`Basic.lean`, `RightCovering.lean`, `LevelNCovering.lean`)**: `halfStripRect` bisects each rectangle $R_l^p$ along $\mathrm{Im}(w) = 2p\pi$ into two half-rectangles $R_l^{p,\pm}$, avoiding $(-\infty, 0]$ (`halfStripRect_zero_avoids_branch_cut`), satisfying the inverse-Lipschitz bound `norm_sub_le_of_mem_halfStripRect`, and increasing the covering count bound `constA` by a uniform constant factor (`RightCovering.lean`).

### 3. Half-Plane Containment Clause in Lemma `\label{lem:eta^k}` (`final.tex:421-424`)

- **Source passage (`final.tex:421-424`, used at `lines 693-700, 875-895, 933-942`)**: Lemma `\label{lem:eta^k}` states that for every $z$ with $-e^M \le \mathrm{Re}(z) < M$, there exists $j \in \{0, 1, 2\}$ satisfying both $|(f^{\tau(z)+j})'(z)| \ge \eta^{\tau(z)+j}$ and $\mathrm{Re}(f^{\tau(z)+j}(z)) \ge M$. Downstream, $\mathcal{M}_{\mathbf{c}}^1$ and $\mathcal{M}_{\mathbf{c}}^n$ assume that every middle point lands in $H_M^+$ at its expanding iterate $\tau(z) + j$.
- **Note**: The geometric derivative growth inequality $|(f^{\tau(z)+j})'(z)| \ge \eta^{\tau(z)+j}$ holds for some $j \in \{0, 1, 2\}$ (in fact $j \in \{0, 1\}$), proved in `exists_norm_deriv_iterExp_ge_eta_pow` (`EtaExpansion.lean`). However, if the last sector begins with $\mathrm{Re}(u) < -3$ so that $f^{\tau(z)}(z)$ lands in $E_0(M)$ near $M + \pi i$ with $|(f^{\tau(z)})'(z)| < \eta^{\tau(z)}$, then the derivative bound recovers only at $j = 1$ (or $j = 2$), while $f^{\tau(z)+1}(z) = -e^{M+1/10} < -M < M$ and $f^{\tau(z)+2}(z) = e^{-e^{M+1/10}} \in (0, 1) \subseteq H_M^{\mathrm{mid}}$, so neither $j = 1$ nor $j = 2$ lies in $H_M^+$.
- **Counterexample (`Errata.lean`, standard Lean axioms)**: `Papers.arxiv_2608_16445.not_lem_eta_pow_literal` proves that for every $N_M \ge 12$ and $M = \exp^{[N_M]}(0)$, the point $z_0 = f_{0,\ldots,0}^{-(N_M+1)}(M + 1/10 + \pi i)$ satisfies $z_0 \in \Lambda_{\mathbf{0}}^{\infty} \cap H_M^{\mathrm{mid}}$, $-e^M \le \mathrm{Re}(z_0) < M$, and $\tau_M(z_0) = N_M + 1$, yet there is no $j \le 2$ satisfying both $|(\exp^{[N_M+1+j]})'(z_0)| \ge \eta^{N_M+1+j}$ and $\mathrm{Re}(\exp^{[N_M+1+j]}(z_0)) \ge M$.
- **Repair (`EtaExpansion.lean`, `BranchAndStayZeroDim.lean`, `MidLevelCovering.lean`, `LevelNCovering.lean`)**: `exists_norm_deriv_iterExp_ge_eta_pow` retains the sharp derivative lower bound (`j ≤ 2`); `dimH_stayMidExpSet_eq_zero` proves that trajectories in $H_M^{\mathrm{mid}}$ whose $\eta^m$-expanding iterates never exit $H_M^{\mathrm{mid}}$ form a set of Hausdorff dimension $0$ (`goodItinerarySet`); and `midCoverCell` pulls back both right-half-plane cells ($\mathrm{Re}(w) \ge M$) and left-half-plane overshoot cells ($\mathrm{Re}(w) \le -M$).

## Source & Attribution

- **Title**: *Dimension of the accumulation set of any hair for the exponential map*
- **Author(s)**: Joanna Horbaczewska, Radosław Opoka, Łukasz Pawelec
- **Copyright**: Copyright © 2026 Joanna Horbaczewska, Radosław Opoka, Łukasz Pawelec (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.16445 (`arXiv:2608.16445v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All declarations reside strictly inside `namespace Papers.arxiv_2608_16445`, exported via `Papers/arxiv_2608_16445.lean`. Every theorem and lemma is verified with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Three minor exposition discrepancies in `final.tex` are documented in `## Formalization Notes`, refuted under standard Lean axioms in `Errata.lean`, and locally repaired without weakening the main theorem (`dimH_itinerarySet_le_one`) or its corollary (`dimH_itinerarySet_eq_one_of_isExpBounded`, `dimH_itinerarySet_eq_one_of_nonempty`, `itinerarySet_nonempty_iff_isExpBounded`):

1. **Main Theorem (`\label{thm1}`, `final.tex:130-134`)**: `dimH_itinerarySet_le_one` proves $\dim_H(\Lambda_{\mathbf{c}}) \le 1$ unconditionally for every itinerary $\mathbf{c} : \mathbb{N} \to \mathbb{Z}$.
2. **Corollary (`final.tex:136-139`)**: `itinerarySet_nonempty_iff_isExpBounded`, `dimH_itinerarySet_eq_one_of_nonempty`, and `dimH_itinerarySet_eq_one_of_isExpBounded` prove that $\Lambda_{\mathbf{c}} \neq \emptyset$ if and only if $\mathbf{c}$ is exponentially bounded, and in that case $\dim_H(\Lambda_{\mathbf{c}}) = 1$.
3. **Dynamical prerequisites formalized directly**:
   - Devaney--Krych / Schleicher--Zimmer characterization, escaping rays along vertical lines, and lower dimension bound $1 \le \dim_H(\Lambda_{\mathbf{c}})$ (`KoebeAndDynamics.lean`);
   - Bounded-orbit cardinality `#(itineraryBoundedSet c) ≤ 2` via Poincaré hyperbolic Schwarz--Pick contraction on the unit disc (`KoebeAndDynamics.lean`);
   - Rescaled Koebe growth and distortion theorems on open disks (`LeftToRightAndDistortion.lean`, `Basic.lean`) reusing `PaperLib.Analysis.Complex.UnivalentDistortion.Distortion`;
   - Inductive multi-level coverings (`LevelNCovering.lean`) and Hausdorff-dimension bound via `PaperLib.Dynamics.IntervalMap.AffineCantorSet`.

## Module Map

| Module | Summary |
|:--- |:--- |
| [`Papers/arxiv_2608_16445.lean`](Papers/arxiv_2608_16445/) | Root module exporting the formalization |
| [`Basic.lean`](Papers/arxiv_2608_16445/Basic.lean) | Iterated exponentials, strips $P_k$, itineraries, half-planes, bisected rectangles $R_k^{p,\pm}$, inverse branches, Koebe distortion |
| [`EscapeSets.lean`](Papers/arxiv_2608_16445/EscapeSets.lean) | Escape target $E_0(M)$, escape time $\tau_M$, escape blocks $E_k^{a_0,\ldots,a_{k-1}}$, amended sign partition |
| [`LeftToRightAndDistortion.lean`](Papers/arxiv_2608_16445/LeftToRightAndDistortion.lean) | Bounds on $\exp^{[n]}(0)$, Koebe growth, `\label{lem:distortion_v0}` |
| [`KoebeAndDynamics.lean`](Papers/arxiv_2608_16445/KoebeAndDynamics.lean) | Nonemptiness characterization, $1 \le \dim_H(\Lambda_{\mathbf{c}})$, bounded-orbit cardinality bound `#(itineraryBoundedSet c) ≤ 2` via Poincaré metric |
| [`EtaFourStep.lean`](Papers/arxiv_2608_16445/EtaFourStep.lean) | Constant $\eta = 1.1$ and 4-step derivative expansion `\label{lem:eta^4}` |
| [`EtaExpansion.lean`](Papers/arxiv_2608_16445/EtaExpansion.lean) | Sector decomposition and cumulative derivative expansion `\label{lem:eta^k}` |
| [`Errata.lean`](Papers/arxiv_2608_16445/Errata.lean) | Counterexamples under standard Lean axioms and amended definitions for the three discrepancies in `final.tex` |
| [`RightCovering.lean`](Papers/arxiv_2608_16445/RightCovering.lean) | Covering constants $A, B, C, D, E, \tilde{C}, \hat{C}(\delta)$, zeroth covering $\mathcal{F}_{\mathbf{c}}^0$, right first-level covering $\mathcal{R}_{\mathbf{c}}^1$ (`\eqref{eq:R<1}`) |
| [`LeftExitDistortion.lean`](Papers/arxiv_2608_16445/LeftExitDistortion.lean) | Left exit times $t_k$, exit radii $r_k$ (`\eqref{eq:r_k>k}`), bounded distortion `\label{lem:distortion}`, `\label{cor:dist}` |
| [`LeftCovering.lean`](Papers/arxiv_2608_16445/LeftCovering.lean) | General left pullback `leftPullback`, left first-level covering $\mathcal{L}_{\mathbf{c}}^1$, `\eqref{eq:estimation_on_L1}`, `\eqref{eq:L<1}` |
| [`BranchAndStayZeroDim.lean`](Papers/arxiv_2608_16445/BranchAndStayZeroDim.lean) | Real-axis split disk pieces, unique holomorphic inverse branches, zero dimension of `critPreimageSet` and non-exiting middle set `stayMidExpSet`, `goodItinerarySet` |
| [`MidLevelCovering.lean`](Papers/arxiv_2608_16445/MidLevelCovering.lean) | Middle pullback covering `midCoverCell` handling right exits, left overshoot exits, and near-critical Whitney grids (`\eqref{eq:M<1}`) |
| [`LevelNCovering.lean`](Papers/arxiv_2608_16445/LevelNCovering.lean) | Multi-level coverings $\mathcal{F}_{\mathbf{c}}^n$, diameter decay $\mathrm{diam}(Q) \le (1/2)^n$, and inductive $(1+\delta)$-sum bound $\le 1$ |
| [`MainTheorem.lean`](Papers/arxiv_2608_16445/MainTheorem.lean) | Threshold $M = \exp^{[N_M]}(0)$ (`\eqref{ineq:<<1}`), `\label{thm1}` (`dimH_itinerarySet_le_one`), Corollary, and non-vacuity witness on `zeroItinerary` |
