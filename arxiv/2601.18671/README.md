# Adaptive Dynamics of Alternating Prisoner's Dilemma with Memory $N$ (`arXiv:2601.18671v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Nataliya A. Balabanova, Hong Duong, and Christian Hilbe, *"Adaptive dynamics of alternating Prisoner's Dilemma with memory $N$"* (`arXiv:2601.18671v1`).

## Overview & Scope

All definitions, lemmas, propositions, theorems, and corollaries of `arXiv:2601.18671v1` (`main.tex`) are formalized inside `namespace Papers.arxiv_2601_18671` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Repeated Alternating Prisoner's Dilemma & Adaptive Dynamics (Sections 2.1–2.3)**: Binary action encoding and lexicographic $2N$-history indexing on `Fin (2 ^ (2 * N))`, donation-game payoff vectors and equality of leader/follower history payoffs (Lemma 2.3), recursive transition matrices $\mathbf{M}_N$ and $16 \times 4$ block decomposition (Eq. (2.5), Lemma 2.5), recursive payoff vector $\mathbf{f}_N$ (Lemma 2.7), determinant expected-payoff representation (Lemma 2.4), and adaptive dynamics ODEs (Eq. (2.1)).
- **Setup & Time-Reversal Symmetries (Sections 2.4–2.5)**: Orthogonal invariance of expected payoffs (Lemma 2.8), reduction of admissible orthogonal symmetries to permutation matrices for $N > 0$ (Lemma 2.9), explicit Klein four-group symmetry matrices $J_N^1, J_N^2, J_N^3, J_N^4$ (Lemma 2.10, Theorem 2.11), and action-inversion time-reversal symmetry of adaptive dynamics (Lemma 2.12, Theorem 2.13).
- **Memory-One Adaptive Dynamics & Equilibrium Plane (Section 3)**: Column-reduced $4 \times 4$ determinant payoff formula (Eq. (3.2)), normalized $(B, C)$ donation-game realization (Remark 3.1), closed-form rational vector field (Eqs. (3.4)–(3.5)), and full five-branch equilibrium classification isolating the two-dimensional interior equilibrium plane (Eq. (3.6)).
- **Stability, Universal Invariants & Global Boundedness (Section 3, Lemma 3.2, Theorem 3.3, Corollaries 3.5–3.6)**: Characteristic polynomial factorization of the Jacobian along the interior equilibrium plane (Eqs. (3.7)–(3.9)), proof that interior equilibria in $(0, 1)^4$ are degenerate saddles while degenerate sources appear on $(0, 1)^3$ (Lemma 3.2), conservation of the quadratic invariants $F_1(p) = (p_1 - 1)^2 + p_3^2$ and $F_2(p) = (p_2 - 1)^2 + p_4^2$ (Theorem 3.3), explicit homeomorphism of positive joint level sets with $S^1 \times S^1$ (Corollary 3.5), and global boundedness of trajectories (Corollary 3.6).
- **Toric Dynamics, Admissible Rectangles & Degenerate Tori (Subsection 3.1)**: Angular coordinates on invariant tori and exact reduced vector field under the standing $B = 1$ normalization (Eqs. (3.10)–(3.11)), exact characterization of the four admissible angle rectangles corresponding to $(0, 1)^4$ and nonvanishing of the toric denominator $G$ (Lemma 3.7), verbatim trigonometric equilibrium reduction, guarded existence characterization, and proof that every admissible rectangle contains at most four equilibria (Lemma 3.8, Corollary 3.9), and common-multiplier desingularized slow-fast dynamics (Eq. (3.19)) as $C_1 \to 0$ and $C_2 \to 0$ with exact $2\pi$-averaging and genuine 2D $\mathbb{T}^2$-aperiodicity of trajectories on non-singular and fourth-quadrant bands (Lemma 3.11).

Mathematical discrepancies in the compiled source (`arXiv:2601.18671v1`) are documented with formal counterexamples and repairs in [Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv_2601_18671.lean](Papers/arxiv_2601_18671/): Top-level module re-exporting all six components.
- [Papers/arxiv_2601_18671/Setup.lean](Papers/arxiv_2601_18671/Setup.lean): Actions, histories, donation payoffs, recursive transition matrices, stationary distributions, and adaptive dynamics ODEs (Sections 2.1–2.3).
- [Papers/arxiv_2601_18671/Symmetries.lean](Papers/arxiv_2601_18671/Symmetries.lean): Admissible orthogonal matrices, Klein four-group symmetries $J_N^1, \dots, J_N^4$, and local/global time-reversal action inversion (Sections 2.4–2.5).
- [Papers/arxiv_2601_18671/MemoryOne.lean](Papers/arxiv_2601_18671/MemoryOne.lean): Reduced $4 \times 4$ payoff determinants, explicit rational memory-one ODEs, and equilibrium branch classification (Section 3).
- [Papers/arxiv_2601_18671/MemoryOneStability.lean](Papers/arxiv_2601_18671/MemoryOneStability.lean): Jacobian characteristic polynomial, eigenvalue sign analysis, quadratic invariants $F_1, F_2$, toric level-set homeomorphisms, and trajectory boundedness (Section 3, Lemma 3.2, Theorem 3.3, Corollaries 3.5–3.6).
- [Papers/arxiv_2601_18671/ToricDynamics.lean](Papers/arxiv_2601_18671/ToricDynamics.lean): Toric angle parametrization, admissible angle rectangles, and equilibrium count bound $\le 4$ (Subsection 3.1, Lemmas 3.7–3.8, Corollary 3.9).
- [Papers/arxiv_2601_18671/DegenerateTori.lean](Papers/arxiv_2601_18671/DegenerateTori.lean): Desingularized toric system (Eq. (3.19)), exact $C_1 \to 0$ and $C_2 \to 0$ fast-slow decompositions, $2\pi$-averaging, and 2D $\mathbb{T}^2$-aperiodicity (Subsection 3.1.2, Lemma 3.11).

## Source & Attribution

- **Title**: Adaptive dynamics of alternating Prisoner's Dilemma with memory $N$
- **Authors**: Nataliya A. Balabanova, Hong Duong, Christian Hilbe
- **Source**: `arXiv:2601.18671v1` (<https://arxiv.org/abs/2601.18671>)
- **Copyright**: Copyright © 2026 Nataliya A. Balabanova, Hong Duong, Christian Hilbe
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Warranty Disclaimer**: Provided as-is without warranties of any kind under Section 5 of the Creative Commons Attribution 4.0 International Public License.
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an AI-generated adapted work translating the mathematical definitions, statements, and proofs of `arXiv:2601.18671v1` into Lean 4.
- **Non-Endorsement**: No endorsement of this formalization by the original authors or arXiv is implied.

## Formalization Notes

Mathematical discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2601.18671v1`, N. Balabanova, H. Duong, C. Hilbe, *"Adaptive dynamics of alternating Prisoner's Dilemma with memory $N$"*), each paired with a formal counterexample and sharp repair in `Papers/arxiv_2601_18671/`:

1. **Section 2.2 (`main.tex`, line 176) — Equal-gains identity**:
   - *Printed statement*: $R + T = S + P$.
   - *Mathematical correction*: Under the Prisoner's Dilemma ordering $T > R > P > S$ (Eq. (2.2)), $R + T > S + P$; the equal-gains-from-switching identity is $R + P = S + T$.
   - *Formalization*: Counterexample `DonationPayoffs.reward_add_temptation_ne_sucker_add_punishment` and repair `DonationPayoffs.reward_add_punishment_eq_sucker_add_temptation` in `Papers/arxiv_2601_18671/Setup.lean`.

2. **Section 2.3 (`main.tex`, lines 312, 325, Eq. (2.5)) — Entry $(4, 2)$ of $\mathbf{M}_1$**:
   - *Printed statement*: Row 4, column 2 of $\mathbf{M}_1$ prints $p_{DC}(1 - q_{DC})$.
   - *Mathematical correction*: The transition probability from state $DD$ to state $DC$ is $p_{DD}(1 - q_{DC})$, matching $p_4(1 - q_3)$ in Eq. (3.1) (line 649); with $p_{DC}(1 - q_{DC})$, row 4 fails to sum to $1$ whenever $p_{DC} \neq p_{DD}$ and $q_{DC} \neq 1$.
   - *Formalization*: Counterexample `paperEq25_row4_sum_ne_one` and repair `transitionMatrix_one` in `Papers/arxiv_2601_18671/Setup.lean`.

3. **Section 2.5 (`main.tex`, line 588, Theorem 2.13) — Time sign in the last coordinate**:
   - *Printed statement*: The transformed trajectory is printed as $(1 - p_{DD\ldots D}(-t), \ldots, 1 - p_{CC\ldots C}(t))$, evaluating the last coordinate at $+t$ rather than $-t$.
   - *Mathematical correction*: Time reversal applies uniformly to every coordinate, giving $(1 - p_{DD\ldots D}(-t), \ldots, 1 - p_{CC\ldots C}(-t))$; evaluating the last coordinate at $+t$ violates the adaptive dynamics ODE on any open neighborhood of $0$ whenever $\dot{p}_{CC\ldots C}(0) \neq 0$.
   - *Formalization*: Counterexample `paperThm213_lastCoord_pos_time_not_trajectory` and repair `isAdaptiveTrajectoryOn_strategyInversion_neg` in `Papers/arxiv_2601_18671/Symmetries.lean` (with non-vacuity witness `exists_strictlyStochastic_adaptiveDynamicsField_zero_ne_zero` in `Papers/arxiv_2601_18671/MemoryOne.lean`).

4. **Section 3, Remark 3.1 (`main.tex`, lines 678–682, Eq. (3.3)) — Donation-game realization of $(B - C, -C, B, 0)$**:
   - *Printed statement*: For arbitrary $a \in \mathbb{R}$, setting $b = -a + B$, $c = a + C$, $d = -a - C - B$ in the donation-game payoff definitions of Section 2.2 (`main.tex`, lines 168–175) is claimed to yield $(R, S, T, P) = (B - C, -C, B, 0)$.
   - *Mathematical correction*: With $b = -a + B$, $c = a + C$, and $d = -a - C - B$, Section 2.2 (`main.tex`, lines 168–175) gives $P = c + d = (a + C) + (-a - C - B) = -B \neq 0$ and $b - d = 2B + C$, yielding $(R, S, T, P) = (B, -B - C, B + C, -B)$ instead of $(B - C, -C, B, 0)$. For any $a \in \mathbb{R}$, setting $b = -a + B - C$, $c = a + C$, $d = -a - C$ gives $(R, S, T, P) = (B - C, -C, B, 0)$ with $c - a = C$ and $b - d = B$.
   - *Formalization*: Counterexamples `paperEq33_not_bcPayoffVector` / `paperEq33_counterexample` and repair `bcDonationPayoffs` / `exists_donationPayoffs_bcPayoffVector` in `Papers/arxiv_2601_18671/MemoryOne.lean`.

5. **Section 3 (`main.tex`, lines 747–749, Eq. (3.7)) — Sign typo in interior equilibrium plane**:
   - *Printed statement*: $p_1 = (1 - C) p_2 + + C(p_4 - 1)$.
   - *Mathematical correction*: From Eq. (3.6) (line 715) at $B = 1$, the interior equilibrium plane is $p_1 = (1 - C) p_2 + C(p_4 + 1)$, $p_3 = C(1 - p_2) + (C + 1) p_4$; no strictly stochastic point on the printed plane with $p_4 - 1$ is an equilibrium.
   - *Formalization*: Counterexamples `paperEq37_not_equilibrium_general` / `paperEq37_not_equilibrium` and repair `IsInteriorEquilibriumPlane` in `Papers/arxiv_2601_18671/MemoryOneStability.lean` and `Papers/arxiv_2601_18671/MemoryOne.lean`.

6. **Section 3, Lemma 3.2 (`main.tex`, lines 773–780) — Domain of degenerate sources**:
   - *Printed statement*: Equilibria on the interior equilibrium plane are stated to be either degenerate saddles or degenerate sources.
   - *Mathematical correction*: For every strictly stochastic strategy $p \in (0, 1)^4$ and $c \in (0, 1)$ on the $B = 1$ equilibrium plane, $\lambda_1 > 0$ and $\lambda_2 < 0$, so all interior equilibria in $(0, 1)^4$ are degenerate saddles; degenerate sources ($\lambda_1 > 0, \lambda_2 > 0$) arise on the extended parameter domain $(p_2, p_4, c) \in (0, 1)^3$ where $p_1 = (1 - c) p_2 + c(p_4 + 1) > 1$.
   - *Formalization*: Disproof `eigenvalueLambda2_neg` (with `eigenvalueLambda1_pos`) and extended-domain witness `eigenvalues_pos_at_extended_witness` in `Papers/arxiv_2601_18671/MemoryOneStability.lean`.

7. **Section 3.1 (`main.tex`, lines 849–850, Eq. (3.11)) — Missing division by $C_1 G$ in $\dot{\phi}$ and factor of $2$ in $\dot{\psi}$**:
   - *Printed statement*: Under the standing normalization $B = 1$, the closing delimiter `\Bigg)` in $\dot{\phi}$ precedes the two expanded terms $+ 8 \sqrt{C_1} \cos^2(\psi) (c \cos(\phi) - (C + 1) \sin(\phi)) - (C - 1) \sqrt{C_2} (\sin(\psi) + \sin(3\psi) + \cos(3\psi))$, leaving them outside the $1 / (C_1 G)$ factor; in $\dot{\psi}$, an overall factor of $2$ is omitted.
   - *Mathematical correction*: Dividing those two expanded terms in $\dot{\phi}$ by $C_1 G$ (they already absorb the outer $\cos(\psi)$ factor) recovers the exact $\dot{\phi}$, while the exact $\dot{\psi}$ equals $2$ times the printed $\dot{\psi}$.
   - *Formalization*: Exact relation `toric_eq_repaired_paperEq311`, interior counterexample `paperEq311_mismatch` (at $c = 1/2$, $C_1 = C_2 = 1/2$, $\phi = \psi = 7\pi/4$), and repaired reduced vector field `toricPhiDot`, `toricPsiDot`, `memoryOneExplicitField_torusParam` in `Papers/arxiv_2601_18671/ToricDynamics.lean`.

8. **Section 3.1, Lemma 3.7 (`main.tex`, lines 931–933) — Swapped endpoints and $C_i = 2$ boundary in admissible angle intervals**:
   - *Printed statement*: For $C_i \in (1, 2]$, the admissible angle intervals are written as $(2\pi - \cos^{-1}(1/\sqrt{C_i}), 2\pi - \sin^{-1}(1/\sqrt{C_i}))$.
   - *Mathematical correction*: For $1 < C_i \le 2$, $\cos^{-1}(1/\sqrt{C_i}) \le \pi / 4 \le \sin^{-1}(1/\sqrt{C_i})$, so the printed open interval is empty; the admissible interval is $(2\pi - \sin^{-1}(1/\sqrt{C_i}), 2\pi - \cos^{-1}(1/\sqrt{C_i}))$, which is non-empty for $1 < C_i < 2$ and empty for $C_i \ge 2$.
   - *Formalization*: Counterexample `paperLemma37_interval_empty` and repair `admissibleAngleInterval`, `mem_admissibleAngleInterval_iff`, `admissibleAngleInterval_eq_empty_of_two_le` in `Papers/arxiv_2601_18671/ToricDynamics.lean`.
