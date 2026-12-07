# Read--Shockley Formula for a General Bravais Lattice in Two Dimensions (`arXiv:2604.20287v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record typographical and algebraic discrepancies identified in the compiled LaTeX source of Lucia Scardia and Edoardo Giovanni Tolotti, *"Read--Shockley formula for a general Bravais lattice in two dimensions"* (`arXiv:2604.20287v1`), together with their formal counterexamples and repairs.

### 1. Vertical Domain Range of $Q_1^l$ and $Q_2^r$ in Section 2.1 (following Eqs. (8)–(9))

- **Compiled location**: Section 2.1 (*The splitting of the domain*), unnumbered definition following Eqs. (8)–(9) for $Q_1^l$ and $Q_2^r$ (lines 338–343 of `main.tex`, `arXiv:2604.20287v1`).
- **Source statement**: The text defines
  $$Q_1^l \coloneq [-r_{\bar n_1}, 0]^2 \setminus D_0, \qquad Q_2^r \coloneq [0, r_{\bar n_2}]^2 \setminus D_0.$$
- **Note**: Writing $[-r_{\bar n_1}, 0]^2 = [-r_{\bar n_1}, 0] \times [-r_{\bar n_1}, 0]$ for $Q_1^l$ and $[0, r_{\bar n_2}]^2 = [0, r_{\bar n_2}] \times [0, r_{\bar n_2}]$ for $Q_2^r$ restricts the vertical coordinate to $[-r_{\bar n_1}, 0]$ and $[0, r_{\bar n_2}]$, respectively, omitting the upper-left rectangle $[-r_{\bar n_1}, 0] \times (0, r_{\bar n_1}]$ from $Q_1$ and the lower-right rectangle $[0, r_{\bar n_2}] \times [-r_{\bar n_2}, 0)$ from $Q_2$ (compare Figure 2).
- **Counterexample and formalization**:
  - Formal counterexample: `Papers.arxiv_2604_20287.literal_partition_missing_point` in [`Papers/arxiv-2604.20287/Partition.lean`](Papers/arxiv_2604_20287/Partition.lean), proving that for every $r_{\bar n_1} > 0$ and core radius $r_0 \in (0, r_{\bar n_1} / 2)$, the point $(-r_{\bar n_1} / 2, r_{\bar n_1} / 2)$ lies in $Q_1 \setminus D_0$ but is missed by `literalHalfSquareLeft` ($[-r_{\bar n_1}, 0]^2 \setminus D_0$) as well as by all trapezoids and triangles of $Q_1$.
  - Formal repair: `halfSquareComp 0 r₀ r₁ = ([-r₁, 0] × [-r₁, r₁]) \ D_0` and `halfSquareComp 1 r₀ r₂ = ([0, r₂] × [-r₂, r₂]) \ D_0`, verified in `square_partition_eq` (`Partition.lean`) to partition $Q_1$ and $Q_2$ completely.

### 2. Factor of $2$ in the Target Width $r_{\bar n_i}$ in Section 2.3, Remark 2

- **Compiled location**: Section 2.3 (*Admissibility of the strain*), Remark 2 (lines 1154–1163 of `main.tex`, `arXiv:2604.20287v1`).
- **Source statement**: For the special case $e_1 \in \{b_1, b_2\}$, Remark 2 states that setting $b_1 = b_2 = e_1$ in the two-strip construction with $r_{\bar n_1} = r_{\bar n_2} = \frac{\tau \varepsilon}{4 \sin\theta}$ satisfies the compatibility condition Eq. (13).
- **Note**: Substituting $b_1 = b_2 = e_1$ and $r_{\bar n_1} = r_{\bar n_2} = \frac{\tau \varepsilon}{4 \sin\theta}$ into the two-strip compatibility identity Eq. (13),
  $$\frac{\tau \varepsilon}{r_{\bar n_1}} b_1 + \frac{\tau \varepsilon}{r_{\bar n_2}} b_2 = 4 \sin\theta\, e_1,$$
  gives $4 \sin\theta\, e_1 + 4 \sin\theta\, e_1 = 8 \sin\theta\, e_1 \neq 4 \sin\theta\, e_1$ whenever $\sin\theta \neq 0$. The value $\frac{\tau \varepsilon}{4 \sin\theta}$ is the exact half-width for a **single-strip** construction ($\frac{\tau\varepsilon}{r} e_1 = 4 \sin\theta\, e_1$), whereas keeping both strips with $b_1 = b_2 = e_1$ requires $r_{\bar n_1} = r_{\bar n_2} = \frac{\tau \varepsilon}{2 \sin\theta}$.
- **Counterexample and formalization**:
  - Formal counterexample: `Papers.arxiv_2604_20287.remark3_literal_discrepancy` in [`Papers/arxiv-2604.20287/Construction.lean`](Papers/arxiv_2604_20287/Construction.lean), proving that $\frac{\tau\varepsilon}{r} e_1 + \frac{\tau\varepsilon}{r} e_1 \neq 4 \sin\theta\, e_1$ for $r = \frac{\tau\varepsilon}{4\sin\theta}$ whenever $\tau\varepsilon \neq 0$ and $\sin\theta \neq 0$.
  - Formal repairs: `remark3_twoStrip_compatibility` (`r = \tau\varepsilon / (2\sin\theta)` in the two-strip construction, with full admissibility `isAdmissible_remark3` in `Admissibility.lean` and energy bound `dislocationEnergy_remark3_le` in `Energy.lean`) and `remark3_singleStrip_compatibility` (`r = \tau\varepsilon / (4\sin\theta)` for the single-strip transition, `Construction.lean`).

## Source & Attribution

- **Title**: *Read--Shockley formula for a general Bravais lattice in two dimensions*
- **Author(s)**: Lucia Scardia, Edoardo Giovanni Tolotti
- **Copyright**: Copyright © 2026 Lucia Scardia, Edoardo Giovanni Tolotti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.20287 (`arXiv:2604.20287v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, geometric constructions, admissibility proofs, energy estimates, and main theorems of Lucia Scardia and Edoardo Giovanni Tolotti, *"Read--Shockley formula for a general Bravais lattice in two dimensions"* (`arXiv:2604.20287v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Variational setup (`Section 1.1`, `Basic.lean`)**: Rectangular domain $\Omega = [-L, L] \times [-2L, 0]$, two-dimensional Bravais lattice $\mathcal{B} = \mathrm{span}_{\mathbb{Z}}\{b_1, b_2\}$ with unit generators $b_1, b_2 \in \mathbb{S}^1$, oriented basis existence (`exists_oriented_lattice_basis`), admissible strain-core class $\mathcal{C}_\varepsilon(\Omega)$ (`(H1)` distributional curl-free condition off $S$, `(H2)` quantized circulation in $\tau\varepsilon\mathcal{B}$ on simple closed Lipschitz curves in $\Omega \setminus \overline{B_{\lambda\varepsilon}(S)}$, `(H3)` symmetric rotation boundary conditions $R_{\pm\theta}$), and semi-discrete dislocation energy $\mathcal{F}_\varepsilon(\beta, S)$ (`Eq. (2)`).
- **Domain splitting & dyadic square decomposition (`Section 2.1`, Figures 1–2, `Partition.lean`, `Interpolation.lean`)**: Four vertical strips $\Sigma_{-\theta}, \Sigma_1, \Sigma_2, \Sigma_\theta$, periodic squares $Q_i^k = Q_i + t_{i,k}$, dyadic annuli $D_n$, triangles $\Delta_{i,k}^{a,n}, \Delta_{i,k}^{b,n}$, trapezoids $T_{i,k}^a, T_{i,k}^b$, half-square complements $Q_{1,k}^l, Q_{2,k}^r$, and affine triangle interpolation gradients (`Eqs. (10)–(11)`).
- **Piecewise affine deformation, piecewise constant strain & compatibility (`Sections 2.2–2.3`, Figure 3, `Construction.lean`, `PiecewiseAffine.lean`)**: Cumulative Burgers vector shift $(k+1)\tau\varepsilon b_i$, piecewise constant strain $\beta$ (`Eq. (12)`), rank-one compatibility condition (`Eq. (13)`), target strip half-widths $r_{\bar n_i}$ (`Eq. (14)`), and Remark 2 (`e_1 \in \{b_1, b_2\}`).
- **Full admissibility in $\mathcal{C}_\varepsilon(\Omega)$ (`Section 2.3`, `CurveFTC.lean`, `Integrability.lean`, `CurlFree.lean`, `Admissibility.lean`)**: $L^1(\Omega)$ and $L^2(\Omega \setminus \overline{B_{\lambda\varepsilon}(S)})$ integrability, distributional $\operatorname{Curl}\beta = 0$ on $\Omega \setminus S$ via integration by parts across all interior interfaces, quantized Burgers vector circulation on arbitrary simple closed Lipschitz curves in $\Omega \setminus \overline{B_{\lambda\varepsilon}(S)}$ (including explicit concentric-square circulations $-\tau\varepsilon b_1$ and $-\tau\varepsilon b_2$ in Section 2.3), symmetric boundary conditions, and non-triviality ($S \neq \emptyset$).
- **Read--Shockley & Lauteri--Luckhaus energy bounds (`Sections 1.2–1.3` & `2.4`, `Energy.lean`, `ReadShockley.lean`)**: Elastic energy bound (`Eq. (19)`), core energy bound (`Eq. (23)`), Read--Shockley upper bound (`Eq. (24)`), Remark 3 square-lattice specialization (`Eqs. (26)–(28)`), and the unrestricted general Bravais lattice Lauteri--Luckhaus scaling bound (`Eq. (3)`, including $\mathcal{B} = \mathbb{Z}^2$ via Remark 2) within the piecewise-constant admissible class (`Eq. (4)`).

## Module Map

- [`Papers/arxiv-2604.20287.lean`](Papers/arxiv_2604_20287/): Root umbrella module re-exporting all 12 leaf modules.
- [`Papers/arxiv-2604.20287/Basic.lean`](Papers/arxiv_2604_20287/Basic.lean): Domain $\Omega$, rotation matrices $R_\theta \in \mathrm{SO}(2)$, $\operatorname{dist}^2(\cdot, \mathrm{SO}(2))$, Bravais lattices, oriented basis existence, admissibility predicates `(H1)`–`(H3)`, and dislocation energy $\mathcal{F}_\varepsilon$.
- [`Papers/arxiv-2604.20287/Interpolation.lean`](Papers/arxiv_2604_20287/Interpolation.lean): Affine triangle interpolation formulas (`Eqs. (10)–(11)`), gradients $\nabla I_{\Delta^{a,n}_{i,k}}, \nabla I_{\Delta^{b,n}_{i,k}}$, and $\mathrm{SO}(2)$-distance bounds (`Eq. (17)`).
- [`Papers/arxiv-2604.20287/Partition.lean`](Papers/arxiv_2604_20287/Partition.lean): Target strip half-widths $r_{\bar n_i}$, dyadic radii $r_n$, strip decomposition (Figure 1), square partition into $D_0$, triangles, trapezoids, and half-square complements (Figure 2), and Lebesgue measure bounds.
- [`Papers/arxiv-2604.20287/Construction.lean`](Papers/arxiv_2604_20287/Construction.lean): Global deformation $u$ (Figure 3) and piecewise constant strain $\beta$ (`Eq. (12)`), singular set $S$, rank-one compatibility (`Eq. (13)`), and Remark 2 analysis.
- [`Papers/arxiv-2604.20287/CurveFTC.lean`](Papers/arxiv_2604_20287/CurveFTC.lean): Lipschitz curve derivatives on finite closed covers and fundamental theorem of calculus for line integrals $\int_0^1 \beta(\gamma(s))\dot\gamma(s)\,ds$.
- [`Papers/arxiv-2604.20287/PiecewiseAffine.lean`](Papers/arxiv_2604_20287/PiecewiseAffine.lean): Exact piecewise-affine potential representations of $\beta$ across every polygonal cell of the middle strips and boundary strips.
- [`Papers/arxiv-2604.20287/Integrability.lean`](Papers/arxiv_2604_20287/Integrability.lean): Measurability, uniform $L^\infty$ bounds, and $L^1$/$L^2$ integrability (`MemLp`) of $\beta$.
- [`Papers/arxiv-2604.20287/CurlFree.lean`](Papers/arxiv_2604_20287/CurlFree.lean): Proof of `(H1)` (`\mathrm{supp}(\mathrm{Curl}\,\beta) \subset S`) by boundary-cancellation integration by parts across every interior triangle, trapezoid, half-square, and strip-interface edge.
- [`Papers/arxiv-2604.20287/Circulation.lean`](Papers/arxiv_2604_20287/Circulation.lean): Explicit counterclockwise boundary circulations $-\tau\varepsilon b_1$ and $-\tau\varepsilon b_2$ around single dislocation cores (Section 2.3).
- [`Papers/arxiv-2604.20287/Admissibility.lean`](Papers/arxiv_2604_20287/Admissibility.lean): Proof of `(H2)` quantized circulation on arbitrary simple closed Lipschitz curves, `(H3)` symmetric boundary conditions, and full admissibility in $\mathcal{C}_\varepsilon(\Omega)$.
- [`Papers/arxiv-2604.20287/Energy.lean`](Papers/arxiv_2604_20287/Energy.lean): Elastic energy estimate (`Eq. (19)`), core energy estimate (`Eq. (23)`), total Read--Shockley bound (`Eq. (24)`), Remark 2 bound, and Remark 3 square-lattice constants $E_0, A, A_{\mathrm{RS}}$ (`Eqs. (26)–(28)`).
- [`Papers/arxiv-2604.20287/ReadShockley.lean`](Papers/arxiv_2604_20287/ReadShockley.lean): Piecewise-constancy theorem (`Eq. (4)`), oriented Read--Shockley bound (`Eq. (24)`), unrestricted general 2D Bravais lattice Lauteri--Luckhaus scaling bound (`exists_admissible_any_bravais_lauteri_luckhaus_bound`, `Eq. (3)`), and concrete hexagonal-lattice joint witness (Figure 3).
