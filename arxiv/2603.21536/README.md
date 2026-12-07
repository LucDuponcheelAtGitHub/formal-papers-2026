# Singularity for Graph-Directed Conjugate Equations Indexed by a Two-Vertex Digraph

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Kazuki Okamura**, *Singularity for graph-directed conjugate equations indexed by a two-vertex digraph* (`arXiv:2603.21536v1`, math.DS, 2026), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Section 4 (`\label{sec:LF}`, `singu-gdR-arXiv-v1.tex`, lines 313–318) — Identity-matrix boundary case in class $\mathscr{M}$**:
   - **Compiled text**: A square matrix $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ belongs to class $\mathscr{M}$ if $0 < a + b \le c + d$, $d > b \ge 0$, $ad - bc > 0$, and $\sqrt{ad - bc} \le \min\{d, c + d\}$. Line 317 then states: *"If $A \in \mathscr{M}$, then, by [Okamura 2024, Lemma 2.9], $\Phi(A; x)$ is a strictly increasing weak contraction with some comparison function on $[0, 1]$."*
   - **Note**: Every positive scalar multiple of the $2 \times 2$ identity matrix $A = a I_2$ ($a > 0$, $b = c = 0$, $d = a$) satisfies all defining inequalities of $\mathscr{M}$ ($0 < a \le a$, $a > 0 \ge 0$, $a^2 > 0$, and $\sqrt{a^2} = a \le \min\{a, a\}$), while $\Phi(a I_2; x) = x$ for all $x \in [0, 1]$. Because any Matkowski–Rus comparison function $\phi : [0, \infty) \to [0, \infty)$ satisfies $\phi(1) < 1$, the identity map $x \mapsto x$ is not a $\phi$-contraction on $[0, 1]$ for any comparison function $\phi$.
   - **Counterexample & Repair in Lean**:
     - `Papers.arxiv_2603_21536.one_isClassM` proves `(1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ IsClassM`.
     - `Papers.arxiv_2603_21536.not_isPhiContractionOn_mobiusMap_one` proves `¬ ∃ φ, IsPhiContractionOn φ (mobiusMap 1)`.
     - `Papers.arxiv_2603_21536.IsClassM.isPhiContractionOn_of_ne_smul_one` proves the exact amended statement: for every $A \in \mathscr{M}$ that is not a scalar multiple of $I_2$, $\Phi(A; \cdot)$ is a strictly increasing $\phi$-contraction on $[0, 1]$. Moreover, `Papers.arxiv_2603_21536.IsLFCompatibleSystem.ne_smul_one` verifies that the compatibility conditions `\eqref{eq:compatible-LF}` automatically exclude scalar multiples of $I_2$, so Theorem `\label{thm:LF}` and Remarks (i)–(ii) hold verbatim.

## Source & Attribution

- **Title**: *Singularity for graph-directed conjugate equations indexed by a two-vertex digraph*
- **Author(s)**: Kazuki Okamura
- **Copyright**: Copyright © 2026 Kazuki Okamura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.21536 (`arXiv:2603.21536v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, intermediate derivations, remarks, theorems, and examples in the compiled TeX source (`singu-gdR-arXiv-v1.tex`, `arXiv:2603.21536v1`) are formalized and proved under standard Lean axioms:

- **Section 2**: Matkowski–Rus $\phi$-contractions and compatible systems on $[0, 1]$, cylinder intervals, symbolic codings, density of endpoint sets, existence and uniqueness of the canonical continuous monotone solution pair $(\varphi_0, \varphi_1)$ of $g_{i,j}(\varphi_j(x)) = \varphi_i(f_{i,j}(x))$, reduction to single-indexed conjugate equations, Lebesgue-a.e. zero-derivative singularity, monotone differentiation reduction, and the graph-directed Hutchinson fixed-point equation $T(K_0, K_1) = (K_0, K_1)$.
- **Section 3 (`\label{sec:affine}`, Theorem `\label{thm:affine}`)**: Exact dichotomy for affine compatible systems with slopes $p_0, p_1, q_0, q_1 \in (0, 1)$: $\varphi_0(x) = \varphi_1(x) = x$ on $[0, 1]$ when $(p_0, p_1) = (q_0, q_1)$, and both $\varphi_0$ and $\varphi_1$ are singular on $(0, 1)$ when $(p_0, p_1) \ne (q_0, q_1)$.
- **Section 4 (`\label{sec:LF}`, Theorem `\label{thm:LF}`, Remarks (i)–(ii))**: Matrix class $\mathscr{M}$, Möbius transformations $\Phi(A; x)$, compatible LF systems, fixed-point parameters $\alpha_i$, singularity of both solutions when $\Phi(A_{i,j}^\top; \alpha_i) \ne \alpha_j$ for some $i, j \in \{0, 1\}$, explicit smooth rational closed forms `\eqref{eq:solution-ac}` when $\Phi(A_{i,j}^\top; \alpha_i) = \alpha_j$ for all $i, j \in \{0, 1\}$, single-indexed specialization (Remark (i)), equivalence of the admissible parameter domains `\eqref{eq:complex-1}` and `\eqref{eq:complex-2}` via the involution $c_{1,1}' = -c_{1,1}/(c_{1,1} + 1)$, and diagonal symmetry when $c_{0,0} = c_{1,1}$ (Remark (ii)).
- **Section 5 (`\label{sec:nl}`, Theorem `\label{thm:nl}`)**: Singularity of both solutions $(\varphi_0, \varphi_1)$ when the source maps are dyadic ($f_{i,0}(x) = x/2$, $f_{i,1}(x) = (x + 1)/2$) and $\prod_{i,j \in \{0,1\}} \|g_{i,j}\|_{\mathrm{Lip}} < 1/16$.
- **Section 6 (`\label{sec:exa}`, Examples `\label{exa:affine}`)**: Concrete formal instantiations of all four illustrative examples.

Numerical plot figures (`region_xy_closed.png`, `region_xz_closed.png`, `gdR_ex1_1.png`–`gdR_ex4_2.png`) are illustrative visualizations of the proved analytical regions and solutions and are not separate mathematical claims.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2603_21536.lean` | Umbrella import re-exporting all modules in `Papers.arxiv_2603_21536` |
| `Papers/arxiv_2603_21536/Framework.lean` | Compatible systems, word compositions, cylinder intervals, symbolic codings, and endpoint density |
| `Papers/arxiv_2603_21536/Solution.lean` | Canonical continuous monotone solution pair `conjSol`, uniqueness on $[0, 1]$, and single-indexed reduction |
| `Papers/arxiv_2603_21536/Singularity.lean` | Singularity predicate `IsSingularOnUnitInterval`, monotone differentiation criterion, cylinder ratio limit, and graph-directed fixed-point equation $T(K_0, K_1) = (K_0, K_1)$ |
| `Papers/arxiv_2603_21536/Affine.lean` | Affine compatible systems and singularity-versus-identity dichotomy |
| `Papers/arxiv_2603_21536/LinearFractional.lean` | Möbius maps, matrix class $\mathscr{M}$, LF compatible systems, joint comparison functions, and $\alpha_i$ invariants |
| `Papers/arxiv_2603_21536/LinearFractionalDichotomy.lean` | Linear fractional singularity-versus-smoothness dichotomy and single-indexed specialization (Remark (i)) |
| `Papers/arxiv_2603_21536/LinearFractionalDomain.lean` | Admissible parameter domains `\eqref{eq:complex-1}` and `\eqref{eq:complex-2}`, conjugacy involution, and diagonal symmetry (Remark (ii)) |
| `Papers/arxiv_2603_21536/Nonlinear.lean` | Unit-interval Lipschitz seminorm and singularity under $\prod_{i,j} \|g_{i,j}\|_{\mathrm{Lip}} < 1/16$ |
| `Papers/arxiv_2603_21536/Examples.lean` | Concrete realizations of Examples `\label{exa:affine}`, and `\label{exa:nl}` |
| `## Formalization Notes` | Formalization notes and source discrepancy record |
