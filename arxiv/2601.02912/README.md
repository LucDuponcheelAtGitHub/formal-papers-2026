# Characteristic Quasi-Polynomials of Truncated Arrangements (`arXiv:2601.02912v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Ying Cao and Houshan Fu, *Characteristic
quasi-polynomials of truncated arrangements*, covering the compiled body of
`Manuscript.tex` (lines 1–1256, through `\end{document}`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer strictly to the compiled body of `Manuscript.tex`
(lines 1–1256, up to `\end{document}`) in `arXiv:2601.02912v1`.

### 1. Non-Central Coefficient Comparisons Require Modular Solvability on All Central Subsets

- **Compiled location**: Lemma 3.2 (`\label{Key-Lemma}`, lines 639–685), Theorem 3.6
  (`\label{Main3}`, lines 737–792), and Theorem 3.7 (`\label{Main4}`, lines 853–862).
- **Note**:
  - In Lemma 3.2, the proof fixes an integral solution $\bm{x}_0$ of
    $[B]_b [\bm{x}_0]_b = [\bm{b}]_b$ and shifts $\bm{a}$ to $\bm{a}^0 := \bm{a} - A \bm{x}_0$.
    In lines 667–684, for $a_i^0 \not\equiv 0 \pmod{b}$, it asserts that multiplying $\bm{\alpha}_i^T$
    by $c = b/a$ gives $\mathrm{rank}\begin{bmatrix} B & \bm{0} \\ c\bm{\alpha}_i^T & a_i^0 \end{bmatrix}
    = \mathrm{rank}\begin{bmatrix} B \\ c\bm{\alpha}_i^T \end{bmatrix} + 1 = n + 1$ with
    $\bar{d}_{\{i\}, n+1} \neq 0$, overlooking that when $a_i^0 \neq 0$ this invariant factor
    criterion applies to the scaled system $[B, \bm{0}; c\bm{\alpha}_i^T, a_i^0]$, not the
    unscaled threshold $q_0$ of $(B, \bm{b}; A, \bm{a})$ (moreover, even when $\bm{x}_0$ solves
    $B\bm{x}_0 \equiv \bm{b} \pmod b$, $[c\bm{x}]_b \in H_{i,b}^{(B,\bm{0})}$ is not ruled out).
    On the $3 \times 3$ system below (`unguarded_comparison_counterexample`), every subset $J$
    is central ($q_0 = 0$), $[B]_8 \bm{x}_0 \equiv [\bm{b}]_8$ is solvable, $4 \mid 8$, and yet
    $\beta_3(4) = 32 > 0 = \beta_3(8)$.
  - In Theorem 3.6 and Theorem 3.7, combinatorial equivalence
    $a \sim_{\mathcal{A}^{(B,\bm{b})}} b$ only equates modular solvability between $a$ and $b$,
    which does not imply solvability of every central subset modulo $b$ ($1 \sim_{\mathcal{A}^{(B,\bm{b})}} b$).
- **Counterexample (`unguarded_comparison_counterexample` in `CountingComparison.lean`)**:
  Let $l = n = 3$, $m = 5$,
  $$B = \begin{bmatrix} 4 & 0 & 0 \\ 0 & 16 & 0 \\ 0 & 0 & 16 \end{bmatrix},\quad
    \bm{b} = \begin{bmatrix} 4 \\ 8 \\ 8 \end{bmatrix},\quad
    A = \begin{bmatrix} 1 & 4 & 4 \\ 1 & 4 & 0 \\ 1 & 0 & 4 \\ 1 & 0 & 0 \\ 2 & 4 & 4 \end{bmatrix},\quad
    \bm{a} = \begin{bmatrix} 5 \\ 3 \\ 3 \\ 1 \\ 6 \end{bmatrix}.$$
  Here $\mathrm{rank}(B) = \mathrm{rank}\begin{bmatrix} B \\ A \end{bmatrix} = 3$, every subset
  $J \subseteq [5]$ satisfies $\bar{r}(J) = r(J) = 3$ (so $q_0 = 0$), $\rho_C = 16$, and for
  $u = 4$ and $v = 8$ we have $4, 8 > q_0$, $4 \mid 8$, $\gcd(4, 16) \mid \gcd(8, 16)$,
  $[\bm{b}]_8 \in \mathrm{Col}_8(B)$, $4 \sim_{\mathcal{A}^{(B,\bm{b})}} 8$, and
  $\gcd(4, 16) \sim_{\mathcal{A}^{(B,\bm{b})}} \gcd(8, 16)$. Nevertheless,
  $\beta_3(4) = \gamma_3(4) = 32$ whereas $\beta_3(8) = \gamma_3(8) = 0$.
- **Amended formalization**: `betaCoeff_mono` (`CoeffComparison.lean`) and `gammaCoeff_mono`
  (`CoeffComparison.lean`) add the exact hypothesis `CombEquiv B b A a 1 v` (respectively
  `CombEquiv B b A a 1 (Nat.gcd v (lcmPeriod B b A a))`), which automatically holds in the central
  case $\bm{a} = \bm{0}, \bm{b} = \bm{0}$ (`betaCoeff_mono_central`, `gammaCoeff_mono_central`) and
  whenever $\gcd(v, \rho_C) = 1$.

### 2. Threshold Value $q_0 = 2$ in the Section 3.1 Example

- **Compiled location**: Section 3.1 Example (`Manuscript.tex`, lines 805–830), specifically
  line 821: *"It is obvious that $\rho_C = 2$ and $q_0 = 2$."*
- **Note**: For $B = \begin{bmatrix} 2 & 0 \end{bmatrix}$, $\bm{b} = [0]$,
  $A = \begin{bmatrix} 2 & 2 \end{bmatrix}$, $\bm{a} = [3]$, both index subsets $J = \emptyset$ and
  $J = \{1\}$ satisfy $\bar{r}(J) = r(J)$ (namely $1 = 1$ for $J = \emptyset$ and $2 = 2$ for
  $J = \{1\}$). Hence $\{J \subseteq [1] : \bar{r}(J) = r(J) + 1\} = \emptyset$, so by the
  paper's convention (line 462), $q_0 = 0$ rather than $q_0 = 2$. All remaining assertions of the
  example—$\rho_C = 2$, $q = 3, 6 > q_0$, $\beta_1(3) = 1 < 2 = \beta_1(6)$, and
  $\beta_2(3) = 1 > 0 = \beta_2(6)$—hold as stated and are proved in `nonCentral_example_spec`
  (`CoeffComparison.lean`).

### 3. Domain Typo in Corollary 4.2

- **Compiled location**: Corollary 4.2 (`\label{Modular-Flow}`, `Manuscript.tex`, line 1134).
- **Note**: Line 1134 writes $b : E(G) \to \mathbb{Z}_q$ instead of
  $b : V(G) \to \mathbb{Z}_q$, even though $(\mathbb{Z}_q, b)$-flows are defined on $b : V(G) \to \mathbb{Z}_q$
  at line 1028 and line 1103 and $\bm{b} \in \mathbb{Z}^n$ ($n = |V(G)|$). The formalization types
  `b : V(G) → ZMod q` and `bZ : V(G) → ℤ` in `GraphColoringFlow.lean` and `FlowApplications.lean`.

## Source & Attribution

- **Title**: *Characteristic quasi-polynomials of truncated arrangements*
- **Author(s)**: Ying Cao, Houshan Fu
- **Copyright**: Copyright © 2026 Ying Cao, Houshan Fu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.02912 (`arXiv:2601.02912v1`, 2026-01-06); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations reside inside `namespace Papers.arxiv_2601_02912` and verify solely under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Formalizes every compiled theorem, proposition, lemma, corollary, and worked example in Sections
  2–4 of `arXiv:2601.02912v1` (20 core numbered results plus the Section 3.1 worked example and
  concrete graph non-vacuity witnesses on $K_3$ and the 3-edge banana multigraph $\Theta$).
- Statements use canonical upstream carriers (`Matrix.IsTotallyUnimodular`, Smith normal form
  invariant factors, `QuasiPolynomial`, `HyperplaneArrangement.charPolyAffine`, `Matroid.IsNBC`,
  `Graph α β` with `G.Orientation`, and `Graph.componentCount`).
- The unguarded non-central monotonicity statements of Lemma 3.2, Theorem 3.6, and Theorem 3.7 fail
  as written without checking modular solvability on all central subsets (`CombEquiv 1`); the
  formalization proves the amended theorems (`betaCoeff_mono`, `gammaCoeff_mono`) with this
  minimal condition and includes a compiling counterexample (`unguarded_comparison_counterexample`)
  in `CountingComparison.lean` (see `## Formalization Notes`).

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2601_02912.lean](Papers/arxiv_2601_02912/) | Umbrella module re-exporting all 13 leaves |
| [ElementaryDivisors.lean](Papers/arxiv_2601_02912/ElementaryDivisors.lean) | SNF invariant factors (`intRank`, `invFactor`, `maxInvFactor`), minor-gcd formula, total unimodularity, and Thompson interlacing |
| [ModularSystems.lean](Papers/arxiv_2601_02912/ModularSystems.lean) | Modular solution sets (`modSolSet`), modulo-$q$ invariant factors, KTT solvability, counting, and modular surjectivity |
| [BrokenCircuit.lean](Papers/arxiv_2601_02912/BrokenCircuit.lean) | Truncated matrices $C_J$, $\bar{C}_J$, centrality (`IsCentralSubset`), broken-circuit positivity ($w_j > 0$), and quotient matroid bridge (`Matroid.IsNBC`) |
| [CharacteristicQuasiPolynomial.lean](Papers/arxiv_2601_02912/CharacteristicQuasiPolynomial.lean) | Modular complements, $q_0$, $\rho_C$, $d_J$, $\tilde{d}_J$, Theorems 2.3 and 2.4, Corollary 2.5, and `HyperplaneArrangement.charPolyAffine` bridge |
| [ArrangementInvariance.lean](Papers/arxiv_2601_02912/ArrangementInvariance.lean) | Row stacking, reindexing invariance, right unimodular invariance, and rank-basis dimension reduction ($A^\star$, $B^\star$) |
| [DeletionRestriction.lean](Papers/arxiv_2601_02912/DeletionRestriction.lean) | Single-row deletion-restriction recurrences |
| [CoeffComparison.lean](Papers/arxiv_2601_02912/CoeffComparison.lean) | Coefficients $\beta_j, \gamma_j$, equivalence `~`, Eq. (3.5), Theorems 3.6–3.7, and Section 3.1 example (`nonCentral_example_spec`) |
| [CountingComparison.lean](Papers/arxiv_2601_02912/CountingComparison.lean) | Corollaries 3.8–3.9, Chen–Wang Theorem 3.10, Theorem 3.12, and counterexample `unguarded_comparison_counterexample` |
| [GraphIncidence.lean](Papers/arxiv_2601_02912/GraphIncidence.lean) | Signed incidence matrices, total unimodularity, invariant factors $1$, and graphic rank/nullity formulas |
| [GraphColoringFlow.lean](Papers/arxiv_2601_02912/GraphColoringFlow.lean) | Submatrix rank identities, $(\mathbb{Z}_q, w)$-group colorings, and nowhere-zero $(\mathbb{Z}_q, b)$-flows |
| [ColoringApplications.lean](Papers/arxiv_2601_02912/ColoringApplications.lean) | Totally unimodular simplifications and Corollary 4.1 |
| [FlowApplications.lean](Papers/arxiv_2601_02912/FlowApplications.lean) | Corollary 4.2 |
| [GraphWitnesses.lean](Papers/arxiv_2601_02912/GraphWitnesses.lean) | Concrete non-vacuity witnesses on $K_3$ and the 3-edge banana multigraph $\Theta$ |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with scoped
`lake build`,
`lake exe runLinter --no-build`,
`lake exe module-system 'Papers.arxiv_2601_02912'`, and
`lake exe axioms --module 'Papers.arxiv_2601_02912'`.
