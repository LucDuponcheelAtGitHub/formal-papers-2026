# Formalization of *Toeplitz operators on pluriharmonic Fock spaces* (`arXiv:2605.23256`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vladan Jaguzović and Đorđije Vujadinović, *Toeplitz operators on pluriharmonic Fock spaces*, [arXiv:2605.23256](https://arxiv.org/abs/2605.23256) (`Pluriharmonic-Fock-spaces.tex`).

## Source & Attribution

- **Title**: *Toeplitz operators on pluriharmonic Fock spaces*
- **Author(s)**: Vladan Jaguzović, Đorđije Vujadinović
- **Copyright**: Copyright © 2026 Vladan Jaguzović, Đorđije Vujadinović (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.23256 (`arXiv:2605.23256v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2605_23256.SchattenToeplitzConjecture` (`ToeplitzSchattenConjecture.lean`, encoding the open Schatten-class conjecture from `Pluriharmonic-Fock-spaces.tex`, `L102–103`), passed explicitly as `(hconj : SchattenToeplitzConjecture α p n)` in `Papers.arxiv_2605_23256.memSchatten_toeplitzMeasureOp_of_conjecture`.

## Scope & Source Notes

All compiled definitions, lemmas, propositions, theorems, and corollaries in `Pluriharmonic-Fock-spaces.tex` (`L89–618`, excluding commented-out draft text) are formalized inside `namespace Papers.arxiv_2605_23256` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.

- **Open Schatten conjecture (`L102–103`)**: formalized faithfully as the `Prop` predicate `SchattenToeplitzConjecture α p n` (requiring `1 ≤ p` and `IsCarlesonMeasure α 2 n μ`). Its `p = 1` instance (`schattenToeplitzConjecture_one`), necessity direction for all `1 ≤ p` (`memLp_measureReal_ball_forall_of_memSchatten`), and sufficiency for orthogonal-invariant measures (`memSchatten_toeplitzMeasureOp_iff_of_isOrthogonalInvariantMeasure_forall`) are proved directly under standard Lean axioms; the general conditional sufficiency corollary (`memSchatten_toeplitzMeasureOp_of_conjecture`) takes `(hconj : SchattenToeplitzConjecture α p n)` explicitly as a hypothesis.
- **Source discrepancies**: three compiled-source discrepancies (`L252`, `L366–372`, `L561`) are documented with compiling counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Canonical Carriers & Libraries

- Ambient complex Euclidean space: `EuclideanSpace ℂ (Fin n)` with Lebesgue measure `volume` and orthogonal-invariant probability measures `gaussianMeasure α p n` bridged to `Complex.gaussianPiMeasure` (`FockBasis`).
- Holomorphic Fock Hilbert space: `HolomorphicFock α n` isometrically isomorphic to `Complex.MultiBargmannFockSpace (1 / α) n`, reusing `PaperLib.Analysis.FockSpace.OrthogonalBergman` and `PaperLib.Analysis.Harmonic.SubMeanValue`.
- Pluriharmonic decomposition & regularity: `TauCeti.Analysis.Complex.Wirtinger.{Basic,Holomorphic}`, `TauCeti.Analysis.Complex.CauchyIntegralPolydisc`, and `TauCeti.Analysis.Complex.Conformal.NormalFamilies`.
- Operator ideals, trace, and Berezin functional calculus: `TauCeti.Analysis.OperatorIdeal.Family.{Schatten,TraceClass}`, `TauCeti.Analysis.OperatorIdeal.ApproximationNumber.{Compact,Positive,Schmidt}`, `TauCeti.Analysis.InnerProductSpace.BorelCalculus.DiagonalMeasure`, and `PaperLib.Analysis.OperatorIdeal.{NuclearTraceClass,QuasiSchatten,PartialTrace}`.

## Section-to-Module Map

| Source section (`Pluriharmonic-Fock-spaces.tex`) | Lean module | Main formalized content |
| :--- | :--- | :--- |
| §1 (`L89–101`) | `FockBasis.lean`, `FockProjection.lean` | $L_\alpha^p(\mathbb{C}^n)$, `HolomorphicFock`, `fockKernel`, `fockMonomialBasis`, bounded projection `fockProjCLM` (`‖P_{p,α}‖ ≤ 2^n`) |
| §1 (`L102–103`), §3.3 (`L561`) | `ToeplitzSchattenConjecture.lean` | `SchattenToeplitzConjecture`, `p = 1` resolution, conditional corollary, `L561` counterexample, `ℂ²` witnesses |
| §2 (`L107–111`) | `PluriharmonicDecomp.lean`, `PluriharmonicProj.lean`, `PluriharmonicFock.lean` | `IsPluriharmonic`, unique Poincaré splitting `f = g + conj ∘ h`, projection bounds, closed $\mathcal{PH}_\alpha^p$ |
| §2.1 (`L113–131`), §2.4 (`L465–471`) | `PluriharmonicFock.lean` | `PluriharmonicFock`, $M \oplus N$ splitting, `pluriharmonicKernel`, `normPluriharmonicKernel`, ONB sum, weak convergence |
| §2.2 (`L132–165`) | `PointEval.lean` | Arbitrary-ball and global $L_\alpha^p$ point-evaluation estimates (`lm:point-evaluation-on-arbitrary-balls`, `lm:local-point-evaluation-estimate-for-harmonic-functions`) |
| §2.3 (`L203–229`) | `Berezin.lean` | `berezinTransform`, compact operator vanishing, Berezin trace formula (`tm:berezin-transform-trace-formula`) |
| §2.3 (`L230–252`) | `BerezinSchatten.lean` | Schatten–Berezin $L^p$ inclusion (`prop:schatten-class-berezin-transform`), `holoBerezinTransform`, power inequalities (`0 ≤ p ≤ 1` vs. `1 ≤ p`) |
| §2.4 (`L259–372`) | `CarlesonMeasures.lean` | `IsCarlesonMeasure` (`tm:characterization-of-Carleson-measures`), `IsVanishingCarlesonMeasure` (`thm:vanishing-Fock-Carleson-measures`), lattice repairs |
| §3.0–3.2 (`L373–549`) | `ToeplitzBoundedCompact.lean` | $L^\infty$, measure, and $L^p(dA)$ Toeplitz operators; boundedness, compactness, and $S_1$ characterizations |
| §3.3 (`L550–566`) | `ToeplitzSchatten.lean` | `opNorm_toeplitzMeasureOp_symbolMeasure_le`, sharp `tsum_singularValue_rpow_toeplitzSymbol_le`, `memSchatten_toeplitzFunctionOp` (`prop:toeplitz-function-operator-shatten-class`) |
| §3.3 (`L569–583, 599–603`) | `ToeplitzBlockDecomp.lean` | `holoProj`, `antiHoloProj`, `toeplitzHoloBlock`, `toeplitzAntiHoloBlock`, four-block identity, `holoToeplitzMeasureOp`, singular-value reduction |
| §3.3 (`L584–618`) | `ToeplitzSchattenRadial.lean` | Schatten necessity (`memLp_measureReal_ball_of_memSchatten`), vanishing `T_{M,μ} P_N` and radial $S_p$ sufficiency (`memSchatten_toeplitzMeasureOp_iff_of_isOrthogonalInvariantMeasure`) |

## Formalization Notes

### Formalization Errata and Statement Notes (`arXiv:2605.23256`)

This file records the three discrepancies identified between the compiled LaTeX source `Pluriharmonic-Fock-spaces.tex` (`arXiv:2605.23256`, submitted `2026-05-22`) and the verified mathematical statements formalized under standard Lean axioms. All items reference only active compiled text between `\maketitle` and `\end{document}` (excluding `%`-commented draft passages).

---

### 1. Exponent restriction in the positive-operator Berezin inequality (`L252`, Subsection 2.3)

- **Source location**: `Pluriharmonic-Fock-spaces.tex`, Subsection 2.3 (*The Berezin transform of operators*), `L252`.
- **Source statement**:
  > For a positive operator on a Hilbert space, by `\cite[Prop. 1.31]{zhuOperatorTheoryFunction2007}`, we have $\langle T^p x, x \rangle \le \langle T x, x \rangle^p$, for every unit vector $x$. This implies that for a positive operator we have $\widetilde{T^p} \le \widetilde{T}^p$.
- **Discrepancy**: Because $t \mapsto t^p$ on $[0, \infty)$ is concave for $0 \le p \le 1$ and convex for $p \ge 1$, the inequality $\langle T^p x, x \rangle \le \langle T x, x \rangle^p$ (and $\widetilde{T^p}(z) \le \widetilde{T}(z)^p$) requires $0 \le p \le 1$ (indeed `\cite[Prop. 1.31]{zhuOperatorTheoryFunction2007}` treats $0 < p < 1$). For $p \ge 1$, the inequality reverses to $\langle T x, x \rangle^p \le \langle T^p x, x \rangle$ for every unit vector $x$, so strict counterexamples exist for all $p > 1$.
- **Lean counterexample**: `Papers.arxiv_2605_23256.exists_positive_sq_berezinTransform_gt` (`Papers/arxiv_2605_23256/BerezinSchatten.lean`). For any $\alpha > 0$, taking $n = 1$, $p = 2$, the normalized kernel $e = k_{ph,\alpha}(\cdot, (1, 0, \dots)) \in \mathcal{PH}_\alpha^2(\mathbb{C})$, and the positive rank-one orthogonal projection $T = \langle e, \cdot \rangle e$ ($T^2 = T$) yields
  $$(\widetilde{T}(0))^2 = (2 e^{1/\alpha} - 1)^{-2} < (2 e^{1/\alpha} - 1)^{-1} = \widetilde{T^2}(0).$$
- **Repaired statements** (`Papers/arxiv_2605_23256/BerezinSchatten.lean`):
  - `re_inner_rpow_le_rpow_re_inner` and `re_berezinTransform_rpow_le`: proved for `0 ≤ p` and `p ≤ 1`.
  - `rpow_re_inner_le_re_inner_rpow` and `rpow_re_berezinTransform_le`: proved the reversed inequality `((berezinTransform α n T z).re) ^ p ≤ (berezinTransform α n (T ^ p) z).re` for `1 ≤ p`.

---

### 2. Lattice covering radius in the $p$-Carleson lattice corollary (`L366–372`, Subsection 2.4)

- **Source location**: `Pluriharmonic-Fock-spaces.tex`, Subsection 2.4 (*$p$-Carleson measures*), Corollary (`L366–372`).
- **Source statement**: For a positive Borel measure $\mu$ on $\mathbb{C}^n$, $r > 0$, and $\{z_k\}$ enumerating $r\mathbb{Z}^{2n}$, item (1) states that $\mu$ is $p$-Carleson iff $\{\mu(B(z_k, r))\} \in \ell^\infty$, and item (2) states that $\mu$ is vanishing $p$-Carleson iff $\{\mu(B(z_k, r))\} \in c_0$.
- **Discrepancy**: In real dimension $2n$, the closed cubes of side length $r$ centered at $r\mathbb{Z}^{2n}$ have circumradius $\frac{r\sqrt{2n}}{2}$. Whenever $n \ge 2$, $\frac{\sqrt{2n}}{2} \ge 1$, so the open balls $\{B(z_k, r)\}_{z_k \in r\mathbb{Z}^{2n}}$ fail to cover $\mathbb{C}^n$ (missing all half-integer points $r(\frac{1}{2} + \frac{i}{2}, \dots, \frac{1}{2} + \frac{i}{2}) + r\mathbb{Z}^{2n}$). Hence an unbounded discrete measure supported on those uncovered points vanishes on every $B(z_k, r)$ while failing to be $p$-Carleson (and vanishing $p$-Carleson).
- **Lean counterexample**: `Papers.arxiv_2605_23256.exists_locallyFinite_lattice_zero_not_carleson_dim2` (`Papers/arxiv_2605_23256/CarlesonMeasures.lean`). For any $\alpha > 0$ and $p \ge 1$, taking $n = 2$, $r = 1$, and the locally finite positive Borel measure $\mu = \sum_{m \in \mathbb{N}} (m + 1)\,\delta_{a_m}$ at $a_m = (m + \tfrac{1}{2} + \tfrac{i}{2},\, \tfrac{1}{2} + \tfrac{i}{2}) \in \mathbb{C}^2$ satisfies $\mu(B(z_k, 1)) = 0$ for all $z_k \in \mathbb{Z}^4$ yet is neither $p$-Carleson nor vanishing $p$-Carleson.
- **Repaired statements** (`Papers/arxiv_2605_23256/CarlesonMeasures.lean`):
  - `isCarlesonMeasure_iff_lattice_dim_le_one` and `isVanishingCarlesonMeasure_iff_lattice_dim_le_one`: hold for the lattice $r\mathbb{Z}^{2n}$ with radius $r$ when $n \le 1$.
  - `isCarlesonMeasure_iff_lattice_of_lt_div_sqrt` and `isVanishingCarlesonMeasure_iff_lattice_of_lt_div_sqrt` (plus `*_of_step_lt` variants): hold for arbitrary $n > 0$ and any lattice $\delta\mathbb{Z}^{2n}$ with step size $0 < \delta < 2r / \sqrt{2n}$ (ensuring $\{B(z_k, r)\}$ covers $\mathbb{C}^n$).

---

### 3. Missing $(\alpha\pi)^{n(p - 1)}$ normalization factor in the $L^p$ Schatten bound (`L561`, Subsection 3.3)

- **Source location**: `Pluriharmonic-Fock-spaces.tex`, Subsection 3.3 (*Schatten class*), proof of Proposition `prop:toeplitz-function-operator-shatten-class` (`L561`).
- **Source statement**:
  > Following the same idea from `\cite[Prop. 7.11]{zhuOperatorTheoryFunction2007}`, we obtain that
  > $$\sum_{n=1}^\infty |\lambda_n|^p \le \int_{\mathbb{C}^n} |\varphi(z)|^p K_{ph,\alpha}(z,z) e^{-\frac{|z|^2}{\alpha}}\,\frac{dA(z)}{(\alpha\pi)^n} \le \frac{2}{(\alpha\pi)^n}\int_{\mathbb{C}^n}|\varphi(z)|^p\,dA(z).$$
- **Discrepancy**: While the Proposition itself (`L550–552`: $p \ge 1$ and $\varphi \in L^p(\mathbb{C}^n, dA) \implies T_\varphi \in S_p$) is true, the intermediate estimate at `L561` omits the factor $(\alpha\pi)^{n(p - 1)}$ when $p > 1$. Because $\langle T_\varphi e_m, e_m \rangle = \int \varphi(w) |e_m(w)|^2 e^{-\|w\|^2/\alpha}\,dA(w)$ whereas $d\nu_m(w) = (\alpha\pi)^{-n} |e_m(w)|^2 e^{-\|w\|^2/\alpha}\,dA(w)$ is the normalized probability measure (`\|e_m\|_{2,\alpha} = 1`), applying Jensen's inequality with exponent $p$ against $d\nu_m$ introduces $(\alpha\pi)^{np}$, giving a net constant of $2(\alpha\pi)^{n(p-1)}$ instead of $\frac{2}{(\alpha\pi)^n}$.
- **Lean counterexample**: `Papers.arxiv_2605_23256.exists_compactSupport_toeplitzSymbol_tsum_singularValue_gt` (`Papers/arxiv_2605_23256/ToeplitzSchattenConjecture.lean`). For $n = 1$, $\alpha = 10$, $p = 2$, and the compactly supported nonnegative radial symbol $\psi = \mathbf{1}_{B(0, 1)} \in L^2(\mathbb{C}, dA)$,
  $$\frac{2}{(10\pi)^1}\int_{\mathbb{C}} \psi^2\,dA = \frac{1}{5} < \left(\frac{9}{10}\pi\right)^2 \le a_0(T_\psi)^2 \le \sum_{m=0}^\infty a_m(T_\psi)^2.$$
- **Repaired statements** (`Papers/arxiv_2605_23256/ToeplitzSchatten.lean`):
  - `schattenQuasiGauge_rpow_toeplitzSymbol_le` and `tsum_singularValue_rpow_toeplitzSymbol_le`: prove the sharp bound $\sum_{m=0}^\infty a_m(T_\psi)^p \le 2 ((\alpha\pi)^n)^{p-1} \int_{\mathbb{C}^n} \psi(w)^p\,dA(w)$ for all $1 \le p$ and nonnegative $\psi \in L^p(\mathbb{C}^n, dA)$.
  - `memSchatten_toeplitzFunctionOp`: proves `T_\varphi \in S_p` for all $1 \le p$ and complex symbols $\varphi \in L^p(\mathbb{C}^n, dA)$.
