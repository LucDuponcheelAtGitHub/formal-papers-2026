# Formalization of `arXiv:2610.11902`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gerhard Schindl, *The differentiation and integration operator on weighted spaces of analytic functions in the weight sequence setting* (`arXiv:2610.11902`).

## Formalization Notes

Formalization notes on Gerhard Schindl, *The differentiation and integration operator on weighted spaces of analytic functions in the weight sequence setting* (`arXiv:2610.11902`, `weightedanalyticdiffintop.tex`):

1. **Section 3.2, Remark `\label{hypercyclthmequrem}` (`weightedanalyticdiffintop.tex`, lines 1141–1144)**:
   - **Note**: The displayed two-sided comparison condition preserving `\eqref{hypercyclthmequ}` ($\liminf_{p \to \infty} M_p / p! = 0$) is printed as $\exists\, C \ge 1\ \forall\, p \in \mathbb{N}: C^{-1} M_p \le N_p \le C N_p$ (citing `\eqref{equ14}`), with a typographical misprint $C N_p$ in place of $C M_p$ on the right-hand side. Taken literally, $N_p \le C N_p$ holds automatically for every positive sequence and $C \ge 1$, so the printed condition does not preserve `\eqref{hypercyclthmequ}`: for the strongly log-convex weight sequences $M_p = 2^{-p} p!$ and $N_p = p!$ (`gevreySeq 1`) with $C = 1$, differentiation $D$ is continuous on both $H^0_{v_M}(\mathbb{C})$ and $H^0_{v_N}(\mathbb{C})$, $1^{-1} M_p \le N_p \le 1 \cdot N_p$ holds for all $p \in \mathbb{N}$, and $\liminf_{p \to \infty} M_p / p! = 0$, whereas $\liminf_{p \to \infty} N_p / p! = 1 \ne 0$.
   - **Formalized repair and counterexample**: `Papers.arxiv_2610_11902.liminf_factorialDiv_eq_zero_iff_of_const_bounds` in `Papers/arxiv_2610_11902/EntireHypercycl.lean` proves invariance under the intended two-sided bound $\exists\, C \ge 1\ \forall\, p \in \mathbb{N}: C^{-1} M_p \le N_p \le C M_p$, and `Papers.arxiv_2610_11902.counterexample_hypercyclthmequrem_literal` verifies the literal counterexample on $M_p = 2^{-p} p!$ and $N_p = p!$.

## Source & Attribution

- **Title**: *The differentiation and integration operator on weighted spaces of analytic functions in the weight sequence setting*
- **Author(s)**: Gerhard Schindl
- **Copyright**: Copyright © 2026 Gerhard Schindl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.11902 (`arXiv:2610.11902v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and counterexample constructions in `weightedanalyticdiffintop.tex` are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses.

All paper-specific declarations reside inside `namespace Papers.arxiv_2610_11902` and are stated on shared complex-analysis, functional-analysis, and linear-dynamics carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- `PaperLib.Analysis.Complex.WeightedAnalytic.WeightSeq` — weight sequences (`IsWeightSeq`, `IsLogConvexSeq`, `IsLogConvexWeightSeq`, `IsLCWeightSeq`, `HasModerateGrowth`), growth relations (`SeqPreceq`, `SeqEquiv`, `SeqTriangle`), Gevrey sequences (`gevreySeq`), associated weight functions (`assocFun`), and sequence-induced weights (`seqWeight`, `seqDiskWeight`).
- `PaperLib.Analysis.Complex.WeightedAnalytic.EntireSpace` — radial entire weights (`IsEntireWeight`, `IsNormalizedEntireWeight`, `IsLogConvexEntireWeight`) and the weighted Banach spaces $H^\infty_v(\mathbb{C})$ (`WeightedEntireInfty`) and $H^0_v(\mathbb{C})$ (`WeightedEntireZero`).
- `PaperLib.Analysis.Complex.WeightedAnalytic.DiskSpace` — radial unit-disk weights (`IsDiskWeight`, `IsNormalizedDiskWeight`, `IsLogConvexDiskWeight`) and the weighted Banach spaces $H^\infty_w(\mathbb{D})$ (`WeightedDiskInfty`) and $H^0_w(\mathbb{D})$ (`WeightedDiskZero`).
- `PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity` — hypercyclicity (`Dynamics.IsHypercyclic`) and the Kitai–Gethner–Shapiro criterion (`Dynamics.isHypercyclic_of_dense_tendsto_zero`).
- `TauCeti.Analysis.Complex.Conformal.Montel.Basic` and `TauCeti.Analysis.Normed.Operator.Compact.Basic` — Montel's theorem and compact linear operators.

## Module Map

The top-level entry point `Papers/arxiv_2610_11902.lean` re-exports fourteen modules under `Papers/arxiv_2610_11902/`:

| Module | Paper Coverage | Main Formalized Content |
|:--- |:--- |:--- |
| `WeightSeqBasics.lean` | §2.1–2.2 (`\label{defweightsequ}`, `\eqref{quotientrootcompprop}`, `\eqref{quotientrootcomppropgen}`, `\eqref{stronglc}`, `\eqref{stirling}`) | Monotonicity of $M_p^{1/p}$, strong logarithmic convexity (`IsStronglyLogConvexSeq`), moderate growth characterizations, sequence scaling, Gevrey sequences, and Stirling bounds and asymptotics. |
| `AssocFunTheory.lean` | §2.2 (`\label{lemma1}`, `\eqref{assointrepr}`) | Dilation identities, rapid decay $\log t / \omega_M(t) \to 0$, right derivatives of $\omega_M$, $(v_M)^{-1}$, and $v_{M,\mathbb{D}}$, integral representation of $\omega_M$, and the 5-way equivalence for $M \approx G^1$. |
| `WeightEssential.lean` | §2.3–2.5 | Essential entire weights, associated weight sequence $M^v_p = \sup_{t \ge 0} t^p v(t)$, monomial norm identities, Komatsu inversion $M^{v_M}_p = M_p$, and weight dilations/powers. |
| `ConvexNorm.lean` | §2.3–2.4 | Normalization of entire and unit-disk weights on $[0, 1]$ / $[0, t_0]$, admissible weights, log-convex entire weight normalization, and convexification near `0`. |
| `DiskBridges.lean` | §2.3–2.6 | Essentiality and log-convexity of $v_{M,\mathbb{D}}$, disk monomial norms, and 4-way continuous-inclusion / set-inclusion equivalences for $H^\infty_{v_{M,\mathbb{D}}}(\mathbb{D})$ and $H^0_{v_{M,\mathbb{D}}}(\mathbb{D})$. |
| `WeightBridgeMu.lean` | §2.4–2.5 (`\eqref{assocsequnormrelation}`, `\eqref{omegavequiv}`) | Normalization invariance of $M^v$, compact-support root bound characterization, critical points, Legendre–Fenchel two-sided bounds between $v$ and $v_{M^v}$, right derivatives of log-convex entire weights, and 4-way / 6-way equivalences for $M^v \approx G^1$. |
| `EntireOperatorsA.lean` | §3.1 | Complex path-integral primitive `entirePrimitive`, operator predicates for differentiation $D$ and integration $J$, Montel tail-bound compactness lemma, and 6-way continuity / compactness characterizations of $D$ on $H^\infty_{v_M}(\mathbb{C})$ and $H^0_{v_M}(\mathbb{C})$. |
| `EntireOperatorsB.lean` | §3.1 | Differentiation characterizations for general log-convex entire weights, continuity and compactness of integration $J$ (with and without moderate growth), failure of compactness under strong log-convexity, surjectivity of $D$, and joint $D$/$J$ characterizations. |
| `EntireGrowthEx.lean` | §3.1 | Lacunary counterexamples separating sequence equivalence $M \approx N$ from Banach-space inclusion, exponential weights $u_\alpha(t) = e^{-\alpha t}$ with $M^\alpha_p = p^p (e\alpha)^{-p}$ and normalized $u^n_\alpha$, and quotient-plateau propagation bounds. |
| `EntireDynamics.lean` | §3.2 | Periodic-point characterizations (`HasDensePeriodicPoints`, `HasNonzeroPeriodicPoint`) for differentiation $D$ on $H^0_v(\mathbb{C})$ and $H^0_{v_M}(\mathbb{C})$, plus non-hypercyclicity and absence of nonzero periodic points for integration $J$ on $H^0_v(\mathbb{C})$ and $H^\infty_v(\mathbb{C})$. |
| `EntireHypercycl.lean` | §3.2 | Hypercyclicity characterizations $\liminf_{p \to \infty} M_p / p! = 0$ for $D$ on $H^0_u(\mathbb{C})$ and $H^0_{v_M}(\mathbb{C})$, constant-domination invariance, quotient lower bound $\liminf \mu_p / p > 1 \Rightarrow \liminf M_p / p! > 0$, and necessary equivalence $M \approx G^1$ under strong log-convexity. |
| `HypercyclExamples.lean` | §3.2 (`\label{example1}`, `\eqref{hypercyclthmequviol}`) | Strongly log-convex weight sequences with hypercyclic $D$ at arbitrary decay rates, loss of hypercyclicity under $M \mapsto M^c$ ($c > 1$), and strongly oscillating log-convex weight sequences with $\liminf M_p / p! = 0$ and $\sup_p \mu_p / p = +\infty$. |
| `HypercyclCor36.lean` | §3.2 | Auxiliary function $u(t) = \sqrt{t} e^{-t}$, sequence $N_p = (p + 1/2)^{p + 1/2} e^{-(p + 1/2)}$, normalized weight $u^n$, weight-vs-sequence criteria for non-hypercyclicity and hypercyclicity, $\alpha$-threshold separation, and the equivalence of $\liminf_{t \to \infty} \frac{t v_M(t) (1/v_M)'_+(t)}{-\log v_M(t)} > 0$ with moderate growth. |
| `DiskOperators.lean` | §3.3 | Complex star-segment primitive on $\mathbb{D}$, continuity of integration $J : H^\infty_{w_{M,\mathbb{D}}}(\mathbb{D}) \to H^\infty_{v_{M,\mathbb{D}}}(\mathbb{D})$, non-continuity (and non-continuity-with-surjectivity) of differentiation $D : H^\infty_{v_{M,\mathbb{D}}}(\mathbb{D}) \to H^\infty_{w_{M,\mathbb{D}}}(\mathbb{D})$ for every log-convex weight sequence $M$, and dyadic/radial asymptotic limits. |
