# The Circle as a Topological Fractal (`arXiv:2609.21611v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Benjamin Vejnar, *The circle as a topological fractal* (`arXiv:2609.21611v1`, `arXiv math.GN (2026)`).

## Mathematical Overview

A compact metrizable space $X$ is a *topological fractal* if it is covered by the images of a finite nonempty family $\mathcal{F}$ of continuous self-maps of $X$ that is *topologically contractive* with respect to every compatible metric $d$ on $X$: for every $\varepsilon > 0$ there exists $n \ge 1$ such that $\mathrm{diam}_d(w(X)) < \varepsilon$ for every $n$-fold composition $w \in \mathcal{F}^n$. The least cardinality of such a witnessing family is the *witnessing number* $\mathrm{wn}(X)$.

This formalization establishes the complete results of the paper under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- **Scale-dependent two-map approximation (Proposition 2.1, Remark 2.2)**: For every $\varepsilon > 0$ there exist continuous maps $f, g : \mathbb{T} \to \mathbb{T}$ with $g = f + \tfrac{1}{2} \pmod{1}$, $f(\mathbb{T}) \cup g(\mathbb{T}) = \mathbb{T}$, and an integer $N \ge 1$ such that every $N$-fold composition $w \in \{f, g\}^N$ has image of intrinsic diameter less than $\varepsilon$. However, for any fixed $L \ge 3$, the closed subarc $E_L = [\tfrac{1}{2}, \tfrac{1}{2} + \tfrac{1}{L}]$ satisfies $g_L(E_L) = E_L$, so no fixed pair $\{f_L, g_L\}$ is topologically contractive.
- **Common nonexpanding remetrization (Lemma 3.1)**: For any nonempty compact metric space $(X, d)$ and finite topologically contractive family $\mathcal{F}$ of continuous self-maps, $\rho(x, y) = \sup_{w \in W} d(w(x), w(y))$ is a compatible metric under which every map in $\mathcal{F}$ is $1$-Lipschitz.
- **Covering numbers and bounded-loss estimate (Lemmas 4.1–4.4, Lemma 5.1)**: On a metric circle $(S, \rho)$, the minimal connected $\varepsilon$-cover cardinality $N_\varepsilon(K)$ is subadditive over finite unions, monotone under $1$-Lipschitz maps, satisfies $\sum_{I \in \mathcal{P}} N_\varepsilon(I) \le N_\varepsilon(\bigcup \mathcal{P}) + 2|\mathcal{P}|$ for finite arc partitions $\mathcal{P}$ with connected union, satisfies $\rho(a, b) \le \varepsilon N_\varepsilon(L)$ for closed arcs $L$ with endpoints $a, b$, and satisfies $0 \le N_\varepsilon(J) - N_\varepsilon(f(J)) \le 12$ whenever $f(S) \cup g(S) = S$ are proper nondegenerate arcs and $\mathrm{int}_S(J)$ avoids the preimage pair $\{u, v\}$ of the endpoints of $f(S)$.
- **Main theorem and witnessing number (Theorem 1.2, Corollary 1.3)**: No pair of continuous self-maps $f, g : S \to S$ with $f(S) \cup g(S) = S$ on a space $S$ homeomorphic to the circle is topologically contractive, and consequently $\mathrm{wn}(S) = 3$.

## Scope & Open Conjectures

All formalizable statements in `main.tex` (Sections 1–6) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Hata's open conjecture (Conjecture 1.1, stating that every Peano continuum is a topological fractal) is defined as the canonical predicate `Dynamics.HataConjecture` in `PaperLib.Dynamics.IteratedFunctionSystem.TopologicalFractal`, while Section 7 (Question 7.1) records the open question of determining $\mathrm{wn}(S^n)$ for $n \ge 2$.

## Formalization Notes

- Every theorem in this package is proved using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- In `coveringNumber`, the fallback branch `0` is unreachable under the public theorems' `[CompactSpace S]`, `e : S ≃ₜ Circle`, and `0 < ε` hypotheses.
- In `sum_coveringNumber_le_of_isClosedArc_partition` (Lemma 4.3), the connectedness hypothesis `_hconn : IsConnected (⋃ I ∈ P, I)` is retained for 1:1 statement parity with the paper, though the proof (as in the paper) does not require it.

## Module Map

- [`Papers/arxiv_2609_21611/TwoMapApprox.lean`](Papers/arxiv_2609_21611/TwoMapApprox.lean): intrinsic metric on `UnitAddCircle` (Section 2), piecewise-linear circle maps $f_L, g_L$, scale-dependent two-map approximation (Proposition 2.1), invariant subarc $E_L$ (Remark 2.2), and an explicit $(2/3)$-Lipschitz three-map covering system on `UnitAddCircle`.
- [`Papers/arxiv_2609_21611/MetricAndCovering.lean`](Papers/arxiv_2609_21611/MetricAndCovering.lean): maximal word diameter $D_n(d, \mathcal{F})$ (Section 3), open-cover equivalence (Section 1), Hata's explicit supremum nonexpanding metric $\rho(x, y) = \sup_{w \in W} d(w(x), w(y))$ (Lemma 3.1), closed arcs and subcontinuum trichotomy on circles, and covering numbers $N_\varepsilon(K)$ (Lemmas 4.1, 4.2, 4.4).
- [`Papers/arxiv_2609_21611/ArcCutLemma.lean`](Papers/arxiv_2609_21611/ArcCutLemma.lean): order-theoretic overlap bound for optimal closed $\varepsilon$-covers and the arc-partition covering-number inequality (Lemma 4.3).
- [`Papers/arxiv_2609_21611/BoundedLoss.lean`](Papers/arxiv_2609_21611/BoundedLoss.lean): four-arc decomposition and the bounded-loss estimate $0 \le N_\varepsilon(J) - N_\varepsilon(f(J)) \le 12$ (Lemma 5.1).
- [`Papers/arxiv_2609_21611/MainTheorem.lean`](Papers/arxiv_2609_21611/MainTheorem.lean): main nonexistence theorem (Theorem 1.2) and exact witnessing number $\mathrm{wn}(S) = 3$ (Corollary 1.3).
- [`PaperLib/Dynamics/IteratedFunctionSystem/TopologicalFractal.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/IteratedFunctionSystem/TopologicalFractal.lean): reusable definitions and theory of Peano continua, topologically contractive families, topological fractals, witnessing numbers, `Dynamics.HataConjecture`, and Hata's common nonexpanding remetrization.

## Source & Attribution

- **Title**: *The circle as a topological fractal*
- **Author(s)**: Benjamin Vejnar
- **Copyright**: Copyright © 2026 Benjamin Vejnar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.21611 (`arXiv:2609.21611v1`); arXiv math.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
