# The Monoid of Orientation-preserving Mappings on a Chain (`arXiv:2611.20987v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of P. M. Catarino and P. M. Higgins, *The Monoid of Orientation-preserving Mappings on a Chain* (`arXiv:2611.20987v1`).

## Formalization Notes

1. **Section 4, proof of Lemma 4.11, first paragraph (`arXiv:2611.20987v1`, `main.tex`, lines 907–912) — proof-step discrepancy (statement itself holds)**:
   - **What the source asserts**: In the case where a single functional-digraph component $C$ of $\alpha \in \mathrm{OP}_n$ equals the whole chain $X$ and $x \in \mathrm{F}(\alpha)$ is its fixed point, the proof sets $i = x$ and $j = x - 1$ (so $C = [x, x - 1]$) and asserts that $\alpha$ is order-preserving with respect to $\le_{x-1}$ (the shifted order whose minimum element is $x$).
   - **Note**: The statement of Lemma 4.11 itself (`∃ i j, C = [i, j]` with $\alpha|_C$ order-preserving with respect to $\le_{i-1}$) is true, and is formalized unconditionally as `Papers.arxiv_2611_20987.funcComponent_mapsTo_and_monotone_shifted` in [`CoreOP.lean`](Papers/arxiv_2611_20987/CoreOP.lean). However, the specific choice $i = x$ in the single-component case $C = X$ does not generally make $\alpha$ monotone with respect to the order having $x$ as minimum: when $b\alpha = x$ fails only at an intermediate value, one can have $a < b$ in the shifted order with $x$ as minimum while $a\alpha > x = b\alpha$. Instead, since $\alpha \in \mathrm{OP}_n$ has a fixed point (or lies in $U = \bigcup_{k=0}^{n-1} O_n^k$), there exists *some* cutpoint $i \in X$ with $C = [i, i - 1]$ and $\alpha$ order-preserving under the corresponding shifted order (equivalently $\alpha \in O_n^k$), though $i$ need not equal the fixed point $x$.
   - **Lean counterexample**: In [`CoreOP.lean`](Papers/arxiv_2611_20987/CoreOP.lean), `Papers.arxiv_2611_20987.fin3ProofStepCounterexample` defines $\alpha = (0, 2, 0)$ in $\mathrm{OP}_3$ (in $0$-based `Fin 3`, corresponding to $(1, 3, 1) \in \mathrm{OP}_3$ in $1$-based notation), and `Papers.arxiv_2611_20987.fin3ProofStepCounterexample_spec` verifies all standing and local assumptions together with the failure of monotonicity for `shiftedLinearOrder 0` (the shifted order on `Fin 3` with fixed point `0` as minimum):
     - $\alpha \in \mathrm{OP}_3$,
     - `0` is a fixed point of $\alpha$ (`α(0) = 0`),
     - the functional digraph of $\alpha$ has a single component $C = \mathrm{Set.univ}$ (since `α(1) = 2` and `α(2) = 0`),
     - yet `1 ≤ 2` in `shiftedLinearOrder 0`, while `α(1) = 2 > 0 = α(2)` in `shiftedLinearOrder 0`.
     Here Lemma 4.11 holds with cutpoint `i = 1` (`j = 0`, `C = [1, 0]`, and $\alpha$ monotone for `shiftedLinearOrder 1`, since `1 ≤₁ 2 ≤₁ 0` maps to `2 ≤₁ 0 ≤₁ 0`).

## Source & Attribution

- **Title**: The Monoid of Orientation-preserving Mappings on a Chain
- **Authors**: Paul M. Catarino and Peter M. Higgins
- **Source**: [`https://arxiv.org/abs/2611.20987`](https://arxiv.org/abs/2611.20987) (`arXiv:2611.20987v1`, originally published in *Semigroup Forum* **58** (1999), 190–206; received May 13, 1996; communicated by John M. Howie)
- **Copyright**: Copyright © 1999, 2026 Paul M. Catarino and Peter M. Higgins (retained under the Creative Commons Attribution 4.0 International license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) (legal code: [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is and without warranties of any kind, to the extent permitted under Section 5 of the CC BY 4.0 license ([`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2611.20987/`, the umbrella module `Papers/arxiv-2611.20987.lean`, and this documentation (`README.md`) constitute an AI-generated Lean 4 formalization adapted from `arXiv:2611.20987v1` (note also the source preprint's own note that minor typographical corrections were made relative to the 1999 journal article). No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope

- **Coverage**: All definitions, lemmas, propositions, theorems, corollaries, and illustrative counterexamples across Sections 1–5 of `arXiv:2611.20987v1` (`main.tex`, lines 1–1315) are formalized on canonical finite transformation monoids `(Function.End (Fin n))ᵐᵒᵖ` (modelling the paper's right-composition convention) and finite `Set`/`Submonoid`/`Subsemigroup` types.
- **Formalization notes**: One proof-step discrepancy in Section 4 (`arXiv:2611.20987v1`, `main.tex` lines 907–912) is documented in `## Formalization Notes` with a compiling Lean counterexample (`Papers.arxiv_2611_20987.fin3ProofStepCounterexample`); the corresponding statement itself holds and is proved unconditionally via `Papers.arxiv_2611_20987.funcComponent_mapsTo_and_monotone_shifted`.

## Section-to-Module Mapping

| Paper section | Topic & main results | Lean module |
|:--- |:--- |:--- |
| Section 1 (`lines 65–212`) & Section 2 intervals | Cyclic / anti-cyclic sequences, reversal, monotone rotations, shifted orders $\le_k$, clockwise intervals $[i, j]$, cyclic convexity | [`CyclicSeq.lean`](Papers/arxiv_2611_20987/CyclicSeq.lean) |
| Section 2 ($O_n$), Lemma 2.9(i), Lemma 4.6 | Monoid $O_n$, regularity, fixed-point property, $|O_n| = \binom{2n-1}{n-1}$, $|E(O_n)| = F_{2n}$, Howie's idempotent generation $\langle E(O_n) \rangle = O_n$ | [`OrderPreserving.lean`](Papers/arxiv_2611_20987/OrderPreserving.lean) |
| Section 2 (`lines 215–384`, `477–516`) | Orientation-preserving monoid $\mathrm{OP}_n$, triple orientation, $\mathrm{OP}_n = Z_n \cdot O_n$ unique factorization, $|\mathrm{OP}_n|$, kernel-class convexity, $O_n \cdot Z_n$, $(O_n \cdot Z_n)^2 = \mathrm{OP}_n$ | [`MonoidOP.lean`](Papers/arxiv_2611_20987/MonoidOP.lean) |
| Section 2 (`lines 419–475`, Lemma 2.9(ii), Thm. 2.10) | Enumeration of idempotents $|E(\mathrm{OP}_n)| = n + \sum_{k=1}^{n-1} k^2 F_{2(n-k)} = F_{2n-1} + F_{2n+1} - (n^2 - n + 2)$ | [`IdempotentsOP.lean`](Papers/arxiv_2611_20987/IdempotentsOP.lean) |
| Section 3 (`lines 518–613`) | Regularity of $\mathrm{OP}_n$, Green's relations $\mathcal{L}$, $\mathcal{R}$, $\mathcal{H}$, $\mathcal{D} = \mathcal{J}$, $\mathcal{L}$/$\mathcal{R}$ comparison with $O_n$, rank-$t$ $(K, R, i)$ bijection | [`GreenOP.lean`](Papers/arxiv_2611_20987/GreenOP.lean) |
| Section 3 (`lines 615–690`) | $\mathcal{D}$-classes, rank-sum recovery of $|\mathrm{OP}_n|$, cyclicity of maximal subgroups and all subgroups of $\mathrm{OP}_n$ | [`SubgroupsOP.lean`](Papers/arxiv_2611_20987/SubgroupsOP.lean) |
| Section 4 (`lines 693–833`) | Conjugate submonoids $O_n^k = a^{-k} O_n a^k$, $\mathcal{R}$/$\mathcal{L}$ idempotent counts, semigroup inverse counts $|V(a^m f)|$, union $U = \bigcup_{k=0}^{n-1} O_n^k$ | [`ConjugateSubsemigroups.lean`](Papers/arxiv_2611_20987/ConjugateSubsemigroups.lean) |
| Section 4 (`lines 835–1074`) | Functional digraph cycles & components, $U = \{\alpha \in \mathrm{OP}_n : \mathrm{Fix}(\alpha) \ne \emptyset\}$, core $\langle E(\mathrm{OP}_n) \rangle = \langle U \rangle = (\mathrm{OP}_n \setminus Z_n) \cup \{1\}$ | [`CoreOP.lean`](Papers/arxiv_2611_20987/CoreOP.lean) |
| Section 5 (`lines 1076–1249`) | Orientation-reversing mappings $\mathrm{OR}_n$, regular monoid $P_n = \mathrm{OP}_n \cup \mathrm{OR}_n$, $|P_n|$, $P_n = T_n$ iff $n \le 3$, Green's relations and dihedral maximal subgroups $D_t$ ($t \ge 3$) | [`OrientationReversing.lean`](Papers/arxiv_2611_20987/OrientationReversing.lean) |
| Umbrella | Re-exports all 9 modules | [`../arxiv-2611.20987.lean`](Papers/arxiv_2611_20987/) |
