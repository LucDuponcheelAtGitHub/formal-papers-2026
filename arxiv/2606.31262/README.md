# Formalization of *Several classes of permutation pentanomials* (`arXiv:2606.31262`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhiguo Ding's paper *"Several classes of permutation pentanomials"* (`arXiv:2606.31262`).

## Formalization Notes

- **Title**: *Several classes of permutation pentanomials*
- **Author**: Zhiguo Ding
- **Source**: https://arxiv.org/abs/2606.31262 (`arXiv:2606.31262v1`)

None.

## Source & Attribution

- **Title**: *Several classes of permutation pentanomials*
- **Author(s)**: Zhiguo Ding
- **Copyright**: Copyright © 2026 Zhiguo Ding (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.31262 (`arXiv:2606.31262`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, theorems, corollaries, and mathematical remarks in `arXiv:2606.31262` are formalized inside `namespace Papers.arxiv_2606_31262` with zero `sorry`s and zero external axioms.

Given a finite field extension $\mathbb{F}_{q^2} / \mathbb{F}_q$ of degree $2$ with $q = p^k$ ($p$ prime, $k > 0$) and powers $Q, R, S$ of $p$, the formalization establishes:

1. **Projective Möbius bijections and Zieve's subgroup criterion**: characterizations of permutation polynomials of the form $X^r B(X^{q-1})$ over $\mathbb{F}_{q^2}$ via $(q+1)$-st roots of unity $\mu_{q+1}$, reciprocal replacement $B(X) \mapsto \pm X^n B(1/X)$, and degree-$1$ rational bijections between $\mu_{q+1}$ and $\mathbb{P}^1(\mathbb{F}_q)$ over both $\overline{\mathbb{F}}_q$ and $\mathbb{F}_{q^2}$.
2. **Eight-term rational and permutation tools**: explicit expansions, non-vanishing on $\mu_{q+1}$, and permutation criteria for $(v X + 1)^{Q+R+S} - v (X + v)^{Q+R+S}$ and $(v X + 1)^{Q+R} (X + v)^S - v (X + v)^{Q+R} (v X + 1)^S$ when $v \in \mathbb{F}_q \cup \mu_{q+1}$ with $v^2 \neq 1$.
3. **Root-of-unity pentanomial classifications**: necessary and sufficient permutation criteria for the pentanomial families $B_1, B_2, B_3$ parameterized by $b = (1 - v^4)/(v^3 - v)$ for a primitive $m$-th root of unity $v \in \mathbb{F}_{q^2}$ ($m \ge 3$), their combined sufficient-condition families, reciprocal invariance, and formal numerator/denominator support bounds.
4. **$\mathbb{F}_q$-linear equivalence and isomorphism classifications**: explicit characterizations of all $\mathbb{F}_q$-linear isomorphisms among $\mathbb{F}_{q^2}$ and $\mathbb{F}_q \times \mathbb{F}_q$, linear equivalence of the $r = Q + R + S$ pentanomial maps to monomial and bivariate power maps, and the resulting alternative proof of the $r = Q + R + S$ permutation classifications.
5. **Small-order specializations ($m \in \{3, 4, 6\}$) and concrete finite-field witnesses**: complete permutation classifications and sufficient conditions for pentanomials ($p \neq 3$, $m \in \{3, 6\}$) and quadrinomials ($p$ odd, $m = 4$) with coefficients in $\{1, -1\}$, exact support cardinalities when $Q, R, S$ are pairwise distinct powers of $p$, and concrete instantiations over $\mathrm{GF}(5^2)$ and $\mathrm{GF}(7^2)$.

## Module Map

- `Papers/arxiv-2606.31262.lean`: top-level umbrella module re-exporting all formalization modules.
- `Papers/arxiv-2606.31262/Background.lean`: Section 2 background on $\mu_{q+1}$, $\mathbb{P}^1(\mathbb{F}_q)$, projective rational evaluation, Zieve's criterion (Lemma 2.2), reciprocal invariance, and Möbius bijections (Lemma 2.3, Lemma 2.4, Proposition 2.5, Corollary 2.6).
- `Papers/arxiv-2606.31262/EightTermTools.lean`: Section 3 rational and permutation tools (Proposition 3.1, Theorem 3.2, Proposition 3.3, Theorem 3.4).
- `Papers/arxiv-2606.31262/PentanomialClassifications.lean`: root-of-unity pentanomial classifications (Theorem 1.1, Theorem 1.2, Theorem 1.3), reciprocal counterparts, and formal numerator/denominator support bounds.
- `Papers/arxiv-2606.31262/LinearEquivalence.lean`: $\mathbb{F}_q$-linear equivalence, $\mathbb{F}_q$-linear isomorphism classifications (Remark 1.13), linear equivalence theorem (Theorem 1.14), and alternative proof for $r = Q + R + S$.
- `Papers/arxiv-2606.31262/SmallOrderCorollaries.lean`: small-order pentanomial and quadrinomial corollaries (Corollary 1.5, Corollary 1.6, Corollary 1.7, Corollary 1.8, Corollary 1.9, Corollary 1.10), pairwise-distinct prime-power support properties, and concrete `GaloisField` instantiations.
- `## Formalization Notes`: source discrepancy log (`None.`).
