# Small complete 3-term progression free sets in cyclic groups and vector spaces (`arXiv:2606.30186`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Small complete 3-term progression free sets in cyclic groups and vector spaces*
- **Author(s)**: Bence Csajbók, Zoltán Lóránt Nagy
- **Copyright**: Copyright © 2026 Bence Csajbók, Zoltán Lóránt Nagy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.30186 (`arXiv:2606.30186v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the compiled source (`june_29.tex`) of Csajbók and Nagy (`arXiv:2606.30186`) in Lean 4 inside `namespace Papers.arxiv_2606_30186`. Every main theorem, structural proposition, lemma, corollary, and upper-bound certificate needed for Theorems 1.2 and 1.3 is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero conditional conjecture hypotheses.

For the Section 2.1 / Appendix A computational table ($1 \le m \le 80$):
- Every explicit $A_m$ ($1 \le m \le 80$) and $B_m$ ($1 \le m \le 80$, $m \notin \{2, 5, 6, 8, 17, 18, 19, 20\}$) certificate is verified in Lean, including $|A_m| < 2\sqrt{m}$ for all $1 \le m \le 80$.
- Non-existence $a_{(2,-1)}(\mathbb{Z}_m) = \infty$ for $m \in \{2, 5, 6, 8, 17, 18, 19, 20\}$ is proved exhaustively.
- Exact minimality is proved for $a(3\text{-}\mathrm{AP}, \mathbb{Z}_m)$ on $1 \le m \le 20$ and for $a_{(2,-1)}(\mathbb{Z}_m)$ on $1 \le m \le 20$, the $8$ impossible moduli, and all $30$ counting-bound tight moduli $\{1, 3, 4, 7, 10\text{--}16, 21, 26, 28, 50\text{--}64, 73\}$. Exact minimality of $f(m)$ for $21 \le m \le 80$ and of $g(m)$ at the remaining $41$ non-tight moduli in $22 \le m \le 80$ is not proved (Theorem 1.2 uses only the verified $< 2\sqrt{m}$ upper-bound certificates).

Weil's bound for polynomial character sums of the quadratic character over odd-characteristic finite fields (Lidl and Niederreiter, *Finite Fields*, 1997, Theorem 5.41), used in the subfield quadratic graph construction, is proved under standard Lean axioms in `PaperLib/NumberTheory/ExponentialSum/QuadraticCharSum.lean` from the Hasse–Weil theorem for algebraic function fields and Kummer superelliptic genus theory.

## Module Overview

- `Papers/arxiv_2606_30186/Defs.lean`: Core progression-avoidance and saturation predicates (`DistinctThreeAPFree`, `CompleteThreeAPFree`, `twoSubSet`, `IsTwoMinusOneAvoiding`, `CompleteTwoMinusOneAvoiding`), minimum cardinality invariants `minCompleteThreeAPFreeCard` ($a(3\text{-}\mathrm{AP}, G)$) and `minCompleteTwoMinusOneCard` ($a_{(2,-1)}(G)$), the $(2,-1)$-avoiding counting lower bound $|G| \le |A|^2$, Proposition 2.1, and additive isomorphism invariance.
- `Papers/arxiv_2606_30186/SmallModuli.lean`: Sound `Nat`-bitmask verification of all $80$ complete $3$-AP-free upper-bound certificates $A_m \subseteq \mathbb{Z}_m$ ($|A_m| < 2\sqrt{m}$) and all $72$ complete $(2,-1)$-avoiding certificates $B_m \subseteq \mathbb{Z}_m$ ($1 \le m \le 80$) from Section 2.1 and Appendix A, exhaustive proof that $a_{(2,-1)}(\mathbb{Z}_m) = \infty$ for $m \in \{2, 5, 6, 8, 17, 18, 19, 20\}$, and proved minimality for $1 \le m \le 20$ and the $30$ counting-bound tight moduli.
- `Papers/arxiv_2606_30186/Cyclic.lean`: $R$-complete integer blocks, injective modular reduction to $\mathbb{Z}_m$, flexible binary subset-sum blocks, Theorem 3.6 for $m \ge 81$, and Theorem 1.2: $a(3\text{-}\mathrm{AP}, \mathbb{Z}_m) < 2\sqrt{m}$ for every $m \ge 1$ and $a_{(2,-1)}(\mathbb{Z}_m) < 2\sqrt{m}$ for every $m \ge 81$.
- `Papers/arxiv_2606_30186/QuadraticGraph.lean`: Endpoint-midpoint complete $3$-AP-free sets, the Cartesian product saturation lemma, the quadratic graph criterion, and the subfield quadratic graph construction producing endpoint-midpoint complete subsets of $\mathbb{F}_p^{k(2L+1)}$ of size $p^{k(L+1)}$.
- `Papers/arxiv_2606_30186/VectorSpace.lean`: Odd-order counting lower bound for complete $3$-AP-free sets, inductive dimension-padding construction, and Theorem 1.3 / Theorem 4.5: for every odd prime $p$ and $\varepsilon > 0$, $a(3\text{-}\mathrm{AP}, \mathbb{F}_p^n) \le C_{p,\varepsilon}\, n^{1+\varepsilon}\, p^{n/2}$ for all $n \ge 1$, together with the two-sided asymptotic $a(3\text{-}\mathrm{AP}, \mathbb{F}_p^n) = p^{n/2 + o(n)}$.
- `Papers/arxiv_2606_30186.lean`: Top-level umbrella module re-exporting all five paper modules.

## Related formalizations

- [https://github.com/0thernes/erdos-142-ten-frontiers](https://github.com/0thernes/erdos-142-ten-frontiers) — Independent Lean 4 formalization (Four 2026 Additive Combinatorics Theorems in Zero-Mathlib Lean 4: Sabatini Class-2 Baer Transfer, Csajbók–Nagy Cyclic 3-AP Saturation, Karingula–Lovett 4-AP Slice Rank, and Elsholtz–Roth Discrete Block Induction) of arXiv:2606.30186.
