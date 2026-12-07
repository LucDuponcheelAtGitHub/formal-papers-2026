# Formalization of `arXiv:2603.15813v1`: *A Note About Jordan's Bound on the Size of Finite Linear Groups*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A note about Jordan's bound on the size of finite linear groups*
- **Author(s)**: Peter Müller
- **Copyright**: Copyright © 2026 Peter Müller (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2603.15813 (`arXiv:2603.15813v1`, submitted 2026-03-16; arXiv `math.GR`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2603_15813.lean` and `Papers/arxiv_2603_15813/*.lean`) together with `README.md` are an AI-generated mathematical formalization adapted from the source preprint by translating and formalizing its mathematical definitions, constructions, lemmas, and theorems in Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope & Foundations

This directory formalizes the mathematical results of `arXiv:2603.15813v1` in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses:

- **Section 1 — Scalar root-of-unity subgroups and $\mathrm{Sym}(n + 1)$ lower bound**:
  - Construction of the finite subgroup $\{\zeta I_n \mid \zeta \in \mathbb{C},\, \zeta^m = 1\} \le \mathrm{GL}_n(\mathbb{C})$ of order $m$ for every $m \ge 1$ and $n \ge 1$, demonstrating that finite subgroups of $\mathrm{GL}_n(\mathbb{C})$ have unbounded order for fixed $n$.
  - Proof that $\mathrm{Sym}(n + 1)$ has no nontrivial abelian normal subgroup for $n \ge 4$, construction of the faithful $n$-dimensional zero-sum coordinate-permutation representation $\mathrm{Sym}(n + 1) \hookrightarrow \mathrm{GL}_n(\mathbb{C})$, and deduction of the universal lower bound $f(n) \ge (n + 1)!$ for $n \ge 4$ on any Jordan index bound $f(n)$.
- **Section 2 — $G$-invariant norms and operator-norm properties**:
  - Group-averaging construction equipping any finite-dimensional complex vector space $V$ with a compatible complex norm invariant under a given finite subgroup $G \le \mathrm{GL}(V)$ (`Lemma 2.1`), together with the induced injective homomorphism $G \hookrightarrow (V \simeq_{\ell i,\mathbb{C}} V)$.
  - Attainment of the operator norm on the unit sphere when $V$ is nontrivial, submultiplicativity and homogeneity of the operator norm, invariance $\|x a y\|_{\mathrm{op}} = \|a\|_{\mathrm{op}}$ under linear isometries $x, y$, $\|x\|_{\mathrm{op}} = 1$ for linear isometries on nontrivial $V$, and the eigenvalue bound $|\mu| \le \|a\|_{\mathrm{op}}$.
- **Section 3 — Trace bound and commutativity near the identity**:
  - Proof that $\|\mathrm{id}_V - x\|_{\mathrm{op}} < 1$ implies $\mathrm{trace}(x) \ne 0$ on any nontrivial finite-dimensional complex normed space (`Lemma 3.1(a)`).
  - Semisimplicity and eigenspace decomposition of finite-order complex linear isometries, properness of eigenspaces of non-scalar endomorphisms, non-expansion of $\|\mathrm{id}_U - a_U\|_{U,\mathrm{op}} \le \|\mathrm{id}_V - a\|_{\mathrm{op}}$ on invariant subspaces, and induction on $\dim_{\mathbb{C}} V$ proving $x y = y x$ whenever $x, y \in \mathrm{Isom}(V)$ generate a finite group and satisfy $\|\mathrm{id}_V - x\|_{\mathrm{op}} < 1/2$ and $\|\mathrm{id}_V - y\|_{\mathrm{op}} < 1/2$ (`Lemma 3.1(b)`).
- **Section 4 — Ball packing argument, $25^{n^2}$ bound, and annular refinement**:
  - Conjugation invariance of $M = \{x \in G \mid \|\mathrm{id}_V - x\|_{\mathrm{op}} < 1/2\}$ and proof that $A = \langle M \rangle$ is an abelian normal subgroup of $G$.
  - Pairwise disjointness of the left-coset balls $x_i + B(1/4)$ in $V \to_L[\mathbb{C}] V$, inclusion in $B(5/4)$ and (for nontrivial $V$) in the annulus $B(5/4) \setminus B(3/4)$, identification of the real dimension $\dim_{\mathbb{R}}(V \to_L[\mathbb{C}] V) = 2n^2$, and additive Haar volume comparison establishing $|G/A| \le 25^{n^2}$ and the Remark 4.1 refinement $|G/A| \le 25^{n^2} - 9^{n^2}$ (`1 \le n`), specialized to both $\mathrm{GL}(V)$ and $\mathrm{GL}_n(\mathbb{C})$ alongside Jordan's qualitative theorem (`Theorem 1.1`) and the two-sided $\mathrm{Sym}(n + 1)$ sandwich $(n + 1)! \le 25^{n^2} - 9^{n^2}$ for $n \ge 4$.

Introductory historical remarks in Section 1 surveying alternative bounds proved in external literature (Blichfeldt, Bieberbach, Frobenius, Dixon, Tao, Breuillard–Green, and Collins's CFSG-dependent optimal bound) are expository background rather than theorems proved in the source note.

## Module Mapping

| Source Section (`jordan-bound.tex`) | Mathematical Content | Lean Module |
| :--- | :--- | :--- |
| Section 1 (lines 63–66, 111–118) | Scalar $m$-th roots of unity subgroups in $\mathrm{GL}_n(\mathbb{C})$, triviality of abelian normal subgroups of $\mathrm{Sym}(n + 1)$ for $n \ge 4$, zero-sum embedding $\mathrm{Sym}(n + 1) \hookrightarrow \mathrm{GL}_n(\mathbb{C})$, and lower bound $f(n) \ge (n + 1)!$ | [`SymmetricLowerBound.lean`](Papers/arxiv_2603_15813/SymmetricLowerBound.lean) |
| Section 2 (`\label{l:uv}`, lines 151–207) | Finite-group norm averaging on finite-dimensional complex vector spaces, isometric group embedding, unit-sphere operator-norm attainment, isometry invariance, and eigenvalue norm bound | [`InvariantNorm.lean`](Papers/arxiv_2603_15813/InvariantNorm.lean) |
| Section 3 (`\label{l:xy=yx}`, lines 208–293) | Non-vanishing trace for $\|\mathrm{id}_V - x\|_{\mathrm{op}} < 1$, eigenspace direct-sum decomposition of finite-order automorphisms, invariant-subspace norm restriction, and commutativity of linear isometries within $1/2$ of $\mathrm{id}_V$ | [`CommutingElements.lean`](Papers/arxiv_2603_15813/CommutingElements.lean) |
| Section 1 (`Theorem 1.1`, line 150) & Section 4 (`Remark 4.1`, lines 294–352) | Abelian normal subgroup $A = \langle M \rangle$, disjoint coset ball packing in $B(5/4)$ and $B(5/4) \setminus B(3/4)$, additive Haar volume scaling in real dimension $2n^2$, explicit bounds $25^{n^2}$ and $25^{n^2} - 9^{n^2}$ on $\mathrm{GL}(V)$ and $\mathrm{GL}_n(\mathbb{C})$, Jordan's qualitative theorem, and $\mathrm{Sym}(n + 1)$ sandwich | [`JordanBound.lean`](Papers/arxiv_2603_15813/JordanBound.lean) |
| Umbrella re-export | Re-exports all four modules under `namespace Papers.arxiv_2603_15813` | [`Papers/arxiv_2603_15813.lean`](Papers/arxiv_2603_15813/) |

## Formalization Notes

None.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2603_15813'
```
