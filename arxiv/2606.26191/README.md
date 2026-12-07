# On Boolean polynomials and the Union-Closed Conjecture (`arXiv:2606.26191`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Mario DeFranco, *On Boolean polynomials and the Union-Closed Conjecture* (`arXiv:2606.26191`).

## Formalization Notes

The notes below record statement discrepancies observed during the Lean 4 formalization of Mario
DeFranco, *On Boolean polynomials and the Union-Closed Conjecture* (`arXiv:2606.26191`, source
file `ICC.tex`). All references are to compiled TeX lines before
`\end{document}`.

### Summary of Statement Discrepancies

Two lemmas in Section 3 of `ICC.tex` contain typographical discrepancies in their stated formulas
compared with the derivations in their proofs:

1. **Section 3, Lemma 1 (`\label{l Member}`, `ICC.tex`, lines 226–236)**: the middle sum indexes
   $(i_1, \ldots, i_k) \in \binom{[1, n]}{k}$ rather than $\binom{[1, m]}{k}$.
2. **Section 3, Lemma 2 (`ICC.tex`, lines 276–289)**:
   - the left-hand side reads $\mathrm{Member}(X, u)\mathrm{PairwiseDistinct}(u, v)$ instead of
     $\mathrm{Member}(X, u \cap v)\mathrm{PairwiseDistinct}(u, v)$;
   - the right-hand side omits outer parentheses grouping the three summands under
     $\sum_{P \in (2^{[1,n]})'} G(P) (\cdots)$ (and prints an extraneous superscript $n$ on
     $\prod_{j \in P^c}^n (1 + u_j v_j)$);
   - the middle sum repeats $\binom{[1, n]}{k}$ instead of $\binom{[1, m]}{k}$;
   - the coefficient $F(W, P)$ (line 283) prints $\prod_{j \in W^c \cap P^c} (1 + u_j)$ rather
     than $\prod_{j \in W^c \cap P^c} (1 + u_j v_j)$.

---

#### 1. Row-Subset Index Set in Section 3, Lemma 1

- **Source location**: `ICC.tex` (`arXiv:2606.26191`),
  Section 3, Lemma 1, lines 226–236 (with the same typo in the expansion on
  line 243).
- **Note**: In $\mathrm{Member}(X, u) = 1 + \prod_{i=1}^m \mathrm{PairwiseDistinct}(u, X_i)$,
  the outer product ranges over the $m$ set indices $1 \le i \le m$, so choosing $k$ indices with
  nonempty $W_{i_l}$ selects a $k$-element subset of $[1, m]$, not $[1, n]$ (which is only even
  typed as a subset of row indices when $n \le m$, and omits rows $n + 1, \ldots, m$ when $n < m$).
  Indeed, lines 257–258 in the paper's proof count $\binom{m - k_0}{k - k_0}$ row extensions,
  confirming $\binom{[1, m]}{k}$ was intended.
- **Lean counterexample**: `Papers.arxiv_2606_26191.counterexample_lemma1_fin_three_two` in
  [`Papers/arxiv_2606_26191/Expansion.lean`](Papers/arxiv_2606_26191/Expansion.lean) constructs `X : Fin 3 → Fin 2 → ZMod 2`
  with $X_0 = X_1 = \emptyset$, $X_2 = \{0\}$, and $u = \{0\}$ (so $m = 3$, $n = 2$), showing
  $\mathrm{Member}(X, u) = 1$ whereas the literal formula using $\binom{[1, n]}{k}$
  (`literalLemma1RHS`) evaluates to $0$.
- **Amended Lean theorem**: `Papers.arxiv_2606_26191.member_eq_expansion` (and its
  `BoolPolyAlg` specialization `member_boolVarMat_eq_expansion`) in
  [`Papers/arxiv_2606_26191/Expansion.lean`](Papers/arxiv_2606_26191/Expansion.lean), replacing $\binom{[1, n]}{k}$ by
  `(Finset.univ : Finset (Fin m)).powersetCard k`.

#### 2. Left-Hand Side and $F(W, P)$ in Section 3, Lemma 2

- **Source location**: `ICC.tex` (`arXiv:2606.26191`),
  Section 3, Lemma 2, lines 276–289.
- **Note**:
  1. Both the Section 3 title (`ICC.tex`, line 212) and the lemma statement (`ICC.tex`, line 278)
     print $\mathrm{Member}(X, u)\mathrm{PairwiseDistinct}(u, v)$ (omitting $\cap v$), whereas the
     right-hand side (`1 + u_j v_j` and $e_r(\{u_j v_j \colon j \in W \cap P^c\})$) and the proof
     (`ICC.tex`, lines 296–308, combining $(u_j + v_j) u_j v_j = 0$ with Lemma 1) evaluate
     $\mathrm{Member}$ at $u \cap v = (u_j v_j)_{j=1}^n$ (Section 2, Definition 5, `ICC.tex`, lines
     126–129). When $u \ne u \cap v$, $\mathrm{Member}(X, u)\mathrm{PairwiseDistinct}(u, v)$
     disagrees with $\mathrm{Member}(X, u \cap v)\mathrm{PairwiseDistinct}(u, v)$.
  2. Line 283 writes $F(W, P) = (\prod_{j \in W^c \cap P^c} (1 + u_j)) \sum_{r=1}^{|W \cap P^c|}
     e_r(\{u_j v_j \colon j \in W \cap P^c\})$. Because $F(W, P)$ arises by multiplying
     $G(P) = \prod_{j \in P}(u_j + v_j)$ against $F(W)$ evaluated at $u \cap v$ (lines 296–308),
     the factor over $j \in W^c \cap P^c$ must be $(1 + u_j v_j)$ rather than $(1 + u_j)$, matching
     the $k = 0$ and $k = m$ terms on lines 279–280.
  3. As in Lemma 1, $\binom{[1, n]}{k}$ on line 280 should be $\binom{[1, m]}{k}$, and
     $G(P)$ multiplies the sum of all three groups of terms rather than only the $k = 0$ term.
- **Lean counterexamples**:
  - `Papers.arxiv_2606_26191.counterexample_lemma2_lhs_fin_two_two` in
    [`Papers/arxiv_2606_26191/Expansion.lean`](Papers/arxiv_2606_26191/Expansion.lean): for $m = n = 2$ with
    $X_0 = X_1 = \emptyset$, $u = \{1\}$, and $v = \emptyset$, the literal left-hand side
    $\mathrm{Member}(X, u)\mathrm{PairwiseDistinct}(u, v)$ evaluates to $0$ while
    $\mathrm{Member}(X, u \cap v)\mathrm{PairwiseDistinct}(u, v) = 1$.
  - `Papers.arxiv_2606_26191.counterexample_lemma2_F_fin_two_three` in
    [`Papers/arxiv_2606_26191/Expansion.lean`](Papers/arxiv_2606_26191/Expansion.lean): for $(m, n) = (2, 3)$ with
    $X_0 = \emptyset$, $X_1 = \{2\}$, $u = \{1, 2\}$, and $v = \{0, 2\}$, even after correcting
    the left-hand side to $\mathrm{Member}(X, u \cap v)\mathrm{PairwiseDistinct}(u, v)$, inserting
    outer parentheses around $G(P)$, and using $\binom{[1, m]}{k}$, keeping the literal factor
    $\prod_{j \in W^c \cap P^c} (1 + u_j)$ (`literalLemma2RHSWithLiteralF`) evaluates to $0$ in
    $\mathbb{F}_2$, whereas $\mathrm{Member}(X, u \cap v)\mathrm{PairwiseDistinct}(u, v) = 1$.
- **Amended Lean theorem**:
  `Papers.arxiv_2606_26191.member_interVec_mul_pairwiseDistinct_eq_expansion` (and its
  `BoolPolyAlg` specialization `member_interVec_mul_pairwiseDistinct_boolPoly_eq_expansion`) in
  [`Papers/arxiv_2606_26191/Expansion.lean`](Papers/arxiv_2606_26191/Expansion.lean).

### Minor Typographical Notes (Handled Directly in Formalization)

- `ICC.tex`, line 57 writes `\{ j \colon 1 \leq i \leq n\}` for $\{j \colon 1 \le j \le n\}$.
- `ICC.tex`, line 176 writes `j \in X_j|_S` for $j \in X_i|_S$.
- `ICC.tex`, line 181 writes `zoo Boolean polynomial` for `zero Boolean polynomial`.
- `ICC.tex`, line 219 writes `Ket W^c` for `Let W^c`.
- `ICC.tex`, line 229 writes an unmatched closing parenthesis `F(\cap_{l=1}^k W_{i_l}))`, and lines
  233 and 283 likewise have an extra closing parenthesis after the elementary symmetric polynomial.
- `ICC.tex`, line 279 writes `\prod_{j \in P^c}^n` with a superfluous superscript $n$.

## Source & Attribution

- **Title**: *On Boolean polynomials and the Union-Closed Conjecture*
- **Author(s)**: Mario DeFranco
- **Copyright**: Copyright © 2026 Mario DeFranco (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.26191 (`arXiv:2606.26191v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, remarks, and theorems from Sections 1–3 of `ICC.tex`
(`arXiv:2606.26191`) are formalized and proved under standard Lean axioms, exported via
[Papers/arxiv_2606_26191.lean](Papers/arxiv_2606_26191/):

- **Section 1 (Introduction)**: Union-closed and intersection-closed formulations `UCC` and `ICC`,
  complementation duality `ucc_iff_icc`, global equivalence
  `forall_icc_iff_franklUnionClosedConjecture` with `Finset.FranklUnionClosedConjecture`, and
  unconditional base cases (`icc_two`, `icc_of_fin_two`).
- **Section 2 (The Boolean polynomial $\mathrm{ICC}_{m,n}(X)$)**: Construction of the Boolean
  algebra `BoolPolyAlg σ`, evaluation homomorphisms `evalSpec`, characteristic polynomials
  `pairwiseDistinct`, `distinct`, `member`, `interVec`, `intersectionClosed`, `HalfMatching`,
  `matchingTerm`, `halfMembership`, and `iccPoly`, Remark 1 and its converse, and Theorem 1
  (`icc_iff_iccPoly_eq_zero`: `ICC m n ↔ iccPoly (boolVarMat m n) = 0`), plus concrete polynomial
  vanishing checks at `(m, n) = (2, 2)` and `(3, 2)`.
- **Section 3 (Formulas for $\mathrm{Member}(X, u)$ and
  $\mathrm{Member}(X, u)\mathrm{PairwiseDistinct}(u, v)$)**: Symmetric-polynomial coefficients
  `fCoeff`, `fPair`, `gPair`, and the repaired expansion identities `member_eq_expansion` and
  `member_interVec_mul_pairwiseDistinct_eq_expansion` (see `## Formalization Notes` for the statement
  discrepancies in Section 3 of `ICC.tex` and their Lean counterexamples).

Section 4 of `ICC.tex` is a single informal sentence noting other problems expressible by Boolean
polynomials and has no mathematical statements to formalize.

## Section-to-Module Mapping

| Source Section | Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 | `UCC`, `ICC`, complementation duality, Frankl equivalence, base cases | [`Papers/arxiv_2606_26191/Conjecture.lean`](Papers/arxiv_2606_26191/Conjecture.lean) | `IsPairwiseUnionClosed`, `IsPairwiseIntersectionClosed`, `UCC`, `ICC`, `ucc_iff_icc`, `forall_icc_iff_franklUnionClosedConjecture`, `icc_two`, `icc_of_fin_two` |
| Section 2 | Boolean polynomial algebra, characteristic polynomials, Remark 1, Theorem 1 | [`Papers/arxiv_2606_26191/Polynomial.lean`](Papers/arxiv_2606_26191/Polynomial.lean) | `BoolPolyAlg`, `boolVarMat`, `evalSpec`, `specEquivSets`, `pairwiseDistinct`, `distinct`, `member`, `interVec`, `intersectionClosed`, `HalfMatching`, `matchingTerm`, `halfMembership`, `iccPoly`, `icc_iff_iccPoly_eq_zero` |
| Section 3 | Symmetric-polynomial coefficients, amended Lemma 1 and Lemma 2, counterexamples | [`Papers/arxiv_2606_26191/Expansion.lean`](Papers/arxiv_2606_26191/Expansion.lean) | `fCoeff`, `fPair`, `gPair`, `member_eq_expansion`, `member_boolVarMat_eq_expansion`, `member_interVec_mul_pairwiseDistinct_eq_expansion`, `counterexample_lemma1_fin_three_two`, `counterexample_lemma2_lhs_fin_two_two`, `counterexample_lemma2_F_fin_two_three` |
| Entry point | Public umbrella re-export | [`Papers/arxiv_2606_26191.lean`](Papers/arxiv_2606_26191/) | Imports `Conjecture`, `Polynomial`, `Expansion` |
