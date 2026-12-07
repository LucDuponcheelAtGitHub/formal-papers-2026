# The finite basis problem for matrix semirings $\mathbf{M}_n(S_7)$ (`arXiv:2607.09677v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Jun Jiao and Miaomiao Ren,
*"The finite basis problem for matrix semirings $\mathbf{M}_n(S_7)$"* (`arXiv:2607.09677v2`,
`JR.tex`), verified with zero `sorry`s under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The finite basis problem for matrix semirings $\mathbf{M}_n(S_7)$*
- **Author(s)**: Jun Jiao, Miaomiao Ren
- **Copyright**: Copyright © 2026 Jun Jiao, Miaomiao Ren (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.09677 (`arXiv:2607.09677v2`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All 30 numbered items in `JR.tex` (`arXiv:2607.09677v2`: Problem 1,
Lemmas 2.1, 2.2, 2.3, 3.1, and 4.1, Theorems 2.4, 2.5, and 3.7, Corollaries 2.6, 3.4, 3.8, 3.9,
4.4, 5.2, 5.3, 5.4, 5.6, and 5.7, Propositions 2.7, 3.2, 3.3, 3.5, 3.6, 4.2, 4.3, 5.1, 5.5, and
5.8, and Remark 2.8) together with all supporting definitions (`S_7`, $S_c(abc) \in \mathsf{V}(S_7)$,
$\mathbf{M}'_n(S_7)$, $S_{(5,5158)}$, linear words, and $3$-uniform hypergraph terms) are
formalized unconditionally under standard Lean axioms. In particular, cited background results used
in the proofs—including the Gao–Jackson–Ren hypergraph nonfinite-basis criterion (Lemma 3.1) and
the Boolean matrix power periodicity and Wielandt exponent bounds (Proposition 2.7)—are proved
directly from first principles.

Scope notes on non-theorem remarks and open questions in the source text:

- **Problem 1** (`\label{prob26052301}`, Section 1) and the two open questions in Section 6
  (whether $[\mathsf{V}(S_7), \mathsf{V}(\mathbf{M}_2(S_7))]$ has uncountable cardinality and
  whether $\mathsf{V}(\mathbf{M}_n(S_7)) = \mathsf{V}(\mathbf{M}_{n+1}(S_7))$ for all $n \ge 2$)
  are stated as open problems in the paper; `Problem26052301` is formalized as a `Prop` predicate.
- The remark in Section 3 noting that $73$ five-element ai-semirings are nonfinitely based omits
  their Cayley tables and establishes the representative example $S_{(5,5158)}$ (Table 2,
  Corollary 3.9), which is formalized in full.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2607_09677.lean` | Top-level module exporting all formalization leaves |
| `Papers/arxiv_2607_09677/Defs.lean` | Three-element flat ai-semiring `S7` (Table 1), quotient embedding $S_c(abc) \hookrightarrow S_7^3 / J$, constant matrices, subsemiring `MPrime n`, five-element ai-semiring `S5_5158` (Table 2), `Problem26052301`, linear words, and `hypergraphTerm` |
| `Papers/arxiv_2607_09677/MatrixVarietyEquiv.lean` | Section 2: matrix product, subsemiring, and homomorphic-image closure (`lemma2_1`, `lemma2_2`, `lemma2_3`), equational-equivalence preservation (`theorem2_4`), and distributive-lattice variety collapse (`remark2_8`) |
| `Papers/arxiv_2607_09677/BooleanMatrixWalks.lean` | Directed walk combinatorics over `D2`, cycle pumping, reachability periodicity, and Frobenius linear combination bounds |
| `Papers/arxiv_2607_09677/EmbeddingChain.lean` | Section 2: `embeddingTheorem` (Theorem 2.5), `variety_matrix_chain` (Corollary 2.6), and `variety_matrix_D2_strict_chain` via `wielandtMat` (Proposition 2.7) |
| `Papers/arxiv_2607_09677/HypergraphCriterion.lean` | Section 3: unconditional proof of `gaoJacksonRen_hypergraph_criterion` (Lemma 3.1) via finite hypergraph semirings and acyclic rainbow $3$-colorings |
| `Papers/arxiv_2607_09677/MatrixS7NonfinitelyBased.lean` | Section 3: matrix arithmetic in $\mathbf{M}_n(S_7)$ (Propositions 3.2–3.6), `theorem3_7` (Theorem 3.7), `corollary3_8_interval` / `corollary3_8_chain` (Corollary 3.8), and `corollary3_9` for $S_{(5,5158)}$ (Corollary 3.9) |
| `Papers/arxiv_2607_09677/IntervalCountablyInfinite.lean` | Section 4: `lemma4_1` (Lemma 4.1), minimality of linear words for $\mathbf{M}_2(S_7)$ (`isMinimalWord_matrix2_S7_of_isLinearWord`, Proposition 4.2), and countably infinite subvariety intervals (`interval_S7_matrix2_S7_strict_chain`, Proposition 4.3; `interval_S7_matrix_S7_infinite`, Corollary 4.4) |
| `Papers/arxiv_2607_09677/NilpotencyMPrime.lean` | Section 5: $\infty$-propagation (`prop5_1`), annihilators (`corollary5_2`, `corollary5_3`), constant-matrix pairs (`corollary5_4`), rows/columns of $A^2$ (`prop5_5`), idempotents (`corollary5_6`), nil-semigroup index `3` (`corollary5_7`), and $5$-nilpotency / non-$4$-nilpotency (`prop5_8`) |
| `PaperLib/Algebra/Semiring/Matrix.lean` | Reusable `n × n` matrix ai-semirings and dimension-step embeddings (`Matrix.embedSucc`) |
| `PaperLib/Algebra/Semiring/CommWordFlat.lean` | Reusable flat ai-semirings `AddIdempSemiring.FlatCommWordSemiring` ($S_c(W)$) and `AddIdempSemiring.ScABC` |
| `PaperLib/Algebra/Semiring/MinimalWord.lean` | Reusable minimal-word / isoterm theory (`AddIdempSemiring.IsMinimalWord`, `AddIdempSemiring.IsIsoterm`) |

## Formalization Notes

### 1. Embedding Coordinates for $3$ and $5$ in the Proof of Corollary 3.9

- **Source location**: `JR.tex`, Section 3, proof of Corollary 3.9,
  lines 956–968 (`arXiv:2607.09677v2`).
- **Discrepancy**: To embed the five-element ai-semiring $S_{(5,5158)}$ (Table 2, where $4 \cdot 2 = 1$
  and $2 \cdot 3 = 5 \cdot 3 = 1$) into $\mathbf{M}_2(S_7)^3$, the proof defines
  $$
  \varphi(1) = ([\infty]_2, [\infty]_2, [\infty]_2), \quad
  \varphi(2) = (A, [\infty]_2, [\infty]_2), \quad
  \varphi(3) = (B, B, [\infty]_2), \quad
  \varphi(4) = ([1]_2, [1]_2, [1]_2), \quad
  \varphi(5) = ([a]_2, [a]_2, [a]_2),
  $$
  with
  $$
  A = \begin{bmatrix} a & a \\ \infty & \infty \end{bmatrix}, \qquad
  B = \begin{bmatrix} 1 & \infty \\ 1 & \infty \end{bmatrix}.
  $$
  However, in $\mathbf{M}_2(S_7)$ we have
  $$
  A \cdot B = \begin{bmatrix} a & \infty \\ \infty & \infty \end{bmatrix} \neq [\infty]_2
  \qquad\text{and}\qquad
  [a]_2 \cdot B = \begin{bmatrix} a & \infty \\ a & \infty \end{bmatrix} \neq [\infty]_2.
  $$
  Consequently, $\varphi(2) \cdot \varphi(3) = (A \cdot B, [\infty]_2, [\infty]_2) \neq \varphi(1)$
  and $\varphi(5) \cdot \varphi(3) = ([a]_2 \cdot B, [a]_2 \cdot B, [\infty]_2) \neq \varphi(1)$, so
  $\varphi$ fails to preserve $2 \cdot 3 = 1$ and $5 \cdot 3 = 1$.
- **Counterexample in Lean**: `Papers.arxiv_2607_09677.matA2S7_mul_matB2S7_ne_inftyMat` in
  `Papers/arxiv_2607_09677/MatrixS7NonfinitelyBased.lean` proves $A \cdot B \neq [\infty]_2$ and
  $[a]_2 \cdot B \neq [\infty]_2$.
- **Repair formalized**: `Papers.arxiv_2607_09677.s5_5158ToMatrix2S7CubeFun` in
  `Papers/arxiv_2607_09677/MatrixS7NonfinitelyBased.lean` defines the embedding
  $\varphi \colon S_{(5,5158)} \to \mathbf{M}_2(S_7)^3$ by
  $$
  \varphi(1) = ([\infty]_2, [\infty]_2, [\infty]_2), \quad
  \varphi(2) = (A, [\infty]_2, [\infty]_2), \quad
  \varphi(3) = ([\infty]_2, B, [\infty]_2), \quad
  \varphi(4) = ([1]_2, [1]_2, [1]_2), \quad
  \varphi(5) = ([a]_2, [\infty]_2, [a]_2),
  $$
  and proves injectivity (`s5_5158ToMatrix2S7CubeFun_injective`), additivity
  (`s5_5158ToMatrix2S7CubeFun_add`), and multiplicativity (`s5_5158ToMatrix2S7CubeFun_mul`),
  establishing Corollary 3.9 (`corollary3_9`).
