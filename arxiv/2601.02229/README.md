# Extended Real Number Arithmetics via Dedekind Cuts

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Andreas H. Hamel, *Extended real number arithmetics via Dedekind cuts* (`arXiv:2601.02229`).

## Formalization Notes

The notes below record four minor formula discrepancies encountered when formalizing Andreas H. Hamel, *Extended real number arithmetics via Dedekind cuts* (`arXiv:2601.02229`, `ExtendedDedekind01-26.tex`). Each item below is accompanied by a compiling counterexample and adjusted formulation in `Papers/arxiv_2601_02229/ErrataWitnesses.lean`.

### 1. Supremum and Infimum Formulas on $(\mathcal{U}, \supseteq)$ (Section 4, Remark 4.3)

- **Source location**: `ExtendedDedekind01-26.tex`, lines 327–331 (Remark 4.3, Eq. (4.2), `arXiv:2601.02229`).
- **Note**: The source states that in $(\mathcal{U}, \supseteq)$,
  $$\sup_{B \in \mathcal{X}} B = \bigcap_{B \in \mathcal{X}} B \quad \text{and} \quad \inf_{B \in \mathcal{X}} B = J\left(\bigcup_{B \in \mathcal{X}} B\right).$$
  Because the order on $\mathcal{U}$ is reverse inclusion $\supseteq$, $\bigcap_{B \in \mathcal{X}} B$ is the intersection (corresponding to the supremum) and $\bigcup_{B \in \mathcal{X}} B$ is the union (corresponding to the infimum). While a union of upper cuts never has a least element—so $J(\bigcup_{B \in \mathcal{X}} B) = \bigcup_{B \in \mathcal{X}} B$—an intersection of upper cuts can acquire a least element and therefore fail condition (B3), requiring the interior operator $J$ on the intersection rather than the union.
- **Counterexample (`erratum_upperCut_sSup_no_least_counterexample`)**: Taking $\mathcal{X} = \{B_n \mid n \in \mathbb{N}\}$ with $B_n = \{q \in \mathbb{Q} \mid -\frac{1}{n+1} < q\} \in \mathcal{U}$, we have $\bigcap_{B \in \mathcal{X}} B = \{q \in \mathbb{Q} \mid 0 \le q\}$, which has least element $0$ and does not belong to $\mathcal{U}$.
- **Amended statement (`UpperCut.sSup_eq`, `UpperCut.coe_sInf` in `Order.lean`)**: For every $\mathcal{X} \subseteq \mathcal{U}$,
  $$\sup_{B \in \mathcal{X}} B = J\left(\bigcap_{B \in \mathcal{X}} B\right) \quad \text{and} \quad \inf_{B \in \mathcal{X}} B = \bigcup_{B \in \mathcal{X}} B.$$

### 2. Sequence Choice in Counterexample to Inf-Additivity of $(\mathcal{L}, +, \subseteq)$ (Section 5)

- **Source location**: `ExtendedDedekind01-26.tex`, lines 401–402 (paragraph following Theorem 5.5, `arXiv:2601.02229`).
- **Note**: To show that $(\mathcal{L}, +, \subseteq)$ is not inf-additive, the source defines $\mathcal{A} = \{A_n\}_{n = 1, 2, \ldots}$ with $A_n = \{q \in \mathbb{Q} \mid q < -1/n\}$ and $\mathcal{A}' = \{\mathbb{Q}\}$, and states that $\inf \mathcal{A} = \emptyset$. However, the sequence $A_n = \{q \in \mathbb{Q} \mid q < -1/n\}$ is increasing in $n$, so $\bigcap_{n \ge 1} A_n = A_1 = \{q \in \mathbb{Q} \mid q < -1\}$, giving $\inf \mathcal{A} = \{q \in \mathbb{Q} \mid q < -1\} \ne \emptyset$ and $\inf \mathcal{A} + \inf \mathcal{A}' = \mathbb{Q} = \inf(\mathcal{A} + \mathcal{A}')$.
- **Counterexample (`erratum_lowerCut_inf_one_div_n_counterexample`)**: Verified in Lean 4 that for $\mathcal{A} = \{\{q \in \mathbb{Q} \mid q < -\frac{1}{n+1}\} \mid n \in \mathbb{N}\}$ and $\mathcal{A}' = \{\mathbb{Q}\}$, $\inf \mathcal{A} = \{q \in \mathbb{Q} \mid q < -1\} \ne \emptyset$ and $\inf \mathcal{A} + \inf \mathcal{A}' = \inf(\mathcal{A} + \mathcal{A}') = \mathbb{Q}$.
- **Amended statement (`lowerCut_not_sInf_additive` in `Residuation.lean`)**: Taking $A_n = \{q \in \mathbb{Q} \mid q < -(n + 1)\}$ ($n \in \mathbb{N}$) and $\mathcal{A}' = \{\mathbb{Q}\}$ yields $\inf \mathcal{A} = \emptyset$, $\inf \mathcal{A} + \inf \mathcal{A}' = \emptyset$, and $\inf(\mathcal{A} + \mathcal{A}') = \mathbb{Q} \ne \emptyset$.

### 3. Operator Symbols in the Extended-Real Infinity Pseudodifference Table (Section 5)

- **Source location**: `ExtendedDedekind01-26.tex`, lines 515–530 (paragraph and display table following Eq. (5.4), `arXiv:2601.02229`).
- **Note**: In lines 515–516, the source identifies $\emptyset \leftrightarrow -\infty$, $\mathbb{Q} \leftrightarrow +\infty$ in $\mathcal{L}$ for $-_{\cdot}$ (giving $(-\infty) -_{\cdot} (-\infty) = +\infty$ from $\emptyset -_{\cdot} \emptyset = \mathbb{Q}$ in Eq. (5.3)) and $\mathbb{Q} \leftrightarrow -\infty$, $\emptyset \leftrightarrow +\infty$ in $\mathcal{U}$ for $-^{\cdot}$ (where line 516 writes $(+\infty) -^{\cdot} (+\infty) = \infty$, omitting the minus sign for $-\infty$ coming from $\emptyset -^{\cdot} \emptyset = \mathbb{Q}$ in Eq. (5.4)). In the summary display table immediately below (lines 521–530), all eight right-hand-side values already match their respective **$\mathcal{L}$-case** ($+\infty, +\infty, -\infty, +\infty$) and **$\mathcal{U}$-case** ($-\infty, +\infty, -\infty, -\infty$) column headings, while only the operator symbols $-^{\cdot}$ and $-_{\cdot}$ are swapped between the two columns.
- **Counterexample (`erratum_ereal_infinity_table_counterexample`)**: Proves directly from Eqs. (5.3) and (5.4) under the order isomorphisms $\mathcal{L} \simeq_o \overline{\mathbb{R}}$ and $\mathcal{U} \simeq_o \overline{\mathbb{R}}$ that the swapped diagonal entries in the display table fail: $(+\infty) -^{\cdot} (+\infty) = -\infty \ne +\infty$, $(-\infty) -^{\cdot} (-\infty) = -\infty \ne +\infty$, $(+\infty) -_{\cdot} (+\infty) = +\infty \ne -\infty$, and $(-\infty) -_{\cdot} (-\infty) = +\infty \ne -\infty$.
- **Amended statement (`ereal_infinity_diff_table` in `Residuation.lean`)**: Under the $\mathcal{L}$-case ($-_{\cdot}$) and $\mathcal{U}$-case ($-^{\cdot}$) identifications:
  - $(+\infty) -_{\cdot} (+\infty) = +\infty$, $(+\infty) -_{\cdot} (-\infty) = +\infty$, $(-\infty) -_{\cdot} (+\infty) = -\infty$, $(-\infty) -_{\cdot} (-\infty) = +\infty$;
  - $(+\infty) -^{\cdot} (+\infty) = -\infty$, $(+\infty) -^{\cdot} (-\infty) = +\infty$, $(-\infty) -^{\cdot} (+\infty) = -\infty$, $(-\infty) -^{\cdot} (-\infty) = -\infty$.

### 4. Lower Positive Cut Multiplication at $S = A = N_L$ (Section 7)

- **Source location**: `ExtendedDedekind01-26.tex`, lines 590–598 (definition display before Theorem 7.1, `arXiv:2601.02229`).
- **Note**: For $S \in \mathcal{L}_+'$ and $A \in \mathcal{L}_+$, the source defines
  $$S \cdot A = \{s a \mid s \in S,\, a \in A \text{ and } (s \ge 0,\, a \ge 0 \text{ or } s a < 0)\}$$
  and immediately states $N_L \cdot A = N_L$ for all $A \in \mathcal{L}_+$. When $S = N_L = \{q \in \mathbb{Q} \mid q < 0\}$ and $A = N_L$, every $s \in S$ and $a \in A$ satisfies $s < 0$ and $a < 0$, hence $sa > 0$, so the set-builder formula evaluates to $\emptyset \ne N_L$.
- **Counterexample (`erratum_lower_posMul_zero_self_counterexample`)**: Proves that `rawSourceLowerPosMul LowerCut.zero LowerCut.zero = ∅`, whereas `(LowerCut.zero : Set ℚ) ≠ ∅`.
- **Amended statement (`LowerCut.posMulNonneg`, `LowerCut.posMul`, `lowerCut_zero_mul` in `Multiplication.lean`)**: Defining
  $$S \cdot A = N_L \cup \{s a \mid s \in S,\, a \in A,\, s \ge 0,\, a \ge 0\}$$
  for $S \in \mathcal{L}_+'$ and $A \in \mathcal{L}_+$ agrees identically with the source formula whenever $S \ne N_L$ or $A \ne N_L$, belongs to $\mathcal{L}_+$, and satisfies $N_L \cdot A = N_L$ for all $A \in \mathcal{L}_+$.

## Source & Attribution

- **Title**: *Extended real number arithmetics via Dedekind cuts*
- **Author(s)**: Andreas H Hamel
- **Copyright**: Copyright © 2026 Andreas H Hamel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.02229 (`arXiv:2601.02229v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, theorems, corollaries, and worked examples in Sections 2–8 of `arXiv:2601.02229` (`ExtendedDedekind01-26.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Power semigroups and extended Dedekind cuts (Sections 2–3)**: Minkowski addition $A + B$ on $\mathcal{P}(W)$ with empty-set absorption $A + \emptyset = \emptyset + A = \emptyset$, ordinary vs. non-ordinary Dedekind cuts $(\emptyset, \mathbb{Q})$ and $(\mathbb{Q}, \emptyset)$, lower and upper cut collections $\mathcal{L}$ and $\mathcal{U}$, Kuratowski interior operators $I$ and $J$, and explicit pairwise bijections among $\mathcal{D}_L$, $\mathcal{D}_U$, $\mathcal{L}$, and $\mathcal{U}$.
- **Complete linear orders and set relations (Section 4)**: complete lattice and linear order structures on $(\mathcal{L}, \subseteq)$ and $(\mathcal{U}, \supseteq)$, rational order embeddings $\mathbb{Q} \hookrightarrow \mathcal{L}$ and $\mathbb{Q} \hookrightarrow \mathcal{U}$, order isomorphism $\mathcal{L} \simeq_o \mathcal{U}$, and coincidence with set-optimization relations.
- **Sup-addition, inf-addition, and pseudodifferences (Section 5)**: commutative ordered monoids $(\mathcal{L}, +)$ and $(\mathcal{U}, +)$, non-existence of additive inverses for non-ordinary cuts, order and additive isomorphisms identifying $(\mathcal{L}, +)$ with $(\overline{\mathbb{R}}, +_{\cdot})$ and $(\mathcal{U}, +)$ with $(\overline{\mathbb{R}}, +^{\cdot})$, sup/inf-additivity, ordinary-cut approximations, and residuated pseudodifferences $-_{\cdot}, -^{\cdot}$ with their complete infinity arithmetic tables.
- **Negatives, opposites, multiplication, and conlinear spaces (Sections 6–7)**: elementwise scaling by $-1$ (and arbitrary $q < 0$) as an additive order-reversing isomorphism between $\mathcal{L}$ and $\mathcal{U}$, additive opposites $A^*, B^*$, positive cut multiplication on $\mathcal{L}_+'$ and $\mathcal{U}_+'$, distributivity/associativity/monotonicity laws, and conlinear space structures on $(\overline{\mathbb{R}}, +_{\cdot}, \cdot)$ and $(\overline{\mathbb{R}}, +^{\cdot}, \cdot)$ over $\mathbb{R}_+$.
- **Convex and set-valued applications (Section 8)**: equivalence between epigraph convexity and Jensen's inequality using $+^{\cdot}$ for arbitrary $\overline{\mathbb{R}}$-valued functions (along with the sup-addition counterexample and concavity counterpart), preservation of convexity under pointwise inf-addition and infimal convolution, and $C$-convex set-valued functions with an explicit planar example whose supporting scalarizations can be improper.

Four minor formula discrepancies in `arXiv:2601.02229` are amended in the main modules and accompanied by compiling counterexamples in `Papers/arxiv_2601_02229/ErrataWitnesses.lean`; see `## Formalization Notes`.

## Module Map

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2601_02229/Cuts.lean` | Sections 2–3 | Minkowski set addition (Proposition 2.1), Dedekind cuts (Definition 3.1), lower/upper sets (Proposition 3.2, Remark 3.4) |
| `Papers/arxiv_2601_02229/InteriorOperators.lean` | Section 3 | Kuratowski interior operators $I, J$ (Proposition 3.3, Remark 3.4), bijections among $\mathcal{D}_L, \mathcal{D}_U, \mathcal{L}, \mathcal{U}$ (Theorem 3.5) |
| `Papers/arxiv_2601_02229/Order.lean` | Section 4 | Set relations (Remark 4.1), complete linear orders on $\mathcal{L}$ (Theorem 4.2) and $\mathcal{U}$ (Remark 4.3), rational order embeddings |
| `Papers/arxiv_2601_02229/Addition.lean` | Section 5 | Commutative ordered monoids $(\mathcal{L}, +)$ (Theorem 5.1) and $(\mathcal{U}, +)$ (Remark 5.2), non-invertibility of $\pm\infty$ (Example 5.3), isomorphisms with $(\overline{\mathbb{R}}, +_{\cdot})$ and $(\overline{\mathbb{R}}, +^{\cdot})$ (Remark 5.4) |
| `Papers/arxiv_2601_02229/Residuation.lean` | Section 5 | Sup/inf-additivity (Theorem 5.5), ordinary-cut approximation (Theorem 5.6, Remark 5.7), pseudodifferences $-_{\cdot}, -^{\cdot}$ (Definition 5.8, Corollaries 5.9–5.10), infinity difference table |
| `Papers/arxiv_2601_02229/Negatives.lean` | Section 6 | Negative rational scaling (Proposition 6.1), additive opposites $A^* = I(-\mathbb{Q}\setminus A)$ and $B^* = J(-\mathbb{Q}\setminus B)$ |
| `Papers/arxiv_2601_02229/Multiplication.lean` | Section 7 | Positive cut multiplication (Theorem 7.1 and dual), conlinear spaces $(\overline{\mathbb{R}}, +_{\cdot}, \cdot)$ and $(\overline{\mathbb{R}}, +^{\cdot}, \cdot)$ (Corollary 7.2) |
| `Papers/arxiv_2601_02229/Applications.lean` | Section 8 | Epigraph convexity vs. Jensen's inequality (Theorem 8.1, Remark 8.2), pointwise inf-addition & infimal convolution (Theorem 8.3), $C$-convex set-valued functions (Example 8.5) |
| `Papers/arxiv_2601_02229/ErrataWitnesses.lean` | Sections 4, 5, 7 | Compiling counterexamples and adjusted formulations for the four discrepancies documented in `## Formalization Notes` |
| `Papers/arxiv_2601_02229.lean` | All | Top-level entry module re-exporting all submodules above |
