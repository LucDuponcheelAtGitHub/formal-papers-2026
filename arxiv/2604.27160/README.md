# Embeddings of Reproducing Kernel Hilbert Spaces with General Weights

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael Gnewuch, Peter Kritzer, and Klaus Ritter, *Embeddings of Reproducing Kernel Hilbert Spaces with General Weights* (`arXiv:2604.27160v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or conditional hypotheses.

## Formalization Notes

Source: Michael Gnewuch, Peter Kritzer, and Klaus Ritter, *Embeddings of Reproducing Kernel Hilbert Spaces with General Weights*, `arXiv:2604.27160v1` (`Gnewuch_Kritzer_Ritter_2026.tex`, dated April 28, 2026).

The notes below record two minor statement discrepancies encountered in Section 3.3 of `arXiv:2604.27160v1`, together with their Lean 4 counterexamples and amended statements in `Papers/arxiv_2604_27160/WeightInvariance.lean`.

### 1. Secondary expression for $\boldsymbol{\xi}$ in Proposition 4

- **Location**: Section 3.3, Proposition 4 (`\label{l7}`, `Gnewuch_Kritzer_Ritter_2026.tex`, lines 1908–1913).
- **Compiled statement**: For POD weights $\gamma_u = \Gamma_{|u|} \prod_{j \in u} \gamma_j$ with $\Gamma_k \le C_a (k!)^a$ and $\eta_u := C^{2|u|} \gamma_u$, lines 1909–1912 write
  $$
  \xi_u := C_a \left(|u|!\right)^a \prod_{j \in u} \left(2^a C^2 \gamma_j\right) = C_a \left(2^{|u|} |u|!\right)^a \eta_u.
  $$
- **Note**: Since $\eta_u = C^{2|u|} \Gamma_{|u|} \prod_{j \in u} \gamma_j$, the right-hand expression equals $\Gamma_{|u|} C_a (|u|!)^a \prod_{j \in u} (2^a C^2 \gamma_j)$, retaining an extra factor $\Gamma_{|u|}$ relative to the primary definition on lines 1909–1911. When $\Gamma_{|u|} < 1$, the secondary expression need not satisfy the upper bound $T^\uparrow_{d,C} \boldsymbol{\gamma} \le c \cdot \boldsymbol{\xi}$ claimed in Proposition 4: for $d = 1$, $C = a = C_a = 1$, $\gamma_1 = 1$, $\Gamma_0 = 1/10$, and $\Gamma_1 = 1$, one has $c = 3$, $(T^\uparrow_{1,1} \boldsymbol{\gamma})_\emptyset = 11/10$, and $c \cdot C_a (2^{|\emptyset|} |\emptyset|!)^a \eta_\emptyset = 3/10 < 11/10$.
- **Counterexample and formalization**:
  - Counterexample to the secondary expression: `Papers.arxiv_2604_27160.podSumOpUpperWeight_erratum_counterexample`.
  - Formalized upper weight and Proposition 4 bound: `Papers.arxiv_2604_27160.podSumOpUpperWeight` uses the primary expression $\xi_u := C_a (|u|!)^a \prod_{j \in u} (2^a C^2 \gamma_j)$ derived in the proof of Proposition 4 (`Gnewuch_Kritzer_Ritter_2026.tex`, lines 1972–1979), for which `Papers.arxiv_2604_27160.podWeight_sumOp_bounds` establishes $\boldsymbol{\eta} \le T^\uparrow_{d,C} \boldsymbol{\gamma} \le c \cdot \boldsymbol{\xi}$.

### 2. Parameter choice in Remark 6

- **Location**: Section 3.3, Remark 6 (`\label{Rem6}`, `Gnewuch_Kritzer_Ritter_2026.tex`, lines 1987–2004).
- **Compiled statement**: Illustrating sharpness of the lower bound $\boldsymbol{0} \le T^\downarrow_{d,C} \boldsymbol{\gamma}$ for POD weights $\boldsymbol{\gamma} \in \mathcal{M}_d$ in Proposition 4, Remark 6 sets $d = 2$, $\gamma_1 := 1$, $\gamma_2 := 1/2$, $\Gamma_1 := 1/2$, and $\Gamma_2 = 1$, obtaining $(T^\downarrow_{2,C} \boldsymbol{\gamma})_{\{1\}} = 0$.
- **Note**: In Section 2.3 (`Gnewuch_Kritzer_Ritter_2026.tex`, line 759) and Proposition 4 (`\label{l7}`, line 1914), $T^\downarrow_{d,C} \boldsymbol{\gamma}$ is defined for completely monotone weights $\boldsymbol{\gamma} \in \mathcal{M}_d$. Under $\gamma_1 = 1$, $\gamma_2 = 1/2$, $\Gamma_1 = 1/2$, $\Gamma_2 = 1$, one has $\gamma_{\{2\}} = \Gamma_1 \gamma_2 = 1/4 < 1/2 = \Gamma_2 \gamma_1 \gamma_2 = \gamma_{\{1,2\}}$, so $(\Delta_{\{1\}} \boldsymbol{\gamma})_{\{2\}} = -1/4 < 0$ and $\boldsymbol{\gamma} \notin \mathcal{M}_2$.
- **Counterexample and formalization**:
  - Verification that the literal parameter choice satisfies $(T^\downarrow_{2,C} \boldsymbol{\gamma})_{\{1\}} = 0$ while lying outside $\mathcal{M}_2$: `Papers.arxiv_2604_27160.rem6_literal_invSumOp_eq_zero_and_not_cm`.
  - Repaired sharpness witness in $\mathcal{M}_2$: setting $\gamma_1 = \gamma_2 = 1/2$ with $\Gamma_0 = 1$, $\Gamma_1 = 1/2$, and $\Gamma_2 = 1$ yields a strictly positive non-product POD weight $\boldsymbol{\gamma} \in \mathcal{M}_2$ satisfying $(T^\downarrow_{2,C} \boldsymbol{\gamma})_{\{1\}} = 0$, formalized in `Papers.arxiv_2604_27160.rem6_repaired_pod_invSumOp_eq_zero`.

## Source & Attribution

- **Title**: *Embeddings of Reproducing Kernel Hilbert Spaces with General Weights*
- **Author(s)**: Michael Gnewuch, Peter Kritzer, Klaus Ritter
- **Copyright**: Copyright © 2026 Michael Gnewuch, Peter Kritzer, Klaus Ritter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.27160 (`arXiv:2604.27160v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, proposition, theorem, corollary, example, and substantive mathematical remark in `arXiv:2604.27160v1` (Sections 1–5 and Appendices A–C) is formalized in `namespace Papers.arxiv_2604_27160` under standard Lean axioms, built on shared reproducing kernel Hilbert space infrastructure in `PaperLib/Analysis/PositiveDefinite/KernelSuperposition.lean`. Two minor statement discrepancies in Section 3.3 (Proposition 4 and Remark 6) are documented with formal counterexamples and amended statements in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2604_27160.lean`: top-level umbrella exporting all formalization modules for `arXiv:2604.27160v1`.
- `Papers/arxiv_2604_27160/Weights.lean` (Sections 2.1–2.2): dimensions $d \in \mathbb{N}_+ \cup \{\infty\}$, coordinate sets $[d]$ and finite subsets $\mathcal{U}_d$, directed-set filter on $\mathcal{U}_\infty$, weight decay $\mathrm{dec}(\boldsymbol{a})$, finite difference operators $\Delta_v$ (Lemmas 1–3), completely monotone weights $\mathcal{M}_d$ (Definition 1, Lemma 4), and null completely monotone weights $\mathcal{N}_d$ with $\Delta_v$-invariance (Lemma 5).
- `Papers/arxiv_2604_27160/SumOperator.lean` (Section 2.3): $C$-summable weights $\mathcal{S}_{d,C}$, sum operator $T^\uparrow_{d,C}$ and inverse $T^\downarrow_{d,C}$ (Lemma 6, Remark 1, Lemmas 7–8), finite-dimensional bijectivity onto $\mathcal{M}_d$ (Theorem 1), infinite-dimensional $\sigma$-continuous class $\mathcal{A}_\infty$ and strict hierarchy $\mathcal{P}_\infty \subsetneq \mathcal{A}_\infty \subsetneq \mathcal{N}_\infty \subsetneq \mathcal{M}_\infty$ (Theorem 2, Lemmas 9–13), and power-summability transfer (Lemma 14).
- `Papers/arxiv_2604_27160/ParticularWeights.lean` (Sections 3.1–3.2): product, POD, and finite-order weights, DKS-type POD complete-monotonicity obstructions (Remark 2), complete monotonicity and $\mathcal{N}_\infty$/$\mathcal{A}_\infty$/$\mathcal{P}_\infty$ characterizations for product weights (Proposition 1), POD prefix-sum bounds (Lemma 15), and $\mathcal{S}_{\infty,C}$ summability criteria (Proposition 2).
- `Papers/arxiv_2604_27160/WeightInvariance.lean` (Section 3.3): invariance of finite-order weights under $T^\uparrow_{d,C}$ and $T^\downarrow_{d,C}$ (Remark 3), explicit product-weight transformations and non-invariance of POD weights (Remark 4), two-sided product-weight and POD-weight bounds (Propositions 3–4, Remarks 5–6), and finiteness characterization for the POD upper-bound constant $c$ (Remark 7).
- `Papers/arxiv_2604_27160/WeightDecay.lean` (Section 3.4): extremal dyadic prefix weight with $\mathrm{dec}(\boldsymbol{\gamma}) = \infty$ and $\mathrm{dec}(T^\uparrow_{\infty,1}\boldsymbol{\gamma}) = 0$ (Remark 8), and preservation of weight decay $\mathrm{dec}(T^\uparrow_{\infty,C}\boldsymbol{\gamma}) = \mathrm{dec}(\boldsymbol{\gamma})$ for POD, product, and finite-order weights (Proposition 5, Corollary 1, Proposition 6; cf. Remark 13).
- `Papers/arxiv_2604_27160/Embeddings.lean` (Section 1 `(2)` and Section 4): canonical scalar RKHS $H(M)$, contractive and restriction containments (Lemmas 16–18), weighted coordinate-product superposition kernels $M^{\boldsymbol{\eta},m}$ on maximal domains $\mathfrak{Z}^{\boldsymbol{\eta},m}$ (Remarks 9–11), finite- and infinite-dimensional contractive embedding and restriction theorems (Theorems 3–4), and strict domain inclusion $\mathfrak{Z}^{T^\uparrow_{\infty,1}\boldsymbol{\eta},m} \subsetneq \mathfrak{Z}^{\boldsymbol{\eta},m}$ on $[0,1]^{\mathbb{N}_+}$ (Remark 12).
- `Papers/arxiv_2604_27160/Applications.lean` (Section 5): deterministic and randomized worst-case errors, linear algorithms based on function evaluations, upper error bounds via $T^\uparrow_{d,C^\uparrow}$ (Corollary 2), lower error bounds via $T^\downarrow_{d,C^\downarrow}$ on $\mathcal{M}_d$ and maximal minorants in $\mathcal{W}_d$ (Lemmas 19–20, Corollary 3, Remark 14), and a joint infinite-dimensional non-vacuity witness on $[0,1]^{\mathbb{N}_+}$.
- `Papers/arxiv_2604_27160/AppendixA.lean` (Appendix A): Kurtz forward difference operators $\Delta'_v$, identity $\mathcal{M}(\mathcal{U}_d) = \mathcal{M}_d$ for $d \in \mathbb{N}_+ \cup \{\infty\}$ (Lemmas 21–22), completely monotonically decreasing functions on $[0,1]^d$, and the restriction bijection onto $\mathcal{M}_d$ on $\{0,1\}^d$ (Lemmas 23–24).
- `Papers/arxiv_2604_27160/AppendicesBC.lean` (Appendices B–C): bijection between finite measures on $\mathcal{U}_d$ and summable weights $\mathcal{S}_{d,1}$, cumulative distribution / density identities and measure-continuity derivation of $\sigma$-continuity on $\mathcal{U}_\infty$ (Appendix B), existence of maximal completely monotone minorants via Zorn's lemma (Lemma 25), and the $d = 2$ non-uniqueness example showing the minorant cone need not admit a greatest element (Example 1, Appendix C).
- `PaperLib/Analysis/PositiveDefinite/KernelSuperposition.lean`: paper-independent Schur / Hadamard Loewner monotonicity, countable nonnegative kernel superpositions, Aronszajn scalar contractive inclusion equivalence, finite tensor-product kernel monotonicity, and restriction RKHS embeddings.
