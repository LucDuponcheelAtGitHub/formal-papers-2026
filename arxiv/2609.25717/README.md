# A common interleaver for two antichain polynomials on $[k] \times P_{n,s}$ (`arXiv:2609.25717v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A common interleaver for two antichain polynomials on $[k] \times P_{n,s}$*
- **Author(s)**: Jian Ding, Lingen Ding
- **Copyright**: Copyright © 2026 Jian Ding, Lingen Ding (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.25717 (`arXiv:2609.25717v1`); arXiv math.CO (2026-09-22, v1)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, propositions, lemmas, corollaries, and theorems in `arXiv:2609.25717v1`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Posets, antichain polynomials, transfer polynomials, and Ferrers shapes** (`Papers/arxiv-2609.25717/Defs.lean`):
  - Finite chains $[m] = \{1, \dots, m\}$ (`Chain`), bundled antichains `Order.Antichain`, lower sets `LowerSet`, the antichain generating polynomial $\mathcal{N}_P(x)$ (`antichainPoly`), and the transfer polynomial $\mathcal{N}_I^k(x)$ (`transferPoly`, Eq. (3)).
  - Ideals $I(a, b) = (\{1\} \times [b]) \cup (\{2\} \times [a])$ of $[2] \times [n]$ (`idealAB`, Eq. (1)), two-row Ferrers shapes $P_{n,s} = I(s, n)$ (`ferrersIdeal`, `FerrersPoset`, Eq. (5)), boundary sums $\mathcal{L}^k_{n,s}(x)$ and $\mathcal{R}^k_{n,s}(x)$ (`LPoly`, `RPoly`, Eq. (2)), row-refined bivariate polynomial $\mathcal{F}^k_{n,s}(u, v)$ (`bivarF`, Eq. (6)), and diagonal specialization $f^k_{n,s}(x) = \mathcal{F}^k_{n,s}(x, x) = \mathcal{N}_{[k] \times P_{n,s}}(x)$ (`diagF`, `diagF_eq_antichainPoly`, Eq. (7)).
  - Interlacing $p \preceq q$ (`Interlaces`), common interleavers (`IsCommonInterleaver`), extended binomial coefficients (`chooseZ`), hypergeometric polynomials $H_{a,k}(x)$ (`HPoly`), integral/differential operators $J, T, Q_{a,k}$ (`JOp`, `TOp`, `QPoly`, Eq. (16)–(17), (20)), and Pick functions (`IsPickFunction`).
- **Transfer decomposition and endpoint identities** (`Papers/arxiv-2609.25717/Enumeration.lean`):
  - Transfer decomposition $\mathcal{N}_{[k] \times Q}(x) = \sum_{I \in J(Q)} \mathcal{N}_I^k(x)$ (`antichainPoly_prod_chain`, Eq. (4)).
  - Proposition 2.1 (Eq. (8)): $\mathcal{L}^k_{n,s}(x) = f^k_{n,s}(x)$ and $\mathcal{R}^k_{n,s}(x) = f^k_{n,s+1}(x) - f^k_{n,s}(x)$ (`LPoly_eq_diagF`, `RPoly_eq_diagF_sub`, `endpoint_identities`), coefficient nonnegativity (`coeff_LPoly_nonneg`, `coeff_RPoly_nonneg`), and $[x^1]\mathcal{R}^k_{n,s}(x) = k$ (`coeff_one_RPoly`, Eq. (36)).
- **Mixed-turn reflection bijection** (`Papers/arxiv-2609.25717/Reflection.lean`):
  - Lemma 2.2 (Eq. (12)–(13)): explicit involution between crossing quadruples of strictly increasing sequences and shifted quadruples (`card_crossing_quadruples`, `card_noncrossing_quadruples`, `card_noncrossing_quadruples_cast`).
- **Bivariate enumeration and rank-one factorization** (`Papers/arxiv-2609.25717/Bivariate.lean`):
  - Proposition 2.3 (Eq. (15)): exact $(u^r v^t)$-coefficient and bivariate sum formula for $\mathcal{F}^k_{n,s}(u, v)$ (`coeff_bivarF`, `bivarF_eq_sum_chooseZ`).
  - Corollary 2.4 (Eq. (18)): rank-one factorization $\mathcal{F}^k_{n,s}(u, v) = H_{n,k}(u) H_{s,k}(v) - \frac{(k+1)(s+1)}{nk} (T H_{n,k})(u)(T H_{s,k})(v)$ (`bivarF_eq_rankOne`).
- **Jacobi zeros, Pick functions, and rank-one pencil real stability** (`Papers/arxiv-2609.25717/StablePencil.lean`):
  - Adjacent-row identity (`TOp_HPoly_adj_eq`, Eq. (19)), Lemma 3.1 (Eq. (21)) Jacobi polynomial representation and simple negative zeros of $Q_{a,k}$ (`eval_QPoly_eq_jacobiPoly`, `QPoly_isPosLeadRealRooted`, `QPoly_roots_nodup`, `QPoly_root_neg`), Lemma 3.2 (Eq. (22)) differential relations (`HPoly_eq_QPoly_add_X_mul_derivative`, `TOp_HPoly_eq_X_mul_derivative`, `HPoly_succ_sub_HPoly`), Lemma 3.3 (Eq. (23)) Pick function property of $N_\lambda / C_\lambda$ (`C_lam_isPosLeadRealRooted_and_roots`, `N_lam_div_C_lam_isPickFunction`, `N_zero_div_C_zero_eq_zero`), and real stability of the rank-one bivariate pencil (`isRealStableBivariate_rankOnePencil`).
- **Main theorem and application to Conjecture 4.3** (`Papers/arxiv-2609.25717/Main.lean` & `Papers/arxiv-2609.25717.lean`):
  - Theorem 3.4 (Eq. (32)–(33)): rank-one factorization and real stability of $\Phi_\lambda(u, v) = \mathcal{F}^k_{n,s}(u, v) + \lambda(\mathcal{F}^k_{n,s+1}(u, v) - \mathcal{F}^k_{n,s}(u, v))$ (`bivarF_pencil_eq_rankOne`, `isRealStableBivariate_bivarF_pencil`).
  - Theorem 3.5 (`chudnovskySeymour_family_iff`, `chudnovskySeymour_pair`) and Lemma 3.6 (`splits_of_tendsto_coeff`).
  - Theorem 1.1 (Eq. (2)): compatibility and existence of a common interleaver for $\mathcal{L}^k_{n,s}(x)$ and $\mathcal{R}^k_{n,s}(x)$ (`isCompatiblePair_LPoly_RPoly`, `exists_commonInterleaver_LPoly_RPoly`), Ding–Dong Conjecture 4.3 at $s = n - 1$ (`antichainPoly_prod_two_chain_splits`), and an explicit non-vacuity witness at $(k, n, s) = (1, 2, 0)$ (`exists_commonInterleaver_witness_1_2_0`).
