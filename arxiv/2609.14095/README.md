# A Rigidity Property of the Deformed $q$-Exponential Function

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Ronald Orozco López
- **Source**: `arXiv:2609.14095v1` (`2026-09-12`, *A Rigidity Property of the Deformed q-Exponential Function*)
- **Axiom Footprint**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero custom axioms, zero external pillar axioms, and zero conditional conjecture hypotheses.

## Formalization Notes

The notes below record three minor statement and proof-step discrepancies observed while formalizing Ronald Orozco López, *A Rigidity Property of the Deformed q-Exponential Function*, `arXiv:2609.14095v1` (`main.tex`). None of the three affects the validity of Lemma 2 or the main rigidity theorem (Theorem 1).

---

### 1. Intermediate Quartic Evaluation in the Proof of Lemma 2

- **Source location**: `arXiv:2609.14095v1`, Section 4.1, proof of Lemma 2 (`main.tex`, line 276).
- **Note**: Substituting $u = \frac{1 + q}{2}$ into the quartic diagonal polynomial $P_4(u, u; q)$, line 276 states

  $$P_4\!\left(\frac{1 + q}{2}, \frac{1 + q}{2}; q\right) = \frac{(1 + q)^2}{32}\bigl(5 + 4q + 14q^2 + 4q^3 + 5q^4\bigr).$$

  Expanding Eq. (5) (`main.tex`, line 161) at $n = 4$ gives

  $$P_4(u, u; q) = 2 u^6 - 2(1 + q + q^2 + q^3) u^3 + (1 + q + 2q^2 + q^3 + q^4) u^2,$$

  where both odd indices $k = 1$ and $k = 3$ contribute $-(1 + q + q^2 + q^3) u^3$. Evaluating at $u = \frac{1 + q}{2}$ yields

  $$P_4\!\left(\frac{1 + q}{2}, \frac{1 + q}{2}; q\right) = \frac{(1 + q)^2 (1 - q)^4}{32} = \frac{(1 + q)^2}{32}\bigl(1 - 4q + 6q^2 - 4q^3 + q^4\bigr)$$

  (the expression on line 276 differs by $\frac{(1 + q)^4 (1 + q^2)}{8}$, corresponding to subtracting only one of the two odd-index terms).
- **Counterexample under standing assumptions**: At $q = \frac{1}{2} \in (0, 1)$, $P_4(\frac{3}{4}, \frac{3}{4}; \frac{1}{2}) = \frac{9}{2048}$, whereas the displayed polynomial evaluates to $\frac{1629}{2048}$ (`Papers.arxiv_2609_14095.deformedCoeffPoly_four_midpoint_half_witness` in [`DeformedPolynomials.lean`](Papers/arxiv_2609_14095/DeformedPolynomials.lean)); in fact the two expressions differ for every $q \in (0, 1)$ (`Papers.arxiv_2609_14095.deformedCoeffPoly_four_midpoint_ne_claimed_of_pos`).
- **Formalized statement**: `Papers.arxiv_2609_14095.deformedCoeffPoly_four_midpoint` proves the exact identity $P_4(\frac{1 + q}{2}, \frac{1 + q}{2}; q) = \frac{(1 + q)^2 (1 - q)^4}{32}$. Because $\frac{(1 + q)^2 (1 - q)^4}{32} > 0$ for all $0 < q < 1$ (`Papers.arxiv_2609_14095.deformedCoeffPoly_four_midpoint_pos`), the statement of Lemma 2 holds unchanged (`Papers.arxiv_2609_14095.not_exists_deformedCoeffPoly_two_and_four_diag_eq_zero`).

---

### 2. Convergence Disk of Euler's First $q$-Exponential Specialization

- **Source location**: `arXiv:2609.14095v1`, Section 2.2 (`main.tex`, lines 105–107).
- **Note**: Lines 105–107 write

  $$e_q(z) = e_q(z, 1) = \sum_{n=0}^{\infty} \frac{z^n}{(q; q)_n} = \frac{1}{(z; q)_\infty}, \qquad \text{convergent in } |z| < \frac{1}{1 - q}.$$

  Under the standing assumption $0 < q < 1$, $(q; q)_n \to (q; q)_\infty \in (0, 1)$, so $\sum_{n=0}^{\infty} \frac{z^n}{(q; q)_n}$ has radius of convergence $1$ (`|z| < 1`), whereas $|z| < \frac{1}{1 - q}$ is the convergence disk of Jackson's $q$-factorial series $\sum_{n=0}^{\infty} \frac{z^n}{[n]_q!} = e_q((1 - q) z, 1)$.
- **Counterexample under standing assumptions**: At $q = \frac{1}{2} \in (0, 1)$ and $z = 1 \in \mathbb{C}$, $|z| = 1 < 2 = \frac{1}{1 - 1/2}$ holds, yet $\sum_{n=0}^{\infty} \frac{1^n}{(1/2; 1/2)_n}$ fails to be summable and $(1; 1/2)_\infty = 0$ (`Papers.arxiv_2609_14095.deformedQExpTerm_one_not_summable_at_one` in [`DeformedQExp.lean`](Papers/arxiv_2609_14095/DeformedQExp.lean)).
- **Amended statements**: `Papers.arxiv_2609_14095.hasSum_deformedQExpTerm_one` and `Papers.arxiv_2609_14095.deformedQExp_one` prove convergence and the product evaluation $e_q(z, 1) = \frac{1}{(z; q)_\infty}$ on $\lVert z \rVert < 1$ (with divergence for $\lVert z \rVert \ge 1$ in `Papers.arxiv_2609_14095.not_summable_deformedQExpTerm_one_of_one_le_norm`), while `Papers.arxiv_2609_14095.deformedQExp_one_mul_one_sub` proves convergence and evaluation of the rescaled $[n]_q!$ series $e_q((1 - q) z, 1)$ on $\lVert z \rVert < \frac{1}{1 - q}$.

---

### 3. Denominator Normalization in the Generalized Rogers–Ramanujan Specialization

- **Source location**: `arXiv:2609.14095v1`, Section 2.2 (`main.tex`, lines 130–133).
- **Note**: For $A, B \in \mathbb{R}$ with $A \ge 0$, lines 130–133 state that setting $u = q^{2A}$ and $z \mapsto q^{A + B} z$ in Eq. (1) gives

  $$\mathcal{R}_q^{(A, B)}(z) = e_q(q^{A + B} z, q^{2A}) = \sum_{n=0}^{\infty} q^{A n^2 + B n} \frac{z^n}{[n]_q!}.$$

  Because Eq. (1) has denominator $(q; q)_n = (1 - q)^n [n]_q!$ (as in the $A = 1, B = 0$ case on line 121), direct substitution produces denominator $(q; q)_n$ rather than $[n]_q!$.
- **Counterexample under standing assumptions**: At $q = \frac{1}{2} \in (0, 1)$, $A = 1 \ge 0$, $B = 0$, and $z = 1 \in \mathbb{C}$, both series are summable and take strictly different values (`Papers.arxiv_2609_14095.genRogersRamanujanQExp_ne_qFactorial_tsum_witness` in [`DeformedQExp.lean`](Papers/arxiv_2609_14095/DeformedQExp.lean)).
- **Amended statements**: `Papers.arxiv_2609_14095.genRogersRamanujanQExp_eq_tsum` proves $e_q(q^{A + B} z, q^{2A}) = \sum_{n=0}^{\infty} q^{A n^2 + B n} \frac{z^n}{(q; q)_n}$, and `Papers.arxiv_2609_14095.genRogersRamanujanQExp_mul_one_sub_eq_qFactorial_tsum` proves the $(1 - q)$-rescaled identity $e_q(q^{A + B} (1 - q) z, q^{2A}) = \sum_{n=0}^{\infty} q^{A n^2 + B n} \frac{z^n}{[n]_q!}$.

## Source & Attribution

- **Title**: *A Rigidity Property of the Deformed q-Exponential Function*
- **Author(s)**: Ronald Orozco López
- **Copyright**: Copyright © 2026 Ronald Orozco López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14095 (`arXiv:2609.14095`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For $0 < q < 1$ and deformation parameters $u, v \in \mathbb{C}$, the deformed $q$-exponential function

$$e_q(z, u) = \sum_{n=0}^{\infty} u^{\binom{n}{2}} \frac{z^n}{(q; q)_n}$$

unifies Jackson's $q$-exponentials $e_q(z) = e_q(z, 1)$ and $E_q(z) = e_q(z, q)$ together with Exton's $q$-exponential ($u = \sqrt{q}$) and the Rogers–Ramanujan family ($u = q^2$ and $u = q^{2A}$). This formalization establishes all propositions (Propositions 1–4), lemmas (Lemmas 1–3), and the main multiplicative inversion rigidity theorem (Theorem 1) of `arXiv:2609.14095v1`:

1. **Formal power series formulation**: Modeling $e_q(X, u)$ in $K\llbracket X \rrbracket$ via `Papers.arxiv_2609_14095.deformedQExpSeries` (well-defined for arbitrary $u, v \in \mathbb{C}$, including $|u| > 1$ where the analytic power series has radius of convergence zero), `Papers.arxiv_2609_14095.deformedQExpSeries_mul_neg_eq_one_iff` proves for $0 < q < 1$ and $u, v \in \mathbb{C}$ that

   $$e_q(X, u) e_q(-X, v) = 1 \iff (u, v) \in \{(1, q), (q, 1)\},$$

   alongside characteristic-zero field and normed-field generalizations (`Papers.arxiv_2609_14095.deformedQExpSeries_mul_neg_eq_one_iff_of_ne`, `Papers.arxiv_2609_14095.deformedQExpSeries_mul_neg_eq_one_iff_of_norm_lt_one`).
2. **Analytic unit-disk formulation**: Modeling the convergent series via `Papers.arxiv_2609_14095.deformedQExp`, `Papers.arxiv_2609_14095.deformedQExp_mul_neg_eq_one_on_ball_iff` proves for $0 < q < 1$ and $u, v \in \mathbb{C}$ that both series converge on the open unit disk $\lVert z \rVert < 1$ and satisfy $e_q(z, u) e_q(-z, v) = 1$ there if and only if $(u, v) \in \{(1, q), (q, 1)\}$.

All definitions and classical specializations in Section 2 are formalized, with the sole exception of the unnumbered background remark in Section 2.2 (`main.tex` lines 124–129) citing Gasper and Rahman's base-$q^5$ ${}_3\phi_2$ transformation for $\mathcal{R}_q(z)$, which is not used in the paper's proofs. Three minor statement and proof-step discrepancies in `arXiv:2609.14095v1` are documented with concrete counterexamples and amended identities in `## Formalization Notes`.

## Module Mapping

| Source Section (`arXiv:2609.14095v1`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Sections 1 & 2 (Eq. (1), Euler $e_q$ & $E_q$, Jackson inversion, Exton $\mathcal{E}_q$, Rogers–Ramanujan $\mathcal{R}_q$ & $\mathcal{R}_q^{(A, B)}$) | [`DeformedQExp.lean`](Papers/arxiv_2609_14095/DeformedQExp.lean) | `Papers.arxiv_2609_14095.deformedQExpSeries`, `Papers.arxiv_2609_14095.deformedQExp`, `Papers.arxiv_2609_14095.deformedQExp_one`, `Papers.arxiv_2609_14095.deformedQExp_self`, `Papers.arxiv_2609_14095.deformedQExp_one_mul_self_neg`, `Papers.arxiv_2609_14095.extonQExp_eq_phi11`, `Papers.arxiv_2609_14095.rogersRamanujanQExp_eq_ramanujanAq`, `Papers.arxiv_2609_14095.genRogersRamanujanQExp_eq_tsum` |
| Sections 3.1–3.2, 3.4 & 4 (Eqs. (2), (4)–(5), Propositions 2–4, Lemmas 1–3) | [`DeformedPolynomials.lean`](Papers/arxiv_2609_14095/DeformedPolynomials.lean) | `Papers.arxiv_2609_14095.deformedHomogPoly`, `Papers.arxiv_2609_14095.deformedCoeffPoly`, `Papers.arxiv_2609_14095.deformedCoeffPoly_eq_sum`, `Papers.arxiv_2609_14095.deformedCoeffPoly_two`, `Papers.arxiv_2609_14095.deformedCoeffPoly_three`, `Papers.arxiv_2609_14095.deformedCoeffPoly_two_and_three_eq_zero_branches`, `Papers.arxiv_2609_14095.deformedCoeffPoly_odd_diag`, `Papers.arxiv_2609_14095.deformedCoeffPoly_four_midpoint`, `Papers.arxiv_2609_14095.not_exists_deformedCoeffPoly_two_and_four_diag_eq_zero`, `Papers.arxiv_2609_14095.eq_jackson_pair_of_deformedCoeffPoly_two_three_eq_zero_complex` |
| Sections 3.1, 3.3 & 4 (Eq. (3), Eq. (6), Proposition 1, even-series parity, Theorem 1) | [`Rigidity.lean`](Papers/arxiv_2609_14095/Rigidity.lean) | `Papers.arxiv_2609_14095.rescale_mul_rescale_deformedQExpSeries_complex`, `Papers.arxiv_2609_14095.deformedQExpSeries_mul_rescale_neg_one_complex`, `Papers.arxiv_2609_14095.deformedQExpSeries_mul_neg_eq_one_iff_deformedCoeffPoly_eq_zero`, `Papers.arxiv_2609_14095.deformedQExp_mul_neg_self_eq_one_add_tsum_even`, `Papers.arxiv_2609_14095.deformedQExpSeries_mul_neg_eq_one_iff`, `Papers.arxiv_2609_14095.deformedQExp_mul_neg_eq_one_on_ball_iff` |
| Top-level umbrella | [`../arxiv-2609.14095.lean`](Papers/arxiv_2609_14095/) | Re-exports `DeformedPolynomials`, `DeformedQExp`, and `Rigidity` |
