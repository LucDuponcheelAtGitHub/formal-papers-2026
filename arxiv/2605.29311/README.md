# Weierstrass Semigroups at Totally Ramified Places of Degree One on Linearized Function Fields

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Weierstrass semigroups at totally ramified places of degree one on linearized function fields* by Huachao Zhang and Chang-An Zhao (`arXiv:2605.29311`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source `main_4_.tex` (`arXiv:2605.29311`, Huachao Zhang and Chang-An Zhao, *Weierstrass semigroups at totally ramified places of degree one on linearized function fields*). Each entry cites the exact source location, provides a Lean 4 counterexample constructed on a linearized function field satisfying all standing assumptions of Section 2.3 (Equation (1)), and points to the amended theorem proved in this formalization.

---

### 1. Omitted positivity requirement $\mathbf{a} \in \mathbb{N}^s$ in the multipoint preliminaries of Section 2.2

- **Source location**: `main_4_.tex:235, 237, 241` (definition of $\Gamma(P_1, \dots, P_s)$, Proposition 2.2, and Lemma 2.3).
- **Note**: Section 2 (`main_4_.tex:189`) fixes $\mathbb{N} = \{1, 2, \dots\}$ and $\mathbb{N}_0 = \{0, 1, \dots\}$, and Lemma 2.4 (`main_4_.tex:248`) asserts $\Gamma(P_1, \dots, P_s) \subseteq G(P_1) \times \dots \times G(P_s)$ (where $0 \notin G(P_i)$). However, the definition of $\Gamma(P_1, \dots, P_s)$ (`main_4_.tex:235`), Proposition 2.2 (`main_4_.tex:237`), and Lemma 2.3 (`main_4_.tex:241`) range over $\mathbf{a} \in \mathbb{N}_0^s$ (or $\mathbf{a} \in H(P_1, \dots, P_s) \subseteq \mathbb{N}_0^s$) without requiring $\mathbf{a} \in \mathbb{N}^s$ (i.e., $a_r > 0$ for all $r$). Allowing zero coordinates breaks all three statements:
  1. For any nonzero pole number $m \in H(P_1)$, the tuple $(m, 0) \in H(P_1, P_2)$ is minimal in fiber $i = 1$ (since $b \le (m, 0)$ and $b_1 = m$ forces $b = (m, 0)$) but not minimal in fiber $i = 2$ (since $(0, 0) \in H(P_1, P_2)$ satisfies $(0, 0) \prec (m, 0)$ with equal second coordinate $0$), giving a counterexample to Proposition 2.2 on $\mathbb{N}_0^s$.
  2. The zero tuple $\mathbf{0} = (0, \dots, 0) \in H(P_1, \dots, P_s)$ is minimal in every fiber and satisfies $\ell(0) = 1 = \ell(-P_i) + 1 = \ell(-P_i - P_j) + 1$ for all $i, j$ (since $\deg(-P_i) = -1 < 0$ and $\deg(-P_i - P_j) = -2 < 0$), yet $0 \notin G(P_1)$, contradicting Lemma 2.4 under the $\mathbb{N}_0^s$ definition of $\Gamma$ and Lemma 2.3 without $\mathbf{a} \in \mathbb{N}^s$.
- **Lean counterexample**: On the genus-$12$ linearized function field $y^4 + y^2 + y = x^2(x + 1)^2(x^2 + x + 1)/(x^3 + x + 1)$ over $\mathbb{F}_8$ (`Example56`) at the distinct rational places $Q_1, Q_2$ (with $m_{H(Q_1)} = 4$):
  - `Papers.arxiv_2605_29311.Example56.isMinimalInFiber_zero_four_zero` and `Example56.not_isMinimalInFiber_one_four_zero` (`ConcreteExamples.lean`),
  - `Papers.arxiv_2605_29311.Example56.isMinimalInFiber_zero_tuple`, `Example56.dim_sub_ofPoint_eq_sub_two_zero_tuple`, `Example56.not_isGap_zero_place`, and `Example56.zero_notMem_multipointGamma_two` (`ConcreteExamples.lean`).
- **Amended statements**: Requiring `∀ r, 0 < a r` (i.e., $\mathbf{a} \in \mathbb{N}^s$, as in Matthews' original definition) makes all four results in Section 2.2 hold unconditionally:
  - `FunctionField.Weierstrass.multipointGamma`, `FunctionField.Weierstrass.exists_isMinimalInFiber_iff_forall`, `FunctionField.Weierstrass.mem_multipointGamma_iff_dim`, `FunctionField.Weierstrass.mem_multipointGamma_iff_dim_of_mem`, and `FunctionField.Weierstrass.isGap_of_mem_multipointGamma` (`PaperLib/FieldTheory/FunctionField/WeierstrassSemigroup.lean`).

---

### 2. Missing exponent shift in the witnessing function of Corollary 4.3

- **Source location**: `main_4_.tex:573–579` (Corollary 4.3).
- **Note**: In the proof of Corollary 4.3 (`main_4_.tex:588–589`), writing $\lambda n_{l_k} = -1 + b_k p^n$ for $1 \le k \le u$ and setting $j_k = j'_k - i b_k$ yields the correct description of $\Gamma(Q_{l_1}, \dots, Q_{l_t})$ in `main_4_.tex:568–572`. However, substituting $j'_k = j_k + i b_k$ into the explicit witnessing function from Theorem 4.1 (`main_4_.tex:542`) shifts the exponent of $p_{l_k}(x)$ from $-j'_k$ to $-(j_k + i b_k)$ for $1 \le k \le u$. The displayed product in `main_4_.tex:577` retains the unshifted exponent $-j_k$, which does not in general have the stated pole divisor when $b_k \neq 0$.
- **Lean counterexample**: On the genus-$2$ linearized function field $y^2 + y = (x^2 + x + 1)^2 / (x^3(x + 1))$ over $\mathbb{F}_2$ (`p = 2, n = 1, s = 2, r = 1, n_1 = 3 \equiv 1 = n_2 \pmod{2}, n_0 = 0`, constructed in `Papers.arxiv_2605_29311.Cor43Counterexample`), taking $t = u = 2, \lambda = 1, i = 1, b_1 = 2, b_2 = 1, j_1 = 1, j_2 = 0$, the unshifted witness `Cor43Counterexample.unshiftedWitness` has pole divisor $3 D_0$ (`Cor43Counterexample.poles_unshiftedWitness`), whereas the claimed pole divisor is $3 Q_1 + Q_2$:
  - `Papers.arxiv_2605_29311.Cor43Counterexample.poles_unshiftedWitness_ne` (`ConcreteCurves.lean`).
- **Formalized statement**: Using exponent $-(j_k + i b_k)$ for $1 \le k \le u$ and $-j_k$ for $u + 1 \le k \le t$ gives the exact pole divisor $\sum_{k=1}^u (j_k p^n + i) Q_{l_k} + \sum_{k=u+1}^t (j_k p^n - i \lambda n_{l_k}) Q_{l_k}$:
  - `Papers.arxiv_2605_29311.poles_multipointWitness_some_equal` (`MultipointCorollaries.lean`).

---

### 3. Non-splitting of $L(Y) = Y^8 + Y^4 + Y^2 + Y$ over $\mathbb{F}_8$ in Example 5.2

- **Source location**: `main_4_.tex:821–823` (Example 5.2).
- **Note**: Example 5.2 states $F = \mathbb{F}_8(x, y)$ defined by $y^8 + y^4 + y^2 + y = x(x + 1)/(x^3 + x + 1)$ and applies Proposition 5.1. The standing hypothesis of Section 2.3 (`main_4_.tex:283`) requires $L(Y)$ to have all $p^n = 8$ roots in the constant field $K$. Over $\mathbb{F}_8 = \mathbb{F}_2[X]/(X^3 + X + 1)$ with primitive root $\alpha$, evaluating $L(\alpha) = \alpha^8 + \alpha^4 + \alpha^2 + \alpha = \alpha \neq 0$ shows that $Y^8 + Y^4 + Y^2 + Y$ does not split completely over $\mathbb{F}_8$. (As noted in `main_4_.tex:187`, extending the constant field to $\overline{\mathbb{F}}_8$ restores complete splitting; over $\mathbb{F}_8$ itself, replacing $L(Y)$ by the split degree-$8$ linearized polynomial $Y^8 + Y$ satisfies all standing assumptions.)
- **Lean counterexample**:
  - `Papers.arxiv_2605_29311.eval_gf8Alpha_trace16` and `Papers.arxiv_2605_29311.not_splits_trace16_gf8` (`ConcreteCurves.lean`).
- **Amended statements**: All displayed invariants ($G(Q_l)$, $H(Q_l)$, $m_{H(Q_l)} = 8$, $F_{H(Q_l)} = 15$, $\Gamma(Q_1, Q_2)$, $\Gamma(Q_1, Q_2, Q_3)$) hold verbatim both over $\overline{\mathbb{F}}_8$ for the exact equation $y^8 + y^4 + y^2 + y = x(x + 1)/(x^3 + x + 1)$ and over $\mathbb{F}_8$ for $y^8 + y = x(x + 1)/(x^3 + x + 1)$:
  - `Papers.arxiv_2605_29311.Example52AlgClosure.*` and `Papers.arxiv_2605_29311.Example52GF8.*` (`ConcreteCurves.lean`, `ConcreteExamples.lean`).

---

### 4. Omitted $s \ge 1$ condition in the multiplicity formula of Proposition 5.3(iii)

- **Source location**: `main_4_.tex:844` (Proposition 5.3(iii)).
- **Note**: Proposition 5.3 is stated for $n_0 > 0$ without assuming $s \ge 1$ (and Corollary 5.4 at `main_4_.tex:873–880` specializes the subsection to $s = 0$), claiming $m_{H(Q_\infty)} = p^n$. While the proof (`main_4_.tex:863`) explicitly writes "$s \ge 1$", when $s = 0$ (so $|I| = 1$) and $n_0 < p^n$, Corollary 3.7 gives $m_{H(Q_\infty)} = \min(p^n, n_0) = n_0 < p^n$.
- **Lean counterexample**: On the genus-$1$ curve $y^3 - y = x^2$ over $\mathbb{F}_3$ ($p = 3, n = 1, s = 0, r = 1, n_0 = 2 < 3$, constructed in `Papers.arxiv_2605_29311.Prop53Counterexample`), $(y)_\infty = 2 Q_\infty$ (`Prop53Counterexample.poles_genYUnit`), giving $m_{H(Q_\infty)} = 2 \neq 3$:
  - `Papers.arxiv_2605_29311.Prop53Counterexample.weierstrassMultiplicity_Q0` and `Prop53Counterexample.weierstrassMultiplicity_Q0_ne_pow` (`ConcreteExamples.lean`).
- **Amended statements**:
  - `Papers.arxiv_2605_29311.weierstrassMultiplicity_infty_separable_pos` (`if 1 ≤ s then p ^ n else min (p ^ n) n₀.toNat`) and `weierstrassMultiplicity_infty_separable_pos_of_pos` (assuming `1 ≤ s`) (`SeparableDenominator.lean`).

---

### 5. Missing factor $p^n$ on $j_0$ in the multipoint formula of Proposition 5.3

- **Source location**: `main_4_.tex:848` (Proposition 5.3).
- **Note**: In the displayed formula for $\Gamma(Q_\infty, Q_1, \dots, Q_t)$, the first coordinate is printed as $j_0 + i n_0$ rather than $j_0 p^n + i n_0$ (a typographical omission of the factor $p^n$; Example 5.6 at `main_4_.tex:917–919` computes with the intended expression $j_0 p^n + i n_0$).
- **Lean counterexample**: On the Example 5.6 curve $y^4 + y^2 + y = x^2(x + 1)^2(x^2 + x + 1)/(x^3 + x + 1)$ over $\mathbb{F}_8$ ($p^n = 4, n_0 = 3, s = t = 3$), taking $i = 2, j_0 = -1, j_1 = 1, j_2 = j_3 = 0$ evaluates $(j_0 + i n_0, j_1 p^n + i, j_2 p^n + i, j_3 p^n + i)$ to $(5, 6, 2, 2)$, which is not in $\Gamma(Q_\infty, Q_1, Q_2, Q_3)$:
  - `Papers.arxiv_2605_29311.Example56.not_mem_multipointGamma_infty_four_unscaled` (`ConcreteExamples.lean`).
- **Formalized statement**: With first coordinate $j_0 p^n + i n_0$:
  - `Papers.arxiv_2605_29311.multipointGamma_infty_separable_pos` (`SeparableDenominator.lean`) and `Example56.multipointGamma_infty_four` (`ConcreteExamples.lean`).

---

### 6. Misprinted tuple $(5, 1, 5)$ in $\Gamma(Q_1, Q_2, Q_3)$ in Example 5.6

- **Source location**: `main_4_.tex:913` (Example 5.6).
- **Note**: In the listing of $\Gamma(Q_1, Q_2, Q_3)$ for $y^4 + y^2 + y = x^2(x + 1)^2(x^2 + x + 1)/(x^3 + x + 1)$ over $\mathbb{F}_8$, the third tuple is printed as $(5, 1, 5)$ instead of $(1, 1, 5)$. At $i = 1$, Proposition 5.5 gives $j_1 + j_2 + j_3 = \lceil 3/4 \rceil = 1$, whose three nonnegative integer solutions yield $(5, 1, 1)$, $(1, 5, 1)$, and $(1, 1, 5)$; the tuple $(5, 1, 5)$ has $j_1 + j_2 + j_3 = 2 \neq 1$.
- **Lean counterexample**:
  - `Papers.arxiv_2605_29311.Example56.not_mem_multipointGamma_three_typo` (`ConcreteExamples.lean`).
- **Formalized statement**:
  - `Papers.arxiv_2605_29311.Example56.multipointGamma_three` (`ConcreteExamples.lean`).

## Source & Attribution

- **Title**: *Weierstrass semigroups at totally ramified places of degree one on linearized function fields*
- **Author(s)**: Huachao Zhang, Chang-An Zhao
- **Copyright**: Copyright © 2026 Huachao Zhang, Chang-An Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.29311 (`arXiv:2605.29311v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, lemmas, propositions, theorems, corollaries, and concrete examples in Sections 2–5 of `main_4_.tex` (`arXiv:2605.29311`) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms or open-conjecture assumptions. Six minor discrepancies identified in the source text are documented with formal counterexamples and amended statements in `## Formalization Notes`.

The formalization builds on canonical function-field and divisor carriers (`TauCeti.Place`, `TauCeti.Divisor`, `TauCeti.IsFunctionField`, `TauCeti.genus`, `TauCeti.riemannRochSpace`), linearized polynomial theory (`PaperLib.FieldTheory.Finite.LinearizedPolynomial`), and general single- and multipoint Weierstrass semigroup machinery (`PaperLib.FieldTheory.FunctionField.WeierstrassSemigroup`). All paper-specific declarations are scoped inside `namespace Papers.arxiv_2605_29311` and re-exported by [`Papers/arxiv_2605_29311.lean`](Papers/arxiv_2605_29311/).

## Module Overview

| Section / Topic | Source (`main_4_.tex`) | Lean Module(s) |
|:--- |:--- |:--- |
| General Weierstrass semigroups & minimal generating sets | §2.1–2.2 (Prop. 2.2, Lemmas 2.3–2.5, Thm. 2.6, Lemma 2.7) | [`PaperLib/FieldTheory/FunctionField/WeierstrassSemigroup.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/FieldTheory/FunctionField/WeierstrassSemigroup.lean) |
| Floor/ceiling identities | §2 (Lemma 2.1) | [`FloorCeil.lean`](Papers/arxiv_2605_29311/FloorCeil.lean) |
| Linearized function fields, ramification, genus & divisors | §2.3 (Equation (1), Principal Divisors) | [`LinearizedField.lean`](Papers/arxiv_2605_29311/LinearizedField.lean), [`LinearizedRamification.lean`](Papers/arxiv_2605_29311/LinearizedRamification.lean), [`LinearizedBasis.lean`](Papers/arxiv_2605_29311/LinearizedBasis.lean) |
| Direct-sum decomposition & dimension of `ℒ(D)` | §3 (Thm. 3.1, Cor. 3.2) | [`RiemannRochDim.lean`](Papers/arxiv_2605_29311/RiemannRochDim.lean) |
| One-point gaps, semigroups, multiplicity, Frobenius & symmetry | §3 (Lemma 3.3, Prop. 3.4, Cors. 3.5–3.7, Thm. 3.8) | [`OnePointWeierstrass.lean`](Papers/arxiv_2605_29311/OnePointWeierstrass.lean) |
| Multipoint minimal generating sets `Γ(Q_{l_1}, …, Q_{l_t})` | §4 (Prop. 4.4, Lemma 4.5, Def. 4.6, Props. 4.7–4.8, Thm. 4.1) | [`MultipointWitness.lean`](Papers/arxiv_2605_29311/MultipointWitness.lean), [`MultipointWeierstrass.lean`](Papers/arxiv_2605_29311/MultipointWeierstrass.lean) |
| Specializations at `λ = -1` and congruent multiplicities | §4 (Cors. 4.2–4.3) | [`MultipointCorollaries.lean`](Papers/arxiv_2605_29311/MultipointCorollaries.lean) |
| Separable-denominator propositions & `s = 0` corollary | §5 (Prop. 5.1, Prop. 5.3, Cor. 5.4, Prop. 5.5) | [`SeparableDenominator.lean`](Papers/arxiv_2605_29311/SeparableDenominator.lean) |
| Concrete finite-field curves, Examples 5.2 & 5.6, and discrepancy witnesses | §2.2 & §5 (Examples 5.2 & 5.6; witnesses for §2.2, Cor. 4.3, Prop. 5.3) | [`ConcreteCurves.lean`](Papers/arxiv_2605_29311/ConcreteCurves.lean), [`ConcreteExamples.lean`](Papers/arxiv_2605_29311/ConcreteExamples.lean) |
