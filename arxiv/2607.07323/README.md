# Lattices and Semilattices Derived from Commutative Rings of Characteristic 2 Satisfying $x^{2^n} \approx x$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper by Ivan Chajda, Miroslav Kolařík, and Helmut Länger (`arXiv:2607.07323`).

## Formalization Notes

Source: Ivan Chajda, Miroslav Kolařík, and Helmut Länger, *Lattices and semilattices derived from commutative rings of characteristic $2$ satisfying the identity $x^{2^n}\approx x$*, `arXiv:2607.07323` (`Cha_Kol_Lae_Rings.tex`).

None. All definitions, lemmas, propositions, theorems, observations, and worked examples in `arXiv:2607.07323` formalized cleanly with their stated hypotheses and conclusions.

## Source & Attribution

- **Title**: *Lattices and semilattices derived from commutative rings of characteristic 2 satisfying the identity $x^{2^n}\approx x$*
- **Author(s)**: Ivan Chajda, Miroslav Kolařík, Helmut Länger
- **Copyright**: Copyright © 2026 Ivan Chajda, Miroslav Kolařík, Helmut Länger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.07323 (`arXiv:2607.07323v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

Every definition, lemma, proposition, theorem, observation, and worked example in `arXiv:2607.07323` (`Cha_Kol_Lae_Rings.tex`) is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **General Construction (Section 2)**:
   - Given a (not necessarily unitary) ring $(R, +, \cdot)$ of characteristic $2$ ($x + x = 0$) and an idempotent, commutative, associative binary operation $\wedge$ that distributes over $+$, defining $x \vee y := x + y + (x \wedge y)$ yields a distributive lattice $(R, \vee, \wedge)$ (`derivedDistribLattice`, Theorem 2.1(i)).
   - When $R$ is unitary and satisfies $x \wedge 1 = x$, adjoining $x' := x + 1$, $\bot := 0$, and $\top := 1$ yields a Boolean algebra $(R, \vee, \wedge, ', 0, 1)$ (`derivedBooleanAlgebra`, Theorem 2.1(ii)).
   - Every unitary ring satisfying $x^{2m} = x$ for some $m \ge 1$ has characteristic $2$ (`charTwo_of_pow_two_mul_eq_self`).

2. **Derived Meet-Semilattice (Section 3)**:
   - On any (not necessarily unitary) commutative ring $R$ of characteristic $2$ satisfying $x^{2^n} = x$ ($n \ge 1$), the binary term operation $x \wedge y := \sum_{i=1}^{q-1} x^i y^{q-i}$ ($q = 2^n$) makes $(R, \wedge)$ a meet-semilattice with least element $0$ whose induced order satisfies $x \le y \iff xy = x^2$ (`derivedSemilatticeInf`, `derivedOrderBot`, Theorem 3.4), together with all algebraic identities of `Lemma 3.1`, `Proposition 3.3`, order characterizations of `Lemma 3.5`, and non-distributivity counterexamples over $\mathbb{F}_{2^n}$ ($n > 1$) and $\mathbb{F}_4$ (`Example 3.6`).

3. **Derived Boolean Algebras in $\mathcal{V}_n$ (Section 4)**:
   - Using trace-dual normal bases $\{\alpha^{2^i}\}$ and $\{\beta^{2^j}\}$ of $\mathbb{F}_q$ over $\mathbb{F}_2$ (`exists_dualNormalBasis`), the binary term operation $x \wedge y := \sum_{i,j=0}^{n-1} \mathrm{Tr}(\alpha \beta_i \beta_j) x^{2^i} y^{2^j}$ induces a Boolean algebra structure on $\mathbb{F}_q$ (`fieldDerivedBooleanAlgebra`, `Lemma 4.1`–`Lemma 4.4`, `Proposition 4.5`, `Theorem 4.6`).
   - The variety $\mathcal{V}_n$ of unitary commutative rings of characteristic $2$ satisfying $x^{2^n} = x$ satisfies $\mathcal{V}_n = \mathsf{SP}(\{\mathbb{F}_q\})$ (`varietyV_iff_embeds_pi_galoisField`, `Proposition 4.7`), so the same binary ring term operation induces a Boolean algebra on every ring in $\mathcal{V}_n$ (`varietyV_exists_term_booleanAlgebra`, `Theorem 4.8`).

4. **Explicit Term Operations for $n \le 5$ (Section 5)**:
   - Explicit quotient field presentations $\mathbb{F}_{2^n} \cong \mathbb{Z}_2[x]/(f_n(x))$, dual normal bases, expanded binary term operations $\wedge$, and induced Boolean algebra instances on every $R \in \mathcal{V}_n$ for $n = 1, 2, 3, 4, 5$ (`Examples 5.1–5.5`).

## Module Map

| File | Paper Coverage |
|:--- |:--- |
| `Papers/arxiv_2607_07323.lean` | Top-level umbrella importing all modules below |
| `Papers/arxiv_2607_07323/GeneralConstruction.lean` | Section 2: `Theorem 2.1`, Frobenius identity, $x^{2m} = x$ characteristic-$2$ observation, `IsCharTwoPowRing`, `InVarietyV` |
| `Papers/arxiv_2607_07323/DerivedSemilattice.lean` | Section 3: `Lemma 3.1`, `Definition 3.2`, `Proposition 3.3`, `Theorem 3.4`, `Lemma 3.5`, `Example 3.6` |
| `Papers/arxiv_2607_07323/DerivedLattice.lean` | Section 4: `Lemma 4.1`–`Lemma 4.4`, `Proposition 4.5`, `Theorem 4.6`, `Proposition 4.7`, `Theorem 4.8` |
| `Papers/arxiv_2607_07323/SmallExamples.lean` | Section 5: `Examples 5.1–5.5` ($n = 1, 2, 3, 4, 5$) and non-field product ring verification |
