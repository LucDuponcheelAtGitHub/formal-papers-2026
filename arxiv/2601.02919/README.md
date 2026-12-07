# Compositional Inverses of Six Classes of Permutation Polynomials (`arXiv:2601.02919v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor statement discrepancies observed while formalizing Rajesh P. Singh, Dinesh
Kumar, and Jitendra Prakash, *Inverses of six classes of permutation polynomials of the form
$x+\gamma\operatorname{Tr}_q^{q^2}(h(x))$ over finite fields of even characteristic*
(`arXiv:2601.02919v2`, compiled source `inverse-10-01-26.tex`). Each item below is accompanied by a
compiling finite-field counterexample in `Papers/arxiv_2601_02919/ConcreteFields.lean` and the
corresponding amended theorem in `namespace Papers.arxiv_2601_02919`.

Note on $f_5$/$f_6$ subscripting: the manuscript itself swaps the $f_5$ and $f_6$ subscripts between
Section 1 (`Theorem 1.5` uses $f_5(x) = x + \gamma\operatorname{Tr}_q^{q^2}(x + x^{q+2})$ and
`Theorem 1.6` uses $f_6(x) = x + \gamma\operatorname{Tr}_q^{q^2}(x^2 + x^{q+2})$) and Section 3
(`Theorem 3.5` uses $f_5(x) = x + \gamma\operatorname{Tr}_q^{q^2}(x^2 + x^{q+2})$ and `Theorem 3.6`
uses $f_6(x) = x + \gamma\operatorname{Tr}_q^{q^2}(x + x^{q+2})$). The Lean formalization follows
Section 3's convention throughout (`permF5` for $x + \gamma\operatorname{Tr}_q^{q^2}(x^2 + x^{q+2})$
and `permF6` for $x + \gamma\operatorname{Tr}_q^{q^2}(x + x^{q+2})$).

1. **`Theorem 1.5` (`inverse-10-01-26.tex:119-122`, $f_5(x) = x + \gamma\operatorname{Tr}_q^{q^2}(x + x^{q+2})$ at $m = 1$)**:
   - **Manuscript statement**: For odd $m$ and $q = 2^m$, $f_5(x) = x + \gamma\operatorname{Tr}_q^{q^2}(x + x^{q+2})$ (labeled $f_6$ in Section 3, `Theorem 3.6`) permutes $\mathbb{F}_{q^2}$ if and only if $\gamma \in \mathbb{F}_{2^2} \setminus \{1\}$.
   - **Observation**: At the smallest odd exponent $m = 1$ ($q = 2$, $\mathbb{F}_{q^2} = \mathbb{F}_4$), every $x \in \mathbb{F}_4$ satisfies $x^{q+2} = x^4 = x$, so $x + x^{q+2} = 0$ in characteristic $2$ and the polynomial reduces to $x$, which permutes $\mathbb{F}_4$ for every $\gamma \in \mathbb{F}_4$, including $\gamma = 1 \notin \mathbb{F}_{2^2} \setminus \{1\}$.
   - **Counterexample & formalized statement**: `erratum_intro_thm5_m1_gamma_one` in `ConcreteFields.lean`; `isPermutation_permF6_iff_of_odd_of_one_lt` (for odd $m > 1$) and `isPermutation_permF6_iff_of_odd` (characterizing all odd $m$ via `m = 1 ∨ (γ ∈ subfieldFour L hK ∧ γ ≠ 1)`) in `PermutationCriteria.lean`.

2. **`Theorem 1.6` (`inverse-10-01-26.tex:123-126`, $f_6(x) = x + \gamma\operatorname{Tr}_q^{q^2}(x^2 + x^{q+2})$ at $m = 1$)**:
   - **Manuscript statement**: For odd $m$ and $q = 2^m$, $f_6(x) = x + \gamma\operatorname{Tr}_q^{q^2}(x^2 + x^{q+2})$ (labeled $f_5$ in Section 3, `Theorem 3.5`) permutes $\mathbb{F}_{q^2}$ if and only if $\gamma \in \mathbb{F}_{2^2} \setminus \{1\}$.
   - **Observation**: At $m = 1$ ($q = 2$, $\mathbb{F}_{q^2} = \mathbb{F}_4$), $x^2 + x^4 = \operatorname{Tr}_2^4(x)^2 \in \mathbb{F}_2$, whose relative trace $\operatorname{Tr}_2^4$ vanishes identically on $\mathbb{F}_4$. Thus the polynomial reduces to $x$ and permutes $\mathbb{F}_4$ for $\gamma = 1$ as well.
   - **Counterexample & formalized statement**: `erratum_intro_thm6_m1_gamma_one` in `ConcreteFields.lean`; `isPermutation_permF5_iff_of_odd_of_one_lt` and `isPermutation_permF5_iff_of_odd` in `PermutationCriteria.lean`.

3. **`Lemma 2.2` (`inverse-10-01-26.tex:143-149`, omitted nonzero hypotheses on $\beta, \delta$)**:
   - **Manuscript statement**: Let $q = 2^m$ and $\beta, \delta \in \mathbb{F}_{q^2}$ satisfy $\beta \neq c\delta$ for all $c \in \mathbb{F}_q^*$. Then $\beta\delta^q + \delta\beta^q \neq 0$.
   - **Observation**: The displayed statement omits $\beta \neq 0$ and $\delta \neq 0$, which are stated in `Lemma 2.3` (`inverse-10-01-26.tex:152`: $\beta, \delta \in \mathbb{F}_{q^2}^*$) and used in the proof of `Lemma 2.2` (`inverse-10-01-26.tex:147-148`) when forming $\beta\delta^{-1}$ and concluding $c \in \mathbb{F}_q^*$. Without $\beta \neq 0$ and $\delta \neq 0$, the pair $(\beta, \delta) = (0, 1)$ satisfies $0 \neq c \cdot 1$ for every $c \in \mathbb{F}_q^*$ while $\beta\delta^q + \delta\beta^q = 0$.
   - **Counterexample & formalized statement**: `erratum_lem1_zero_beta_m3` in `ConcreteFields.lean`; `mul_pow_two_pow_add_mul_pow_two_pow_ne_zero` (assuming `β ≠ 0` and `δ ≠ 0`) in `LinearizedBasis.lean`.

4. **`Theorem 3.3` (`inverse-10-01-26.tex`, Section 3, trace argument parenthesization in $f_3^{-1}$)**:
   - **Manuscript statement**: The displayed statement of `Theorem 3.3` writes the $\operatorname{Tr}_q^{q^2}(\gamma) = 1$ branch of $f_3^{-1}(x)$ as $\operatorname{Tr}_q^{q^2}(1+\gamma)x + \gamma(\operatorname{Tr}_q^{q^2}(x))^t$.
   - **Observation**: In characteristic $2$, $\operatorname{Tr}_q^{q^2}(1) = 0$, so when $\operatorname{Tr}_q^{q^2}(\gamma) = 1$ the scalar $\operatorname{Tr}_q^{q^2}(1 + \gamma)$ equals $1$, and the unparenthesized polynomial $x + \gamma(\operatorname{Tr}_q^{q^2}(x))^t$ evaluates at $x = \gamma \neq 0$ to $\gamma + \gamma \cdot 1^t = 0$, colliding with $0 \mapsto 0$. As derived at the end of the proof of `Theorem 3.3`, the intended expression is $\operatorname{Tr}_q^{q^2}((1+\gamma)x) + \gamma(\operatorname{Tr}_q^{q^2}(x))^t$.
   - **Counterexample & formalized statement**: `erratum_thm3_3_unparenthesized_trace_m3` in `ConcreteFields.lean`; `invG3TraceOne` and `isCompositionalInverse_permF3_invG3TraceOne` in `Defs.lean` and `InversesCubic.lean`.

5. **`Lemma 2.1` and `Theorem 3.3`–`Theorem 3.6` (`inverse-10-01-26.tex`, Sections 2–3, positivity of $t$ when $m = 1$)**:
   - **Manuscript statement**: The displayed statements of `Lemma 2.1` (`inverse-10-01-26.tex:135-137`) and `Theorem 3.3`–`Theorem 3.6` characterize the cubic-inverse exponent $t$ solely by $3t \equiv 1 \pmod{2^m - 1}$, whereas the proof bodies of `Theorem 3.3` and `Theorem 3.4` specify `"Let $t$ be a positive integer satisfying $3t \equiv 1 \mod{(2^m-1)}$."`
   - **Observation**: For every $m > 1$, $2^m - 1 > 1$, so any non-negative integer $t$ satisfying $3t \equiv 1 \pmod{2^m - 1}$ automatically satisfies $t > 0$ (`pos_of_three_mul_modEq_one`). At the odd boundary $m = 1$, however, the modulus is $2^1 - 1 = 1$, so $t = 0$ satisfies $3 \cdot 0 \equiv 1 \pmod 1$ while the $0$-th polynomial power $P(X)^0 = 1$ is constant, causing $X^0$ over $\mathbb{F}_2$ and the $t = 0$ specializations of $f_3^{-1}, f_4^{-1}, f_5^{-1}, f_6^{-1}$ over $\mathbb{F}_4$ to fail injectivity.
   - **Counterexample & formalized statement**: `erratum_zero_exp_m1` in `ConcreteFields.lean`; `isCompositionalInverse_X_cube`, `isCompositionalInverse_permF3_invG3TraceOne`, `isCompositionalInverse_permF4_invG4TraceOne`, `isCompositionalInverse_permF5_invG5`, and `isCompositionalInverse_permF6_invG6` (requiring `0 < t`, accompanied by `_of_one_lt` corollaries deducing `0 < t` automatically when `1 < m` and `_cubicInvExp` specializations using the positive canonical witness `cubicInvExp m = (2 * 2 ^ m - 1) / 3` for all odd $m \ge 1$).

## Source & Attribution

- **Title**: *Inverses of six classes of permutation polynomials of the form $x+\gamma\operatorname{Tr}_q^{q^2}(h(x))$ over finite fields of even characteristic*
- **Author(s)**: Rajesh P. Singh, Dinesh Kumar, Jitendra Prakash
- **Copyright**: Copyright © 2026 Rajesh P. Singh, Dinesh Kumar, Jitendra Prakash (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.02919 (`arXiv:2601.02919v2`, `arXiv:2601.02919`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes in Lean 4 (`namespace Papers.arxiv_2601_02919`) the definitions,
auxiliary lemmas, six permutation polynomial characterizations, and six explicit compositional
inverse theorems in Sections 1, 2, and 3 of Rajesh P. Singh, Dinesh Kumar, and Jitendra Prakash,
*Inverses of six classes of permutation polynomials of the form
$x+\gamma\operatorname{Tr}_q^{q^2}(h(x))$ over finite fields of even characteristic*
(`arXiv:2601.02919v2`, `inverse-10-01-26.tex`).

Every declaration in `Papers.arxiv_2601_02919` is verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved
conjecture hypotheses. In particular, all six permutation polynomial criteria from Jiang et al.
(*Finite Fields Appl.* 101, 2025, 102522) recalled in Section 1 (`Theorem 1.1`–`Theorem 1.6`) are
proved directly from finite-field first principles in `PermutationCriteria.lean`, and the
abbreviated proof sketches for `Theorem 3.5` and `Theorem 3.6` in Section 3 are completed in full in
`InversesOdd.lean`. Five minor statement discrepancies in the manuscript (boundary behavior at
$m = 1$ in `Theorem 1.5` and `Theorem 1.6`, omitted nonzero hypotheses in `Lemma 2.2`, trace
parenthesization in `Theorem 3.3`, and positivity of the modular inverse exponent $t$ when $m = 1$
in `Lemma 2.1` and `Theorem 3.3`–`Theorem 3.6`) are documented with compiling finite-field
counterexamples in `## Formalization Notes` and `ConcreteFields.lean`.

## Mathematical Formulation & Canonical Carriers

Results are stated universe-polymorphically over an arbitrary quadratic extension of fields
`{K L : Type*} [Field K] [Field L] [Algebra K L]` satisfying `hK : Nat.card K = 2 ^ m` and
`hfin : Module.finrank K L = 2`, using upstream `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- Permutation polynomials via `Polynomial.IsPermutation` and `Polynomial.IsPermutation.toEquiv`
  (`PaperLib.FieldTheory.Finite.PermutationPolynomial`).
- $q$-linearized polynomials via `Polynomial.IsQLinearized`
  (`PaperLib.FieldTheory.Finite.LinearizedPolynomial`).
- Field trace and norm via `Algebra.trace K L`, `Algebra.norm K`, and finite-field subfield
  lattices `IntermediateField.frobeniusPow` (`PaperLib.FieldTheory.Finite.SubfieldLattice`).
- Concrete finite-field towers $\mathbb{F}_{2^{2m}} / \mathbb{F}_{2^m}$ via `GaloisField 2 (2 * m)`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2601_02919/Defs.lean` | `IsCompositionalInverse`, reduced uniqueness `existsUnique_compositionalInverse_degree_lt` (`inverse-10-01-26.tex:66-67`), `tracePoly`, `tMap`, `tInvMap`, `permF1`..`permF6`, and inverse polynomials `invG1`..`invG6` (`invG3Base`, `invG3TraceOne`, `invG3`, `invG4Base`, `invG4TraceOne`, `invG4`). |
| `Papers/arxiv_2601_02919/QuadraticTrace.lean` | Characteristic-two quadratic extension identities, `algebraMap_trace_eq_eval_tracePoly`, $\operatorname{Tr}_q^{q^2}(x^3 + x^{q+2}) = (\operatorname{Tr}_q^{q^2}(x))^3$, `{1, α}` basis coordinate uniqueness, and the four-element subfield `subfieldFour`. |
| `Papers/arxiv_2601_02919/LinearizedBasis.lean` | Section 2 auxiliary results (`Lemma 2.1`–`Lemma 2.4`, `inverse-10-01-26.tex:131-228`): linearized scaled trace maps, cubic monomial inverse `isCompositionalInverse_X_cube`, Frobenius determinant `mul_pow_two_pow_add_mul_pow_two_pow_ne_zero`, $2 \times 2$ Frobenius matrix row elimination (`frobSystemMatrix`, `frobRowElimMatrix`), `isCompositionalInverse_tMap_tInvMap`, and `trace_mul_tInvMap`. |
| `Papers/arxiv_2601_02919/PermutationCriteria.lean` | Section 1 permutation polynomial criteria (`Theorem 1.1`–`Theorem 1.6`, `inverse-10-01-26.tex:79-126`): trace-fiber reduction `bijective_add_mul_algebraMap_trace_iff`, `isPermutation_permF1_iff`..`isPermutation_permF4_iff`, and odd-degree criteria `isPermutation_permF6_iff_of_odd_of_one_lt`, `isPermutation_permF6_iff_of_odd`, `isPermutation_permF5_iff_of_odd_of_one_lt`, and `isPermutation_permF5_iff_of_odd`. |
| `Papers/arxiv_2601_02919/InversesCubic.lean` | Section 3 first four compositional inverse theorems (`Theorem 3.1`–`Theorem 3.4`, `inverse-10-01-26.tex`): `isCompositionalInverse_permF1_invG1`, `isCompositionalInverse_permF2_invG2`, `isCompositionalInverse_permF3_invG3Base`, `isCompositionalInverse_permF3_invG3TraceOne`, `isCompositionalInverse_permF3_invG3`, `isCompositionalInverse_permF4_invG4Base`, `isCompositionalInverse_permF4_invG4TraceOne`, and `isCompositionalInverse_permF4_invG4`. |
| `Papers/arxiv_2601_02919/InversesOdd.lean` | Section 3 fifth and sixth compositional inverse theorems (`Theorem 3.5`–`Theorem 3.6`, `inverse-10-01-26.tex`): `{1, γ}` coordinate expansions, cubic coordinate equivalences, `isCompositionalInverse_permF5_invG5`, and `isCompositionalInverse_permF6_invG6` (plus `_of_one_lt` and `_cubicInvExp` specializations). |
| `Papers/arxiv_2601_02919/ConcreteFields.lean` | Concrete `GaloisField` instantiations on $\mathbb{F}_{64}/\mathbb{F}_8$ (`m = 3`), $\mathbb{F}_{16}/\mathbb{F}_4$ (`m = 2`), and $\mathbb{F}_4/\mathbb{F}_2$ (`m = 1`), verifying joint non-degenerate satisfiability and providing compiling counterexamples for all items in `## Formalization Notes`. |
