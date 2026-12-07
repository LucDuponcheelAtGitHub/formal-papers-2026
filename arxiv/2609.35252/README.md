# Weak Hall's Conjecture, Approximation Gains, and Continued Fractions (`arXiv:2609.35252`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **R. Laniewski and K. Müller**, *"Weak Hall's conjecture, approximation gains, and continued fractions"*, `arXiv:2609.35252` (September 28, 2026).

## Source & Attribution

- **Title**: *Weak Hall's conjecture, approximation gains, and continued fractions*
- **Author(s)**: R. Laniewski, K. Müller
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.35252 (`arXiv:2609.35252v1`); arXiv math.NT (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2609_35252/` and `Papers/arxiv_2609_35252.lean` live inside `namespace Papers.arxiv_2609_35252` and verify under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems.

Open number-theoretic conjectures studied in the paper are represented strictly as `Prop` predicates and passed as explicit hypotheses on conditional results:

- `Int.WeakHallConjecture` (`PaperLib.NumberTheory.Diophantine.HallConjecture`): Conjecture 1.1, together with its multiplicative-constant equivalence `Int.weakHallConjecture_iff_exists_pos_const` (§1).
- `TauCeti.AbcConjecture` and `TauCeti.AbcConjectureWithExponent` (`TauCeti.NumberTheory.AbcConjecture`): the Masser–Oesterlé $abc$ conjecture and its exponent-$\kappa$ form (§4, §6).
- `WeierstrassCurve.SemistableSzpiroConjecture` (`PaperLib.AlgebraicGeometry.EllipticCurve.SemistableSzpiro`): Szpiro's conjecture $|\Delta_{\min}(E)| \ll_\varepsilon N_E^{6 + \varepsilon}$ for semistable elliptic curves $E / \mathbb{Q}$, together with Oesterlé's derivations of `TauCeti.AbcConjectureWithExponent (3 / 2)` via the Frey curve and `TauCeti.AbcConjectureWithExponent (6 / 5)` via its quotients by subgroups of order $2$ (`PaperLib.AlgebraicGeometry.EllipticCurve.FreyTwoIsogeny`, §4 Remark 4.3).

## Module Map

| Module | Paper Section | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_35252/Solutions.lean` | §2 | Mordell solutions $(x, y, k)$ ($y^2 = x^3 + k$, $x, y \ge 1$, $k \ne 0$), primitivity $\gcd(x, y) = 1$, invariants $M = \max\{x^3, y^2\}$, $P = x y \lvert k \rvert \ge 2$, $N = \mathrm{rad}(x y \lvert k \rvert) \ge 2$, gains $G_a$, $G_p$, Hall exponent $c = \log \lvert k \rvert / \log x$, quality $X = \log M / \log N$, and Lemma 2.2 (`\label{lem:mordelltriple}`, `\label{eq:product}`: $X = G_a G_p$, $G_p \ge 1$, $G_a \le X$). |
| `Papers/arxiv_2609_35252/HallGain.lean` | §3 | Critical exponent $\gamma(\kappa) = 3/\kappa - 5/2$, universal floor $G_a > 6/11$, Proposition 3.2, Theorem 3.1 (`\label{thm:hallgain}`: equivalence of Weak Hall's conjecture with finiteness of $\{s \mid G_a > 1 + \varepsilon\}$), Remark 3.3 (`\label{rem:threequarters}`: optimality of $3/4$ via $(n, 1, 1 - n^3)$), and Remark 3.4 (`\label{rem:critical}`: sequential limit correspondence and counterexamples). |
| `Papers/arxiv_2609_35252/AbcSzpiro.lean` | §4 | Set-wise $abc$ inequality with exponent $\kappa$ and equivalence with `TauCeti.AbcConjectureWithExponent`, Corollary 4.1, Remark 4.2 (`\label{rem:nonprimitive}`: non-primitive extension via $g = \gcd(x^3, y^2)$, full implication `TauCeti.AbcConjecture → Int.WeakHallConjecture`, and Elkies's $\gcd(x, y) = 3$ solution), Remark 4.3 (`\label{rem:szpiro}`: consequences of `WeierstrassCurve.SemistableSzpiroConjecture` at exponents $3/2$ and $6/5$), and Remark 4.4 (`\label{rem:normalized}`, `\label{eq:normalized-power}`: quadratic-approximation product $P' = x^2 y \lvert k \rvert$, $\log N / \log x \to 3$, and $G_p' \to 4/3$). |
| `Papers/arxiv_2609_35252/ContinuedFractions.lean` | §5–§6 | Complete quotients and convergent error identity, Proposition 5.1, Proposition 5.2, $u = 2\sqrt{x} + O(x^{-2})$, equivalence of primitive weak Hall with partial-quotient bounds $a_{n+1}(\sqrt{x}) \ge x^\delta$, the explicit example $5234^3 + 17 = 378661^2$, and the unconditional and `TauCeti.AbcConjecture`-conditional gain and partial-quotient asymptotics of Question 6.1. |
| `Papers/arxiv_2609_35252.lean` | Umbrella | Re-exports all four paper modules. |
