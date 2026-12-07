# On Two Families of Period Integrals Related to Catalan's Constant

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Payman Eskandari
- **Source**: `arXiv:2609.26308v1` (2026), *On two families of period integrals related to Catalan's constant*
- **Umbrella module**: `Papers.arxiv_2609_26308` (`Papers/arxiv_2609_26308.lean`)

## Formalization Notes

- **Paper**: Payman Eskandari, *On two families of period integrals related to Catalan's constant*, `arXiv:2609.26308v1` (2026).

None.

## Source & Attribution

- **Title**: *On two families of period integrals related to Catalan's constant*
- **Author(s)**: Payman Eskandari
- **Copyright**: Copyright © 2026 Payman Eskandari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.26308 (`arXiv:2609.26308v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory provides a complete, unconditional formalization of `arXiv:2609.26308v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No `megatheorem` pillars or
conditional conjectures are assumed, and every section, definition, convergence characterization,
recurrence relation, base-case evaluation, proposition, corollary, and theorem of the paper is
formalized.

Catalan's constant $G = \sum_{n=0}^{\infty} (-1)^n / (2n + 1)^2$ is bridged in
`CatalanEvaluations.lean` via `TauCeti.Polylog.polylog_two_eq_integral` and
`TauCeti.Polylog.polylog_two_I_im` from `PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm`.

## Mathematical Overview

The paper relates two families of two-dimensional period integrals producing rational linear forms
in $1$ and Catalan's constant $G$:

1. **Motivic period integrals** over the simplex
   $\Delta = \{(x, y) \in \mathbb{R}^2 : x \ge 0,\; y \ge 0,\; 1 - x - y \ge 0\}$, defined using
   $$f(x, y) = x^2 y^2, \qquad g(x, y) = 1 - x^2 - y^2, \qquad h(x, y) = \prod_{\delta, \delta' \in \{\pm 1\}} (1 - \delta x - \delta' y) = g^2 - 4f,$$
   and reparametrized for $\varepsilon \in \{0, 1\}$ and $s, m, n \in \mathbb{Z}$ ($m, n, s + n \ge 0$) by
   $$I_\varepsilon(s, m, n) = \int_\Delta \left(\frac{4f}{g^2}\right)^s \left(\frac{h}{g^2}\right)^m f^n \frac{dx\,dy}{g^\varepsilon} = 4^s \int_\Delta \frac{f^{s+n} h^m}{g^{2s + 2m + \varepsilon}}\,dx\,dy.$$
2. **Hypergeometric period integrals** over the unit square $[0, 1]^2$, reparametrized for
   $s, m, n \in \mathbb{Z}$ ($m, n, s + n \ge 0$) by
   $$J(s, m, n) = \int_{[0, 1]^2} \frac{x^{m - 1/2} y^m (1 - x)^n (1 - y)^{n - 1/2}}{(1 - xy)^{n - s + 1}}\,dx\,dy.$$

The main result (Theorem 1.1 and its reformulation Theorem 2.1) proves that for all integers
$m, n \ge 0$ and $\varepsilon \in \{0, 1\}$ with $0 \le m \le 2n + 1 - \varepsilon$,
$$I_\varepsilon(0, m, n) = A_\varepsilon(m, n) \cdot J(n - m + 1 - \varepsilon, m, n),$$
where the Gamma-factor
$$A_\varepsilon(m, n) = 2^{-2n - 3} \frac{\Gamma(n + \frac{1}{2}) \Gamma(n + \frac{3}{2} - \varepsilon)}{\Gamma(2n - m + \frac{3}{2} - \varepsilon) \Gamma(m + \frac{1}{2})} \in \mathbb{Q}$$
simplifies on the Rivoal–Zudilin diagonal $n = m$ to $2^{-2m - 3}$.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| §1–§2 Setup & Convergence | `Papers/arxiv_2609_26308/Defs.lean`, `Papers/arxiv_2609_26308/DefsGamma.lean` | `motivicSimplex`, `motivicF`, `motivicG`, `motivicH`, `motivicH_eq_motivicG_sq_sub_four_motivicF`, sharp `↔` convergence criteria (`integrableOn_origMotivicIntegrand_iff`, `integrableOn_motivicIntegrand_iff`, `integrableOn_rzHypergeomIntegrand_iff`, `integrableOn_origHypergeomIntegrand_iff`, `integrableOn_hypergeomIntegrand_iff`), `gammaFactor`, `exists_rat_eq_gammaFactor`, shift-ratio and Legendre-duplication identities |
| §3 Motivic Recurrences | `Papers/arxiv_2609_26308/MotivicRecurrences.lean` | Pascal relation (`motivicIntegral_pascal`), Proposition 3.1 (`motivicIntegral_pole_reduction_one`, `motivicIntegral_pole_reduction_zero`), Corollary 3.3 (`motivicIntegral_zero_pole_reduction_first`, `motivicIntegral_zero_pole_reduction_second`), and $m = 0$ boundary Beta identities |
| §4 Hypergeometric Recurrences | `Papers/arxiv_2609_26308/HypergeomRecurrences.lean` | Pascal relation (`hypergeomIntegral_pascal`), Propositions 4.1–4.2 (`hypergeomIntegral_pole_reduction_first`, `hypergeomIntegral_pole_reduction_second`), Corollary 4.3 (`hypergeomPlaneIntegral_special_first`, `hypergeomPlaneIntegral_special_second`), Corollary 4.6 (`renormHypergeomIntegral_pole_reduction_first`, `renormHypergeomIntegral_pole_reduction_second`), and $m = 0$ boundary relation |
| §5.1–§5.2 Base Evaluations | `Papers/arxiv_2609_26308/CatalanEvaluations.lean` | $(\varepsilon, m) = (0, 0)$ Beta/factorial evaluations (`motivicPlaneIntegral_zero_zero_eq_factorial`, `renormHypergeomIntegral_zero_zero_eq_factorial`, `motivicPlaneIntegral_zero_zero_eq`) and Catalan-series evaluations $I_1(0, 0) = G$ (`motivicPlaneIntegral_one_zero_zero`) and $J_1(0, 0) = 8G$ (`hypergeomPlaneIntegral_one_zero_zero`) |
| §1, §2, §5.2–§5.4 Main Theorems | `Papers/arxiv_2609_26308/MainTheorem.lean` | Proposition 5.1 (`motivicPlaneIntegral_one_zero_recurrence`, `renormHypergeomIntegral_one_zero_recurrence`, `motivicPlaneIntegral_one_zero_eq`), $m = 1$ identity (`motivicPlaneIntegral_one_eq_renormHypergeomIntegral`), Theorem 2.1 (`motivicIntegral_zero_eq_gammaFactor_mul_hypergeomIntegral`), Theorem 1.1 (`motivic_eq_hypergeom_odd_pole`, `motivic_eq_hypergeom_even_pole`), diagonal $n = m$ identities (`motivic_eq_hypergeom_diag_odd_pole`, `motivic_eq_hypergeom_diag_even_pole`), and explicit rational linear forms in $1$ and $G$ |
