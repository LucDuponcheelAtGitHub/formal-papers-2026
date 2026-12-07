# Formalization of `arXiv:2609.25098v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Doron Zeilberger's article *"Approximating Pi (and other constants) by Radicals in the Footsteps of Rabbi Abraham Ibn Ezra and Guru RSJ Reddy"* (`arXiv:2609.25098v1`).

## Formalization Notes

Source: Doron Zeilberger, *"Approximating Pi (and other constants) by Radicals in the Footsteps of Rabbi Abraham Ibn Ezra and Guru RSJ Reddy"* (`arXiv:2609.25098v1`, `reddy.tex`).

None.

## Source & Attribution

- **Title**: *Approximating Pi (and other constants) by Radicals in the Footsteps of Rabbi Abraham Ibn Ezra and Guru RSJ Reddy*
- **Author(s)**: Doron Zeilberger
- **Copyright**: Copyright © 2026 Doron Zeilberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.25098 (`arXiv:2609.25098v1`); arXiv math.HO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations and proofs are verified in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Ibn Ezra approximations (`IbnEzra.lean`)**: Formalizes Proposition 1 (`(20 / 9) * √2` is the unique best approximation to `π` of the form `(a / b) * √2` with positive integers `a, b` and `b < 77`), sharpness of `b < 77` via `(171 / 77) * √2`, Lagrange's continued-fraction best-approximation theorem of the second kind (`isStrictBestIbnEzraApprox_of_convergent`), and exact verification of the first twenty continued fraction convergents of `π / √2` together with their strict champion optimality.
- **RSJ Reddy approximations (`Reddy.lean`)**: Formalizes Proposition 2 (Reddy's "Cosmic Pi" `(14 - √2) / 4` is the unique best approximation to `π` of the form `(a - b * √2) / c` with positive integers `a, b, c` and `b, c ≤ 6`), sharpness of `b, c ≤ 6` at `K = 8` via `(35 - 7 * √2) / 8`, and exact optimality and error bounds for `BestRad(Pi, sqrt(2), K)` at `K ∈ {10, 20, 40, 100}`.
- **PSLQ integer-relation approximations (`PSLQApprox.lean`, `ConstantBounds.lean`)**: Proves unconditional certified decimal accuracy bounds for all nine PSLQ approximations `seq(BestRadF(Pi, sqrt(2), i), i = 2..10)` of `π`, as well as unconditional 10-decimal-place and 20-decimal-place agreement bounds for `BestRadF(Zeta(3), gamma, 10)` and `BestRadF(Zeta(3), gamma, 20)` from certified 21-digit bounds on `ζ(3)` and Euler's constant `γ`.

## Module Map

- `Papers/arxiv_2609_25098.lean`: Top-level module re-exporting all submodules.
- `Papers/arxiv_2609_25098/Defs.lean`: Core definitions (`ibnEzraApprox`, `IsBestIbnEzraApprox`, `IsStrictBestIbnEzraApprox`, `reddyApprox`, `IsBestReddyApprox`, `IsUniqueBestReddyApprox`), high-precision bounds on `√2` and `π / √2`, and finite integer optimality certificates.
- `Papers/arxiv_2609_25098/IbnEzra.lean`: Proposition 1, sharpness at `b = 77`, continued-fraction champion theorem, and the first twenty convergents of `π / √2`.
- `Papers/arxiv_2609_25098/Reddy.lean`: Proposition 2, sharpness at `K = 8`, and `BestRad(Pi, sqrt(2), K)` for `K = 10, 20, 40, 100`.
- `Papers/arxiv_2609_25098/ConstantBounds.lean`: Certified 21-decimal-digit bounds on `ζ(3)` and Euler's constant `γ` via odd-zeta tail estimates and DeTemple's sequence.
- `Papers/arxiv_2609_25098/PSLQApprox.lean`: Unconditional error certificates for `BestRadF(Pi, sqrt(2), i)` (`i = 2..10`) and `BestRadF(Zeta(3), gamma, d)` (`d = 10, 20`).
- `## Formalization Notes`: Formalization formalization notes (`None.`).
