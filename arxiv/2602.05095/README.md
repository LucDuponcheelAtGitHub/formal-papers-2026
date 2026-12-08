# Dead Ends in Square-Free Digit Walks (`arXiv:2602.05095v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Dead ends in square-free digit walks* (`arXiv:2602.05095v2`, `math.CO`,
2026).

## Source & Attribution

- **Title**: *Dead ends in square-free digit walks*
- **Author(s)**: Evan Chen, Chris Cummins, Ben Eltschig, Dejan Grubisic, Leopold Haller, Letong Hong, Andranik Kurghinyan, Kenny Lau, Hugh Leather, Seewoo Lee, Aram Markosyan, Ken Ono, Manooshree Patel, Gaurang Pendharkar, Vedant Rathi, Alex Schneidman, Volker Seeker, Shubho Sengupta, Ishan Sinha, Jimmy Xin, Jujian Zhang
- **Copyright**: Copyright © 2026 Evan Chen, Chris Cummins, Ben Eltschig, Dejan Grubisic, Leopold Haller, Letong Hong, Andranik Kurghinyan, Kenny Lau, Hugh Leather, Seewoo Lee, Aram Markosyan, Ken Ono, Manooshree Patel, Gaurang Pendharkar, Vedant Rathi, Alex Schneidman, Volker Seeker, Shubho Sengupta, Ishan Sinha, Jimmy Xin, Jujian Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.05095 (`arXiv:2602.05095v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Open Conjecture**: The open Infinite Square-Free Digit Walk Conjecture of Miller et al.
  (Section 1) is formalized as the `Prop` definition `Nat.SquarefreeDigitWalkConjecture` in
  `PaperLib.NumberTheory.DigitWalk.Basic` (together with its Kőnig-lemma tree equivalences) and
  is never assumed in the paper's unconditional results.
- **Non-Theorem Narrative**: Section 3 (*AxiomProver*) describes the authors' experimental setup
  and contains no mathematical definitions or claims beyond those already formalized in Sections 1,
  2, and 4.

## Module Map

| Module | Contents & Source Correspondence (`arXiv:2602.05095v2`) |
|:--- |:--- |
| `PaperLib/NumberTheory/DigitWalk/Basic.lean` | Constrained base-$b$ digit walks, rooted digit-walk trees, Kőnig's infinity lemma equivalence, `Nat.IsSquarefreeDeadEnd`, base-$2$ minimal dead end $22$, and `Nat.SquarefreeDigitWalkConjecture` (Section 1). |
| `Papers/arxiv_2602_05095/LocalObstruction.lean` | Chinese Remainder Theorem residue-set counting (Lemma 2.1), digit sets $\mathcal{D}_b$ and $\mathcal{D}$, bad residue sets $B_{p,b}(S)$, local obstruction counts $\nu_{p,b}(S)$, and explicit prime-by-prime formulas for $p \ge 7$, $p = 3$, $p = 2$, and $p = 5$ (Propositions 4.1–4.4). |
| `Papers/arxiv_2602_05095/EulerProduct.lean` | Primes up to $z$, primorials $P(z)$ and $M(z) = P(z)^2$, truncated and infinite Euler products $C_{b,z}(S)$ and $C_b(S)$, absolute convergence and quantitative $O(1/z)$ tail bounds (Lemma 2.5), dead-end density constants $c_{\mathrm{dead}}(b)$ and $c_{\mathrm{dead}}$, and the Section 4.2 logarithmic double-series identity. |
| `Papers/arxiv_2602_05095/InclusionExclusion.lean` | Möbius square-free indicator identity $\mu(n)^2 = \mathbf{1}_{n\text{ square-free}}$ (Section 2), dead-end indicator product, exact digit inclusion-exclusion (Proposition 2.2), elementary residue-class counting in $[1, X]$, Section 1 walk examples ($5 \to 51 \to 519$), and Miller et al.'s explicit decimal dead end $N = 231546210170694222$. |
| `Papers/arxiv_2602_05095/SieveAsymptotics.lean` | $z$-sifted counting (Lemma 2.3), large-prime square bounds (Lemma 2.4), simultaneous square-free asymptotics (Proposition 2.6), strict positivity $c_{\mathrm{dead}}(b) > 0$ for all $b \ge 2$, and the main dead-end density asymptotics in base $b$ (Theorem 1.2) and base $10$ (Theorem 1.1). |
| `Papers/arxiv_2602_05095/StochasticModel.lean` | Section 1 "Blind Unlimited Model" recursion $P_{k+1} = ((1 - \rho) + \rho P_k)^{10}$ with $\rho = 6/\pi^2$, convergence to the extinction probability $\ell$, fixed-point equation, and certified rational enclosures for $\rho P_1 \approx 5.21818 \times 10^{-5}$ and $\ell \approx 8.59502 \times 10^{-5}$. |
| `Papers/arxiv_2602_05095/PrimePowerTails.lean` | Prime-reciprocal-power tail series $S_k = \sum_{p > 73} p^{-2k}$ and certified rational enclosures for $S_1$, $S_2$, and $S_3$ from $\zeta(2) = \pi^2/6$, $\zeta(4) = \pi^4/90$, and $\zeta(6) = \pi^6/945$ (Section 4.2). |
| `Papers/arxiv_2602_05095/NumericalDensity.lean` | Exact rational linear-combination reductions over $\prod_{p \ge 7}(1 - a/p^2)$, certified enclosure $1.31705 \times 10^{-9} < c_{\mathrm{dead}} < 1.31706 \times 10^{-9}$, ratio comparison showing $\rho P_1 / c_{\mathrm{dead}} \in (39600, 39700)$, and certified enclosures for Table 1 prime bases $b \in \{2, 3, 5, 7\}$. |
| `Papers/arxiv_2602_05095.lean` | Top-level umbrella re-exporting all modules and `Papers.arxiv_2602_05095.main_decimal_deadEnd_theorem`. |

## Related formalizations

- **AxiomMath/dead-ends (Lean 4 formalization by Evan Chen, Kenny Lau, Seewoo Lee, Ken Ono, Jujian Zhang et al.)** ([https://github.com/AxiomMath/dead-ends](https://github.com/AxiomMath/dead-ends)) — Authors' original Lean 4/Mathlib formalization (produced with AxiomProver) accompanying arXiv:2602.05095 (2026); this Lean 4 package is an independent AI-generated formalization from the paper.
