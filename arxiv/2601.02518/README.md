# Formalization of `arXiv:2601.02518v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled LaTeX source
`main_Jan1_PH_final.tex` of `arXiv:2601.02518v1`
(Cadavid, Hoyos, Jorgenson, Smajlović, and Vélez, *Diffusion Computation versus Quantum
Computation: A Comparative Model for Order Finding and Factoring*).

### 1. Exponent vs. Power of Two in Lemma  (Section 3, line 649)

- **Compiled source statement (`arXiv:2601.02518v1`, line 649)**:
  > For any $a \in \mathbb{Z}_N^\ast$, the largest power of $2$ dividing $\mathrm{ord}_N(a)$ is strictly less than $\log_2 N$.
- **Note**: Read literally as the power $2^{v_2(\mathrm{ord}_N(a))}$, the inequality $2^{v_2(\mathrm{ord}_N(a))} < \log_2 N$ does not hold in general; the paper's own proof (lines 659–663) shows that the *exponent* ($2$-adic valuation) satisfies $v_2(\mathrm{ord}_N(a)) \le \max_i c_i < \log_2 N$, equivalently $2^{v_2(\mathrm{ord}_N(a))} < N$. That exponent bound is precisely what ensures $2^{v_2(\mathrm{ord}_N(a))} \mid 2^M$ for $M = \lfloor \log_2 N \rfloor + 1$ and hence that $\mathrm{ord}_N(a^{2^M})$ is odd.
- **Counterexample under all standing assumptions**: Take $N = 15 = 3 \cdot 5$ (odd, composite, $m = 2$ distinct odd prime factors) and $a = 2 \in (\mathbb{Z}/15\mathbb{Z})^\ast$. Then $\mathrm{ord}_{15}(2) = 4 = 2^2$, so the largest power of $2$ dividing $\mathrm{ord}_{15}(2)$ is $2^2 = 4 > \log_2 15$, whereas its $2$-adic valuation is $v_2(\mathrm{ord}_{15}(2)) = 2 < \log_2 15$. Formalized in `Papers.arxiv_2601_02518.counterexample_oddify_two_pow_gt_logb` (`Papers/arxiv_2601_02518/OrderOddification.lean`).
- **Formalized statement**: Both `Papers.arxiv_2601_02518.two_pow_factorization_orderOf_lt` ($2^{v_2(\mathrm{ord}_N(a))} < N$) and `Papers.arxiv_2601_02518.factorization_orderOf_lt_logb` ($v_2(\mathrm{ord}_N(a)) < \log_2 N$), together with `Papers.arxiv_2601_02518.odd_orderOf_pow_two_dyadicBound` ($\mathrm{Odd}(\mathrm{ord}_N(a^{2^M}))$), are proved in `Papers/arxiv_2601_02518/OrderOddification.lean`.

### 2. Exact Equality vs. Lower Bound in Lemma  (Section 3, lines 559–563)

- **Compiled source statement (`arXiv:2601.02518v1`, lines 559–563)**:
  > Moreover, if $a$ is chosen uniformly at random from $\mathbb{Z}_N^\ast$, then with probability $p(m) = 1 - \frac{m+1}{2^m}$, the element $x = a^{2^{s-1}q}$ (when $s > 0$) satisfies $x^2 \equiv 1 \pmod N$ and $x \not\equiv \pm 1 \pmod N$.
- **Note**: As the paper's proof (lines 587–603) shows, $p(m) = 1 - (m + 1)/2^m$ is the *exact* probability of the sufficient decreasing-valuation CRT parity condition (that there exist indices $i < j$ with $d_i$ odd and $d_j$ even), and hence a *lower bound* on the probability of obtaining a nontrivial square root of $1$ modulo $N$ (as stated with "at least $p(m)$" in Proposition , line 676, and Section 5, line 956). Other parity patterns can also produce a nontrivial square root of unity.
- **Counterexample under all standing assumptions**: Take $N = 21 = 3 \cdot 7$ (odd, composite, $m = 2$ distinct odd prime factors, where $c_1 = c_2 = 1$). Here $p(2) = 1/4$, while exactly $6$ of the $12$ units in $(\mathbb{Z}/21\mathbb{Z})^\ast$ have even order with $a^{\mathrm{ord}_{21}(a)/2} \not\equiv \pm 1 \pmod{21}$, giving exact probability $1/2 > 1/4 = p(2)$. Formalized in `Papers.arxiv_2601_02518.prob_nontrivial_sqrt_twentyOne` (`Papers/arxiv_2601_02518/OrderOddification.lean`).
- **Formalized statement**: `Papers.arxiv_2601_02518.prob_isGoodParity_units` proves the exact equality $\Pr(\mathrm{IsGoodParity}) = p(m)$ for the sufficient parity event (`Papers/arxiv_2601_02518/NumberTheoryParity.lean`), while `Papers.arxiv_2601_02518.prob_even_orderOf_nontrivial_sqrt_ge` proves the lower bound $\Pr(s > 0 \wedge x^2 \equiv 1 \wedge x \not\equiv \pm 1) \ge p(m)$ (`Papers/arxiv_2601_02518/OrderOddification.lean`).

## Source & Attribution

- **Title**: *Diffusion Computation versus Quantum Computation: A Comparative Model for Order Finding and Factoring*
- **Author(s)**: Carlos A. Cadavid, Paulina Hoyos, Jay Jorgenson, Lejla Smajlović, and J. D. Vélez
- **Copyright**: Copyright © 2026 Carlos A. Cadavid, Paulina Hoyos, Jay Jorgenson, Lejla Smajlović, and J. D. Vélez, retained under the source license.
- **Source**: <https://arxiv.org/abs/2601.02518> (exact formalized version: `arXiv:2601.02518v1`, staged from `main_Jan1_PH_final.tex`, 2026-01-05).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (Legal Code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The original paper is provided under CC BY 4.0 as-is and without warranties of any kind (see Section 5 of the CC BY 4.0 Legal Code, <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2601_02518/` and `Papers/arxiv_2601_02518.lean`, together with `README.md`, constitute an AI-generated Lean 4 formalization adapted from the source preprint (translating and formalizing its mathematical definitions, theorems, proofs, and concrete arithmetic examples). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes all mathematical theorems, propositions, lemmas, corollaries, algorithmic soundness/probability guarantees, continuous-time RC-network ODE/sampling asymptotics, and concrete composite-modulus examples in Sections 2–9 and Figure 7 of the compiled LaTeX source `main_Jan1_PH_final.tex` (excluding `%`-commented draft blocks and non-mathematical runtime plots/timings).
- **Formalization notes**: Two minor wording discrepancies in Section 3 (`arXiv:2601.02518v1`) are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

All paper-specific definitions and theorems live in `namespace Papers.arxiv_2601_02518` and are re-exported by [`Papers/arxiv_2601_02518.lean`](Papers/arxiv_2601_02518/).

- **Core shared definitions** → [`Defs.lean`](Papers/arxiv_2601_02518/Defs.lean)
  - Dyadic exponent bound `dyadicBound`, `runningGcd`, `successProb`, signed dyadic words (`DyadicStep`, `wordExponent`, `wordEndpoint`, `IsWordCollision`, `loopDiff`, `IsNontrivialWordCollision`), and the half-lazy dyadic Cayley walk on `Subgroup.zpowers b ⊆ (ZMod N)ˣ` via `ProbabilityTheory.groupWalkMatrix` and `Matrix.lazyChain`.
- **Section 2 — Diffusion preliminaries** → [`WeightedGraphMixing.lean`](Papers/arxiv_2601_02518/WeightedGraphMixing.lean) & [`WeightedCayley.lean`](Papers/arxiv_2601_02518/WeightedCayley.lean)
  - Undirected loopless weighted graphs modeled via `ElectricalNetwork.ResistorNetwork`, adjacency, simple-walk, half-lazy (`Matrix.lazyChain`), and probabilistic Laplacian operators, discrete heat equation, spectral bounds, simplicity of eigenvalue `1`, uniform spectral-gap mixing bound `|p_n(x) - 1/|V|| ≤ λ_1^n`, weighted Cayley networks diagonalized by `AddChar G ℂ`, and the concrete `cycle3CayleyNetwork` witness.
- **Section 3 — Number-theoretic preliminaries** → [`NumberTheoryParity.lean`](Papers/arxiv_2601_02518/NumberTheoryParity.lean) & [`OrderOddification.lean`](Papers/arxiv_2601_02518/OrderOddification.lean)
  - CRT decompositions (`crtRingEquiv`, `crtUnitsEquiv`), cyclicity of odd prime-power unit groups, nontrivial square roots from parity pairs, dyadic repetition reduction, exact uniform probability `p(m) = 1 - (m + 1) / 2^m` of `IsGoodParity`, amplification bounds, cyclic-power orders, dyadic oddification, factoring-to-order reduction, and `N = 15` / `N = 21` witnesses and formalization notes counterexamples.
- **Section 4 — Diffusion order finding** → [`DyadicWalk.lean`](Papers/arxiv_2601_02518/DyadicWalk.lean) & [`OrderFinding.lean`](Papers/arxiv_2601_02518/OrderFinding.lean)
  - `groupWalkMatrix` and `Matrix.lazyChain` stochasticity/symmetry bridges, local averaging, Doubling Lemma (`exists_dyadic_mul_mod_mem_middle_half`), explicit Fourier diagonalization (`dyadicHeatKernel_pow_eq`, `dyadicHeatKernel_one_eq`), convergence to `1 / orderOf b`, main diffusion order-finding accuracy and uniqueness theorem, reciprocal rounding rule, and `N = 21` / `N = 299` witnesses.
- **Section 5 — Diffusion-assisted factoring algorithm** → [`FactoringAlgorithm.lean`](Papers/arxiv_2601_02518/FactoringAlgorithm.lean)
  - End-to-end single-trial factoring procedure `diffusionFactorTrial`, unconditional divisor soundness (`diffusionFactorTrial_sound`), single-trial bound `≥ 1 - (m + 1) / 2^m`, `k`-trial failure decay `≤ (3/4)^k`, and `N = 15` witness.
- **Section 6 — Relation finding via collisions and gcd stabilization** → [`LoopRelations.lean`](Papers/arxiv_2601_02518/LoopRelations.lean) & [`ZetaGcdLaw.lean`](Papers/arxiv_2601_02518/ZetaGcdLaw.lean)
  - Signed dyadic word bounds, loop multiples (`loopDiff_of_nontrivialWordCollision`), running-gcd divisibility/stabilization, exact Möbius inversion formula for coprime `s`-tuples, Dirichlet series `1 / ζ(s)`, quantitative `O((δ_{s=2} log Q + 1) / Q)` error bound, and exact values at `s = 2` and `s = 4`.
- **Section 7 — Walk collision bounds** → [`WalkCollisions.lean`](Papers/arxiv_2601_02518/WalkCollisions.lean)
  - Independent-restart product law (`iidWalkProb`, `iidWalkPMF`), collision parameter `collisionParam`, exact expected colliding pairs `E[Z] = k(k - 1)/2 · S_2(n)`, large-time limit `k(k - 1) / (2r)`, and `N = 21` witness.
- **Section 8 (Examples 1–5)** → [`ExampleCore.lean`](Papers/arxiv_2601_02518/ExampleCore.lean), [`ExampleDiffusion.lean`](Papers/arxiv_2601_02518/ExampleDiffusion.lean), & [`ExampleCycles.lean`](Papers/arxiv_2601_02518/ExampleCycles.lean)
  - Formal verification of Examples 1–5 (`N = 299 = 13 * 23` with exact threshold `n ≥ 17`, `N = 1022117 = 1009 * 1013`, `F_5 = 2^32 + 1 = 641 * 6700417`, `N = 8219999 = 251 * 32749`, `N = 1099551473989 = 1048589 * 1048601`).
- **Section 9 — Continuous-time RC-network diffusion & Figure 7** → [`RCNetwork.lean`](Papers/arxiv_2601_02518/RCNetwork.lean) & [`ExampleCore.lean`](Papers/arxiv_2601_02518/ExampleCore.lean)
  - Continuous-time RC-network Laplacian `ResistorNetwork.laplacianMatrix`, Kirchhoff's identity, heat ODE (`hasDerivAt_rcVoltage`, `rcVoltage_deriv_eq`), exact discrete sampling (`rcVoltage_succ_mul`), `O(Δt^2)` first-order expansion, and the 3-node RC-network `rc21Network` for `N = 21`, `a = 2`.
