# A Generalized Monoid of Infinite Words (`arXiv:2608.20444v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A generalized monoid of infinite words: asymptotic prefix–suffix quotients and algebraic structure* by A. Álvarez Cruz and E. A. Álvarez Gutiérrez (`arXiv:2608.20444v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Paper**: *A generalized monoid of infinite words: asymptotic prefix–suffix quotients and algebraic structure*
- **Authors**: A. Álvarez Cruz and E. A. Álvarez Gutiérrez
- **Source**: `arXiv:2608.20444v1` (`SemigroupForum4b.tex`)

All numbered definitions, lemmas, propositions, theorems, and corollaries in Sections 2–5 hold as stated under standard Lean axioms. In auxiliary remarks and examples in Sections 4.4 and 5, three minor statement discrepancies were identified during formalization; each is accompanied in `Papers/arxiv-2608.20444/Renormalization.lean` and `Papers/arxiv-2608.20444/Scales.lean` by an explicit counterexample to the unamended wording together with an adjusted formulation preserving all downstream results.

---

### 1. Monotonicity Direction and Endpoint Positivity for Admissible Scales

- **Source location**: `SemigroupForum4b.tex` (`arXiv:2608.20444v1`), Section 5, Definition of admissible scale (lines 2365–2369) and canonical logarithmic specialization (lines 2383–2384).
- **Source statement**: Defines an admissible scale as *"an unbounded nondecreasing function $\varphi : (0, 1] \to \mathbb{R}_{>0}$"*, and states immediately below that *"the logarithmic equivalence of Definition 2.3 is the special case $\varphi(\varepsilon) = \log_2(1/\varepsilon)$."*
- **Note**:
  1. Any function $\varphi : (0, 1] \to \mathbb{R}$ that is literally nondecreasing (`Monotone`) with respect to $\varepsilon \in (0, 1]$ satisfies $\varphi(\varepsilon) \le \varphi(1)$ for every $\varepsilon \in (0, 1]$, and is therefore bounded above on $(0, 1]$; no function on $(0, 1]$ is simultaneously `Monotone` in $\varepsilon$, positive, and unbounded above (`Papers.arxiv_2608_20444.bddAbove_range_of_monotone_Ioc01`, `Papers.arxiv_2608_20444.not_exists_monotone_pos_unbounded_Ioc01`). In the small-parameter regime $\varepsilon \to 0^+$, "nondecreasing" refers to growth in $1/\varepsilon$, i.e., `Antitone` in $\varepsilon$.
  2. At the included right endpoint $\varepsilon = 1 \in (0, 1]$, the canonical logarithmic scale $\varphi(\varepsilon) = \log_2(1/\varepsilon)$ takes the value $\log_2(1) = 0 \notin \mathbb{R}_{>0}$ (`Papers.arxiv_2608_20444.logScale_one_eq_zero`), while it is strictly positive on $(0, 1)$ (`Papers.arxiv_2608_20444.logScale_pos_of_lt_one`).
- **Formalization**: `Papers.arxiv_2608_20444.IsAdmissibleScale` requires `Antitone φ`, strict positivity `0 < φ ε` on `(0, 1)` (`(ε : ℝ) < 1`), and `Filter.Tendsto φ atZeroIoc Filter.atTop` (equivalent under `Antitone φ` to `¬ BddAbove (Set.range φ)` by `Papers.arxiv_2608_20444.isAdmissibleScale_iff_not_bddAbove`). Under this definition, the logarithmic, polynomial, and exponential scales are all admissible (`isAdmissibleScale_logScale`, `isAdmissibleScale_polyScale`, `isAdmissibleScale_expScale`), and Proposition 5.1 holds in full generality (`scaleWordEquiv_eq_of_isBigO_symm`, `scaleWordEquiv_le_of_isLittleO`).

---

### 2. Leading Constant in the Fibonacci Subsequential Asymptotic

- **Source location**: `SemigroupForum4b.tex` (`arXiv:2608.20444v1`), Section 5, Example 2, item (c) (lines 2418–2420).
- **Source statement**: *"For $n = F_k$, the $k$-th Fibonacci number, one has $F_k \sim \phi^k$ with $\phi = (1 + \sqrt{5})/2$, hence $\log_2 F_k \sim k \log_2 \phi$."*
- **Note**: Under standard asymptotic equivalence $a_k \sim b_k \iff \lim_{k \to \infty} a_k / b_k = 1$ (`Asymptotics.IsEquivalent Filter.atTop`, as used in item (b) on lines 2415–2417 for $p_k \sim k \log k$), Binet's formula gives $\lim_{k \to \infty} F_k / \phi^k = 1 / \sqrt{5} \neq 1$ (`Papers.arxiv_2608_20444.tendsto_fib_div_goldenRatio_pow`), so $F_k$ is not asymptotically equivalent to $\phi^k$ (`Papers.arxiv_2608_20444.not_fib_isEquivalent_goldenRatio_pow`).
- **Formalization**: `Papers.arxiv_2608_20444.fib_isEquivalent_goldenRatio_pow_div_sqrt_five` establishes the exact Binet asymptotic $F_k \sim \phi^k / \sqrt{5}$, from which `Papers.arxiv_2608_20444.logb_two_fib_isEquivalent` and `Papers.arxiv_2608_20444.logScale_fib_succ_isEquivalent` derive the stated logarithmic conclusion $\log_2 F_k \sim k \log_2 \phi$ unchanged (since the additive constant $-\log_2 \sqrt{5}$ is $o(k \log_2 \phi)$).

---

### 3. Balanced-Product Locus in Polynomial-Window Logarithmic Cesàro Renormalization

- **Source location**: `SemigroupForum4b.tex` (`arXiv:2608.20444v1`), Section 4.4, Remark 13 (lines 2033–2036).
- **Source statement**: For the polynomial prefix window $N_\alpha(\varepsilon) = \lfloor \varepsilon^{-\alpha} \rfloor$ ($\alpha > 0$) under the standing assumptions $s > 0$ and $\mathrm{val}(\mathtt{a}), \mathrm{val}(\mathtt{b}) > 0$, states that *"with the logarithmic time $t = \log_2(1/\varepsilon)$, the quantity $N_\alpha(2^{-t}) = \lfloor 2^{\alpha t} \rfloor$ grows exponentially, so the logarithmic Cesàro mean of Definition 4.1 would diverge."*
- **Note**: In the preceding display (lines 2025–2030), the exponential factor $N_\alpha(2^{-t})$ is multiplied by $-\frac{1}{2}\log((s + \mathrm{val}(\mathtt{a}))(s + \mathrm{val}(\mathtt{b})))$. When $(s + \mathrm{val}(\mathtt{a}))(s + \mathrm{val}(\mathtt{b})) = 1$ (for example over `Bool` with $s = 1/4$, $\mathrm{val}(\mathtt{true}) = 1/4$, and $\mathrm{val}(\mathtt{false}) = 7/4$, so $s > 0$ and distinct positive letter encodings satisfy $(s + \mathrm{val}(\mathtt{true}))(s + \mathrm{val}(\mathtt{false})) = (1/2) \cdot 2 = 1$), each complete $\mathtt{ab}$-pair contributes zero to $\log |z_{2^{-t}}|$, leaving $\log |z_{2^{-t}}| = O(1)$ and a convergent logarithmic Cesàro mean equal to $0$ (`Papers.arxiv_2608_20444.hasLogCesaroMean_shiftedInvPolyNet_oscillatingNet_of_mul_eq_one`, `Papers.arxiv_2608_20444.exists_hasLogCesaroMean_shiftedInvPolyNet_oscillatingNet`).
- **Formalization**: `Papers.arxiv_2608_20444.not_hasLogCesaroMean_shiftedInvPolyNet_oscillatingNet` proves that for every $\alpha > 0$, $s > 0$, and positive letter encoding $\mathrm{val} > 0$ with $(s + \mathrm{val}(a))(s + \mathrm{val}(b)) \neq 1$, the unadapted logarithmic Cesàro mean of `shiftedInvPolyNet` on `oscillatingNet a b` diverges (admits no finite limit $L \in \mathbb{R}$), while the polynomial-scale Cesàro limits hold unconditionally for all parameter values in both regimes $0 < \alpha \le 1$ (`tendsto_cesaro_shiftedInvPolyNet_of_le_one`) and $\alpha > 1$ (`tendsto_cesaro_shiftedInvPolyNet_of_one_lt`).

## Source & Attribution

- **Title**: *A generalized monoid of infinite words: asymptotic prefix-suffix quotients and algebraic structure*
- **Author(s)**: A. Alvarez Cruz, E. A. Alvarez Gutierrez
- **Copyright**: Copyright © 2026 A. Alvarez Cruz, E. A. Alvarez Gutierrez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.20444 (`arXiv:2608.20444v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, propositions, lemmas, theorems, corollaries, examples, and mathematical remarks in Sections 2–5 of `arXiv:2608.20444v1` (`SemigroupForum4b.tex`) are formalized in `namespace Papers.arxiv_2608_20444` under standard Lean axioms, with no external axiom pillars or conditional hypotheses. Three minor statement discrepancies in auxiliary remarks and examples in Sections 4.4 and 5 (the balanced-product locus `(s + val a) * (s + val b) = 1` for unadapted polynomial-window logarithmic Cesàro renormalization, monotonicity direction and right-endpoint positivity of admissible scales on `(0, 1]`, and the `1 / √5` leading constant in Binet's Fibonacci asymptotic) are documented with explicit counterexamples and adjusted formulations in `## Formalization Notes`, `Papers/arxiv-2608.20444/Renormalization.lean`, and `Papers/arxiv-2608.20444/Scales.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2608.20444/Defs.lean` | Small-parameter domain `(0, 1]` and filter `atZeroIoc`; `lcp`, `lcs`, and bidirectional ultrametric `dPS`; moderate and negligible word nets; asymptotic equivalence, `O(ε^m)` characterization, logarithm-base invariance, multiplicative congruence, `GeneralizedWordMonoid α`, and simplified moulds (Section 2). |
| `Papers/arxiv-2608.20444/AlgebraicStructure.lean` | Canonical injective homomorphism `iota : FreeMonoid α →* GeneralizedWordMonoid α`; left-divisibility preorder and failure of antisymmetry and right compatibility; triviality of units; unary and dyadically oscillating idempotents; Green's relations and von Neumann regularity; word-reversal `StarMul` anti-involution (Section 3). |
| `Papers/arxiv-2608.20444/UnarySubmonoid.lean` | Moderate natural-number length nets and quotient `ModerateNatQuotient`; commutative unary submonoid `unarySubmonoid` and multiplicative isomorphism `unarySubmonoidMulEquiv`; Green's relations and absorbing superlogarithmic class in the unary submonoid; characterization of unary idempotents; failure of left and right cancellation (Section 3). |
| `Papers/arxiv-2608.20444/MouldAction.lean` | Colombeau algebra `GeneralizedComplex = ℰ_M(ℂ) / 𝒩(ℂ)`; descent of logarithmic-prefix functionals and failure on superlogarithmic windows; classical divergence of the first-letter observable; generalized multiplicative and additive mould evaluations; right and left absorption for logarithmically long generalized words (Sections 3, 4.2, 4.3, 4.5). |
| `Papers/arxiv-2608.20444/Renormalization.lean` | Guarded multiplicative and additive logarithmic Cesàro means (`HasLogCesaroMean`, `HasAddLogCesaroMean`); exact renormalized values on the dyadically oscillating word and representative independence; polynomial-window scale-adapted limits, unadapted logarithmic Cesàro divergence, and pointwise decay (Section 4.4). |
| `Papers/arxiv-2608.20444/ClassicalExtension.lean` | Cantor prefix metric and stabilization on `ℕ → α`; non-Cauchy and non-convergence of the oscillating net; `ClassicalWord α` and Perrin–Pin concatenation obstructions; truncation map `iotaInfty`, non-canonicity, failure to intertwine concatenation, injectivity, and strict inclusion `Set.range iotaInfty ⊂ Set.univ` (Sections 4.2, 4.6). |
| `Papers/arxiv-2608.20444/Scales.lean` | Admissible asymptotic scales `IsAdmissibleScale`, `φ`-equivalence, and `ScaledGeneralizedWordMonoid α φ`; monotonicity and quotient homomorphisms; dyadic, prime (`Nat.nth Nat.Prime`), and Fibonacci (`Nat.fib`) subsequential scales; strict hierarchy of logarithmic, polynomial, and exponential scales; scale-dependent unary idempotents (Section 5). |
| `Papers/arxiv-2608.20444.lean` | Umbrella module re-exporting all seven modules above. |
