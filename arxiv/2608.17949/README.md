# Tail Exponents of Conditional Guesswork via the Method of Types

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of Adway Girish, Andreina Patrizia Motter, and Emre Telatar,
*Tail Exponents of Conditional Guesswork via the Method of Types* (`arXiv:2608.17949v1`).

All paper declarations live inside `namespace Papers.arxiv_2608_17949` on canonical `PMF`
carriers from `Mathlib` and `TauCeti`, bridged to `PaperLib.InformationTheory.Entropy`.

## Source & Attribution

- **Title**: *Tail Exponents of Conditional Guesswork via the Method of Types*
- **Authors**: Adway Girish, Andreina Patrizia Motter, and Emre Telatar
- **Copyright**: Copyright © 2026 Adway Girish, Andreina Patrizia Motter, and Emre Telatar
  (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2608.17949 (`arXiv:2608.17949v1`, submitted 2026-08-18,
  updated 2026-08-19)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  canonical URL: https://creativecommons.org/licenses/by/4.0/,
  legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original work is licensed under CC BY 4.0 and provided
  "as-is" without warranties or representations of any kind, as set forth in Section 5 of the
  CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2608_17949.lean` and
  `Papers/arxiv_2608_17949/*.lean`) and companion documentation
  (`Papers/arxiv_2608_17949/README.md`) constitute an AI-generated formalization adapted from the
  source preprint `arXiv:2608.17949v1`, translating and formalizing its mathematical definitions,
  propositions, theorems, remarks, and proofs in Lean 4. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Mathematical Scope

This formalization proves every compiled definition, proposition, theorem, remark, and application
in Sections 2, 3, and 4 of `arXiv:2608.17949v1` under standard Lean axioms:

1. **Section 2 — Preliminaries (`InformationMeasures.lean`, `EmpiricalTypes.lean`,
   `MethodOfTypes.lean`, `TiltedCalculus.lean`, `CondTiltedCalculus.lean`,
   `GuessworkBounds.lean`)**:
   - Base-2 discrete Shannon entropy $H(P)$, Kullback–Leibler divergence $D(Q \Vert P)$,
     cross-entropy $H(Q \Vert P) = H(Q) + D(Q \Vert P)$, conditional entropy
     $H_{P_{XY}}(X \mid Y)$, conditional KL divergence
     $D(Q_{X \mid Y} \Vert P_{X \mid Y} \mid Q_Y)$, and conditional cross-entropy
     $H(Q_{X \mid Y} \Vert P_{X \mid Y} \mid Q_Y)$, with bridges to
     `PaperLib.InformationTheory.Entropy.Shannon`,
     `PaperLib.InformationTheory.Entropy.SourceCoding`, and `Mathlib`'s `klDiv`.
   - Support-generalized unconditional tilted distributions $P^{(\lambda)}$, conditional tilted
     distributions $P_{X \mid Y}^{(\lambda)}$, tilted $Y$-marginal $Q_{Y,\lambda}$
     (Equation (2)), exact Pythagorean identities, continuity, strict antitonicity,
     and unique solvability of the tilting equations.
   - Method of types for $n$-length sequences: empirical counts, empirical $n$-types
     $Q_{\boldsymbol{x}}$, polynomial type-counting bound $|\mathcal{P}_n(\mathcal{X})| \le
     (n + 1)^{|\mathcal{X}|}$, type classes $\mathcal{T}_Q^n$ and conditional type classes
     $\mathcal{T}_V^n(\boldsymbol{y})$, exact i.i.d. and conditional sequence probabilities,
     Csiszár–Körner polynomial-factor exponential upper and lower bounds, and support-preserving
     $n$-type and conditional $n$-type approximations.
   - Unconditional, conditional, and joint guessing preorders $\succeq$ and $\succ$
     (Section 2.3), optimal guesswork rankings $G(\boldsymbol{x})$ and
     $G(\boldsymbol{x} \mid \boldsymbol{y})$, support-filtered type-counting sandwich bounds
     $\ell(Q_{\boldsymbol{x}}) \le G(\boldsymbol{x}) \le u(Q_{\boldsymbol{x}})$ and
     $\ell(Q_{\boldsymbol{x} \mid \boldsymbol{y}}, \boldsymbol{y}) \le
     G(\boldsymbol{x} \mid \boldsymbol{y}) \le
     u(Q_{\boldsymbol{x} \mid \boldsymbol{y}}, \boldsymbol{y})$, finite-$n$ tail upper bounds,
     and Arikan–Markov moment/tail inequalities.

2. **Section 3 — Tail Exponents of Guesswork (`UniformCutoffs.lean`,
   `UnconditionalExponent.lean`, `SingleCondExponent.lean`, `ConditionalExponent.lean`)**:
   - **Proposition 1** and **Remark 1**: full asymptotic limit proofs
     $-\frac{1}{n + 1} \log_2 \Pr\{G(\boldsymbol{X}) \gtrless 2^{(n + 1) h}\} \to
     D(P^{(\lambda_h)} \Vert P) \cdot \mathds{1}\{h \gtrless H(P)\}$ for every optimal guesswork
     sequence `G n`, unique $\lambda_h > 0$, equivalence with the variational infima
     $e_X^{\gtrless}(h) = E^{\gtrless}(h)$, Remark 1 optimal Arikan–Markov parameter
     $\rho = 1/\lambda_h - 1$, and a concrete non-vacuity witness (`prop1_nonvacuous_witness`).
   - **Theorem 1**: full asymptotic limit proofs
     $-\frac{1}{n + 1} \log_2 \Pr\{G(\boldsymbol{X} \mid \boldsymbol{Y}) \gtrless 2^{(n + 1) h}
     \mid \boldsymbol{Y} = \boldsymbol{y}^{(n)}\} \to
     D(P_{X \mid Y}^{(\lambda_{h,Q})} \Vert P_{X \mid Y} \mid Q) \cdot
     \mathds{1}\{h \gtrless H_{Q P_{X \mid Y}}(X \mid Y)\}$ along arbitrary sequences
     $Q_{\boldsymbol{y}^{(n)}} \to Q$ without full-support restriction on $P_{X \mid Y}$, for all
     $h \in (0, \sum_y Q(y) \log_2 |\operatorname{supp}(P_{X \mid Y}(\cdot \mid y))|)$, with unique
     $\lambda_{h,Q} > 0$, variational equivalence, and a non-full-support non-vacuity witness
     (`thm1_nonvacuous_witness`).
   - **Theorem 2** and **Remarks 2–4**: full asymptotic limit
     proofs $-\frac{1}{n + 1} \log_2 \Pr\{G(\boldsymbol{X} \mid \boldsymbol{Y}) \gtrless
     2^{(n + 1) h}\} \to D(Q_{Y,\lambda_h} P_{X \mid Y}^{(\lambda_h)} \Vert P_{XY}) \cdot
     \mathds{1}\{h \gtrless H(X \mid Y)\}$ without full-support restriction on $P_{XY}$, for all
     $h \in (0, \max_y \log_2 |\operatorname{supp}(P_{X \mid Y}(\cdot \mid y))|)$, with unique $\lambda_h > 0$,
     variational equivalence, Remark 2 symmetric-channel collapse ($Q_{Y,\lambda_h} = P_Y$),
     Remark 3 two-stage marginal infimum decomposition, Remark 4 phase transition
     ($\Pr\{G < 2^{nh}\} \to 0/1$ and $\frac{1}{n + 1} \mathbb{E}[\log_2 G] \to H(X \mid Y)$),
     and a non-full-joint-support non-vacuity witness (`thm2_nonvacuous_witness`).

3. **Section 4 — Application to Password Guessing (`PasswordModel.lean`,
   `PasswordGuessing.lean`)**:
   - Conditional min-entropy $H_\infty(X \mid Y) = -\log_2(\sum_y P_Y(y) \max_x P_{X \mid Y}(x \mid y))$
     and convergence $e_{X \mid Y}^{<}(\eta) \to H_\infty(X \mid Y)$ as $\eta \to 0^+$ under
     unique conditional maximizers.
   - Zipf source on `Fin m` ($s > 0$) and $m$-ary erasure channel on `Option (Fin m)`
     ($\epsilon \in (0, 1)$), direct Theorem 2 instantiation on `zipfErasureJointPMF`, operational
     sub-exponential lockout bounds for attempt budgets $t_n \le 2^{(n + 1)\eta}$, closed-form
     small-rate exponent $-\log_2((1 - \epsilon) + \epsilon / \sum_{i=1}^m i^{-s})$, sharp
     benchmark verification for $m = 100, s = 0.8, \epsilon = 0.5, \delta = 10^{-6}$
     ($E \in (0.83, 0.84)$, $\lceil \log_2(10^6) / E \rceil = 24$, $2^{-24 E} < 10^{-6}$), and a
     joint non-vacuity witness (`passwordGuessing_nonvacuous_witness`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2608.17949v1`) | Lean Module | Key Contents |
|:--- |:--- |:--- |
| Section 2.1 | `Papers.arxiv_2608_17949.InformationMeasures` | Base-2 entropies, KL/cross-entropy, support predicates, tilted distributions, Pythagorean identities |
| Section 2.2 | `Papers.arxiv_2608_17949.EmpiricalTypes` | Empirical counts, empirical $n$-types, joint empirical types, polynomial type-counting bound |
| Section 2.2 | `Papers.arxiv_2608_17949.MethodOfTypes` | Type classes, conditional type classes, exact probabilities, Csiszár–Körner bounds, support-preserving approximations |
| Section 2.3 & Section 3 | `Papers.arxiv_2608_17949.TiltedCalculus` | Guessing preorders, unconditional variational exponents, tilted continuity/strict monotonicity, boundary optimality |
| Section 2.3 & Section 3 | `Papers.arxiv_2608_17949.CondTiltedCalculus` | Conditional/joint guessing preorders, conditional/averaged variational exponents, tilted calculus for Theorems 1–2 |
| Section 2.3 & Remark 1 | `Papers.arxiv_2608_17949.GuessworkBounds` | Optimal guesswork rankings, type-counting sandwich bounds, tail probabilities, finite-$n$ polynomial-factor upper bounds, Arikan–Markov bounds |
| Section 3 | `Papers.arxiv_2608_17949.UniformCutoffs` | Uniform asymptotic cutoff lemmas bridging finite-$n$ guesswork tails to variational entropy sets |
| Section 3 (Proposition 1; Remark 1) | `Papers.arxiv_2608_17949.UnconditionalExponent` | Proposition 1 (unconditional guesswork exponent); Remark 1 (optimal $\rho = 1/\lambda_h - 1$); non-vacuity witness |
| Section 3 (Theorem 1) | `Papers.arxiv_2608_17949.SingleCondExponent` | Theorem 1 without full-support restriction on $P_{X \mid Y}$, non-vacuity witness |
| Section 3 (Theorem 2; Remarks 2–4) | `Papers.arxiv_2608_17949.ConditionalExponent` | Theorem 2 (conditional guesswork exponent); Remarks 2–4 (including $\frac{1}{n}\mathbb{E}[\log_2 G] \to H(X \mid Y)$); non-vacuity witness |
| Section 4 | `Papers.arxiv_2608_17949.PasswordModel` | Conditional min-entropy, $\eta \to 0^+$ limit, Zipf + erasure channel, sharp numerical benchmark $E \in (0.83, 0.84)$ and $n = 24$ |
| Section 4 | `Papers.arxiv_2608_17949.PasswordGuessing` | Direct Theorem 2 instantiation on `zipfErasureJointPMF`, sub-exponential lockout bounds, benchmark lockout theorem, non-vacuity witness |

## Formalization Notes

None.
