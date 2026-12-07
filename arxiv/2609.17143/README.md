# *On certain fine properties of sequence spaces* (`arXiv:2609.17143`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hanuš Kameník, *On certain fine properties of sequence spaces* (`arXiv:2609.17143`, staged `2026-09-15`; source metadata title *On Certian Fine Properties of Sequence Spaces*; no `arxiv_metadata.json` version suffix supplied), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2609_17143`.

## Source & Attribution

- **Title**: *On certain fine properties of sequence spaces* (source metadata title: *On Certian Fine Properties of Sequence Spaces*)
- **Author(s)**: Hanuš Kameník
- **Copyright**: Copyright © 2026 Hanuš Kameník (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.17143 (`arXiv:2609.17143v1`, dated `2026-09-15` in `SOURCE_LICENSE.txt`; no `arxiv_metadata.json` version suffix present); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, examples, lemmas, propositions, and theorems in Sections 2–6 of the compiled LaTeX source (`main.tex` and `body.tex`), including the main characterization of when a Lorentz–Zygmund sequence space coincides with an Orlicz sequence space (`lorentzZygmund_coincides_orlicz_iff`, Theorem 6.5). Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry`s.

Six minor statement discrepancies in intermediate claims (Section 4 finite-locus continuity at jump endpoints and density-integral converse for everywhere-infinite densities, Example 4.4(a) modular and `p = 1, α = 0` complementary asymptotics, Lemma 6.2 for `λ > 1`, and Lemma 6.3 for constant `a_n = e`) are documented in [Formalization Notes](#formalization-notes), together with verified counterexamples and sharpened statements used in the formalization and proof of Theorem 6.5.

## Index Convention & Canonical Carriers

Sequences in `𝓜 = (ℕ → EReal)` are indexed from `0 : ℕ`, so index `n : ℕ` corresponds to the `(n + 1)`-th term of a 1-indexed sequence `{a_n}_{n=1}^∞`. The formalization builds directly on canonical shared carriers:

- `MeasureTheory.Measure.decreasingRearrangement` (`TauCeti.MeasureTheory.Function.DecreasingRearrangement`),
- `MeasureTheory.Equimeasurable` (`PaperLib.MeasureTheory.Function.Equimeasurable`),
- `MeasureTheory.Measure.maximalRearrangement` (`PaperLib.MeasureTheory.Function.MaximalRearrangement`),
- `MeasureTheory.IsYoungFunction`, `MeasureTheory.youngComplement`, `MeasureTheory.SatisfiesDelta2`, `MeasureTheory.eLuxemburgNorm`, and `MeasureTheory.youngInv` (`PaperLib.MeasureTheory.Function.OrliczSpace` and `OrliczBanach`),
- `MeasureTheory.eLpNorm` over `(ℕ, MeasureTheory.Measure.count)`.

## Module Map

| Module | Source Section | Main Results |
| :--- | :--- | :--- |
| `Papers.arxiv_2609_17143.Rearrangement` | Section 2 | Distribution function, decreasing rearrangement `a*`, maximal sequence `a**`, Proposition 2.1(i)–(iv), discrete Hardy–Littlewood inequality |
| `Papers.arxiv_2609_17143.Defs` | Sections 3–5 | `SeqLe`, `SeqApprox`, `NearZeroSim`, `zygmundProfile`, `expZygmundProfile`, `IsBanachSeqNorm`, `IsQuasiBanachSeqNorm`, `IsRearrangementInvariant`, `associateNorm`, `fundamentalSeq`, `seqLuxemburgNorm`, `lorentzZygmundNorm`, `modLorentzZygmundNorm` |
| `Papers.arxiv_2609_17143.SequenceSpaces` | Section 3 | Discrete `ℓ^p` spaces, derivation of `(P5)`, set-inclusion embedding, generalized Hölder inequality, associate space Banach property, quasi-concavity of `φ_X`, Proposition 3.5 (`X ↪ ℓ^∞` and `X = ℓ^∞ ↔ φ_X ≈ 1`) |
| `Papers.arxiv_2609_17143.AssociateDuality` | Sections 3 & 5 | Fundamental sequence identity `φ_X(n) φ_{X'}(n) = n` and Lorentz–Luxemburg bidual theorem `X'' = X` |
| `Papers.arxiv_2609_17143.WeightedSums` | Section 5 | Lemma 5.1(i)–(v) (`powLogTerm_sum_*`, `powLogTerm_tsum_*`), convergence/divergence criteria, iterated-logarithm series |
| `Papers.arxiv_2609_17143.DiscreteHardy` | Section 5 | Discrete weighted Hardy inequalities (`q = 1`, `1 < q < ∞` Muckenhoupt condition, dual partial-sum Hardy inequality) |
| `Papers.arxiv_2609_17143.OrliczSpaces` | Section 4 | Young function characterization, interior continuity + endpoint jump counterexample (discrepancy #0a), `ℓ^A` membership equivalence, Fenchel–Moreau biconjugation `Ã̃ = A`, `ℓ^A` as r.i. BSS, `(ℓ^A)' = ℓ^{Ã}`, Proposition 4.2, `φ_{ℓ^A}(n) = 1 / A⁻¹(1/n)`, Proposition 4.3, and uniqueness via `φ_{ℓ^A} ≈ φ_{ℓ^B}` |
| `Papers.arxiv_2609_17143.YoungDensity` | Section 4 | Monotone density `youngDensity`, right-continuous inverse `youngDensityInv`, integral representations `A(t) = ∫₀ᵗ f(τ) dτ` and `Ã(t) = ∫₀ᵗ f⁻¹(τ) dτ`, repaired converse, and everywhere-infinite density counterexample (discrepancy #0b) |
| `Papers.arxiv_2609_17143.YoungExamples` | Section 4 | Example 4.4(a)–(b), global `Δ₂` modular equivalence, complementary asymptotics, counterexamples and repairs for discrepancies #1a and #1b |
| `Papers.arxiv_2609_17143.LorentzZygmund` | Section 5 | Propositions 5.3–5.7 (`‖·‖_{(p,q;α)} ≲ ‖·‖_{p,q;α}`, qBSS/BSS norms, fundamental sequences in all six regimes, associate spaces) |
| `Papers.arxiv_2609_17143.OrliczEstimates` | Section 6 | Lemma 6.1 (`ℓ^{p,q;α} = ℓ^{r,s;β}`), Lemma 6.2 (+ discrepancy #2 counterexample/repair), Lemma 6.3 (+ discrepancy #3 counterexample/repair), Lemma 6.4, diagonal `ℓ^{p,p;α}`–`ℓ^A` bridge |
| `Papers.arxiv_2609_17143.Intersection` | Section 6 | Theorem 6.5 (`lorentzZygmund_coincides_orlicz_iff`) characterizing `ℓ^{p,q;α} = ℓ^A`, joint non-vacuity witnesses for all four regimes, and negative separation (`ℓ^{2,1;0}`) |

## Formalization Notes

This file records statement discrepancies encountered while formalizing the compiled LaTeX source (`body.tex`) of Hanuš Kameník, *On certain fine properties of sequence spaces* (`arXiv:2609.17143`, staged `2026-09-15` in `SOURCE_LICENSE.txt`; no `arxiv_metadata.json` version suffix supplied), together with Lean 4 counterexamples and sharpened replacements used in the formalization. The main characterization theorem (Theorem 6.5) holds verbatim as stated in the preprint.

### 0a. Section 4 (`body.tex:301`): continuity at right endpoints of the finiteness locus

- **Compiled statement**: Immediately after stating the Young function axioms (non-decreasing, convex, left-continuous on `[0, ∞)`, `A(0) = 0`, non-constant on `(0, ∞)`), `body.tex:301` asserts that every Young function `A` is continuous wherever it is finite-valued (`A(t) < ∞`).
- **Discrepancy**: Left-continuity plus convexity guarantees continuity on the *interior* `{t ≥ 0 : ∃ b, t < b ∧ A(b) < ∞}` of `{t ≥ 0 : A(t) < ∞}`, including right-continuity at `0` (`Papers.arxiv_2609_17143.IsYoungFunction.continuousAt_of_lt_top`), but fails at a finite right-endpoint jump to `∞`. In particular, for `barrierYoung` (`0` on `[0, 1]` and `∞` on `(1, ∞)`), `barrierYoung 1 = 0 < ∞` while `barrierYoung` is discontinuous at `1` (`Papers.arxiv_2609_17143.not_continuousAt_barrierYoung_one`, `exists_isYoungFunction_not_continuousAt_of_lt_top` in `OrliczSpaces.lean`).
- **Repaired statement**: Continuity holds at every `x` strictly below some `b` with `A(b) < ∞` (`IsYoungFunction.continuousAt_of_lt_top` and `IsYoungFunction.continuousWithinAt_of_lt_top`).

### 0b. Section 4 (`body.tex:308`): converse integral representation for everywhere-infinite densities

- **Compiled statement**: The text asserts that conversely, if `f : [0, ∞) → [0, ∞]` is non-decreasing, non-constant on `[0, ∞)`, and satisfies `f(0) = 0`, then `A(t) = ∫₀ᵗ f(τ) dτ` is a Young function.
- **Discrepancy**: Because `f` is allowed to take the value `+∞`, the function `f(0) = 0` and `f(τ) = ∞` for `τ > 0` satisfies `f(0) = 0`, monotonicity, and `f(0) ≠ f(1)`, yet yields `A(0) = 0` and `A(t) = ∞` for every `t > 0`. This `A` is constant on `(0, ∞)` and finite nowhere on `(0, ∞)`, violating both Axiom (iv) and the requirement `∃ x₁ > 0, A(x₁) < ∞` (`Papers.arxiv_2609_17143.not_isYoungFunction_lintegral_zero_top` in `YoungDensity.lean`).
- **Repaired statement**: Adding the guard `∃ x₁ > 0, f(x₁) < ∞` (together with `f(0) = 0`, monotonicity, and non-constancy `∃ x₂, f(x₂) ≠ f(0)`) ensures `A(t) = ∫₀ᵗ f(τ) dτ` is a Young function (`Papers.arxiv_2609_17143.isYoungFunction_lintegral_of_monotone` in `YoungDensity.lean`).

### 1a. Example 4.4(a) (`body.tex:431`): modular vs. `ℓ¹` finiteness criterion

- **Compiled statement**: For either `1 < p < ∞, α ∈ ℝ` or `p = 1, α ≤ 0`, the Young function `A` with `A(t) = t^p (1 - log t)^{α p}` near `0` is stated to satisfy `‖a‖_A < ∞` if and only if `∑_{n=1}^∞ |a_n| < ∞` for every `a ∈ 𝓜`.
- **Discrepancy**: The equivalence with `∑ |a_n| < ∞` holds only in the case `p = 1, α = 0` (`zygmundYoung_lt_top_iff_tsum_enorm_lt_top`). Whenever `1 < p < ∞` (for any `α ∈ ℝ`) or `p = 1, α < 0`, the space `ℓ^A` strictly contains `ℓ¹`:
  - For `1 < p < ∞`, the sequence `a_n = (n + 1)⁻¹` satisfies `‖a‖_A < ∞` and `∑ |a_n| = ∞` (`exists_seqLuxemburgNorm_lt_top_and_tsum_enorm_eq_top_of_one_lt`).
  - For `p = 1, α < 0`, the sequence `a_n = ((n + 1)(1 + log(n + 1)))⁻¹` satisfies `‖a‖_A < ∞` and `∑ |a_n| = ∞` (`exists_seqLuxemburgNorm_lt_top_and_tsum_enorm_eq_top_of_eq_one_neg`).
  - Combined refutation: `Papers.arxiv_2609_17143.zygmundYoung_erratum_1a` in `YoungExamples.lean`.
- **Repaired statement**: The intended `Δ₂` modular equivalence `‖a‖_A < ∞ ↔ ∑_{n=1}^∞ A(|a_n|) < ∞` holds for every finite-valued Young function `A ~ t^p (1 - log t)^{α p}` (`Papers.arxiv_2609_17143.zygmundYoung_lt_top_iff_tsum_lt_top` and `seqLuxemburgNorm_lt_top_iff_tsum_lt_top_of_satisfiesDelta2`).

### 1b. Example 4.4(a) (`body.tex:437`): complementary function at `p = 1, α = 0`

- **Compiled statement**: The complementary function `Ã` in Example 4.4(a) is given as `Ã(t) ~ e^{-t^{1/α}}` for `p = 1`, while the standing hypothesis on line 426 allows `p = 1, α ≤ 0`.
- **Discrepancy**: At `p = 1, α = 0`, the exponent `1 / α` is undefined (division by zero), and `A(t) = t` near `0` has complementary function `Ã(t) ~ 0` (`Ã` vanishes identically on a neighborhood of `0`), which is not equivalent to any strictly positive expression on `(0, ∞)` (including the totalized `exp(-t^{1/0}) = e⁻¹`).
  - Formalized in `YoungExamples.lean`: `youngComplement_zygmundProfile_of_eq_one_zero_sim_zero`, `not_nearZeroSim_youngComplement_zygmundProfile_one_zero_exp`, and `not_nearZeroSim_youngComplement_zygmundProfile_one_zero_expZygmund`.
- **Repaired statement**: The asymptotic `Ã(t) ~ exp(-t^{1/α})` holds for `p = 1, α < 0` (`youngComplement_zygmundProfile_of_eq_one_neg`), while `Ã ~ 0` holds at `p = 1, α = 0` (`youngComplement_zygmundProfile_of_eq_one_zero_sim_zero`).

### 2. Lemma 6.2 (`body.tex:943-948`): unscaled Young-type inequality for `λ > 1`

- **Compiled statement**: For all `a, b > 1` and `λ > 0`, `a b ≤ exp(a^{1/λ}) + b (1 + log b)^λ`.
- **Discrepancy**: The inequality holds as written for `0 < λ ≤ 1` (`young_exp_log_ineq_of_le_one`), but fails for every `λ > 1`:
  - Concrete counterexample: `λ = 10`, `a = 3^{10}`, `b = 2` gives `exp(3) + 2 (1 + log 2)^{10} ≤ 2112 < 118098 = a b` (`Papers.arxiv_2609_17143.lemma6_2_counterexample_concrete`).
  - Universal refutation for every `λ > 1`: taking `b = exp(y - 1)` and `a = (y + 1)^λ` for sufficiently large `y` yields `exp(a^{1/λ}) + b (1 + log b)^λ < a b` (`Papers.arxiv_2609_17143.lemma6_2_fails_of_one_lt`).
- **Repaired statement**: For all `λ > 0`, `a ≥ 0`, and `b ≥ 1`,
  $$a b \le (2 \lambda)^{\lambda} \exp(a^{1/\lambda}) + 2^{\lambda} b (1 + \log b)^{\lambda}$$
  (`Papers.arxiv_2609_17143.young_exp_log_ineq_repaired`), which suffices for the dyadic series estimate in Lemma 6.3.

### 3. Lemma 6.3 (`body.tex:950-959`): upper bound needed on `a*_1`

- **Compiled statement**: For `1 ≤ p < ∞`, `λ ≥ 0`, and every `a ∈ 𝓜`,
  `∑_{n=1}^∞ (a_n^*)^p (1 + log n)^λ < ∞` if and only if `∑_{n=1}^∞ (a_n^*)^p (1 - log(a_n^*))^λ < ∞`.
- **Discrepancy**: Without an upper bound on `a_1^* = ‖a‖_∞`, finiteness of the right-hand side does not imply `a_n^* → 0` (nor that `1 - log(a_n^*) > 0`). In particular, for any `p ≥ 1` and `λ > 0`, the constant sequence `a_n = e` has `a_n^* = e` and `1 - log(a_n^*) = 0` for all `n`, so the right-hand sum equals `0 < ∞` while the left-hand sum diverges to `∞` (`Papers.arxiv_2609_17143.lemma6_3_counterexample` in `OrliczEstimates.lean`).
- **Repaired statement**: Under the sharp upper bound `a_1^* < e` (and in particular under `a_1^* ≤ 1`), the equivalence holds for all `1 ≤ p < ∞` and `λ ≥ 0` (`tsum_pow_mul_log_iff_tsum_zygmundSummand` and `tsum_pow_mul_log_iff_tsum_zygmundSummand_of_le_one`). In Theorem 6.5, scaling `a` into a small neighborhood of `0` via homogeneity reduces the membership equivalence `‖a‖_{p,p;α} < ∞ ↔ ‖a‖_A < ∞` directly to this repaired form (`lorentzZygmund_diag_lt_top_iff_orlicz`).
