# Compactness and Spectral Properties of Multiplier Operators in the Walsh System

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Compactness and Spectral Properties of Multiplier Operators in the Walsh System* (`arXiv:2602.22844`) by Michael Ruzhansky, Sergo A. Episkoposian, and Rafik Yeghoyan.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
`Compactness_Walsh_System.tex` (`arXiv:2602.22844`), together with
compiling Lean 4 counterexamples and corrected formulations.

### 1. Conjugate Exponent in the Walsh Synthesis Estimate (Lemma 2.4, Section 2.3)

- **Source location**: `Compactness_Walsh_System.tex`, Lemma 2.4 (lines 277–285).
- **Source statement**: For $1 < p < 2$ and $p' = \frac{p}{p-1}$, there exists $C_S(p) > 0$ such
  that for every $c = \{c_n\} \in \ell^{p'}$, the series $\sum_{n \ge 0} c_n W_n$ converges in
  $L^p[0, 1]$ and
  $$\left\|\sum_{n=0}^{\infty} c_n W_n\right\|_{L^p} \le C_S(p)\,\|c\|_{\ell^{p'}}.$$
- **Mathematical note**: By Banach-space duality applied to the Walsh Hausdorff–Young inequality
  (Lemma 2.3, $\mathcal{F}_W : L^q[0, 1] \to \ell^{q'}$ for $1 \le q \le 2$), the synthesis
  operator maps $\ell^q(\mathbb{N}_0) \to L^{q'}[0, 1]$ for $1 \le q \le 2$ (formalized as
  `walshSynthesis` in `Papers/arxiv-2602.22844/HausdorffYoung.lean` with norm $1$). When
  $1 < p < 2$, one has $p' > 2 > p$, so the exponents are reversed and the $\ell^{p'} \to L^p$
  estimate does not hold.
- **Lean counterexamples (`Papers/arxiv-2602.22844/BentPolynomials.lean`)**:
  - `not_walsh_synthesis_finset_bound`: for every $1 < p < 2$, refutes any uniform finite-sum
    bound $\|\sum_{n < N} c_n W_n\|_{L^p} \le C (\sum_{n < N} |c_n|^{p'})^{1/p'}$ using shifted
    quadratic bent polynomials $\sum_{m < 2^{2k}} \varepsilon_k(m) W_{2^{2k+1}+m}$ of constant
    modulus $2^k$ on $[0, 1]$ (hence $L^p$ norm $2^k$ versus $\ell^{p'}$ norm $2^{2k/p'}$).
  - `not_walsh_synthesis_holderConjugate` and `exists_memℓp_not_summable_walshLp`: construct a
    single sequence in $\ell^{p'}$ whose Walsh terms $c_n W_n$ fail to be summable in $L^p[0, 1]$.

### 2. Boundedness of $\ell^\infty$ Walsh Multipliers for $p \ne 2$ (Lemma 2.6, Section 2.4)

- **Source location**: `Compactness_Walsh_System.tex`, Lemma 2.6 (lines 302–320, proof lines
  322–390).
- **Source statement**: For every $1 < p < \infty$ and $b = \{b_n\}_{n \ge 0} \in \ell^\infty$,
  $T_b$ extends to a bounded operator on $L^p[0, 1]$ with $\|T_b\|_{L^p \to L^p} \le
  C_S(p) C_{HY}(p) \|b\|_{\ell^\infty}$ ($1 < p < 2$) and $\le C_S(p') C_{HY}(p')
  \|b\|_{\ell^\infty}$ ($2 < p < \infty$).
- **Mathematical note**: At $p = 2$, every $b \in \ell^\infty$ induces a bounded Walsh multiplier
  on $L^2[0, 1]$ with $\|T_b\|_{L^2 \to L^2} \le \|b\|_{\ell^\infty}$ (`walshMultiplierTwoOfBdd`
  and `norm_walshMultiplierTwoOfBdd_le` in `Papers/arxiv-2602.22844/HausdorffYoung.lean`). For
  $p \ne 2$, the proof in lines 339–349 invokes Lemma 2.4 with the swapped exponent; bounded
  symbols $b \in \ell^\infty$ do not in general define bounded Walsh multipliers on $L^p[0, 1]$ for
  any $p \in [1, \infty] \setminus \{2\}$.
- **Lean counterexamples (`Papers/arxiv-2602.22844/LinftyErrata.lean`)**:
  - `not_exists_walshMultiplier_bentBddSymbol_top`, `not_exists_walshMultiplier_bentBddSymbol`,
    and `not_lem_linftyMultiplier`: exhibit a single unimodular symbol `bentBddSymbol`
    ($\|b\|_{\ell^\infty} = 1$) supported on $[2^{2k+1}, 2^{2k+1} + 2^{2k})$ that maps flat block
    sums of $L^p$ norm $2^{2k(1 - 1/p)}$ to bent polynomials of $L^p$ norm $2^k$ (and vice versa),
    proving that no bounded Walsh multiplier with symbol `bentBddSymbol` exists on $L^p[0, 1]$ for
    any $p \in [1, \infty] \setminus \{2\}$.
- **Impact on Theorem 4.3 (Section 4.3, line 809)**: The source proof of
  $\overline{\{a_n\}} \subset \sigma(T_a)$ applies Lemma 2.6 to
  $(a_n - \lambda)^{-1} \in \ell^\infty$ when $p \ne 2$. The spectral inclusion itself holds
  unconditionally for all $1 \le p \le \infty$ and is proved directly in
  `Papers/arxiv-2602.22844/Spectral.lean` (`IsWalshMultiplier.closure_range_subset_spectrum`) from
  $a_n \in \sigma(T_a)$ (Proposition 4.1) and closedness of the spectrum in
  $\mathcal{B}(L^p[0, 1])$.

### 3. Sufficiency `(ii) ⇒ (i)` of $a_n \to 0$ for Compactness on $L^p[0, 1]$ when $p \ne 2$ (Theorem 3.1, Section 3.1)

- **Source location**: `Compactness_Walsh_System.tex`, Theorem 3.1 (lines 457–465, proof lines
  516–571).
- **Source statement**: For every $1 < p < \infty$ and bounded Walsh multiplier
  $T_a : L^p[0, 1] \to L^p[0, 1]$, $T_a$ is compact in $L^p[0, 1]$ if and only if $a_n \to 0$ as
  $n \to \infty$.
- **Mathematical note**:
  - Necessity `(i) ⇒ (ii)` holds for all $1 \le p \le \infty$
    (`IsWalshMultiplier.tendsto_zero_of_isCompactOperator`, `tendsto_zero_of_isCompactOperator_top`,
    and `tendsto_zero_of_isCompactOperator_ennreal` in `Papers/arxiv-2602.22844/Compactness.lean`).
  - At $p = 2$, sufficiency `(ii) ⇒ (i)` holds unconditionally
    (`isCompactOperator_iff_tendsto_zero_two` in `Papers/arxiv-2602.22844/Compactness.lean`).
  - For $p \ne 2$, lines 530–556 invoke Lemma 2.4 to conclude norm convergence of the finite-rank
    truncations $T_a^{(N)}$. Without an additional hypothesis ensuring truncation convergence (such
    as boundedness of $T_a$ on an outer exponent $L^r[0, 1]$ with $1 \le r < p < 2$ or
    $2 < p < r < \infty$, formalized via Riesz–Thorin interpolation in
    `isCompactOperator_of_isWalshMultiplier_outer_lt_two` and
    `isCompactOperator_of_isWalshMultiplier_outer_gt_two` in
    `Papers/arxiv-2602.22844/Compactness.lean`), $a_n \to 0$ and $L^p$-boundedness do not imply
    compactness.
- **Lean counterexamples (`Papers/arxiv-2602.22844/VanishingSymbol.lean`,
  `Papers/arxiv-2602.22844/CompactnessErrata.lean`)**:
  - `exists_noncompact_walshMultiplier_tendsto_zero_four` and
    `exists_noncompact_walshMultiplier_tendsto_zero_four_thirds`: construct a vanishing symbol
    `vanishingNonCompactSymbol` ($a_n \to 0$) supported on sparse dyadic blocks
    $[2^{4m+1}, 2^{4m+1} + 2^{4m})$ with weights $2^{-m} \varepsilon_{2m}(s)$ that defines a
    bounded non-compact Walsh multiplier on $L^4[0, 1]$ and, via Banach-space transpose, on
    $L^{4/3}[0, 1]$.

### 4. Phase Normalization in Necessity of Theorem 3.1 (Section 3.1, line 478)

- **Source location**: `Compactness_Walsh_System.tex`, proof of Theorem 3.1 (line 478).
- **Mathematical note**: Line 478 defines $u_k := a_{n_k} / |a_{n_k}|$, which gives
  $T_a(u_k W_{n_k}) = (a_{n_k}^2 / |a_{n_k}|) W_{n_k}$ rather than $|a_{n_k}| W_{n_k}$ as written
  in line 483. Choosing $u_k := \overline{a_{n_k}} / |a_{n_k}| = |a_{n_k}| / a_{n_k}$ gives
  $T_a(u_k W_{n_k}) = |a_{n_k}| W_{n_k}$, as implemented in
  `Papers/arxiv-2602.22844/Compactness.lean`.

## Source & Attribution

- **Title**: *Compactness and Spectral Properties of Multiplier Operators in the Walsh System*
- **Author(s)**: Michael Ruzhansky, Sergo A. Episkoposian, Rafik Yeghoyan
- **Copyright**: Copyright © 2026 Michael Ruzhansky, Sergo A. Episkoposian, Rafik Yeghoyan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.22844 (`arXiv:2602.22844v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, counterexamples, and amended criteria are formalized inside `namespace Papers.arxiv_2602_22844` on canonical `MeasureTheory.Lp ℂ p MeasureTheory.unitIntervalVolume` and `lp (fun _ : ℕ ↦ ℂ) p` spaces and proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Proved paper results**:
  - Definition 2.1 (pointwise trigonometric-sign Rademacher and Walsh–Paley functions and almost-everywhere equivalence with canonical dyadic Rademacher/Walsh functions), Definition 2.2 (bounded Walsh multiplier operators `IsWalshMultiplier`), `L^1`-uniqueness, `L^p`-density (`1 ≤ p < ∞`), finite-rank truncations, Banach-space transpose duality, and Lemma 2.7 / Remark 2.8 (`‖W_n - W_m‖_{L^p} = 2^{1 - 1/p}` for `1 ≤ p < ∞` and `2` for `p = ∞`).
  - Lemma 2.3: Walsh Hausdorff–Young inequality `‖ℱ_W f‖_{ℓ^{p'}} ≤ ‖f‖_{L^p}` for `1 ≤ p ≤ 2` via Riesz–Thorin interpolation.
  - Theorem 3.1: necessity `IsCompactOperator T → a_n → 0` for all `1 ≤ p ≤ ∞`, exact equivalence `IsCompactOperator T ↔ a_n → 0` on `L^2[0, 1]`, and repaired `1 < p < ∞` sufficiency criteria via dyadic partial sums `S_{2^k}` and Riesz–Thorin interpolation from an outer boundedness exponent `r`.
  - Theorem 3.3: exact `L^p[0, 1] → L^2[0, 1]` compactness criterion `IsCompactOperator T ↔ a_n → 0` for `2 ≤ p < ∞`.
  - Proposition 4.1, Theorem 4.2, Theorem 4.3, and Proposition 4.5: point spectrum `a_n ∈ σ(T_a)`, complete characterization `σ(T_a) = closure {a_n}` and exact resolvent norm on `L^2[0, 1]`, lower spectral inclusion `closure {a_n} ⊆ σ(T_a)` for all `1 ≤ p ≤ ∞`, and Riesz–Schauder spectral structure for compact Walsh multipliers.
  - Section 5 examples: compact harmonic multiplier `a_n = (n + 1)⁻¹` (`harmMultiplier`, `harmMultiplierLpToL2`) and non-compact alternating multiplier `a_n = (-1)^n` realized via the measure-preserving dyadic half-shift (`altMultiplier`, `altMultiplierLpToL2`).
- **Statement discrepancies & formalization notes (`## Formalization Notes`)**:
  - Lemma 2.4 states synthesis from `ℓ^{p'} → L^p` (`1 < p < 2`); the true dual estimate maps `ℓ^p → L^{p'}` (`walshSynthesis` in `HausdorffYoung.lean`), while `ℓ^{p'} → L^p` fails for every `1 < p < 2` (`BentPolynomials.lean`).
  - Lemma 2.6 states that every `b ∈ ℓ^∞` defines a bounded Walsh multiplier on `L^p[0, 1]` for `1 < p < ∞`; this holds at `p = 2` (`walshMultiplierTwoOfBdd`) and fails for every `p ∈ [1, ∞] \ {2}` (`LinftyErrata.lean`).
  - Theorem 3.1 (`(ii) ⇒ (i)`) invokes Lemma 2.4 to deduce compactness on `L^p[0, 1]` from `a_n → 0` and `L^p`-boundedness when `p ≠ 2`; explicit counterexamples with `a_n → 0` exist at `p = 4` and `p = 4/3` (`VanishingSymbol.lean`, `CompactnessErrata.lean`).

## Module Map

- `Papers/arxiv-2602.22844.lean`: Umbrella export module.
- `Papers/arxiv-2602.22844/WalshLp.lean`: Rademacher/Walsh definitions, `L^1`-uniqueness, `L^p`-density, `IsWalshMultiplier`, finite-rank truncations, transpose duality, and Lemma 2.7 / Remark 2.8 (Walsh distance).
- `Papers/arxiv-2602.22844/HausdorffYoung.lean`: Walsh Hausdorff–Young (Lemma 2.3), dual synthesis `ℓ^q → L^{q'}` (`1 ≤ q ≤ 2`), contractive `L^p ↪ L^q` inclusion, and `ℓ^p` / `ℓ^2` multiplier constructions.
- `Papers/arxiv-2602.22844/Compactness.lean`: Necessity (`1 ≤ p ≤ ∞`), `L^2` equivalence, dyadic partial-sum contractivity, Riesz–Thorin outer-exponent compactness sufficiency (`1 < p < ∞`), and `L^p → L^2` compactness (Theorem 3.3).
- `Papers/arxiv-2602.22844/Spectral.lean`: Point spectrum (Proposition 4.1), `L^2` spectrum and resolvent norm (Theorem 4.2), lower spectral inclusion (Theorem 4.3), compact-operator spectrum (Proposition 4.5), and Section 5 examples.
- `Papers/arxiv-2602.22844/BentPolynomials.lean`: XOR character multiplicativity, bent Walsh polynomials, and refutations of Lemma 2.4 (`1 < p < 2`).
- `Papers/arxiv-2602.22844/LinftyErrata.lean`: Refutation of Lemma 2.6 for all `p ∈ [1, ∞] \ {2}`.
- `Papers/arxiv-2602.22844/VanishingSymbol.lean`: Sparse block-bent vanishing symbol and orthogonal `L^4` square-function estimate.
- `Papers/arxiv-2602.22844/CompactnessErrata.lean`: Non-compact bounded Walsh multipliers on `L^4[0, 1]` and `L^{4/3}[0, 1]` with `a_n → 0`, refuting `(ii) ⇒ (i)` of Theorem 3.1.
- `## Formalization Notes`: Detailed mathematical record of the source discrepancies and Lean counterexamples.
