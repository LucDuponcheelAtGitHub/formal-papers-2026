# Formalization of `arXiv:2601.00529v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies observed while formalizing Daewoong Cheong, Hunseok Kang, and Jinbeom Kim, *"The Mattila-Sjölin problem for the $k$-distance over a finite field"* (`arXiv:2601.00529v1`, source file `20260101_MS_k-distance_Arxiv.tex`). All referenced line numbers, equations, and `\label` tags refer to `arXiv:2601.00529v1`.

### 1. Typographical Slip in Quadratic Character Definition (Section 2.1)

- **Source location**: Section 2.1 (`20260101_MS_k-distance_Arxiv.tex`, lines 194–195).
- **Note**: The text states *"$\eta(c) = 1$ if $c$ is a square and $1$ otherwise"*, where the second `1` is a typographical slip for `-1`. If $\eta$ took the value $1$ on non-squares, it would be the trivial character and Proposition , `\eqref{GSQETA}`, and Lemma  would fail.
- **Formalization repair**: Formalized directly using Mathlib's `quadraticChar F` (`Defs.lean`, `Prelims.lean`), which sends nonzero squares to `1` and non-squares to `-1` in odd characteristic.

### 2. Standard vs. General Gauss Sum in Lemma  and Proposition 

- **Source location**: Section 2.2 (line 307), Section 3.2 (Lemma , lines 358–363), and Section 3.3 (Proposition , lines 389–396).
- **Note**: Section 2.2 switches from the canonical trace character $\chi_1$ (`stdChar F`) to an arbitrary fixed nontrivial additive character $\chi$ (*"whose choice will not affect our results"*), while Lemma  and Proposition  retain the standard Gauss sum $\mathcal{G}_1 = \mathcal{G}(\eta, \chi_1)$ rather than $\mathcal{G}(\eta, \chi) = \eta(b)\mathcal{G}_1$ (for $\chi = \chi_b$, $b \neq 0$).
- **Counterexample**: [`lem3_1_false_arbitrary_char_vs_stdChar`](Papers/arxiv_2601_00529/SphereFourier.lean) proves in Lean that over $F = \mathrm{ZMod}\,3$, $d = 1$, $\alpha = 0$, $s = 1$, $m = 0$, and the nontrivial additive character $e = \mathrm{stdCharShift}\,F\,2 = \chi_2$, the true Gauss sum is $\mathcal{G}(\eta, \chi_2) = -\mathcal{G}_1 \neq \mathcal{G}_1$, giving a counterexample to the unadjusted $\mathcal{G}_1$ right-hand side of .
- **Formalization repair**: Both Lemma  (`sum_coordZeroSlice_addChar_mul_quadNormSq_sub_dotProduct_ne_zero`, `sum_coordZeroSlice_addChar_mul_quadNormSq_sub_dotProduct`) and `sphereTermA` /  (`vecFourier_kSphereIndicator`) are stated and proved for any primitive additive character `e : AddChar F ℂ` using `gaussSumQuad F e` in place of `gaussSumQuad F (stdChar F)`.

### 3. Missing $t \neq 0$ Hypothesis in Proposition 

- **Source location**: Section 3.3, Proposition  (`20260101_MS_k-distance_Arxiv.tex`, lines 389–396).
- **Note**: Proposition  is stated for all $t \in \mathbb{F}_q$, although its proof explicitly invokes $t \neq 0$ on line 408 to cancel the tail sum `\eqref{spm2}` over $\alpha \ge k$. At $t = 0$, `\eqref{spm2}` does not vanish.
- **Counterexample**: [`prop_FSF_false_at_zero`](Papers/arxiv_2601_00529/SphereFourier.lean) proves in Lean that for $F = \mathrm{ZMod}\,3$, $d = 2$, $k = 1$, $t = 0$, and $m = 0$, the left-hand side $\widehat{S_1^0}(0)$ equals $5/9$, whereas $3^{-3}(A(0,0) + B(0)) = 0$.
- **Formalization repair**: `vecFourier_kSphereIndicator` (`SphereFourier.lean`) adds the hypothesis `ht : t ≠ 0` (together with `hk : k ≤ d` and `hF : ringChar F ≠ 2`), matching the subsequent use in Section 4 (, line 437), which only evaluates  at $t \in \mathbb{F}_q^*$.

### 4. Missing $t \neq 0$ Hypothesis in Lemma (i)

- **Source location**: Section 4, Lemma (i) (, lines 457–460).
- **Note**: Lemma  quantifies over $E \subset \mathbb{F}_q^d$ without constraining $t \neq 0$ in the statement, whereas the Section 5 proof (line 487) assumes $t \in \mathbb{F}_q^*$ so that the Kloosterman/Salié sum over $s \in \mathbb{F}_q^*$ has non-vanishing linear parameter $-t$ (`norm_twistedQuadKloostermanSum_le`). At $t = 0$, the `s`-sum in $A(0, 0)$ degenerates to a character sum of size $\approx q^{d/2 + 1}$ rather than $q^{(d+1)/2}$.
- **Counterexample**: [`lemma_main_part_i_false_at_zero`](Papers/arxiv_2601_00529/MainTheorem.lean) proves in Lean that for $d = 2$, $k = 1$, $t = 0$, and $E = (\mathrm{ZMod}\,p)^2$ over odd primes $p$, the left-hand side equals $|A(0, 0)| = (p - 1)|\eta(-1)p + 1| \ge (p - 1)^2$, whereas the right-hand side is $C p^{3/2}$, giving a counterexample to any uniform constant $C > 0$ independent of $q$ as $p \to \infty$.
- **Formalization repair**: `norm_sphereTermA_le` and `norm_sum_normSq_vecFourier_mul_sphereTermA_le` (`KDistEstimates.lean`) include `ht : t ≠ 0` and establish the explicit constant $2 \cdot 3^d$.

### 5. Unscaled Negative Term in Lemma (ii)

- **Source location**: Section 4, Lemma (ii) (, lines 457–463) and Section 5 (`\eqref{aux}`, lines 518–521, 652).
- **Note**: Using the paper's notation $A \gtrsim B$ for $A \ge c B$ with a constant $0 < c \le 1$ independent of $q$ (line 103), Lemma (ii) writes
  $$\sum_{m \in \mathbb{F}_q^d} |\widehat{E}(m)|^2 B(m) \gtrsim q^{-d}|E|^2 - q^{-k}|E|,$$
  which multiplies the subtracted term $q^{-k}|E|$ by $c \le 1$ rather than preserving a $(d, k)$-dependent combinatorial constant ($\binom{d}{k}$ or $2^d$) on the negative term (even though Section 5's `\eqref{aux}` drops an implicit constant in $|B_{\mathrm{auxiliary}}| \lesssim q^{-k}|E|$). On small $q$ and sparse Hamming balls where $q^{-d}|E|^2 > q^{-k}|E|$ yet no two points of $E$ have fewer than $k$ zero coordinates in their difference, the true left-hand side is $0$ while the stated right-hand side is strictly positive.
- **Counterexample**: [`lemma_main_part_ii_false_small_q`](Papers/arxiv_2601_00529/MainTheorem.lean) proves in Lean that for $F = \mathrm{ZMod}\,3$, $d = 5$, $k = 3$, and $E = \{x \in \mathbb{F}_3^5 : \mathcal{Z}(x) \ge 4\}$, one has $|E| = 11$ and every $x, y \in E$ differ in at most $2$ coordinates (so $\mathcal{Z}(x - y) \ge 3$, making the Plancherel count `|(E ×ˢ E).filter (zeroCount (p.1 - p.2) < 3)|` equal to $0$). Hence $\sum_m |\widehat{E}(m)|^2 B(m) = 0$, while $3^{-5}\cdot 11^2 - 3^{-3}\cdot 11 = 22/243 > 0$, giving a counterexample to $0 \ge c \cdot \frac{22}{243}$ for every $c > 0$.
- **Formalization repair**: Both explicit-constant forms are proved unconditionally without dropping constants on the negative term:
  - [`sum_normSq_vecFourier_mul_sphereTermB_ge_section5`](Papers/arxiv_2601_00529/SphereBDecomposition.lean) establishes $\ge |E|^2 / q^d - 2^d q^{-k}|E|$ via the paper's Section 5 `bMain + bAux` decomposition; and
  - [`sum_normSq_vecFourier_mul_sphereTermB_ge_sharp`](Papers/arxiv_2601_00529/KDistEstimates.lean) establishes the sharp bound $\ge |E|^2 / q^d - \binom{d}{k} q^{-k}|E|$ via the Plancherel identity `sum_normSq_vecFourier_mul_sphereTermB_eq`.
  Both forms imply `thm_first_star` and `thm_first` cleanly.

## Source & Attribution

- **Title**: *The Mattila-Sjölin problem for the k-distance over a finite field*
- **Author(s)**: Daewoong Cheong, Hunseok Kang, Jinbeom Kim
- **Copyright**: Copyright © 2026 Daewoong Cheong, Hunseok Kang, Jinbeom Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.00529 (`arXiv:2601.00529`, version formalized: `arXiv:2601.00529v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations are scoped inside `namespace Papers.arxiv_2601_00529` and exported via `Papers/arxiv_2601_00529.lean`.
- **Standing hypotheses**: The finite field $F$ is assumed to have odd characteristic (`ringChar F ≠ 2`) whenever quadratic characters, Gauss sum evaluations, or division by $4$ appear (tacit in the preprint). Theorems `thm_first_star` and `thm_first` hold for all $2 \le d$ and $k \le d$ (generalizing $1 \le k \le d$, since $k = 0$ is vacuous under $|E| \ge (2 \cdot 3^d + 2^d + 1)|F|^d$).
- **Conjectures**: Conjecture  is formalized as `KDistMSConjectureOdd` and `KDistMSConjectureEven`. The odd-dimensional part `KDistMSConjectureOdd` is proved unconditionally (`kDistMSConjectureOdd_true`), while the even-dimensional part `KDistMSConjectureEven` remains open (defined only, matching the paper).
- **Statement discrepancies**: Minor statement issues in `arXiv:2601.00529v1` (missing `t ≠ 0` in  and , standard vs. general Gauss sum `\mathcal{G}_1` in /, and the unscaled negative term in ) are documented with compiling Lean counterexamples and repairs in `## Formalization Notes`.

## Module Structure

| Module | Contents & Source Correspondence |
|:--- |:--- |
| [`Papers/arxiv_2601_00529.lean`](Papers/arxiv_2601_00529/) | Top-level re-export umbrella for `Papers.arxiv_2601_00529`. |
| [`Defs.lean`](Papers/arxiv_2601_00529/Defs.lean) | Standard and $k$-distance sets, $k$-spheres and slices, Gauss sum definitions, admissibility predicates, conjectures, and the sharp flat lower-bound witness `coordSubspace`. |
| [`Prelims.lean`](Papers/arxiv_2601_00529/Prelims.lean) | Section 2: character orthogonality, explicit quadratic Gauss sums, quadratic exponential sums, Kloosterman/Salié Weil bounds, and discrete Fourier/Plancherel identities. |
| [`SphereFourier.lean`](Papers/arxiv_2601_00529/SphereFourier.lean) | Section 3: level-set exponential sums, Fourier expansion of the $k$-sphere ( for `t ≠ 0`), and formalization notes counterexamples `prop_FSF_false_at_zero` and `lem3_1_false_arbitrary_char_vs_stdChar`. |
| [`KDistEstimates.lean`](Papers/arxiv_2601_00529/KDistEstimates.lean) | Sections 4–5: pair-count Fourier identities, `sphereTermA` estimate ( with constant `2 * 3^d`), and sharp Plancherel identity and `d.choose k` lower bound on `sphereTermBReal`. |
| [`SphereBDecomposition.lean`](Papers/arxiv_2601_00529/SphereBDecomposition.lean) | Section 5: combinatorial decomposition `bMain + bAux`, auxiliary bound, splitting into `bM1 + bM2 + bM3`, binomial cancellation `bM2_eq_zero`, `bM3_eq`, and Section 5 lower bound ( with constant `2^d`). |
| [`MainTheorem.lean`](Papers/arxiv_2601_00529/MainTheorem.lean) | Main lower bounds (`kDistCount_ge_section5`, `kDistCount_ge_sharp`), Theorems  (`thm_first_star`) and  (`thm_first`), unconditional proof of `KDistMSConjectureOdd` (`kDistMSConjectureOdd_true`), proper-subset non-vacuity witness (`thm_first_star_proper_subset_witness`), and formalization notes disproofs for Lemma  (`lemma_main_part_i_false_at_zero`, `lemma_main_part_ii_false_small_q`). |

## Canonical Shared Infrastructure Used

- Quadratic forms, subset indicators, discrete Fourier transforms, and Plancherel theorems from `PaperLib.Combinatorics.FiniteFieldDistance.Basic`.
- Canonical additive character `AddChar.FiniteField.stdAddChar` and primitivity from `PaperLib.FieldTheory.Finite.QuadraticInvolution`.
- Explicit finite-field quadratic Gauss sums from `PaperLib.NumberTheory.GaussSum.QuadraticFiniteField` and `TauCeti.NumberTheory.GaussSum.Basic`.
- Kloosterman and Salié sum definitions and Weil square-root bounds from `PaperLib.NumberTheory.Kloosterman.{Defs,WeilBound.SharpBound,DiscriminantSum}`.
- Multiplicative character orthogonality (`sum_hom_units_eq_zero`) and quadratic characters from `Mathlib`.
