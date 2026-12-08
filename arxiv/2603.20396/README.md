# Compression is all you need: Modeling Mathematics (`arXiv:2603.20396v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, monoid macro-expansion theorems, and compression-biased PageRank theory from *Compression is all you need: Modeling Mathematics* (`arXiv:2603.20396v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source `arxiv_version.tex` (`arXiv:2603.20396v1`) together with formalized counterexamples and adjusted formulations in `Papers/arxiv_2603_20396/`.

1. **Asymptotic sphere density factor in Remark 5 and Section 3.5.5 (`arxiv_version.tex:812-816`, echoed at `arxiv_version.tex:1105`)**
   - **Statement in preprint**: Remark 5 (and Section 3.5.5) claims that the probabilistic sparse macro set $M = P \cup R$ constructed in the proof of Theorem 5 has sphere density $|M \cap S_r| / |S_r| \sim 2 / \log r$ and $|M \cap S_r| \sim 2 n^r / \log r$ (carrying over the upper bound $\le 2 / \log(e + r) + o(1)$ from Step 2 of Theorem 5's proof at `arxiv_version.tex:686-691` as an asymptotic equality; Theorem 5 itself only asserts $|M \cap S_r| / |S_r| \to 0$ and is unaffected).
   - **Discrepancy & formalized repair**: With the specified inclusion probability $p_\ell = 1 / \log(e + \ell)$ (`arxiv_version.tex:663`), two-sided multiplicative Chernoff concentration and the first Borel–Cantelli lemma give $|(M \cap S_r)| / (n^r / \log(e + r)) \to 1$ and $(|(M \cap S_r)| / |S_r|) / (1 / \log r) \to 1$ almost surely, whereas $(|(M \cap S_r)| / |S_r|) / (2 / \log r)$ and $|(M \cap S_r)| / (2 n^r / \log r)$ converge to $1/2$ and therefore do not converge to $1$ (`ae_randomMacro_asymptotic_density` in `Papers/arxiv_2603_20396/FreeProbabilisticDensity.lean`, and joint witness `exists_randomMacro_asymptotic_density_erratum` in `Papers/arxiv_2603_20396/FreeProbabilistic.lean`). This matches the `~ 1/\log(r)` density reported in Table 1 (`arxiv_version.tex:374`).

2. **Strictly smaller $k$-th power decomposition for $m = 1$ in Section 3.5.2 (`arxiv_version.tex:1069`)**
   - **Statement in preprint**: In the Waring regime $M = \{m^k : m \ge 1\}$ ($k \ge 2$) on $A_1 = \mathbb{N}$, Section 3.5.2 writes that "$m^k$ can be written as a sum of at most $g(k)$ $k$-th powers of strictly smaller integers, so wrapped length is at most $g(k)$, independent of $m$."
   - **Discrepancy & formalized repair**: At $m = 1$, $1^k = 1$ is not a sum of $k$-th powers of natural numbers strictly smaller than $1$, since $a_j < 1$ implies $a_j = 0$ and $0^k = 0$ (`not_sum_strictly_smaller_pow_one` in `Papers/arxiv_2603_20396/AbelianWaring.lean`). Nevertheless, $1^k \cdot a_0 = a_0$ lies in the primitive generating set $G$, so its wrapped length in $G' \setminus \{a_0\}$ is $1 \le g(k)$ (`abelianWrappedLength_powerMacro_one`). For general $m \ge 1$, applying Waring's theorem to $m^k - 1$ together with one copy of $1 \in G$ gives the sharp uniform wrapped length bound $|m^k|_{G' \setminus \{m^k\}} \le g(k) + 1$ (`abelianWrappedLength_powerMacro_le_succ`), while every element $u \notin M$ satisfies $|u|_{G' \setminus \{u\}} \le g(k)$ (`abelianWrappedLength_powerMacro_generic`).

3. **Index-by-one shift in recursive monoid depth in Section 3.5.3 (`arxiv_version.tex:1079`)**
   - **Statement in preprint**: In the double-logarithmic regime $M = \{b^{b^j} : j \ge 0\}$ ($b \ge 2$) on $A_1 = \mathbb{N}$, Section 3.5.3 writes that "$m_j = b^{b^j}$ has $\log|m_j|_G = b^j \log b$, which grows exponentially in $j = \mathrm{depth}(m_j)$."
   - **Discrepancy & formalized repair**: At $j = 0$, $m_0 = b^{b^0} = b \ge 2$ does not belong to the primitive generating set $G = \{1\}$; its optimal representation in $G' \setminus \{m_0\}$ uses $b$ copies of $1 \in G$ (`abelianWrappedLength_doubleLog_zero`), so $\mathrm{depth}(m_0) = 1 \neq 0$ (`abelianDepth_doubleLog_zero` in `Papers/arxiv_2603_20396/AbelianAppendix.lean`). By induction using optimal representations in $m_{j-1}$ (`abelianWrappedLength_doubleLog_succ`), $\mathrm{depth}(m_j) = j + 1$ for all $j \ge 0$ (`abelianDepth_doubleLog`).

## Source & Attribution

- **Title**: *Compression is all you need: Modeling Mathematics*
- **Author(s)**: Vitaly Aksenov, Eve Bodnia, Michael H. Freedman, Michael Mulligan
- **Copyright**: Copyright © 2026 Vitaly Aksenov, Eve Bodnia, Michael H. Freedman, Michael Mulligan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.20396 (`arXiv:2603.20396v1`); arXiv cs.AI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions and theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2603_20396` (with three minor discrepancies documented and repaired in `## Formalization Notes`):

- **Section 2, Section 3.5, and Section 5 definitions (`Defs.lean`)**: Free abelian monoid $A_n = \mathrm{Fin}\,n \to_0 \mathbb{N}$ and free non-abelian monoid $F_n = \mathrm{FreeMonoid}\,(\mathrm{Fin}\,n)$, primitive word length $|w|_G$, balls $B_G(r)$, spheres $S_r$, macro sets $M$, augmented length $|w|_{G'}$, expansion function $f_{G'}(s) \in \mathbb{N}^\infty$, wrapped length $|u|_{G' \setminus \{u\}}$, recursive monoid depth, reductive compression $T_0$, deductive compression $I_0$, and biased PageRank transition probabilities $P(v, u)$.
- **Main expansion theorems (Section 2 & Appendix A)**:
  - **Theorem 1** (`AbelianPlace.lean`): exact ball count $n \lfloor \log_b r \rfloor$ and exponential expansion $b^{s/(n(b-1))-1} \le f_{G'}(s) \le n b \cdot b^{s/(n(b-1))}$ from base-$b$ place-notation macros in $A_n$ ($n \ge 1, b \ge 2$), together with Section 3.5.1 regime benchmarks (`abelianWrappedLength_placeMacro = b`, `abelianDepth_placeMacro = j` in $A_1$).
  - **Theorem 2** (`AbelianUpper.lean`): exact ball cardinality $\binom{r+n}{n}$ and quasi-exponential upper bound $f_{G'}(s) \le \exp(K s \log s)$ for polylogarithmically dense macro sets in $A_n$ ($n \ge 1$).
  - **Theorem 3** (`AbelianWaring.lean`): exact power-macro count $n \lfloor r^{1/k} \rfloor \le n r^{1/k}$ ($k \ge 2$), unconditional infinite expansion $f_{G'}(s) = \infty$ for all $s \ge n\,g(k)$ via the Hardy–Littlewood/Shnirel'man proof of Hilbert's Waring theorem (`PaperLib.NumberTheory.Analytic.WeylSum.HilbertWaring`), uniform augmented and wrapped length bounds (`abelianAugLength_powerMacro`, `abelianWrappedLength_powerMacro_generic`, `abelianWrappedLength_powerMacro_le_succ`, plus the `m = 1` repair `not_sum_strictly_smaller_pow_one`), and the $k = 2$ specialization $s \ge 4n$ using `Nat.waringNumber_two = 4`.
  - **Theorem 4** (`FreePolynomial.lean`): exact free-ball cardinality $\frac{n^{r+1}-1}{n-1}$ ($n \ge 2$) and linear expansion bound $f_{G'}(s) < d s$ for polynomially dense macro sets in $F_n$ ($n \ge 2$), including the constant-density ($p = 0$) specialization.
  - **Theorem 5** (`FreeProbabilisticDensity.lean`, `FreeProbabilistic.lean`): existence of a sparse macro set $M \subset F_n$ ($n \ge 2$) with vanishing sphere density $|M \cap S_r| / |S_r| \to 0$ (and exact asymptotic density `|(M ∩ S_r)| / (n^r / log(e + r)) → 1`, correcting Remark 5's `~ 2 / log r` factor), superlinear expansion $f_{G'}(s) \ge \exp(c \sqrt{s})$ ($f_{G'}(s)/s \to \infty$ in $\mathbb{R}_{\ge 0}^\infty$), and $B_G(r) \subseteq B_{G'}(\lfloor K(\log r)^2 \rfloor)$ for large $r$, constructed via log-periodic deterministic words combined with a product Bernoulli random inclusion process.
  - **Theorem 6** and **Theorem 7** (`AbelianAppendix.lean`): polynomial expansion $c_1 s^{b/(b-1)} \le f_{G'}(s) \le c_2 s^{(2b-1)/(b-1)}$ for double-logarithmic macro sets $\{b^{b^j} a_i\}$, linear expansion $s \le f_{G'}(s) \le L s$ for finite macro sets in $A_1 = \mathbb{N}$ and $A_n$ ($n \ge 1$), and Section 3.5.3 wrapped length and depth formulas (`abelianWrappedLength_doubleLog_zero`, `abelianWrappedLength_doubleLog_succ`, `abelianDepth_doubleLog`, `abelianDepth_doubleLog_zero`).
- **Compression-biased PageRank (`PageRank.lean`)**: Parametric combined compression $J_0 = \beta T_0 + (1-\beta) I_0$, column-stochasticity and positivity of $P(v, u)$, mass conservation of `pageRankStep`, existence, uniqueness, and strict positivity of the stationary probability distribution $\pi \in \mathrm{StdSimplex}\,\mathbb{R}\,V$ (`existsUnique_pageRankStationary`) via $\ell^1$ contraction, and the stationary interest score $I_1(u) = \pi(u)$ (`pageRankStationary`).
- **Empirical corpus measurements**: Section 3 empirical measurements on the MathLib dependency graph (histograms and median scatter plots in Figures 2–5) are observational data rather than mathematical theorems and are outside the scope of this formalization.

## Module Map

- `Papers/arxiv_2603_20396.lean` — Root umbrella importing all paper modules.
- `Papers/arxiv_2603_20396/Defs.lean` — Free abelian/non-abelian monoid carriers, word lengths, balls, spheres, augmented representations, expansion functions, and corpus compression/PageRank operators.
- `Papers/arxiv_2603_20396/AbelianPlace.lean` — Place-notation macro count and exponential expansion in $A_n$ (`abelian_place_expansion`), plus Section 3.5.1 wrapped length and depth benchmarks (`abelianWrappedLength_placeMacro`, `abelianDepth_placeMacro`).
- `Papers/arxiv_2603_20396/AbelianUpper.lean` — Ball cardinality $\binom{r+n}{n}$ and quasi-exponential upper bound under polylogarithmic macro growth in $A_n$ (`abelian_polylog_upper_bound`).
- `Papers/arxiv_2603_20396/AbelianWaring.lean` — Power macro count and density bound (`powerMacroSet_ncard_inter_abelianBall`, `powerMacroSet_card_le`), unconditional Waring infinite expansion (`abelian_waring_expansion`), four-square specialization (`abelian_squares_infinite_expansion`), and Section 3.5.2 wrapped/augmented length bounds.
- `Papers/arxiv_2603_20396/FreePolynomial.lean` — Free ball cardinality (`freeBall_ncard`), composition counting, AM–GM bound, and linear expansion upper bound under polynomial macro density in $F_n$ (`free_polynomial_linear_expansion`, `free_constant_density_linear_expansion`).
- `Papers/arxiv_2603_20396/FreeProbabilisticDensity.lean` — Log-periodic word family, product Bernoulli random macro space, two-sided Chernoff concentration, and exact almost-sure asymptotic sphere density in $F_n$ (`ae_randomMacro_asymptotic_density`).
- `Papers/arxiv_2603_20396/FreeProbabilistic.lean` — Early-substring halving lemma, Borel–Cantelli covering, recursive halving, and superlinear expansion in $F_n$ (`ae_randomMacro_superlinear`, `free_probabilistic_superlinear_expansion`, `exists_randomMacro_asymptotic_density_erratum`).
- `Papers/arxiv_2603_20396/AbelianAppendix.lean` — Double-logarithmic greedy recurrence, finite-macro linear expansion in $A_1$ and $A_n$ (`abelian_double_log_expansion_one`, `abelian_double_log_expansion`, `abelian_finite_expansion_one`, `abelian_finite_expansion`), and Section 3.5.3 wrapped length and depth formulas (`abelianDepth_doubleLog`, `abelianDepth_doubleLog_zero`).
- `Papers/arxiv_2603_20396/PageRank.lean` — Combined compression score `combinedCompression`, transition stochasticity/positivity, existence and uniqueness of the stationary distribution (`existsUnique_pageRankStationary`), and strict positivity of `pageRankStationary`.

## Related formalizations

- **Companion Lean formalization (Vitaly Aksenov, Eve Bodnia, Michael H. Freedman et al.)** ([https://github.com/Aksenov239/lean-fun](https://github.com/Aksenov239/lean-fun)) — Original Lean formalization referenced in arXiv:2603.20396; this Lean 4 package is an independent AI-generated formalization from the paper.
