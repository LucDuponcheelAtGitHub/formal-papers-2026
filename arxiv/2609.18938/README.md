# Formalization of `arXiv:2609.18938`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Qiyu Yang and Shengbo Zhao, *"An Omega result for partial sums of the
Riemann zeta function"* (`arXiv:2609.18938`), proved unconditionally **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An Omega result for partial sums of the Riemann zeta function*
- **Author(s)**: Qiyu Yang, Shengbo Zhao
- **Copyright**: Copyright © 2026 Qiyu Yang, Shengbo Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.18938 (`arXiv:2609.18938v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized claims**: Every compiled theorem, lemma, corollary, construction, and intermediate
  estimate in `main.tex` (Section 1 Theorem 1 and its large-$B$ and
  $B = 1$ specializations, Section 2 Lemma 1 and the long resonator, Section 3 resonance integral
  bounds and partial summation via the Dickman--de Bruijn function, and Section 4's critical-strip
  Omega lower bound) is formalized in `namespace Papers.arxiv_2609_18938`.
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`). Both
  Tenenbaum's uniform smooth-number counting estimate (`Lemma 1`) and the total Dickman integral
  $\int_0^\infty \rho(u)\,\mathrm{d}u = e^\gamma$ are proved unconditionally.
- **Proof-level remarks**:
  - In Section 3 (`\eqref{M2I2}`, `main.tex:302`), the informal text writes `2 M_2 = I_2 + O(...)`
    whereas conjugate symmetry across $[-T, -T^\theta] \cup [T^\theta, T]$ yields
    `2 Re(M_2) = I_2 + O(...)`. Our formalization proves the exact bound on `I_2 - 2 Re(M_2)`
    (`norm_resonanceFullNumInt_sub_two_mul_re_le`), which implies the maximum bound verbatim via
    `Re(M_2) ≤ ‖M_2‖`.
  - In Section 3 (`main.tex:474`), the informal text applies `\eqref{Dfinal}` citing $N \le X^B$,
    whereas $X = \frac{1 - \theta}{4} \log T \log_2 T < \log T \log_2 T$. For sufficiently large
    $T$ we have $X \ge (\log T \log_2 T)^{1/2}$, hence $N \le (\log T \log_2 T)^B \le X^{2B}$, so
    applying `exists_abs_resonatorDirichletSum_sub_log_mul_integral_le` at exponent `2 * B` yields
    Theorem 1 verbatim.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2609_18938.lean` | Root module re-exporting the paper modules |
| `Papers/arxiv_2609_18938/Resonator.lean` | Partial sums $\zeta_N(s)$, cutoff $X(\theta, T)$, weights $r_X(n)$, finite Euler product $R_X(t)$, PNT upper bound, smooth weighted sum $\mathcal{A}(x, y)$ |
| `Papers/arxiv_2609_18938/ResonanceIntegrals.lean` | Gaussian kernel $\phi$ and Fourier transform, resonance integrals $M_1, M_2, I_1, I_2$, symmetric truncation bounds, $\mathrm{Im}(I_2) = 0$, lower bounds for $I_1$ and $\mathrm{Re}(I_2)/I_1$ |
| `Papers/arxiv_2609_18938/SmoothDirichletSum.lean` | Partial summation identities and uniform Dickman--de Bruijn estimates for $D_N$ and $D_N(\sigma)$ |
| `Papers/arxiv_2609_18938/OmegaResult.lean` | Lemma 1, resonance maximum inequality, Theorem 1 (`1`-line), large-$B$ and $B = 1$ specializations, Section 4 critical-strip analogue, non-vacuity |

Shared library prerequisites proved under standard Lean axioms in `PaperLib`:
- `PaperLib.NumberTheory.SmoothNumbers.UniformAsymptotics`: Tenenbaum's uniform smooth counting
  estimate $\Psi(x, y) = x \rho(\log x / \log y) + O(x / \log y)$ for $x \ge y \ge 2$.
- `PaperLib.NumberTheory.SmoothNumbers.Laplace`: Laplace transform of the Dickman--de Bruijn
  function and total integral $\int_0^\infty \rho(u)\,\mathrm{d}u = e^\gamma$.

## Source-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2609_18938.*`) |
| :--- | :--- |
| $\zeta_N(s)$ (line 186, `\eqref{partialupper}`) | `zetaPartialSum`, `norm_zetaPartialSum_one_add_mul_I_le`, `norm_zetaPartialSum_sigma_add_mul_I_le` |
| Theorem 1 (, lines 191--202) | `omega_zetaPartialSum_one_line`, `omega_zetaPartialSum_one_line_sSup` |
| Theorem 1 large-$B$ corollary (lines 208--211) | `omega_zetaPartialSum_one_line_large_B` |
| Theorem 1 $B = 1$ specialization (lines 214--218) | `omega_zetaPartialSum_one_line_B_one` |
| Lemma 1 (, lines 232--239) | `lemma_1_smooth_counting` |
| Resonator $r_X, R_X$ & `\eqref{Rupper}` (lines 245--265) | `resonatorCutoff`, `resonatorCoeff`, `resonator`, `resonator_eq_prod`, `exists_norm_resonator_sq_le_rpow` |
| Integrals $M_1, M_2, I_1, I_2$ & `\eqref{max}` (lines 272--322) | `resonanceDenomInt`, `resonanceNumInt`, `resonanceFullDenomInt`, `resonanceFullNumInt`, `norm_resonanceNumInt_div_le_sSup`, `sSup_norm_zetaPartialSum_ge_of_resonance` |
| Ratio bound `\eqref{I2I1lower}` (lines 325--340) | `re_resonanceFullNumInt_ge_mul`, `re_resonanceFullNumInt_div_ge` |
| Partial summation `\eqref{DNeq}` & `\eqref{Aapproximate}`--`\eqref{Dfinal}` (lines 348--475) | `resonatorSmoothSum`, `resonatorDirichletSum_eq_div_add_integral`, `exists_abs_resonatorSmoothSum_sub_mul_dickmanRho_le`, `exists_abs_resonatorDirichletSum_sub_log_mul_integral_le` |
| Section 4 critical-strip analogue (lines 489--492) | `exists_abs_resonatorDirichletSumSigma_sub_le`, `omega_zetaPartialSum_critical_strip`, `omega_zetaPartialSum_critical_strip_sSup` |
| Joint hypothesis & interval non-vacuity | `omega_zetaPartialSum_nonvacuous` |
