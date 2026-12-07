# de la Vallée Poussin Means of Walsh–Fourier Expansions (`arXiv:2605.05135`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Ushangi Goginava, *"de la Vallée Poussin Means of
Walsh-Fourier Expansions"* (`arXiv:2605.05135`, arXiv math.CA, May 2026).

All compiled mathematical definitions, constructions, lemmas, propositions, corollaries, and
theorems from `walshVP.tex` are formalized faithfully under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including a complete
proof of Rodin's weak-type `(1, 1)` inequality for strong Cesàro means of Walsh–Fourier
series (`MeasureTheory.mul_volume_walshStrongCesaroMaximal_gt_le`). Question 3.1
(`\label{prob:critical}`, concerning the critical logarithmic square-root Orlicz class) is
explicitly formalized as the open mathematical predicate
`Papers.arxiv_2605_05135.CriticalOrliczWalshVPQuestion`.

## Formalization Notes

None. Every compiled definition, lemma, proposition, corollary, and theorem in
`walshVP.tex` (`arXiv:2605.05135`) holds as stated and is
formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *de la Vallée Poussin Means of Walsh-Fourier Expansions*
- **Author(s)**: Ushangi Goginava
- **Copyright**: Copyright © 2026 Ushangi Goginava (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.05135 (`arXiv:2605.05135v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- `Papers/arxiv_2605_05135.lean` — root export module importing all paper modules below.
- `Papers/arxiv_2605_05135/WindowSeq.lean` — nondecreasing window sequences
  `1 ≤ λ_n ≤ n`, the asymptotic dichotomy `n = O(λ_n)` vs. `⨆ n ≥ 1, n / λ_n = ∞`, and
  recursive extraction of `2γ`-separated dyadic frequency indices.
- `Papers/arxiv_2605_05135/Orlicz.lean` — Orlicz functions `ω` on `[0, ∞)`, Orlicz classes
  `L_ω([0, 1))`, recursive subcritical parameter selection below `t √(log t)`, series
  membership via dyadic Jensen bounds, and concrete subcritical/critical Orlicz functions.
- `Papers/arxiv_2605_05135/DeLaValleePoussin.lean` — Walsh de la Vallée Poussin means
  `V_n^{(λ)}(f; x)`, linearity, spectral block invariance, and pointwise convergence on Walsh
  polynomials whenever `λ_n → ∞`.
- `Papers/arxiv_2605_05135/BlockPolynomial.lean` — auxiliary block polynomials `P_{m, γ}`,
  Rademacher product-indicator identity, `L¹` and `L^∞` bounds, spectral localization, and
  large partial-sum lower bounds (Proposition 2.1 and Corollary 2.2).
- `Papers/arxiv_2605_05135/Divergence.lean` — termwise series commutation, three-way block
  decomposition, everywhere divergence in subcritical Orlicz classes (Theorem 1.1(b)), and the
  critical logarithmic square-root question (Question 3.1).
- `Papers/arxiv_2605_05135/Convergence.lean` — maximal operator `M_λ`, domination by Rodin's
  strong Cesàro maximal operator plus a finite initial head, weak-type `(1, 1)` inequality,
  almost everywhere convergence in `L¹([0, 1))` when `n = O(λ_n)` (Theorem 1.1(a)), and the
  combined Theorem 1.1 dichotomy.
- Shared reusable Walsh–Fourier foundations in `PaperLib/Analysis/WalshFourier/`:
  - `PaperLib.Analysis.WalshFourier.Basic` (orthonormality, Walsh–Dirichlet kernels,
    Parseval/Bessel estimates, `L¹([0, 1))` density of Walsh polynomials),
  - `PaperLib.Analysis.WalshFourier.Kernel` (Paley's kernel identity, dyadic block
    decomposition, and dyadic-XOR kernel pairing),
  - `PaperLib.Analysis.WalshFourier.ShiftedMaximal` (1D `[0, 1)` Calderón–Zygmund
    decomposition and shifted dyadic maximal weak-type `(1, 1)` bounds),
  - `PaperLib.Analysis.WalshFourier.StrongCesaro` (strong Cesàro maximal operator, dyadic
    Walsh square function, good-part bound, and Calderón–Zygmund bad series API),
  - `PaperLib.Analysis.WalshFourier.Rodin` (Rodin's weak-type `(1, 1)` inequality for
    Walsh strong Cesàro means with explicit constant `1024`).

## Paper-to-Lean Correspondence

| Source item | Description | Lean declaration(s) in `Papers.arxiv_2605_05135` |
|:--- |:--- |:--- |
| Eq. `(1.1)` (`\eqref{eq:lambda-basic}`) | Monotone window sequence `1 ≤ λ_n ≤ n` | `IsWalshWindowSeq` |
| Eq. `(1.2)` (`\eqref{eq:vp-def}`) | Walsh de la Vallée Poussin means `V_n^{(λ)}(f; x)` | `walshVPMean` |
| Section 1 Orlicz class | `L_ω([0, 1))` and monotonicity of `ω(t) / t` | `IsOrliczFunction`, `MemOrliczClass`, `IsOrliczFunction.monotoneOn_div_id` |
| Theorem 1.1(a) | `n = O(λ_n)` implies `V_n^{(λ)}(f; x) → f(x)` a.e. on `[0, 1)` for `f ∈ L¹` | `tendsto_walshVPMean_ae_of_isBigO` |
| Theorem 1.1(b) | `sup_{n≥1} n/λ_n = ∞` and `ω(t) = o(t √(log t))` imply everywhere divergence | `exists_memOrliczClass_limsup_walshVPMean_eq_top`, `exists_memOrliczClass_forall_gt_walshVPMean` |
| Theorem 1.1 | Combined sharp convergence/divergence dichotomy | `walshVPMean_dichotomy` |
| Proposition 2.1(i)–(iv) | `L¹`, `L^∞`, spectral, and partial-sum bounds for `P_{m, γ}` | `integral_abs_blockPoly_le_one`, `abs_blockPoly_le`, `walshSpec_blockPoly_subset`, `exists_partialSum_blockPoly_ge` |
| Corollary 2.2 | `V_{ℓ(x)}^{(λ)}(P_{m,γ}; x) = S_{ℓ(x)}(P_{m,γ}; x)` and lower bound | `walshVPMean_blockPoly_eq_partialSum`, `abs_walshVPMean_blockPoly_ge` |
| Eq. `(3.1)`–`(3.3)` (`\eqref{eq:maximal-dominated}`, `\eqref{eq:Mlambda-weak}`) | Maximal operator `M_λ`, Cesàro domination, and weak-type `(1, 1)` | `walshVPMaximal`, `walshVPMaximal_le_mul_walshStrongCesaroMaximal_add_fin`, `mul_volume_walshVPMaximal_gt_le` |
| Question 3.1 | Critical logarithmic square-root Orlicz convergence problem | `CriticalOrliczWalshVPQuestion`, `tendsto_walshVPMean_ae_of_criticalOrliczWalshVPQuestion` |

## Prose Notes & Witnesses

- **Remark 1.2** (`walshVP.tex`, lines 157–159): Historical comparison noting that the
  trigonometric analogue of Theorem 1.1(b) remains open, Tandori's `L¹` divergence theorem,
  and Leindler's trigonometric analogue of Theorem 1.1(a); contains no additional formal claim.
- **Concrete witnesses**: Full/half windows (`isWalshWindowSeq_id`, `isWalshWindowSeq_divTwo`,
  `tendsto_walshVPMean_id_ae`, `tendsto_walshVPMean_divTwo_ae`), square-root window
  (`isWalshWindowSeq_natSqrt`, `iSup_div_natSqrt_eq_top`), subcritical/critical Orlicz
  functions (`subcriticalLogQuarterOrlicz`, `criticalSqrtLogOrlicz`), everywhere divergence
  witness (`exists_memOrliczClass_subcriticalLogQuarter_natSqrt_div`), and `w_0 = 1` Cesàro
  witness (`MeasureTheory.walshStrongCesaroMaximal_walshFun_zero_eq_one`).
