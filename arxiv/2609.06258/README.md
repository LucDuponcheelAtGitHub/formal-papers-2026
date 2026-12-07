# An interpolation problem for extended Gevrey regularity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *An interpolation problem for extended Gevrey regularity* by Jelena Dimitrić, Đorđe Vučković, and Milica Žigić (`arXiv:2609.06258v1`), verified completely without `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Reference: Jelena Dimitrić, Đorđe Vučković, Milica Žigić, *An interpolation problem for extended Gevrey regularity*, `arXiv:2609.06258v1` (`novo.tex`).

### 1. Initial Index $d_0 = 0$ in the Subsequence Associated-Function Bound (Lemma 4.5)

- **Source location**: Section 4.2, Lemma 4.5 and the associated-function comparison (`novo.tex`, lines 807–818).
- **Note**: On line 808, the subsequence associated function
  $$T_{\tau,\sigma,(d_n)}(x) = \sup_{n \in \mathbb{N}_0} \ln \frac{x^{d_n}}{M_{d_n}^{\tau,\sigma}}, \qquad x \ge 0,$$
  is defined for a sequence $(d_n)_{n \in \mathbb{N}_0}$ satisfying $d_0 = 0$ and $\lim_{n\to\infty} d_n = \infty$, which ensures $T_{\tau,\sigma,(d_n)}(x) = 0$ on $[0, 1]$ (line 810). However, Lemma 4.5 (line 813) states the two-sided comparison
  $$T_{\tau,\sigma,(d_n)}(x) \le T_{\tau,\sigma}(x) \le T_{\tau_1,\sigma,(d_n)}(x) + C_1, \qquad x \ge 0,$$
  for an increasing divergent sequence $(d_n)_{n \in \mathbb{N}_0}$ of *positive* integers ($d_0 \ge 1$). When $d_0 \ge 1$ and $x \in (0, 1)$, every term $\ln(x^{d_n}/M_{d_n}^{\tau_1,\sigma}) \le d_0 \ln x$ tends to $-\infty$ as $x \to 0^+$, whereas $T_{\tau,\sigma}(x) = 0$ on $[0, 1]$, so no finite constant $C_1$ satisfies the upper bound on $[0, 1)$.
- **Formal counterexample**: `Papers.arxiv_2609_06258.ExtGevrey.not_extAssocFun_le_extAssocFunSubseq_add_on_Icc_zero_one_of_pos` in `Papers/arxiv_2609_06258/GelfandShilovInterpolation.lean` disproves the $[0, 1]$ bound for any sequence with $d_0 \ge 1$ (instantiated on $d_n = 2^n$).
- **Formal resolution**: `Papers.arxiv_2609_06258.ExtGevrey.extAssocFun_le_extAssocFunSubseq_add` proves the two-sided bound across all $x \ge 0$ under `HasLacunaryGrowthZero d L` ($d_0 = 0$, matching line 808 and the lacunary condition in lines 735–739, equation (20)), while `extAssocFun_le_extAssocFunSubseq_add_of_pos` proves the bound for all $x \ge 1$ when $d_0 \ge 1$.

### 2. Inequality Direction in the Proof of Lemma 3.2

- **Source location**: Appendix, proof of Lemma 3.2 (`novo.tex`, line 916).
- **Note**: Under the hypothesis $D > \mathrm{e}$, line 916 writes $\frac{D}{\mathrm{e}} < 1$; the intended inequality placing the unique critical point $x = D / \mathrm{e}$ inside $[1, \infty)$ is $\frac{D}{\mathrm{e}} > 1$.
- **Formal resolution**: The statement of Lemma 3.2 (`novo.tex`, lines 477–479) holds as stated and is formalized in `Papers.arxiv_2609_06258.ExtGevrey.isMaxOn_div_rpow_self`, `isGreatest_div_rpow_self`, and `div_rpow_self_lt_of_ne` (`Papers/arxiv_2609_06258/Weights.lean`).

### 3. Quantitative Constant for Initial Orders $0 \le k < d_0$ in Theorem 3.4

- **Source location**: Section 3, Theorem 3.4 (`novo.tex`, lines 492–505 and proof lines 507–634).
- **Note**: Theorem 3.4 assumes extended Gevrey bounds on $|f^{(d_n)}|$ along an increasing divergent sequence $(d_n)_{n \in \mathbb{N}_0}$ of positive integers ($d_0 \ge 1$) and concludes $f \in \mathcal{E}_{\{\sigma\}}([a,b])$, adding: "More precisely, $\max_{x \in [a,b]} |f^{(n)}(x)| \le C M_n^{\tau, \sigma}$, $n \in \mathbb{N}_0$, where $\tau = 2\tau_0 L^\sigma$ and $C = 2 C_0 A$, with $A$ as in (6)." Because $d_0 \ge 1$, the bounds on $f^{(d_n)}$ alone do not constrain the initial derivatives $f^{(k)}$ for $0 \le k < d_0$ (for example, any constant function $f(x) = K$ with $|K| > 2 C_0 A$ satisfies $f^{(d_n)} \equiv 0$ for all $n \in \mathbb{N}_0$, yet $|f^{(0)}(x)| = |K| > 2 C_0 A M_0^{\tau,\sigma} = 2 C_0 A$).
- **Formal resolution**: In `Papers/arxiv_2609_06258/GevreyInterpolation.lean`, the headline membership claim $f \in \mathcal{E}_{\{\sigma\}}([a,b])$ with $\tau = 2 \tau_0 L^\sigma$ (`interpTau`) is proved in `extGevrey_roumieu_interpolation` and `memExtGevreyRoumieu_of_lacunary`. The exact constant $C = 2 C_0 A$ (`interpConst`) is proved for all orders $k \ge d_0$ in `extGevrey_roumieu_interpolation_of_le`, and across all $k \in \mathbb{N}_0$ whenever the initial orders $0 \le k < d_0$ also satisfy the bound (`extGevrey_roumieu_interpolation_exact_of_init`). Across all $k \in \mathbb{N}_0$ without additional hypotheses on $0 \le k < d_0$, `extGevrey_roumieu_interpolation_quantitative` (and `extGevrey_roumieu_interpolation_global_quantitative`) establishes the bound with `max (interpConst ...) (initInterpConst ...)`, where `initInterpConst` controls $0 \le k < d_0$ via $F_0 = \sup_{x \in [a,b]} |f(x)|$ and Cartan–Gorny interpolation between $0$ and $d_0$.

### 4. Implicit Regularity Hypotheses in Condition 4 of Theorems 4.2, 4.6, and 4.7

- **Source location**: Section 4.1, Theorem 4.2 (`novo.tex`, lines 705–723), and Section 4.2, Theorems 4.6 and 4.7 (`novo.tex`, lines 844–893).
- **Note**: In Condition 4 of the Fourier-analytic characterizations (Theorem 4.2 for Roumieu and Beurling extended Gelfand–Shilov spaces, and their lacunary counterparts Theorems 4.6 and 4.7), the bounds on $\widehat{\varphi}^{(\alpha)}$ and $\xi^\beta \widehat{\varphi}(\xi)$ implicitly treat $\widehat{\varphi} = \mathcal{F}\varphi$ in the classical $L^1(\mathbb{R})$/$C^\infty(\mathbb{R})$ sense without explicitly stating $\varphi \in L^1(\mathbb{R})$ and $\widehat{\varphi} \in C^\infty(\mathbb{R})$. Because Mathlib totalizes the Fourier integral `𝓕` to `0` on non-integrable functions and `iteratedDeriv` to `0` at points where a function fails differentiability (for instance, $\varphi(x) = (1 + x^2)^{-1}$ is smooth and integrable with $\widehat{\varphi}(\xi) = \pi \mathrm{e}^{-2\pi|\xi|}$, which fails smoothness at $\xi = 0$ yet would satisfy totalized `iteratedDeriv` bounds), the totalized Condition 4 alone would be strictly weaker than intended.
- **Formal resolution**: Condition 4 in `memExtGSRoumieu_tfae`, `memExtGSBeurling_tfae`, `memExtGSRoumieu_iff_cond4`, and `memExtGSBeurling_iff_cond4` (`Papers/arxiv_2609_06258/GelfandShilovSpaces.lean`), as well as `memExtGSRoumieu_lacunary_tfae`, `memExtGSBeurling_lacunary_tfae`, `memExtGSRoumieu_iff_lacunary4`, and `memExtGSBeurling_iff_lacunary4` (`Papers/arxiv_2609_06258/GelfandShilovInterpolation.lean`), explicitly requires `Integrable φ ∧ ContDiff ℝ ∞ (𝓕 φ)`.

## Source & Attribution

- **Title**: *An interpolation problem for extended Gevrey regularity*
- **Author(s)**: Jelena Dimitrić, Đorđe Vučković, Milica Žigić
- **Copyright**: Copyright © 2026 Jelena Dimitrić, Đorđe Vučković, Milica Žigić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.06258 (`arXiv:2609.06258v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and remarks in the compiled LaTeX source (`novo.tex`, lines 1–1084) are formalized inside `namespace Papers.arxiv_2609_06258.ExtGevrey` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using the Cartan–Gorny derivative interpolation inequality on compact intervals (`PaperLib.Analysis.Calculus.CartanGorny`).

## Module Map

| Module | Contents | Source (`novo.tex`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_06258/Weights.lean` | Weight sequence $M_n^{\tau,\sigma}$, properties `(M.1)`, $\widetilde{(M.2)}$, $\widetilde{(M.2)'}$, $(M.3)'$, counterexamples to `(M.2)` / Albano–Mughetti / Rainer–Schindl bounds, supremum absorption, and extremal calculus lemmas | §2.1, §2.2, §3, Appendix (`lines 119–303, 477–486, 904–947`) |
| `Papers/arxiv_2609_06258/Spaces.lean` | Boundary case $\sigma = 1$, analytic lower bound, constructive Banach spaces $\mathcal{E}_{h,\tau,\sigma}([a,b])$, continuous inclusions, extended Gevrey spaces with/without $h^{n^\sigma}$, and locally convex topological isomorphism | §2.1–§2.3 (`lines 160–170, 259–455`) |
| `Papers/arxiv_2609_06258/GevreyInterpolation.lean` | Quantitative Roumieu and Beurling lacunary derivative interpolation theorems on $[a, b]$ with explicit translation-invariant constants | §3 (`lines 460–651`) |
| `Papers/arxiv_2609_06258/GelfandShilovSpaces.lean` | Extended Gelfand–Shilov spaces $\mathcal{S}_{\{\mathcal{M}_\sigma\}}^{\{\mathcal{M}_\sigma\}}(\mathbb{R})$ and $\mathcal{S}_{(\mathcal{M}_\sigma)}^{(\mathcal{M}_\sigma)}(\mathbb{R})$, associated function $T_{\tau,\sigma}$, Fourier invariance, and five-way characterizations | §4.1 (`lines 661–723`) |
| `Papers/arxiv_2609_06258/GelfandShilovInterpolation.lean` | Roumieu and Beurling lacunary interpolation on $\mathbb{R}$, subsequence associated-function comparison $T_{\tau,\sigma,(d_n)}$, and five-way lacunary characterizations | §4.2 (`lines 726–893`) |
| `Papers/arxiv_2609_06258.lean` | Top-level library export aggregating all paper modules | All sections |

## Key Formalized Results

- **Weight Sequence & Counterexamples**: `extGevreyWeight`, `extGevreyWeight_logConvex`, `extGevreyWeight_tilde_M2`, `extGevreyWeight_tilde_M2_prime`, `summable_extGevreyWeight_div_succ`, `not_komatsu_M2_extGevreyWeight`, `not_conditionX_extGevreyWeight`, `unbounded_root_ratio_extGevreyWeight`, `isGreatest_rpow_div_rpow_extGevrey`, `rpow_mul_extGevreyWeight_half_le`.
- **Extended Gevrey Spaces & Topological Equivalence**: `ExtGevreyBanach` (with `NormedAddCommGroup`, `NormedSpace ℝ`, `CompleteSpace`), `extGevreyBanachInclusion`, `MemExtGevreyRoumieu`, `MemExtGevreyBeurling`, `extGevreyRoumieuEquivWithFactor`, `extGevreyBeurlingEquivWithFactor`.
- **Extended Gevrey Lacunary Interpolation**: `extGevrey_roumieu_interpolation_quantitative`, `extGevrey_roumieu_interpolation`, `memExtGevreyRoumieu_of_lacunary`, `extGevrey_beurling_interpolation`, `memExtGevreyBeurling_of_lacunary`.
- **Extended Gelfand–Shilov Spaces & Lacunary Interpolation**: `MemExtGSRoumieu`, `MemExtGSBeurling`, `extAssocFun`, `memExtGSRoumieu_tfae`, `memExtGSBeurling_tfae`, `memExtGSRoumieu_of_lacunary`, `memExtGSBeurling_of_lacunary`, `extAssocFunSubseq`, `extAssocFun_le_extAssocFunSubseq_add`, `memExtGSRoumieu_lacunary_tfae`, `memExtGSBeurling_lacunary_tfae`.
