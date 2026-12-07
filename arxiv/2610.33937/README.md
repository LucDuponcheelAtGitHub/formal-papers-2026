# Berezin Transform Commutators (`arXiv:2610.33937`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Berezin Transform Commutators* by Alexander Borichev, Gérard Fantolini, and El-Hassan Youssfi (`arXiv:2610.33937`, `BFY2-l.tex`).

## Scope

Every compiled definition, geometric estimate, kernel estimate, lemma, proposition, and theorem in `BFY2-l.tex` is formally proved in `Papers/arxiv_2610_33937/` (together with reusable Mittag-Leffler large-argument asymptotics in `PaperLib/Analysis/SpecialFunctions/MittagLeffler/LargeArg.lean`) under standard Lean axioms, with zero `sorry`s. Two localized formalization notes (concerning the large-$|z|$ threshold in the near-diagonal lower bounds of Section 3 and the angular-mode index in the finite-rank proof step of Section 6) are documented with formalized counterexamples and sharp repairs under `## Formalization Notes` below.

## Source & Attribution

- **Title**: *Berezin Transform Commutators*
- **Author(s)**: Alexander Borichev, Gérard Fantolini, El-Hassan Youssfi
- **Copyright**: Copyright © 2026 Alexander Borichev, Gérard Fantolini, El-Hassan Youssfi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.33937 (`arXiv:2610.33937v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Large-$|z|$ threshold in near-diagonal kernel lower bounds (`BFY2-l.tex:419-421`, `BFY2-l.tex:436-439`, and `BFY2-l.tex:517-520`, `arXiv:2610.33937`)**:
   - *Compiled statements*: The two-sided near-diagonal lower bounds for $K_\alpha(z,w)$ in `(3.4)` ($|z - w| \le R|z|^{1 - m/2}$) and `(3.6)` ($d_\alpha(z,w) < R$), as well as for $B_\alpha(z,w)$ in `(3.10)` ($d_\alpha(z,w) < R$), are stated for all $z, w \in \mathbb{C}$ without an explicit large-$|z|$ threshold $R_0 \le |z|$.
   - *Formalized counterexample*: Because $E_{1/2, 1/2}$ vanishes at some $u_0 \in \mathbb{C}^\times$ (`Papers.arxiv_2610_33937.exists_mittagLeffler_half_eq_zero`), at $m = 4$ and any $\alpha > 0$ choosing $z = \alpha^{-1/2} u_0 \neq 0$ and $w = 1$ gives $K_\alpha(z, w) = 0$ and $B_\alpha(z, w) = 0$ (`Papers.arxiv_2610_33937.exists_genFockKernel_eq_zero_of_four`). Setting $R = d_\alpha(z, w) + 1$ (respectively $R = |z - w||z| + 1$) refutes all three unrestricted lower bounds (`Papers.arxiv_2610_33937.not_genFockKernel_asymp_unrestricted`, `Papers.arxiv_2610_33937.not_berezinKernel_asymp_unrestricted`, and `Papers.arxiv_2610_33937.not_genFockKernel_near_lower_unrestricted`).
   - *Sharp repair and impact*: Requiring a large-$|z|$ threshold $R_0 \le \|z\|$ (with $R_0 \ge 1$) establishes the two-sided bounds (`Papers.arxiv_2610_33937.norm_genFockKernel_asymp_of_near`, `Papers.arxiv_2610_33937.norm_genFockKernel_asymp_of_bergmanDist_lt`, and `Papers.arxiv_2610_33937.berezinKernel_asymp_of_bergmanDist_lt`) and suffices for all downstream applications in the paper.

2. **Angular-mode index in the proof of Theorem 6.1 (`BFY2-l.tex:1101-1102`, `arXiv:2610.33937`)**:
   - *Compiled proof step*: Inside the proof of Theorem 6.1 (`BFY2-l.tex:1101-1102`), the paper asserts that finite rank of $\mathcal{C}_{\alpha,\beta}$ implies `(6.1)` for every angular mode $N \ge 0$ and cofinitely many $\delta > 0$, and then specializes to $N = 0$ to invoke Lemma 6.2 (`BFY2-l.tex:1117-1132`).
   - *Formalized counterexample*: Finite rank on $L^2(\mathbb{C}, dA)$ together with preservation of every angular mode $f(z) = z^N g(|z|)$ (`BFY2-l.tex:1006-1007`) does not force vanishing at $N = 0$ (or on any fixed finite set of modes). For any $m > 0$, the rank-1 self-adjoint operator $T(u) = \langle F_{0,1}, u \rangle_{L^2(\mathbb{C}, dA)}\,F_{0,1}$ (`Papers.arxiv_2610_33937.radialZeroModeRankOneOp`) has finite rank (`hasFiniteRange_radialZeroModeRankOneOp`), is symmetric (`isSymmetric_radialZeroModeRankOneOp`), and preserves every angular mode $N \ge 0$ (`radialZeroModeRankOneOp_preserves_radialMode`), yet satisfies $T(F_{0,\delta}) \neq 0$ for every $\delta > 0$ (`radialZeroModeRankOneOp_apply_zero_ne_zero`, `not_frequently_radialZeroModeRankOneOp_apply_zero_eq_zero`).
   - *Sharp repair and impact*: By pairwise orthogonality of distinct angular modes in $L^2(\mathbb{C}, dA)$, a finite-rank operator preserving all angular modes must annihilate $F_{N,\delta}$ for all cofinitely many modes $N \ge N_0$ and every $\delta > 0$ (`Papers.arxiv_2610_33937.exists_radialPowerTestLp_eq_zero_of_hasFiniteRange`). Applying the $x = 1/\delta \to 0^+$ asymptotic expansion of `(6.1)` at two consecutive modes $N_0$ and $N_0 + 1$ (`Papers.arxiv_2610_33937.eq_of_frequently_kfin_two`) yields $\alpha = \beta$ unconditionally for all $m > 0$ with $m \ne 2$, leaving Theorem 6.1 and Theorem 1.2 completely valid while also proving Lemma 6.2 in full.

## Module Architecture

### Reusable Library Module (`PaperLib/`)

- `PaperLib.Analysis.SpecialFunctions.MittagLeffler.LargeArg` — Large-argument Hankel-contour exponential asymptotics, quadratic remainder estimate for $E_{a,a}$ ($0 < a < 1$), global sectorial bound across $\mathbb{C}$, and positive-axis asymptotic equivalences for the two-parameter Mittag-Leffler function $E_{a,b}(z)$.

### Paper Modules (`Papers/arxiv_2610_33937/`)

All paper-specific declarations live inside `namespace Papers.arxiv_2610_33937` and are re-exported by [`Papers/arxiv_2610_33937.lean`](Papers/arxiv_2610_33937/):

- `FockKernel.lean` — Weighted Fock measure $\varkappa_{m,\alpha} \mathrm{e}^{-\alpha |z|^m} \, dA$, Hilbert space $\mathcal{F}^m_\alpha$, monomial norms, reproducing kernel $K_\alpha(z,w)$, and Berezin kernel $B_\alpha(z,w)$.
- `FockSeries.lean` — Stieltjes moments $s_{n,\alpha}$, entire series $H_\alpha(z)$, and positivity/series identities for $K_\alpha$ and $B_\alpha$.
- `BergmanMetric.lean` — Smoothed weight $\phi_\alpha$, complex Laplacian $\partial\bar\partial \phi_\alpha$, intrinsic scale $\tau_\alpha$, piecewise $C^1$ curves, and Bergman distance $d_\alpha$.
- `BergmanBalls.lean` — Near-shell and far-shell asymptotic equivalences for $d_\alpha(z,w)$ (`(2.1)`) and Euclidean area estimates for Bergman balls $D_\alpha(z,r)$ (`(2.2)`).
- `KernelEstimates.lean` — Global, diagonal, and near-diagonal Mittag-Leffler asymptotics for $K_\alpha(z,w)$ (`(3.1)`–`(3.4)`).
- `BergmanKernelDecay.lean` — Global off-diagonal Gaussian decay of $|K_\alpha(z,w)|$ in intrinsic Bergman distance (`(3.5)`).
- `BergmanKernelLocal.lean` — Local and diagonal reproducing kernel equivalences (`(3.6)`, `(3.7)`, completing Lemma 3.1) and unrestricted lower-bound counterexamples.
- `BerezinKernelDecay.lean` — Asymptotics and Gaussian decay for $B_\alpha(z,w)$ (Lemma 3.2).
- `CommutatorKernelDiff.lean` — Global off-diagonal Gaussian bound and near-diagonal asymptotic expansion for the commutator integrand $G_{\alpha,\beta}(z,u,w)$ (Lemma 3.3).
- `BerezinBoundedness.lean` — Berezin transform $\mathcal{B}_\alpha$, uniform Gaussian-Bergman Schur integral bound (Lemma 4.1), $L^2(\mathbb{C}, dA)$-boundedness for $m \ge 2$ (Proposition 4.1), commutator $\mathcal{C}_{\alpha,\beta}$, and non-compactness of $\mathcal{B}_\alpha$ for $m > 2$ (Proposition 4.2).
- `BerezinBoundednessLowOrder.lean` — Elementary polar-Parseval and Stirling Schur test extending $L^2(\mathbb{C}, dA)$-boundedness of $\mathcal{B}_\alpha$ and $[\mathcal{B}_\alpha, \mathcal{B}_\beta]$ to all $m > 0$.
- `CommutatorKernel.lean` — Commutator integral kernel $C_{\alpha,\beta}(z,w)$, integrability of $G_{\alpha,\beta}$, pointwise Gaussian domination, and almost-everywhere kernel representation of $\mathcal{C}_{\alpha,\beta}$.
- `NearDiagonalCancellation.lean` — Near-diagonal cancellation at large distance $\sup_{w \in D_\alpha(z,M)} |C_{\alpha,\beta}(z,w)| = o(\tau_\alpha(z)^{-2})$ (Lemma 5.3).
- `Compactness.lean` — Auxiliary Gaussian operator truncation (Lemma 5.1), far-off-diagonal norm decay (Lemma 5.2), outer near-diagonal decay (`(5.2)`), compact interior Hilbert-Schmidt piece (Lemma 5.4), and compactness of $[\mathcal{B}_\alpha, \mathcal{B}_\beta]$ for $m \ge 2$ (Theorem 5.1 and Theorem 1.1).
- `RadialModeMoments.lean` — Radial-power test functions $F_{N,\delta}(z) = z^N \mathrm{e}^{-\delta |z|^m}$, angular-mode preservation of $\mathcal{B}_\alpha$, pointwise iterated commutator, and Gaussian-convolution vanishing at $m = 2$.
- `FiniteRankMoments.lean` — Moments $V_{\alpha,\beta}(k)$, $U_{\alpha,\beta}(k)$, binomial Gamma ratios $P_{m,k,N}$, origin limits, and the identities `(6.1)` and `(6.3)`.
- `FiniteRankAsymptotics.lean` — Asymptotic extraction `(6.2)`, first-principles proof of Lemma 6.2, and two-mode asymptotic extraction `eq_of_frequently_kfin_two`.
- `FiniteRank.lean` — Angular-mode finite-rank vanishing for cofinitely many modes $N \ge N_0$, Theorem 6.1, Theorem 1.2, and the rank-1 counterexample `radialZeroModeRankOneOp` to `BFY2-l.tex:1101-1102`.

## Source-to-Lean Correspondence

| Compiled Source Statement (`BFY2-l.tex`) | Lean Declaration(s) (`Papers.arxiv_2610_33937.*`) |
| :--- | :--- |
| Theorem 1.1 (L238–244) | `isCompactOperator_berezinCommutator` |
| Theorem 1.2 (L250–261) | `berezinCommutatorOfPos_tfae`, `berezinCommutator_tfae`, `berezinCommutatorOfPos_eq_zero_iff` |
| Section 2 ((2.1), (2.2), L272–329) | `bergmanDist_asymp_near_shell`, `bergmanDist_asymp_far_shell`, `volume_real_bergmanBall_asymp` |
| Lemma 3.1 (L429–500) | `norm_genFockKernel_le_bergman`, `norm_genFockKernel_asymp_of_bergmanDist_lt`, `genFockKernel_diag_asymp`, `not_genFockKernel_asymp_unrestricted`, `not_genFockKernel_near_lower_unrestricted` |
| Lemma 3.2 (L509–538) | `exists_berezinKernel_sub_exp_le`, `berezinKernel_le_gaussian`, `berezinKernel_asymp_of_bergmanDist_lt`, `not_berezinKernel_asymp_unrestricted` |
| Lemma 3.3 (L563–593) | `abs_commutatorKernelDiff_le`, `exists_commutatorKernelDiff_sub_le` |
| Proposition 4.1 (L641–699) | `berezinTransformCLM`, `coeFn_berezinTransformCLM`, `norm_berezinTransformCLM_le`, `berezinTransformCLMOfPos` |
| Lemma 4.1 (L656–696) | `sup_integral_gaussian_bergman_lt_top`, `exists_integral_gaussian_bergman_tail_le` |
| Proposition 4.2 (L703–781) | `not_isCompactOperator_berezinTransformCLM` |
| Theorem 5.1 (L790–797) | `isCompactOperator_berezinCommutator_of_two_lt` |
| Lemma 5.1 (L816–841) | `gaussianBergmanKernelCLM`, `gaussianBergmanTailKernelCLM`, `tendsto_norm_gaussianBergmanTailKernelCLM` |
| Lemma 5.2 (L844–905) | `commutatorFarCLM`, `tendsto_norm_commutatorFarCLM` |
| Lemma 5.3 (L909–951) | `tendsto_commutatorKernel_near_diag` |
| Lemma 5.4 (L969–979) | `commutatorInnerCLM`, `isCompactOperator_commutatorInnerCLM` |
| Theorem 6.1 (L1009–1138) | `not_hasFiniteRange_berezinCommutatorOfPos`, `not_hasFiniteRange_berezinCommutator`, `radialZeroModeRankOneOp` (proof step L1101–1102 counterexample/repair in Formalization Notes) |
| Lemma 6.2 (L1117–1132) | `weightedBerezinKernelMoment_eq_of_lt_half_m`, `weightedBerezinKernelMoment_eq_of_tendsto_of_lt_half_m`, `not_frequently_berezinIteratedDiff_zero_zero`, `not_forall_tendsto_berezinIteratedDiff_zero_zero` |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using:

```bash
lake build PaperLib.Analysis.SpecialFunctions.MittagLeffler.LargeArg
lake exe runLinter --no-build PaperLib.Analysis.SpecialFunctions.MittagLeffler.LargeArg
lake env .lake/build/bin/module-system Papers.arxiv_2610_33937 PaperLib.Analysis.SpecialFunctions.MittagLeffler.LargeArg
```
