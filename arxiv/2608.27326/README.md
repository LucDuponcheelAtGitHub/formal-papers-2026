# Arbitrarily Fast Quantum Dispersion in Long-Range Crystals

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Arbitrarily Fast Quantum Dispersion in Long-Range Crystals* by Gaétan Leclerc, Mostafa Sabri, and Tuomas Sahlsten (`arXiv:2608.27326v2`).

## Source & Attribution

- **Title:** Arbitrarily Fast Quantum Dispersion in Long-Range Crystals
- **Authors:** Gaétan Leclerc, Mostafa Sabri, Tuomas Sahlsten
- **Source:** [arXiv:2608.27326v2](https://arxiv.org/abs/2608.27326) (`arXiv:2608.27326v2`, submitted 2026-10-15)
- **Original copyright & license:** Copyright © 2026 the author(s), distributed under the Creative Commons Attribution 4.0 International License ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal code at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer & adaptation notice:** In accordance with §5 of CC BY 4.0, the original work is provided as-is without warranties of any kind. This directory contains an AI-authored adapted formalization in Lean 4 (mathematical statements and proofs translated and formalized in Lean 4 under `Papers.arxiv_2608_27326`). No endorsement by the original authors is implied.

## Formalization Notes

Several minor statement hypotheses or constants in `CCrystals.tex` (`arXiv:2608.27326v2`) admit counterexamples or typographical ambiguities under the literal phrasing in the paper; in each case we formalize the sharp statement (with explicit real-carrier counterexamples where the literal phrasing fails) and all downstream consequences:

1. **Tree Lemma constant and boundary exponent (Lemma 2.4, `CCrystals.tex:427-433`)**: The literal constant $C_\lambda := (c_\lambda / 8)^{-1} \rho_\lambda^{-N}$ fails when $c_\lambda > 8$ (for instance $\varphi(\theta) = 1000\cos(2\pi\theta)$, $\lambda = 8$, $\mu = 1/2$, $k = 2$, $N = 10$, $c_\lambda = 1600$ on small intervals at depth $n = 1$), and at $N = 1, \lambda = 2, \mu\lambda^k = 2$ one has $\gamma = 1$. We formalize this counterexample in `Papers.arxiv_2608_27326.counterexample_fixed_tree_lemma_literal_const` and prove the sharp repair `Papers.arxiv_2608_27326.fixed_tree_lemma` with $C_\lambda := \max((c_\lambda / 8)^{-1}, 1)\rho_\lambda^{-N}$ and $\gamma \in (0, 1]$ ($\gamma < 1$ for $N \ge 2$) along with all downstream Dolgopyat and Fourier-decay theorems (`fixed_L2_dolgopyat`, `main_part1_of_not_analytic`, `main_part1`, `main_theorem`).
2. **Large-lacunarity Separation Lemma threshold (Lemma 2.8, `CCrystals.tex:673-676, 681`)**: In the parenthetical lower bound for $\lambda$ at `CCrystals.tex:674`, the constant $L_{\varphi^{(2)}}$ appears in the numerator of $4(\|\varphi\|_{C^3} L_{\varphi^{(2)}})^2$ instead of the denominator, and the proof at `CCrystals.tex:681` requires $\mu\lambda \ge 2$. We state `Papers.arxiv_2608_27326.large_separation_lemma` with `∃ C₁ ≥ 4` and explicit `2 ≤ μ * lam` (matching Lemma 2.8 and its downstream Theorem 2.10 / Theorem 1.2(2) consequences, where `C₁` is absorbed into `max C₁ (μ ^ (-(2 / β)))`).
3. **$C^{1+\alpha}$ van der Corput homogeneity (Theorem 4.3, `CCrystals.tex:943-948`)**: The literal upper bound $C \|h\|_{C^{1+\alpha}} \|\chi\|_{C^\alpha} |\xi|^{-\alpha\gamma/6}$ with $C$ depending only on $C_0$ fails as $\|h\|_{C^{1+\alpha}} \to 0$ (witnessed for $C_0 = 2$, $\alpha = 1/2$, $h_\gamma(\theta) = \frac{1}{2} 2^{-1/\gamma} \theta^2$ as $\gamma \to 0^+$ at $\xi = 1$, $m = 0$, $\chi \equiv 1$). We formalize the counterexample in `Papers.arxiv_2608_27326.counterexample_c1Alpha_vanDerCorput_homogeneous` and prove the repaired bound `Papers.arxiv_2608_27326.c1Alpha_vanDerCorput` with $(1 + \|h\|_{C^{1+\alpha}})$ and an explicit $C(C_0) \ge 1$ depending only on $C_0$, together with all downstream corollaries (`poly_oscIntegral_of_periodic_analytic`, `poly_dispersion_of_analytic_floquet`, `poly_dispersion_of_hasExpDecay`, `poly_dispersion_of_locallyFinite`, `main_part1`, `main_theorem`).
4. **Non-constancy of crystal weights and Theorem 1.6(ii) exponent range (Proposition 1.5(ii) / Corollary 3.5(ii), `CCrystals.tex:177-179, 856-863`; Corollary 4.2 / Theorem 1.6(i), `CCrystals.tex:185-187, 932-934`; Corollary 4.5 / Theorem 1.6(ii), `CCrystals.tex:185-187, 968-970`)**: Purely on-site weights $w = \delta_0$ (`CrystalWeights.onSiteOne`, giving $H_{\mathbf{w}} = I$) and identically zero lacunary amplitudes $\mu \equiv 0$ satisfy the standing crystal weight conditions, are eventually decreasing, finitely supported, and exponentially decaying, yet have constant Floquet function $h \equiv 1$ (or $0$), pure point spectrum, and $\|e^{-it H_{\mathbf{w}}}\|_{\ell^1 \to \ell^\infty} \equiv 1$. We prove explicit counterexamples (`counterexample_monotone_purelyAC_without_nonconst` and `counterexample_lacunary_dispersive_zero`) and formalize the intended statements under `W.IsNonConstant` ($\exists k \ne 0,\, 0 < w_k$) and $\exists j,\, 0 < \mu_j$ (matching `CCrystals.tex:862` and `CCrystals.tex:965`), with `theorem_1_6` matching $\beta \in (0, 1/2]$ from `CCrystals.tex:185-187`.
5. **Graph Hausdorff dimension for $\delta$-nonflat functions (Section 4.2 Example (iii), `CCrystals.tex:994-996`)**: In Section 4.2 Example (iii), the text claims $\dim_H(\mathcal{G}) = 1$ for any $\delta$-nonflat function on $[0, 1]$, estimating $\operatorname{diam}(J_{i,j} \times I_i) \le 2^{-n+1}$ even though the intervals $J_{i,j}$ covering $f^{-1}(I_i)$ have length $2^{-\delta n} \gg 2^{-n}$ when $\delta < 1$. Without continuity, a bounded $(1/5)$-nonflat function on $[0, 1]$ can have graph Hausdorff dimension strictly greater than $1$; we formalize this counterexample in `Papers.arxiv_2608_27326.counterexample_dimH_graph_without_continuous`. Under the continuity hypothesis `ContinuousOn f (Set.Icc 0 1)` (satisfied by every continuous example discussed in Section 4.2 Example (iii)), `Papers.arxiv_2608_27326.dimH_graph_eq_one_of_isDeltaNonflat` establishes $\dim_H(\mathcal{G}) = 1$ via a covering argument at scale $2^{-\delta n}$.

## Module Architecture

- Paper modules (`Papers.arxiv_2608_27326`):
  - `CrystalFloquet.lean` — `CrystalWeights`, `discreteLaplacian` witness, Hamiltonian `crystalOp` on $\ell^2(\mathbb{Z})$, Floquet function `floquetFun`, Schrödinger evolution `schrodingerEvolution`, `expOpL1ToLinfty` dispersive norm, `spectralMeasure`, and PVM/AC bridges.
  - `TransferOperators.lean` — inverse branches `invBranch`, `wordBranch`, transfer operators `transferOp` and `iterTwistedTransferOp`, exponential mixing, Lasota–Yorke inequality (`lasota_yorke`), and oscillatory integral reductions.
  - `DispersionObstructions.lean` — Paley–Wiener no-exponential-dispersion obstruction (`not_exp_decay_diagonal_entry`, `not_exp_decay_dispersive`), local $C^\alpha$ lower bound (`lower_bound_of_local_holder`, `dispersive_lower_bound_of_local_holder`), and Abel-summation sequence lemma (`eventually_antitone_summable_props`).
  - `MonotoneSobolevObstructions.lean` — $C^1((0,1))$ Floquet regularity for eventually decreasing weights (`floquetFun_contDiffOn_Ioo_of_eventually_decreasing`), $1/t$ dispersive lower bound, purely AC spectral interval (`exists_purelyAC_interval_of_eventually_decreasing`, `counterexample_monotone_purelyAC_without_nonconst`), Kahane's $W^{1,2}(\mathbb{T})$ $t^{-1/2}$ obstruction (`dispersive_lower_bound_of_inW12`, `dispersive_lower_bound_of_locallyFinite`), and `witness_discreteLaplacian_monotone_and_inW12`.
  - `C1VanDerCorput.lean` — $C^1$ van der Corput lemma (`c1_vanDerCorput`, `c1_vanDerCorput_of_contDiff`), Hölder norms, and `IsDeltaNonflat` definitions.
  - `C1AlphaVanDerCorput.lean` — Corollary 4.2 / Theorem 1.6(i) (`lacunaryCrystal_dispersive`, `counterexample_lacunary_dispersive_zero`, `witness_lacunaryCrystal_nontrivial`), Theorem 4.3 (`c1Alpha_vanDerCorput`, `counterexample_c1Alpha_vanDerCorput_homogeneous`), and Corollaries 4.4–4.5 / Theorem 1.6(ii) (`poly_dispersion_of_analytic_floquet`, `poly_dispersion_of_hasExpDecay`, `poly_dispersion_of_locallyFinite`, `witness_discreteLaplacian_poly_dispersion`).
  - `NonflatnessComparison.lean` — Section 4.2 comparisons: $\delta$-nonflatness implies Frostman (`frostman_of_isDeltaNonflat`), flat-exponential example (`c1_vanDerCorput_flatExpPhase`, `not_frostman_flatExpDeriv`), graph Hausdorff dimension $1$ (`dimH_graph_eq_one_of_isDeltaNonflat`, `counterexample_dimH_graph_without_continuous`), and `witness_isDeltaNonflat_id`.
  - `FixedLacunarityDolgopyat.lean` — Section 2.2 fixed-$\lambda$ separation lemma, Tree Lemma (`fixed_tree_lemma`, `counterexample_fixed_tree_lemma_literal_const`), $L^2$ Dolgopyat estimate (`fixed_L2_dolgopyat`), and non-analytic Part (1) (`main_part1_of_not_analytic`).
  - `LargeLacunarityDolgopyat.lean` — Section 2.3 periodic analytic non-concentration, separation & tree lemmas, $L^2$ and $C^1$ Dolgopyat estimates (`dolgopyat_estimate`), and large-$\lambda$ Part (2) (`main_part2_strict`, `main_part2`).
  - `LargeLacunarityLimit.lean` — Appendix A (Theorem A.1): weak convergence of Weierstrass occupation measures `(W_{μ,λ})_* dθ` to the i.i.d. random series law `iidWeierstrassLimitLaw` and polynomial Fourier decay (`large_lacunarity_limit`).
  - `MainResults.lean` — Unconditional Theorem 1.2 (`main_part1`, `main_theorem`), Theorem 1.1 (`main_crystal_arbitrarily_fast_dispersion`), Corollary 1.3 (`localTime_exists_contDiff`, `localTime_cos_weierstrass`, `localTime_sin_weierstrass`), Theorem 1.6 (`theorem_1_6`), and Section 1.4 spectral/transport results (`weierstrassCrystal_purePointSubspace_eq_bot`, `weierstrassCrystal_purelyAC_of_lam_mul_lt_one`, `weierstrassCrystal_purelyAC_of_large_lacunarity`, `weierstrassCrystal_inW12_iff`).
- Supporting paper-independent `PaperLib` modules (`PaperLib.Analysis.Fourier.*`):
  - `OscillatoryDerivativeBound.lean` — Pólya–Van der Corput $k$-th derivative sublevel-set bounds and Stein's $C^k$ oscillatory integral bounds.
  - `AnalyticSublevel.lean` — uniform Hölder sublevel non-concentration and periodic Frostman bounds for real-analytic functions.
  - `HadamardLacunary.lean` — Hadamard-lacunary sequences, symmetric/tail spectra, and difference-multiplicity bounds.
  - `LacunaryZeroSet.lean` — Zygmund's $\Lambda(4)$ inequality, tail $L^2$ observability, and positive-measure zero-set theorem.
  - `LacunaryLevelSet.lean` — Lebesgue measure zero of level sets of real Hadamard-lacunary trigonometric series on $[0, 1]$.
  - `MeasureFourierDecay.lean` — polynomial characteristic-function decay $\implies C^k$ inversion/occupation density and Paley–Wiener no-exponential-decay theorem.

## Theorem Correspondence

| Paper Reference (`CCrystals.tex`) | Lean Declaration (`Papers.arxiv_2608_27326.*`) |
|---|---|
| Theorem 1.1 (`thm:maincrystal`, L74–80) | `main_crystal_arbitrarily_fast_dispersion` |
| Theorem 1.2(1) (`thm:main`, L129–137) | `main_part1`, `main_part1_of_not_analytic`, `main_theorem` |
| Theorem 1.2(2) (`thm:main`, L138–147) | `main_part2_strict`, `main_part2`, `main_theorem` |
| Corollary 1.3 (`cor:localtime`, L158–160) | `localTime_exists_contDiff`, `localTime_cos_weierstrass`, `localTime_sin_weierstrass` |
| Proposition 1.4 / Prop 3.1 (`thm:noexponential-intro`, `thm:exponential`, L171–173, 783–785) | `not_exp_decay_diagonal_entry`, `not_exp_decay_dispersive` |
| Proposition 1.5(i) / Cor 3.5(i) (`prp:lbreg`, `cor:monotone`, L177–179, 856–858) | `dispersive_lower_bound_of_eventually_decreasing` |
| Proposition 1.5(ii) / Cor 3.5(ii) (`prp:lbreg`, `cor:monotone`, L177–179, 856–858) | `exists_purelyAC_interval_of_eventually_decreasing`, `counterexample_monotone_purelyAC_without_nonconst` |
| Theorem 1.6(i) / Cor 4.2 (`thm:1.6`, `cor:dis`, L185–187, 932–934) | `lacunaryCrystal_dispersive`, `counterexample_lacunary_dispersive_zero`, `theorem_1_6` |
| Theorem 1.6(ii) / Cor 4.5 (`thm:1.6`, L185–187, 968–970) | `poly_dispersion_of_locallyFinite`, `poly_dispersion_of_hasExpDecay`, `theorem_1_6` |
| Section 1.4 (`sec:transpec`, L191–209) | `weierstrassCrystal_purePointSubspace_eq_bot`, `weierstrassCrystal_purelyAC_of_lam_mul_lt_one`, `weierstrassCrystal_purelyAC_of_large_lacunarity`, `weierstrassCrystal_inW12_iff` |
| Lemma 2.1 (`lem:ly`, L316–318) | `lasota_yorke`, `lasota_yorke_of_phaseDerivSup` |
| Theorem 2.2 ($L^2$-Dolgopyat, L355–358) | `fixed_L2_dolgopyat` |
| Lemma 2.3 (`lem:sepk`, L383–386) | `fixed_separation_lemma` |
| Lemma 2.4 (Tree Lemma, L427–433) | `fixed_tree_lemma`, `counterexample_fixed_tree_lemma_literal_const` |
| Theorem 2.5 (`thm:trueDolgopyat`, L580–585) | `dolgopyat_estimate` |
| Lemma 2.6 (L2-to-$C^1$, L601–605) | `dolgopyat_of_L2_dolgopyat` |
| Lemma 2.7 (`lem:analfro`, L655–658) | `periodic_analytic_nonconcentration` |
| Lemma 2.8 (`lem:sep`, L673–676) | `large_separation_lemma` |
| Lemma 2.9 (Tree lemma, L695–700) | `large_tree_lemma` |
| Theorem 2.10 (`L^2`-Dolgopyat, L724–731) | `large_L2_dolgopyat` |
| Proposition 3.2 (`thm:maxdis`, L798–803) | `lower_bound_of_local_holder`, `dispersive_lower_bound_of_local_holder` |
| Lemma 3.3 (L827–829) | `eventually_antitone_summable_props` |
| Theorem 3.4 (`thm:monotone-regularity`, L837–839) | `floquetFun_contDiffOn_Ioo_of_eventually_decreasing` |
| Lemma 3.6 (`lem:kahane`, L865–867) | `dispersive_lower_bound_of_inW12`, `dispersive_lower_bound_of_locallyFinite` |
| Theorem 4.1 (`thm:c1vandercorput`, L886–891) | `c1_vanDerCorput`, `c1_vanDerCorput_of_contDiff` |
| Theorem 4.3 (`thm:c1+alphavandercorput`, L943–948) | `c1Alpha_vanDerCorput`, `counterexample_c1Alpha_vanDerCorput_homogeneous` |
| Corollary 4.4 (`cor:a3`, L964–966) | `poly_oscIntegral_of_periodic_analytic`, `poly_dispersion_of_analytic_floquet` |
| Section 4.2 (`sec:earlyvdc`, L972–997) | `frostman_of_isDeltaNonflat`, `c1_vanDerCorput_flatExpPhase`, `volume_sublevel_flatExpDeriv`, `not_frostman_flatExpDeriv`, `dimH_graph_eq_one_of_isDeltaNonflat`, `counterexample_dimH_graph_without_continuous` |
| Theorem A.1 (`thm:largelim`, L1007–1013) | `large_lacunarity_limit` |
