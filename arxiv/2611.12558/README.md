# Gelfand and sampling numbers of weighted Wiener spaces (`arXiv:2611.12558v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Moritz Moeller, *Gelfand and sampling numbers of weighted Wiener spaces* (`arXiv:2611.12558v1`).

## Formalization Notes

Source: Moritz Moeller, *Gelfand and sampling numbers of weighted Wiener spaces*, `arXiv:2611.12558v1` (`main.tex`).

1. **Cardinality of a dyadic hyperbolic block $I_{\mathbf{k}}$ (Definition 2.3, Eq. (2.7), `main.tex:299–301`)**:
   - *Compiled source statement*: Defines $I_0 = \{0\}$, $I_n = \{k \in \mathbb{Z} : 2^{n-1} \le k < 2^n\}$ for $n \in \mathbb{N}$, and $I_{-n} = -I_n$, and writes
     $$\#I_{\mathbf{k}} = 2^{\|\mathbf{k}\|_1 - d}$$
     for $\mathbf{k} \in \mathbb{Z}^d$.
   - *Discrepancy*: Whenever $\mathbf{k}$ has one or more zero coordinates, the factor $I_0 = \{0\}$ has cardinality $1 = 2^0$ rather than $2^{-1}$, so the exact cardinality is
     $$\#I_{\mathbf{k}} = 2^{\|\mathbf{k}\|_1 - \#\{i \mid k_i \neq 0\}}.$$
     In particular, at $\mathbf{k} = \mathbf{0}$ for $d \ge 1$, $\#I_{\mathbf{0}} = 1 \neq 2^{0 - d} = 2^{-d}$ (the same remark applies to the intermediate block-count prose at `main.tex:317`, whereas the resulting total layer-cardinality formula $C(j) = \#\mathrm{hyp}_j = 2^j \binom{j+d-1}{j}$ in Eq. (2.10) at `main.tex:318` is exact for all $d \ge 1, j \ge 0$).
   - *Formalization & witness*: `Papers.arxiv_2611_12558.card_dyadicIntBox` proves the exact formula $\#I_{\mathbf{k}} = 2^{\|\mathbf{k}\|_1 - \#\{i \mid k_i \neq 0\}}$, and `Papers.arxiv_2611_12558.card_dyadicIntBox_zero_ne` proves $\#I_{\mathbf{0}} \neq 2^{\|\mathbf{0}\|_1 - d}$ for every $d \ge 1$.

2. **Target space in the sampling-to-Gelfand comparison (Lemma 3.7, `main.tex:428–434`)**:
   - *Compiled source statement*: States $c_m(X)_Y \le \varrho_m(X)_Y$ for a quasi-Banach space $X \hookrightarrow C(\mathbb{T}^d)$ and a Banach space $Y$ with $C(\mathbb{T}^d) \hookrightarrow Y$, adding in particular the case $\mathcal{A}^r_\theta \hookrightarrow \mathcal{A} \hookrightarrow C(\mathbb{T}^d) \hookrightarrow L_q(\mathbb{T}^d)$ for $r > (1 - 1/\theta)_+$.
   - *Formalization convention*: To match `PaperLib.UnitAddTorus.eSamplingWidthLp` and the "In particular" clause used throughout Section 7, `Papers.arxiv_2611_12558.eGelfandWidth_le_eSamplingWidthLp` (and its specialization `Papers.arxiv_2611_12558.eGelfandWidth_wiener_le_eSamplingWidthLp`) is formalized for $Y = L_q(\mathbb{T}^d)$ with $1 \le q \le \infty$ rather than an abstract Banach space $Y$ with $C(\mathbb{T}^d) \hookrightarrow Y$.

3. **Clamp $\min\{1, \cdot\}$ in the finite-dimensional Gelfand-number bound (Lemma 5.4, `main.tex:663–668`)**:
   - *Compiled source statement*: Citing Foucart–Pajor–Rauhut–Ullrich ([FPRU10, Theorem 1.1]), states for $0 < p \le 1$, $p < q \le 2$, and $1 \le m < N$ that
     $$c_m(\ell_p^N)_{\ell_q^N} \asymp \Big(\frac{\log(e N / m)}{m}\Big)^{1/p - 1/q}.$$
   - *Discrepancy*: Without the outer $\min\{1, \cdot\}$ clamp present in [FPRU10, Theorem 1.1], fixing $m = 1$ gives $(\log(e N))^{1/p - 1/q} \to \infty$ as $N \to \infty$, whereas the identity $\ell_p^N \to \ell_q^N$ has operator norm $1$ for $p < q$ and therefore satisfies $c_1(\ell_p^N \to \ell_q^N) \le c_0(\ell_p^N \to \ell_q^N) = 1$.
   - *Formalization*: Following [FPRU10, Theorem 1.1], `Papers.arxiv_2611_12558.fpru_lpFiniteId_bounds` (wrapping `PaperLib.NormedSpace.fpru_quasiGelfandNumber_id_lpFin`) restores the clamp $\big(\min\{1, \log(e N / m) / m\}\big)^{1/p - 1/q}$, which leaves all downstream Section 5 asymptotics unchanged.

4. **Threshold and oversampling guards in the sparse Fourier sampling bound (Proposition 7.1, `main.tex:1038–1044`)**:
   - *Compiled source statement*: Citing Moeller–Stasyuk–Ullrich ([MSU26, Theorem 3.7]), states that for any $X \hookrightarrow C(\mathbb{T}^d)$, any $M, m \in \mathbb{N}$, and $2 \le q \le \infty$,
     $$\varrho_{\lceil m d \log(m)^2 \log(M) \rceil}(X)_{L_q} \lesssim m^{1/2 - 1/q}\big(m^{-1/2}\sigma_m(X)_{\mathcal{A}} + E_{[-M,M]^d}(X)_{L_\infty}\big).$$
   - *Discrepancy*: Without the threshold guard $m \ge 3$ (and $M \ge 3$), at $m = 1$ we have $\log(1) = 0$ and hence $\lceil m d \log(m)^2 \log(M) \rceil = 0$ regardless of $d$ and $M$, so the left-hand side becomes the zero-sample recovery error $\varrho_0(X)_{L_q}$. Taking $d = 1$ and the constant-function subspace $X = \mathbb{C} \hookrightarrow C(\mathbb{T}^1)$, we have $\varrho_0(\mathbb{C})_{L_2} = 1$ while $\sigma_1(\mathbb{C})_{\mathcal{A}} = 0$ and $E_{[-M,M]^1}(\mathbb{C})_{L_\infty} = 0$. Furthermore, in [MSU26, Theorem 3.7], the sampling budget has the form $n = C_0 \lceil m d (\log m)^2 \log M \rceil$ for an oversampling constant $C_0 \ge 1$ depending on the dimension $d$ (and quasi-norm modulus $K$), which is absorbed into the asymptotic variable $m$ in Theorem 7.4 and Corollary 7.5.
   - *Formalization & witness*: `PaperLib.UnitAddTorus.msu_eSamplingWidthLp_le` and `Papers.arxiv_2611_12558.samplingWidthLp_le_msu` include $1 \le C_0$ in the sampling budget $C_0 \lceil m d (\log m)^2 \log M \rceil$ and the guards $1 \le d$, $3 \le m$, $3 \le M$; `PaperLib.UnitAddTorus.not_msu_samplingWidth_without_oversampling` proves the failure at $m = 1$ on $\mathbb{C} \hookrightarrow C(\mathbb{T}^1)$ for every $M \in \mathbb{N}$ and $C \in \mathbb{R}$.

## Source & Attribution

- **Title**: *Gelfand and sampling numbers of weighted Wiener spaces*
- **Author(s)**: Moritz Moeller
- **Copyright**: Copyright © 2026 Moritz Moeller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2611.12558 (`arXiv:2611.12558v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, and corollaries of `arXiv:2611.12558v1` are formalized in `Papers.arxiv_2611_12558` (`Papers/arxiv_2611_12558/`) on canonical `UnitAddTorus (Fin d)`, `Lp`, `ContinuousMap`, `lp`, `WeightedWienerSpace`, and `MixedSobolevSpace` carriers — including Temlyakov's Littlewood–Paley dyadic block inequality (`UnitAddTorus.temlyakov_eLpNorm_le_dyadicBlockSum`, Lemma 6.2, in `Papers.arxiv_2611_12558.Prerequisites.Analysis.FunctionalSpaces.MixedBesov.HyperbolicBlockLq`), Lemma 5.3 (`quasiGelfandNumber_lpFiniteId_rev`), the lower bound of Proposition 7.3, best $m$-term approximation asymptotics Proposition 7.2 (`bestMTerm_wiener_asymp`), Theorems 4.1, 4.2, and 5.1, all four Wiener-to-Wiener Gelfand theorems (Theorems 5.7, 5.8, 5.9, and 5.10), all $L_q$/$L_\infty$ Gelfand results (Theorems 6.1 and 6.3, Corollary 6.4), and all sampling bounds (Theorem 7.4, Corollary 7.5, and Corollary 7.8). Minor statement repairs and conventions (Definition 2.3 / Eq. (2.7), Lemma 3.7, Lemma 5.4, and Proposition 7.1) are documented in `## Formalization Notes`.

## Axioms

This formalization introduces zero `sorry`, zero `admit`, and zero paper-local custom axioms. All declarations in Sections 2–6 (including all trigonometric approximation, best $m$-term approximation, and Wiener/$L_q$/$L_\infty$ Gelfand-number results) depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The Section 7 sampling upper bounds (`samplingWidthLp_le_msu`, `samplingWidthLp_wiener_gt_two`, `samplingWidthLp_wiener_linfty`, `samplingWidthLp_wiener_le_two`) additionally depend on one upstream `PaperLib` megatheorem via `PaperLib.UnitAddTorus.msu_samplingWidthLp_le`:

- `PaperLib.MeasureTheory.haviv_regev_orthonormal_l2_discretization` (Bourgain / Haviv–Regev $L_2$-universal discretization for bounded orthonormal systems).

## Module Structure

- `Papers/arxiv_2611_12558/Defs.lean`: Asymptotic notations (`AsympLe`, `AsympEq`), `quasiNormModulus`, product weight `omegaWeight`, `WeightedWienerSpace d r θ`, and isometric coefficient map `coeffMap`.
- `Papers/arxiv_2611_12558/Embeddings.lean`: Embedding criterion `HasWeightedEmbedding`, `diagOp`, `embedSpace`, `toCont`, `toLp`, hyperbolic layers/crosses (`hypLayer`, `hypCross`, `layerCard`, `invLayerIndex`), `eGelfandWidth`, `IsSFunction`, `eBestMTermApprox`, and `eBestTrigApprox`.
- `Papers/arxiv_2611_12558/HarmonicAnalysis.lean`: Cardinality of dyadic boxes (`card_dyadicIntBox`, `card_dyadicIntBox_zero_ne`) and hyperbolic layers (`card_hypLayer`), asymptotics for `layerCard` and `invLayerIndex`, and Hausdorff–Young embeddings (Proposition 2.4).
- `Papers/arxiv_2611_12558/TrigApproxTail.lean` & `HarmonicAndApprox.lean`: Tail bounds, fooling functions, Theorem 4.1 (`eBestTrigApprox_wiener_cube_asymp`), Theorem 4.2 (`eBestTrigApprox_wiener_hypCross_asymp`), and Proposition 7.3 (`eBestTrigCubeApproxLinfty_wiener_asymp`).
- `Papers/arxiv_2611_12558/GelfandProps.lean` & `GelfandBlocks.lean`: Gelfand width comparison (Lemma 3.4), Pietsch $s$-number axioms `(S1)`–`(S4)` and Proposition 3.6 (`quasiGelfandNumber_isSFunction`), commutative-diagram equality Theorem 5.1 (`quasiGelfandNumber_embedSpace_eq`), Lemma 5.3 (`quasiGelfandNumber_lpFiniteId_rev`), wrappers for Lemmas 5.4, 5.5, and 5.6, and Lemma 3.7 (`eGelfandWidth_le_eSamplingWidthLp`).
- `Papers/arxiv_2611_12558/WienerGelfand.lean`: Theorem 5.7 (`quasiGelfandNumber_wiener_ge_eta`) and Theorem 5.9 (`quasiGelfandNumber_wiener_two_le`).
- `Papers/arxiv_2611_12558/WienerGelfandSubtwoAux.lean` & `WienerGelfandSubtwo.lean`: Theorem 5.8 (`quasiGelfandNumber_wiener_lt_two`) and Theorem 5.10 (`quasiGelfandNumber_wiener_one_le_two_le`).
- `Papers/arxiv_2611_12558/LqGelfandAux.lean`, `LqGelfandUpperAux.lean`, `LqGelfandUpper.lean`, & `LqGelfand.lean`: Theorem 6.1 (`quasiGelfandNumber_wiener_lq_le_two`), Lemma 6.2 (`temlyakov_dyadicBlockSum_lp_le`), Theorem 6.3 (`quasiGelfandNumber_wiener_lq_gt_two`), and Corollary 6.4 (`quasiGelfandNumber_wiener_linfty`).
- `Papers/arxiv_2611_12558/SamplingAux.lean`, `SamplingAuxUpper.lean`, & `Sampling.lean`: Proposition 7.1 (`samplingWidthLp_le_msu`), Proposition 7.2 (`bestMTerm_wiener_asymp`), Theorem 7.4 (`samplingWidthLp_wiener_gt_two`), Corollary 7.5 (`samplingWidthLp_wiener_linfty`), and Corollary 7.8 (`samplingWidthLp_wiener_le_two`).

## Paper-to-Lean Statement Mapping

- **Section 2 (Weighted Wiener spaces)**:
  - Definition 2.1 ($\mathcal{A}^r_\theta(\mathbb{T}^d)$): `WeightedWienerSpace`, `wienerWeightedENorm`, `WeightedWienerSpace.isQuasiNorm`.
  - Remark 2.2 / Eq. (2.3) ($A_r$): `coeffMap`, `norm_coeffMap`, `coeffMap_injective`.
  - Definition 2.3 (Eqs. (2.6)–(2.12)): `hypLayer`, `hypCross`, `card_dyadicIntBox`, `card_dyadicIntBox_zero_ne` (formalization note), `card_hypLayer`, `layerCard_asymp`, `invLayerIndex_asymp`.
  - Proposition 2.4 (Hausdorff–Young): `eLpNorm_lp_le_wiener_zero`, `wienerZeroToLp`, `norm_wienerZeroToLp_le`, `wiener_zero_norm_le_eLpNorm`.
- **Section 3 (Some $s$-numbers)**:
  - Definition 3.1: `PaperLib.UnitAddTorus.eSamplingWidthLp`, `PaperLib.UnitAddTorus.samplingWidthLp`.
  - Definition 3.2: `PaperLib.NormedSpace.quasiGelfandNumber`, `ContinuousLinearMap.gelfandNumber`.
  - Definition 3.3 & Lemma 3.4 ($\frac{1}{2} c_m(F)_Y \le c_m(\mathrm{id}) \le c_m(F)_Y$): `eGelfandWidth`, `quasiGelfandNumber_le_eGelfandWidth`, `eGelfandWidth_le_two_mul_gelfandNumber`.
  - Definition 3.5 & Proposition 3.6: `IsSFunction`, `quasiGelfandNumber_isSFunction`, `quasiGelfandNumber_zero_eq`, `quasiGelfandNumber_comp_add_le`, `quasiGelfandNumber_add_rpow_le`, `quasiGelfandNumber_eq_zero_of_rank_range_le`, `quasiGelfandNumber_id_lpFin_two`.
  - Lemma 3.7: `eGelfandWidth_le_eSamplingWidthLp`, `eGelfandWidth_wiener_le_eSamplingWidthLp` (see `## Formalization Notes` for $Y = L_q(\mathbb{T}^d)$ convention).
  - Definition 3.8: `eBestMTermApprox`, `PaperLib.UnitAddTorus.eBestMTermWiener`, `eBestMTermWienerTo`.
  - Definition 3.9: `eBestTrigApprox`, `PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty`.
- **Section 4 (Error of best Trigonometric Approximation)**:
  - Theorem 4.1: `eBestTrigApprox_wiener_cube_asymp`.
  - Theorem 4.2: `eBestTrigApprox_wiener_hypCross_asymp`.
- **Section 5 (Gelfand numbers in Wiener spaces)**:
  - Theorem 5.1: `quasiGelfandNumber_embedSpace_eq`.
  - Definition 5.2 ($\ell_p^N$): `lp (fun _ : Fin N ↦ ℂ) p`, `PaperLib.NormedSpace.lpFiniteId`.
  - Lemma 5.3: `quasiGelfandNumber_lpFiniteId_rev`.
  - Lemma 5.4: `fpru_lpFiniteId_bounds` (see `## Formalization Notes` for $\min\{1, \cdot\}$ clamp).
  - Lemma 5.5: `vybiral_lpFiniteId_lt_two_bounds`.
  - Lemma 5.6: `vybiral_lpFiniteId_ge_two_bounds`, `vybiral_lpFiniteId_one_ge_two_lower`.
  - Theorem 5.7: `quasiGelfandNumber_wiener_ge_eta`.
  - Theorem 5.8: `quasiGelfandNumber_wiener_lt_two`.
  - Theorem 5.9: `quasiGelfandNumber_wiener_two_le`.
  - Theorem 5.10: `quasiGelfandNumber_wiener_one_le_two_le`.
- **Section 6 (Gelfand numbers in $L_q$)**:
  - Theorem 6.1: `quasiGelfandNumber_wiener_lq_le_two`.
  - Lemma 6.2: `temlyakov_dyadicBlockSum_lp_le`.
  - Theorem 6.3: `quasiGelfandNumber_wiener_lq_gt_two`.
  - Corollary 6.4: `quasiGelfandNumber_wiener_linfty`.
- **Section 7 (Consequences for sampling recovery in $L_q$)**:
  - Proposition 7.1: `samplingWidthLp_le_msu` (see `## Formalization Notes` for threshold/oversampling guards).
  - Proposition 7.2: `bestMTerm_wiener_asymp`.
  - Proposition 7.3: `eBestTrigCubeApproxLinfty_wiener_asymp`.
  - Theorem 7.4: `samplingWidthLp_wiener_gt_two`.
  - Corollary 7.5: `samplingWidthLp_wiener_linfty`.
  - Corollary 7.8 ($1 \le q \le 2$): `samplingWidthLp_wiener_le_two`.
