# Gelfand and sampling numbers of weighted Wiener spaces (`arXiv:2611.12558v1`)

Lean 4 formalization of Moritz Moeller, *Gelfand and sampling numbers of weighted Wiener spaces* (`arXiv:2611.12558v1`).

## Formalization Notes

Source: Moritz Moeller, *Gelfand and sampling numbers of weighted Wiener spaces*, `arXiv:2611.12558v1` (`main.tex`).

1. **Cardinality of a dyadic hyperbolic block `I_k` (`Vol_Ik`, Definition `cross`, `main.tex:299–301`)**:
   - *Compiled source statement*: Defines $I_0 = \{0\}$, $I_n = \{k \in \mathbb{Z} : 2^{n-1} \le k < 2^n\}$ for $n \in \mathbb{N}$, and $I_{-n} = -I_n$, and writes
     $$\#I_{\mathbf{k}} = 2^{\|\mathbf{k}\|_1 - d}$$
     for $\mathbf{k} \in \mathbb{Z}^d$.
   - *Discrepancy*: Whenever $\mathbf{k}$ has one or more zero coordinates, the factor $I_0 = \{0\}$ has cardinality $1 = 2^0$ rather than $2^{-1}$, so the exact cardinality is
     $$\#I_{\mathbf{k}} = 2^{\|\mathbf{k}\|_1 - \#\{i \mid k_i \neq 0\}}.$$
     In particular, at $\mathbf{k} = \mathbf{0}$ for $d \ge 1$, $\#I_{\mathbf{0}} = 1 \neq 2^{0 - d} = 2^{-d}$ (the same remark applies to the intermediate block-count prose at `main.tex:317`, whereas the resulting total layer-cardinality formula $C(j) = \#\mathrm{hyp}_j = 2^j \binom{j+d-1}{j}$ in `C_j` at `main.tex:318` is exact for all $d \ge 1, j \ge 0$).
   - *Formalization & witness*: `Papers.arxiv_2611_12558.card_dyadicIntBox` proves the exact formula $\#I_{\mathbf{k}} = 2^{\|\mathbf{k}\|_1 - \#\{i \mid k_i \neq 0\}}$, and `Papers.arxiv_2611_12558.card_dyadicIntBox_zero_ne` proves $\#I_{\mathbf{0}} \neq 2^{\|\mathbf{0}\|_1 - d}$ for every $d \ge 1$.

2. **Threshold and oversampling guards in the sparse Fourier sampling bound (`prop:samp_A1`, `main.tex:1038–1044`)**:
   - *Compiled source statement*: Citing Moeller–Stasyuk–Ullrich (`[Theorem 3.7]{MSU26}`), states that for any $X \hookrightarrow C(\mathbb{T}^d)$, any $M, m \in \mathbb{N}$, and $2 \le q \le \infty$,
     $$\varrho_{\lceil m d \log(m)^2 \log(M) \rceil}(X)_{L_q} \lesssim m^{1/2 - 1/q}\big(m^{-1/2}\sigma_m(X)_{\mathcal{A}} + E_{[-M,M]^d}(X)_{L_\infty}\big).$$
   - *Discrepancy*: Without the threshold guard $m \ge 3$ (and $M \ge 3$), at $m = 1$ we have $\log(1) = 0$ and hence $\lceil m d \log(m)^2 \log(M) \rceil = 0$ regardless of $d$ and $M$, so the left-hand side becomes the zero-sample recovery error $\varrho_0(X)_{L_q}$. Taking $d = 1$ and the constant-function subspace $X = \mathbb{C} \hookrightarrow C(\mathbb{T}^1)$, we have $\varrho_0(\mathbb{C})_{L_2} = 1$ while $\sigma_1(\mathbb{C})_{\mathcal{A}} = 0$ and $E_{[-M,M]^1}(\mathbb{C})_{L_\infty} = 0$. Furthermore, in `[Theorem 3.7]{MSU26}`, the sampling budget has the form $n = C_0 \lceil m d (\log m)^2 \log M \rceil$ for an oversampling constant $C_0 \ge 1$ depending on the dimension $d$ (and quasi-norm modulus $K$), which is absorbed into the asymptotic variable $m$ in `thm:samp_main` and `cor:samp_L_infty`.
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

All definitions, intermediate lemmas, propositions, theorems, and corollaries of `arXiv:2611.12558v1` are formalized in `Papers.arxiv_2611_12558` (`Papers/arxiv_2611_12558/`) on canonical `UnitAddTorus (Fin d)`, `Lp`, `ContinuousMap`, `lp`, and `MixedSobolevSpace` carriers — including Temlyakov's Littlewood–Paley dyadic block inequality (`UnitAddTorus.temlyakov_eLpNorm_le_dyadicBlockSum`, `lem:tem93`, in `PaperLib.Analysis.FunctionalSpaces.MixedBesov.HyperbolicBlockLq`), `lem:gel_rev` (`quasiGelfandNumber_lpFiniteId_rev`), the lower bound of `prop:E_M/L_q`, best $m$-term approximation asymptotics `prop:bestm_ca` (`bestMTerm_wiener_asymp`), `thm:E_M`, `thm:E_M_hyp`, `thm:gel_emb`, all four Wiener-to-Wiener Gelfand theorems (`thm:gel_th>eta`, `thm:gel_th<eta<2`, `thm:gel_2<th<eta`, `thm:gel_th<2<eta`), all $L_q$/$L_\infty$ Gelfand theorems (`thm:gel_L_q<2`, `thm:gel_L_q>2`, `cor:gel_L_infty`), and all sampling bounds (`thm:samp_main`, `cor:samp_L_infty`, and the $1 \le q \le 2$ corollary). Two source statement discrepancies are documented with verified counterexamples in `## Formalization Notes`.

## Axioms

This formalization introduces zero `sorry`, zero `admit`, and zero paper-local custom axioms. All declarations in Sections 2–6 (including all trigonometric approximation, best $m$-term approximation, and Wiener/$L_q$/$L_\infty$ Gelfand-number results) depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The Section 7 sampling upper bounds (`samplingWidthLp_le_msu`, `samplingWidthLp_wiener_gt_two`, `samplingWidthLp_wiener_linfty`, `samplingWidthLp_wiener_le_two`) additionally depend on one upstream `PaperLib` megatheorem via `PaperLib.UnitAddTorus.msu_samplingWidthLp_le`:

- `PaperLib.MeasureTheory.haviv_regev_orthonormal_l2_discretization` (Bourgain / Haviv–Regev $L_2$-universal discretization for bounded orthonormal systems).

## Module Structure

- `Papers/arxiv_2611_12558/Defs.lean`: Asymptotic notations (`AsympLe`, `AsympEq`), `quasiNormModulus`, product weight `omegaWeight`, `WeightedWienerSpace d r θ`, and isometric coefficient map `coeffMap`.
- `Papers/arxiv_2611_12558/Embeddings.lean`: Embedding criterion `HasWeightedEmbedding`, `diagOp`, `embedSpace`, `toCont`, `toLp`, hyperbolic layers/crosses (`hypLayer`, `hypCross`, `layerCard`, `invLayerIndex`), `eGelfandWidth`, `IsSFunction`, `eBestMTermApprox`, and `eBestTrigApprox`.
- `Papers/arxiv_2611_12558/HarmonicAnalysis.lean`: Cardinality of dyadic boxes (`card_dyadicIntBox`, `card_dyadicIntBox_zero_ne`) and hyperbolic layers (`card_hypLayer`), asymptotics for `layerCard` and `invLayerIndex`, and Hausdorff–Young embeddings (`prop:Haus_young`).
- `Papers/arxiv_2611_12558/TrigApproxTail.lean` & `HarmonicAndApprox.lean`: Tail bounds, fooling functions, `thm:E_M` (`eBestTrigApprox_wiener_cube_asymp`), `thm:E_M_hyp` (`eBestTrigApprox_wiener_hypCross_asymp`), and `prop:E_M/L_q` (`eBestTrigCubeApproxLinfty_wiener_asymp`).
- `Papers/arxiv_2611_12558/GelfandProps.lean` & `GelfandBlocks.lean`: Gelfand width comparison, Pietsch $s$-number axioms `(S1)`–`(S4)` and `prop:all_s_num` (`quasiGelfandNumber_isSFunction`), commutative-diagram equality `thm:gel_emb` (`quasiGelfandNumber_embedSpace_eq`), `lem:gel_rev` (`quasiGelfandNumber_lpFiniteId_rev`), wrappers for `lem:gel_rates_ell`/`lem:gel_p>1`/`lem:gel_1<p<2`, and `lem:gel_samp` (`eGelfandWidth_le_eSamplingWidthLp`).
- `Papers/arxiv_2611_12558/WienerGelfand.lean`: `thm:gel_th>eta` (`quasiGelfandNumber_wiener_ge_eta`) and `thm:gel_2<th<eta` (`quasiGelfandNumber_wiener_two_le`).
- `Papers/arxiv_2611_12558/WienerGelfandSubtwoAux.lean` & `WienerGelfandSubtwo.lean`: `thm:gel_th<eta<2` (`quasiGelfandNumber_wiener_lt_two`) and `thm:gel_th<2<eta` (`quasiGelfandNumber_wiener_one_le_two_le`).
- `Papers/arxiv_2611_12558/LqGelfandAux.lean`, `LqGelfandUpperAux.lean`, `LqGelfandUpper.lean`, & `LqGelfand.lean`: `thm:gel_L_q<2` (`quasiGelfandNumber_wiener_lq_le_two`), `lem:tem93` (`temlyakov_dyadicBlockSum_lp_le`), `thm:gel_L_q>2` (`quasiGelfandNumber_wiener_lq_gt_two`), and `cor:gel_L_infty` (`quasiGelfandNumber_wiener_linfty`).
- `Papers/arxiv_2611_12558/SamplingAux.lean`, `SamplingAuxUpper.lean`, & `Sampling.lean`: `prop:samp_A1` (`samplingWidthLp_le_msu`), `prop:bestm_ca` (`bestMTerm_wiener_asymp`), `thm:samp_main` (`samplingWidthLp_wiener_gt_two`), `cor:samp_L_infty` (`samplingWidthLp_wiener_linfty`), and the $1 \le q \le 2$ corollary (`samplingWidthLp_wiener_le_two`).

## Paper-to-Lean Statement Mapping

- **Section 2 (`sec:wW_spaces`)**:
  - Definition `Wmix` ($\mathcal{A}^r_\theta(\mathbb{T}^d)$): `WeightedWienerSpace`, `wienerWeightedENorm`, `WeightedWienerSpace.isQuasiNorm`.
  - Remark `rem:embed` / `eq:Ar` ($A_r$): `coeffMap`, `norm_coeffMap`, `coeffMap_injective`.
  - Definition `cross` (`Ik`, `Vol_Ik`, `square`): `hypLayer`, `hypCross`, `card_dyadicIntBox`, `card_dyadicIntBox_zero_ne` (formalization note), `card_hypLayer`, `layerCard_asymp`, `invLayerIndex_asymp`.
  - Proposition `prop:Haus_young` (Hausdorff–Young): `eLpNorm_lp_le_wiener_zero`, `wienerZeroToLp`, `norm_wienerZeroToLp_le`, `wiener_zero_norm_le_eLpNorm`.
- **Section 3 (`sec:s-numbers`)**:
  - Definition `defi_nl_samp`: `PaperLib.UnitAddTorus.eSamplingWidthLp`, `PaperLib.UnitAddTorus.samplingWidthLp`.
  - Definition `def:gel_num`: `PaperLib.NormedSpace.quasiGelfandNumber`, `ContinuousLinearMap.gelfandNumber`.
  - Definition `def:gel_wid` & Lemma (`\frac{1}{2} c_m(F)_Y \le c_m(\mathrm{id}) \le c_m(F)_Y`): `eGelfandWidth`, `quasiGelfandNumber_le_eGelfandWidth`, `eGelfandWidth_le_two_mul_gelfandNumber`.
  - Definition `def:sfunc` & Proposition `prop:all_s_num`: `IsSFunction`, `quasiGelfandNumber_isSFunction`, `quasiGelfandNumber_zero_eq`, `quasiGelfandNumber_comp_add_le`, `quasiGelfandNumber_add_rpow_le`, `quasiGelfandNumber_eq_zero_of_rank_range_le`, `quasiGelfandNumber_id_lpFin_two`.
  - Lemma `lem:gel_samp`: `eGelfandWidth_le_eSamplingWidthLp`, `eGelfandWidth_wiener_le_eSamplingWidthLp`.
  - Definition `def:bm`: `eBestMTermApprox`, `PaperLib.UnitAddTorus.eBestMTermWiener`, `eBestMTermWienerTo`.
  - Definition `defi:E_M`: `eBestTrigApprox`, `PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty`.
- **Section 4 (`sec:E_M`)**:
  - Theorem `thm:E_M`: `eBestTrigApprox_wiener_cube_asymp`.
  - Theorem `thm:E_M_hyp`: `eBestTrigApprox_wiener_hypCross_asymp`.
- **Section 5 (`sec:gel_ca`)**:
  - Theorem `thm:gel_emb` (Figure `fig:com_Gel`): `quasiGelfandNumber_embedSpace_eq`.
  - Definition ($\ell_p^N$): `lp (fun _ : Fin N ↦ ℂ) p`, `PaperLib.NormedSpace.lpFiniteId`.
  - Lemma `lem:gel_rev`: `quasiGelfandNumber_lpFiniteId_rev`.
  - Lemma `lem:gel_rates_ell`: `fpru_lpFiniteId_bounds`.
  - Lemma `lem:gel_p>1`: `vybiral_lpFiniteId_lt_two_bounds`.
  - Lemma `lem:gel_1<p<2`: `vybiral_lpFiniteId_ge_two_bounds`, `vybiral_lpFiniteId_one_ge_two_lower`.
  - Theorem `thm:gel_th>eta`: `quasiGelfandNumber_wiener_ge_eta`.
  - Theorem `thm:gel_th<eta<2`: `quasiGelfandNumber_wiener_lt_two`.
  - Theorem `thm:gel_2<th<eta`: `quasiGelfandNumber_wiener_two_le`.
  - Theorem `thm:gel_th<2<eta`: `quasiGelfandNumber_wiener_one_le_two_le`.
- **Section 6 (`sec:gel_Lq`)**:
  - Theorem `thm:gel_L_q<2`: `quasiGelfandNumber_wiener_lq_le_two`.
  - Lemma `lem:tem93`: `temlyakov_dyadicBlockSum_lp_le`.
  - Theorem `thm:gel_L_q>2`: `quasiGelfandNumber_wiener_lq_gt_two`.
  - Corollary `cor:gel_L_infty`: `quasiGelfandNumber_wiener_linfty`.
- **Section 7 (`sec:samp_Lq`)**:
  - Proposition `prop:samp_A1`: `samplingWidthLp_le_msu` (see `## Formalization Notes` for threshold/oversampling guards).
  - Proposition `prop:bestm_ca`: `bestMTerm_wiener_asymp`.
  - Proposition `prop:E_M/L_q`: `eBestTrigCubeApproxLinfty_wiener_asymp`.
  - Theorem `thm:samp_main`: `samplingWidthLp_wiener_gt_two`.
  - Corollary `cor:samp_L_infty`: `samplingWidthLp_wiener_linfty`.
  - Final Corollary ($1 \le q \le 2$): `samplingWidthLp_wiener_le_two`.
