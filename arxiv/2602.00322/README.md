# Bourgain–Morrey Sequence Spaces (`arXiv:2602.00322v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statements in Francisco Alejandro Villegas Acuña, *Bourgain-Morrey sequence spaces: structural properties, relations to classical $\ell^p$ spaces and duality* (`arXiv:2602.00322v2`, `elsarticle-template-num.tex`) that do not hold literally under the paper's standing assumptions, together with the formalized counterexamples and adjusted formulations.

### 1. Scale Normalization in Definition 3.5, Lemma 3.6, and Corollaries 2.3.1 / 5.0.2

- **Compiled location**: Section 3.2, Definition 3.5, centered and dyadic-length norm formulas (lines 314–342 of `elsarticle-template-num.tex`), Lemma 3.6, and their specialization to $r = p$ in Corollaries 2.3.1 and 5.0.2.
- **Literal statement**: Definition 3.5 defines
  $$\|x\|^{\mathcal{S}}_{\ell^p_{q,r}} = \left(\sum_{N=0}^\infty \sum_{m \in \mathbb{Z}} (2N+1)^{r(1/q - 1/p)} \left(\sum_{l \in S_{m,N}} |x(l)|^p\right)^{r/p}\right)^{1/r}$$
  and
  $$\|x\|^{\mathcal{A}}_{\ell^p_{q,r}} = \left(\sum_{N=0}^\infty \sum_{m \in \mathbb{Z}} (2^{N+1}+1)^{r(1/q - 1/p)} \left(\sum_{l \in S_{m,2^N}} |x(l)|^p\right)^{r/p}\right)^{1/r},$$
  without normalizing by the number of intervals at each scale containing a fixed coordinate ($2N + 1$ centers $m$ for each length $2N + 1$ in $\mathcal{S}$ and $\mathcal{A}$, and $N + 1$ scales up to length $N$ in $\mathcal{S}$).
- **Counterexamples**:
  - In `Papers/arxiv_2602_00322/RawNormCounterexamples.lean`, `centeredENormRaw_eq_top_of_ne_zero` proves that whenever $r(1/p - 1/q) \le 2$, the unnormalized centered series equals $+\infty$ for every nonzero sequence $x \ne 0$ (in particular throughout the $r = p$ family of Corollaries 2.3.1 and 5.0.2, `centeredENormRaw_eq_top_of_self` in `EquivalentNorms.lean`).
  - `dyadicLengthENormRaw_eq_top_of_ne_zero` (`dyadicLengthENormRaw_eq_top_of_self` in `EquivalentNorms.lean`) proves that whenever $r(1/p - 1/q) \le 1$, the unnormalized dyadic-length series equals $+\infty$ for every nonzero sequence $x \ne 0$.
  - Even in the supercritical regime $r(1/p - 1/q) > 2$ where the unnormalized centered series is finite on $c_{00}(\mathbb{Z})$, `not_equiv_centeredENormRaw_dyadic` proves unboundedness of the norm ratio $\|x\|^{\mathcal{S}}_{\mathrm{raw}} / \|x\|^{\mathcal{D}}_{\ell^1_{2,6}}$ at $(p, q, r) = (1, 2, 6)$ along the finite-support family `indicatorDyadicVec K`, so the unnormalized centered functional is not equivalent to the dyadic norm on $\ell^1_{2, 6}(\mathbb{Z})$ (refuting Lemma 3.6).
- **Formalization**: In `Papers/arxiv_2602_00322/NormEquivConv.lean`, normalizing the weights by the center-multiplicity factors $(2N + 1)^{-2}$ and $(2^{N + 1} + 1)^{-1}$ gives `centeredNorm` (weight $(2N + 1)^{r(1/q - 1/p) - 2}$) and `dyadicLengthNorm` (weight $(2^{N + 1} + 1)^{r(1/q - 1/p) - 1}$), which characterize membership in $\ell^p_{q, r}(\mathbb{Z})$ (`memBourgainMorrey_iff_centeredENorm_lt_top`, `memBourgainMorrey_iff_dyadicLengthENorm_lt_top`) and are two-sided equivalent to the dyadic norm (`exists_centeredNorm_equiv`, `exists_dyadicLengthNorm_equiv`).

### 2. Dyadic Norm Translation and $\ell^1$-Convolution Constants in Lemma 3.7 and Section 7

- **Compiled location**: Section 3.2, Lemma 3.7 (lines 361–374 of `elsarticle-template-num.tex`), and its applications to the dyadic norm in Sections 7.2–7.5.
- **Literal statement**: Lemma 3.7 states exact translation invariance $\|x(\cdot - t)\|_{\ell^p_{q,r}} = \|x\|_{\ell^p_{q,r}}$ and constant-$1$ convolution submultiplicativity $\|x * y\|_{\ell^p_{q,r}} \le \|y\|_{\ell^1} \|x\|_{\ell^p_{q,r}}$ for $\|\cdot\|_{\ell^p_{q,r}}$ without distinguishing between the translation-invariant norms ($\|\cdot\|^{\mathcal{S}}$, $\|\cdot\|^{\mathcal{A}}$) and the dyadic norm $\|\cdot\|^{\mathcal{D}}$ when $r \ne p$.
- **Counterexamples**:
  - In `Papers/arxiv_2602_00322/TransConv.lean`, `exists_dyadic_norm_shift_ne` shows that for $p = 1, q = 2, r = \infty$ and $x = e^{-1} + e^0$, shifting by $t = 1$ strictly changes the dyadic norm because $\{-1, 0\}$ splits across $I(1, -1)$ and $I(1, 0)$ whereas $\{0, 1\} = I(1, 0)$ lies in a single level-$1$ dyadic interval.
  - In `Papers/arxiv_2602_00322/Conv.lean`, `exists_dyadic_norm_conv_gt_mul` shows that for $p = 1, q = 2, r = 2$, $x = e^{-1} + e^0$, and $y = \delta_1$ ($\|y\|_{\ell^1} = 1$), $\|x * y\|_{\ell^1_{2,2}} > \|y\|_{\ell^1} \|x\|_{\ell^1_{2,2}}$ (with $\|x\|^2 = 4$ and $\|x * y\|^2 \ge 5$).
- **Formalization**:
  - Exact shift invariance and constant-$1$ convolution submultiplicativity hold unconditionally for `centeredNorm` and `dyadicLengthNorm` (`centeredNorm_shift`, `dyadicLengthNorm_shift` in `TransConv.lean`; `centeredNorm_conv_le`, `dyadicLengthNorm_conv_le` in `Conv.lean`) and for the dyadic norm when $r = p$ (`BourgainMorreySeq.norm_shift_self` in `TransConv.lean`; `BourgainMorreySeq.norm_conv_le_self` in `Conv.lean`).
  - For general $1 \le r \le \infty$, the dyadic norm satisfies explicit quasi-invariance and quasi-submultiplicativity (`BourgainMorreySeq.norm_shift_le` in `TransConv.lean`; `BourgainMorreySeq.norm_conv_le` and `norm_convOp_le` in `Conv.lean` and `Applications.lean`), which yield all operator-boundedness, Neumann-series, and Wiener-invertibility results of Section 7 (`Applications.lean` and `DifferenceEquations.lean`).

### 3. Sharp Parameter Conditions in Lemma 6.5

- **Compiled location**: Section 6.2, Lemma 6.5 (lines 1007–1016 of `elsarticle-template-num.tex`), and Appendix proof (lines 1452–1507).
- **Literal statement**: Lemma 6.5 states that for every family $\{u_I\}_{I \in \mathcal{D}}$ with $\operatorname{supp} u_I \subset I$ and $\|u_I\|_{\ell^p(I)} \le 1$, and every coefficient array $(\lambda_I)_{I \in \mathcal{D}} \in \ell^r(\mathcal{D})$, the dyadic synthesis
  $$x(n) := \sum_{I \in \mathcal{D}} \lambda_I |I|^{\frac{1}{q} - \frac{1}{p}} u_I(n)$$
  satisfies $\|x\|_{\ell^p_{q,r}} \le C(p, q, r)\|\lambda\|_{\ell^r}$ for all $1 < p < q < \infty$ and $1 < r < \infty$. In the Appendix proof, Step 1 (large scales) requires $r(1/q - 1/p) + \beta < 0$ (satisfied by choosing $0 < \beta < r(1/p - 1/q)$), whereas Step 2 (small scales) and single-scale summation require $1/r + 1/q < 2/p$ (when $r < p$) and $r < q$ (when $r \ge p$).
- **Counterexamples**: In `Papers/arxiv_2602_00322/BlockSynthesisCounterexamples.lean`:
  - `not_exists_const_dyadicSynthesis_of_q_le_r` disproves any uniform bound $\|x\|_{\ell^p_{q,r}} \le C \|\lambda\|_{\ell^r}$ whenever $1 \le p < q \le r < \infty$, with explicit interior-parameter counterexamples `not_exists_const_dyadicSynthesis_2_3_4` at $(p, q, r) = (2, 3, 4)$ and `not_exists_const_dyadicSynthesis_2_3_3` at $(p, q, r) = (2, 3, 3)$.
  - `not_exists_const_dyadicSynthesis_of_two_div_lt` disproves any uniform bound whenever $1 \le p < q < \infty$, $1 \le r < \infty$, and $2/p < 1/r + 1/q$, with explicit interior-parameter counterexample `not_exists_const_dyadicSynthesis_3_4_3halves` at $(p, q, r) = (3, 4, 3/2)$.
- **Formalization**: In `Papers/arxiv_2602_00322/BlockSynthesis.lean`, `exists_const_dyadicSynthesis_le` establishes the uniform dyadic synthesis estimate $\|x\|_{\ell^p_{q,r}} \le C \|\lambda\|_{\ell^r}$ under the side conditions $1 < p < q < \infty$, $1 < r < q$, and $1/r + 1/q < 2/p$ (including the entire regime $1 < p \le r < q < \infty$, `exists_const_dyadicSynthesis_le_of_le`). The boundary $1/r + 1/q = 2/p$ is left open. Note that Theorem 6.4, Proposition 6.6, and Theorem 6.7 in `Duality.lean` do not rely on Lemma 6.5 and hold unconditionally for all $1 < p < q < \infty$ and $1 < r < \infty$.

## Source & Attribution

- **Title**: *Bourgain-Morrey sequence spaces: structural properties, relations to classical $\ell^{p}$ spaces and duality*
- **Author(s)**: Francisco Alejandro Villegas Acuña
- **Copyright**: Copyright © 2026 Francisco Alejandro Villegas Acuña (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.00322 (`arXiv:2602.00322v2`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of Francisco Alejandro Villegas Acuña's paper
*Bourgain-Morrey sequence spaces: structural properties, relations to classical $\ell^p$ spaces and duality* (`arXiv:2602.00322v2`), located in `elsarticle-template-num.tex`.
All declarations reside inside `namespace Papers.arxiv_2602_00322` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- **`Papers/arxiv_2602_00322.lean`**: Root umbrella module re-exporting all 14 submodules below.
- **`Papers/arxiv_2602_00322/Defs.lean`** (Sections 2–3): Centered discrete intervals $S_{m, N} = [m - N, m + N] \cap \mathbb{Z}$, dyadic intervals $I(j, k) = [2^j k, 2^j (k + 1)) \cap \mathbb{Z}$, finitely supported sequences $c_{00}(\mathbb{Z})$, canonical unit sequences $e^j$, the Banach space `BourgainMorreySeq p q r` ($\ell^p_{q, r}(\mathbb{Z})$) with isometric embedding into the mixed-norm dyadic $\ell^r(\ell^p)$ space, and exact point-mass norms (Example 3.8).
- **`Papers/arxiv_2602_00322/RawNormCounterexamples.lean`** (Section 3.2): Divergence and inequivalence counterexamples for the unnormalized centered and dyadic-length expressions in Definition 3.5.
- **`Papers/arxiv_2602_00322/NormEquivConv.lean`** (Section 3.2): Scale-normalized centered norm `centeredNorm` (weight $(2N + 1)^{r(1/q - 1/p) - 2}$) and dyadic-length norm `dyadicLengthNorm` (weight $(2^{N + 1} + 1)^{r(1/q - 1/p) - 1}$), together with two-sided equivalence with the dyadic norm (Definition 3.5, Lemma 3.6).
- **`Papers/arxiv_2602_00322/TransConv.lean`** (Section 3.2): Banach norm axioms for `centeredNorm` and `dyadicLengthNorm`, exact integer translation invariance for `centeredNorm`, `dyadicLengthNorm`, and the $r = p$ dyadic norm, dyadic quasi-invariance for general $r$, shift counterexample for $r \ne p$ (Lemma 3.7(i)), and discrete $\ell^1(\mathbb{Z})$-convolution.
- **`Papers/arxiv_2602_00322/Structural.lean`** (Section 2, Section 4): Density of $c_{00}(\mathbb{Z})$ (Theorem 2.1), separability (Corollary 4.0.1), continuous embeddings $\ell^1(\mathbb{Z}) \hookrightarrow \ell^p_{q, r}(\mathbb{Z}) \hookrightarrow \ell^r(\mathbb{Z})$ (Propositions 2.2, 4.1, 4.3; Corollaries 4.2.1, 4.4.1), endpoint collapse $\ell^p_{q, 1}(\mathbb{Z}) \simeq \ell^1(\mathbb{Z})$ with dual $\ell^\infty(\mathbb{Z})$ (Corollary 4.4.2), strict-inclusion counterexamples for $r > 1$ and $r > q$ (Examples 4.5, 4.6), and dual inclusions $\ell^{r'}(\mathbb{Z}) \hookrightarrow (\ell^p_{q, r}(\mathbb{Z}))^* \hookrightarrow \ell^\infty(\mathbb{Z})$ (Corollary 4.6.1).
- **`Papers/arxiv_2602_00322/Conv.lean`** (Section 3.2, Section 7.1): Complete $\ell^1(\mathbb{Z})$-convolution algebra laws, Banach $\ell^1(\mathbb{Z})$-module action `BourgainMorreySeq.conv` and `BourgainMorreySeq.convCLM`, exact constant-$1$ convolution bounds for `centeredNorm`, `dyadicLengthNorm`, and the $r = p$ dyadic norm, quasi-submultiplicative dyadic bound for general $r$, and dyadic convolution counterexample when $r \ne p$ (Lemma 3.7(ii)).
- **`Papers/arxiv_2602_00322/BlockSpace.lean`** (Section 6.1): Dyadic $(q', p')$-blocks `IsDyadicBlock`, block decompositions `IsBlockDecomposition`, and the Banach block space `BlockSpace p q r` ($\mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$).
- **`Papers/arxiv_2602_00322/BlockSpaceOps.lean`** (Section 6.1, Appendix): Canonical unit vectors in $\mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$, density of $c_{00}(\mathbb{Z})$, continuous embedding $\ell^{r'}(\mathbb{Z}) \hookrightarrow \mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$, extension-by-zero operator `extByZeroCLM` (Lemma 7.12), and dual $\ell^{r'}$ testing criterion (Lemma 7.13).
- **`Papers/arxiv_2602_00322/Duality.lean`** (Section 2, Section 6.2): Canonical pairing between $\ell^p_{q, r}(\mathbb{Z})$ and $\mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$, preduality isometric isomorphism $\ell^p_{q, r}(\mathbb{Z}) \simeq_{\mathrm{li}} (\mathrm{h}^{p'}_{q', r'}(\mathbb{Z}))^*$ (Theorem 6.4), reflexivity of $\ell^p_{q, r}(\mathbb{Z})$ and $\mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$ (Proposition 6.6), and isometric duality $(\ell^p_{q, r}(\mathbb{Z}))^* \simeq_{\mathrm{li}} \mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$ (Theorems 2.4 and 6.7).
- **`Papers/arxiv_2602_00322/EquivalentNorms.lean`** (Section 2, Section 5, Section 6.2): Exact identification $\ell^p_{q, p}(\mathbb{Z}) \simeq \ell^p(\mathbb{Z})$ with norm identity $\|x\|_{\ell^p_{q, p}} = (1 - 2^{p/q - 1})^{-1/p} \|x\|_{\ell^p}$ (Theorem 2.3), inherited structural/duality properties (Corollary 5.0.1), three uncountable families of pairwise distinct equivalent norms on $\ell^p(\mathbb{Z})$ (Corollaries 2.3.1 and 5.0.2), Hilbertian parallelogram law at $p = r = 2$ (Remark 5.2), boundary collapse $\ell^p_{\infty, r}(\mathbb{Z}) \simeq \ell^r(\mathbb{Z})$ at $q = \infty$ (Proposition 5.3), and block space collapse $\mathrm{h}^{p'}_{q', p'}(\mathbb{Z}) \simeq \ell^{p'}(\mathbb{Z})$ (Corollary 6.8.1).
- **`Papers/arxiv_2602_00322/BlockSynthesis.lean`** (Section 6.2, Appendix): Dyadic synthesis operator `dyadicSynthesis` and proof of boundedness from $\ell^r(\mathcal{D})$ into $\ell^p_{q, r}(\mathbb{Z})$ under the sharp conditions $1 < p < q < \infty$, $1 < r < q$, and $1/r + 1/q < 2/p$ (Lemma 6.5).
- **`Papers/arxiv_2602_00322/BlockSynthesisCounterexamples.lean`** (Section 6.2, Appendix): Counterexamples showing that uniform dyadic synthesis bounds fail whenever $1 \le p < q \le r < \infty$ or $2/p < 1/r + 1/q$.
- **`Papers/arxiv_2602_00322/Applications.lean`** (Subsections 7.1–7.3): $1$-unconditional Schauder basis $\{e^n\}_{n \in \mathbb{Z}}$ and symmetric partial-sum projections $P_N$ (Proposition 7.1), convolution operators $T_k$ including two-point and three-point smoothing averages (Subsection 7.2), diagonal $\ell^\infty(\mathbb{Z})$ multiplication operators $M_a$ (Proposition 7.5), block-space adjoints $T^* : \mathrm{h}^{p'}_{q', r'} \to \mathrm{h}^{p'}_{q', r'}$, Schauder's compactness equivalence, finite-support kernel truncation, and non-compactness of every nonzero convolution operator (Subsection 7.3).
- **`Papers/arxiv_2602_00322/DifferenceEquations.lean`** (Subsections 7.4–7.6): Small-kernel Neumann series solvability for $(I - T_k) x = f$ when $\|k\|_{\ell^1} < 1$ (Proposition 7.6), Fourier symbol and Wiener invertibility $(I - T_k)^{-1} = I + T_g$ whenever $1 - \widehat{k}(\theta) \ne 0$ on $[0, 2\pi]$ (Theorem 7.7), closed-form Fourier symbol and exact inverse kernel $g_{\lambda, \alpha}$ for the geometric kernel $k_\alpha(n) = (1 - \alpha)\alpha^{|n|}$ (Subsection 7.5), and existence, uniqueness, and a priori norm bounds for nonlinear difference equations $x = T_k x + F(x) + f$ via Banach's fixed point theorem (Proposition 7.10).

## Scope

- **Formalization notes**: Three statements in `arXiv:2602.00322v2` require side conditions or scale-normalization corrections in full generality; both the counterexamples to the literal statements and the amended theorems are formalized and documented in `## Formalization Notes`.
