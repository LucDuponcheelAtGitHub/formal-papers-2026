# Uniqueness for an Inverse Problem of Determining Order and Temporal Factor of the Source (`arXiv:2606.31113`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ravshan Ashurov** and **Masahiro Yamamoto**, *"Uniqueness for an inverse problem of determining order and temporal factor of the source for time-fractional evolution equations"* (`arXiv:2606.31113`, *Inverse Problems*, DOI: `10.1088/1361-6420/aec043`).

## Formalization Notes

Source: Ravshan Ashurov and Masahiro Yamamoto, *"Uniqueness for an inverse problem of determining order and temporal factor of the source for time-fractional evolution equations"*, `arXiv:2606.31113` (*Inverse Problems*, DOI: `10.1088/1361-6420/aec043`), compiled from `main.tex` (lines 1–1134).

Below are four statement discrepancies identified during formalization, each paired with a counterexample and a amended statement inside `namespace Papers.arxiv_2606_31113`.

---

### 1. Smooth Example Class $\widetilde{\mathcal{P}}_1 \subseteq \widetilde{\mathcal{P}}$ (`main.tex`, lines 280–285)

- **Compiled statement**: Lines 280–285 introduce
  $$\widetilde{\mathcal{P}}_1 := \Bigl\{ p \in C^\ell[0,T] : \exists\, \ell_0 \in \{0,1,\dots,\ell-1\} \text{ such that } \frac{\mathrm{d}^{\ell_0} p}{\mathrm{d}t^{\ell_0}}(0) \neq 0 \text{ and } \frac{\mathrm{d}^{\ell_0+1} p}{\mathrm{d}t^{\ell_0+1}}(0) = 0 \Bigr\}$$
  as an example of $\widetilde{\mathcal{P}}$ ("In this case $a \geq m + 2$").
- **Note**: Two implicit Taylor-expansion hypotheses are needed for $\widetilde{\mathcal{P}}_1 \subseteq \widetilde{\mathcal{P}}$:
  1. $\ell_0$ must be the *minimal* non-vanishing derivative order at $0$ ($\frac{\mathrm{d}^k p}{\mathrm{d}t^k}(0) = 0$ for all $k < \ell_0$). Without minimality, $p(t) = 1 + t \in C^3[0, T]$ satisfies the condition at $\ell = 3, \ell_0 = 1$ ($p'(0) = 1 \neq 0$, $p''(0) = 0$), yet $p \notin \widetilde{\mathcal{P}}$ because its leading term at $0$ has degree $m = 0$ with exact remainder $t^1$.
  2. One needs $\ell_0 + 2 \leq \ell$ so that Taylor's theorem yields an $O(t^{\ell_0 + 2})$ remainder. At $\ell = 1, \ell_0 = 0$, $p(t) = 1 + t^{3/2} \in C^1[0, T]$ satisfies $p(0) = 1 \neq 0$ and $p'(0) = 0$, yet $p \notin \widetilde{\mathcal{P}}$ because its remainder is $t^{3/2} \neq O(t^2)$.
- **Counterexamples**:
  - `Papers.arxiv_2606_31113.isInClassPTilde1_one_add_id_not_isInClassPTilde` (`AdmissibleClasses.lean`)
  - `Papers.arxiv_2606_31113.isInClassPTilde1_one_add_rpow_not_isInClassPTilde` (`AdmissibleClasses.lean`)
- **Formalized statement**: `Papers.arxiv_2606_31113.IsInClassPTilde1Minimal` includes both $\frac{\mathrm{d}^k p}{\mathrm{d}t^k}(0) = 0$ ($k < \ell_0$) and $\ell_0 + 2 \leq \ell$, and `Papers.arxiv_2606_31113.IsInClassPTilde1Minimal.isInClassPTilde` proves $\widetilde{\mathcal{P}}_1^{\mathrm{min}} \subseteq \widetilde{\mathcal{P}}$.

---

### 2. Theorem 1.1, Second Assertion (`main.tex`, lines 260–265)

- **Compiled statement**: After the first paragraph of Theorem 1.1 proves $\alpha = \beta$ assuming $\alpha$ and $\beta$ both lie in $(0, 1)$ or both lie in $(1, 2)$, the second paragraph states: *"Furthermore, assume that $A = \widetilde{A}$, $(f,\psi)_X \neq 0$, and $\psi \in \mathcal{D}(A)$. If $(u_{p,\alpha}(t), \psi)_X = (u_{q,\beta}(t), \psi)_X$, $0 < t < T$, and $p, q \in \mathcal{P}$, then $\alpha = \beta$ and $p = q$ on $(0, T)$"*, without repeating the same-interval condition on $\alpha$ and $\beta$ (which line 835 of the proof carries over via *"under the assumption $A = \widetilde{A}$ and $\alpha = \beta$ (as proved above)"*).
- **Note**: If $\alpha \in (0, 1)$ and $\beta \in (1, 2)$ are allowed to lie in different intervals, the second assertion does not hold even when $A = \widetilde{A}$ and $f = \psi = e_0$ on $X = \ell^2(\mathbb{N}, \mathbb{R})$ with $A = \mathrm{harmonicMulOp}$: taking $T = 1$, $\alpha = 1/2 \in (0, 1)$, $\beta = 3/2 \in (1, 2)$, $p(t) = t \in \mathcal{P}$, and $q(t) = E_{1/2, 1}(-t^{1/2}) + t^{3/2} E_{1/2, 5/2}(-t^{1/2}) \in \mathcal{P}$ yields $(u_{p, 1/2}(t), \psi)_X = t^{3/2} E_{1/2, 5/2}(-t^{1/2}) = (u_{q, 3/2}(t), \psi)_X$ for all $t \in (0, 1)$ while $\alpha \neq \beta$ and $p \neq q$.
- **Counterexample**: `Papers.arxiv_2606_31113.thm1_part2_false_without_same_interval` (`InverseProblemOne.lean`).
- **Formalized statement**: `Papers.arxiv_2606_31113.uniq_of_isInClassP_inner_fractionalEvolutionSol_eq` and `Papers.arxiv_2606_31113.uniq_on_Ioo_of_isInClassP_inner_fractionalEvolutionSol_eq` (`InverseProblemOne.lean`), which retain the same-interval hypothesis $(\alpha \in (0, 1) \land \beta \in (0, 1)) \lor (\alpha \in (1, 2) \land \beta \in (1, 2))$.

---

### 3. Theorem 1.2 (`main.tex`, lines 287–297 and line 898)

- **Compiled statement**: Theorem 1.2 assumes $p, q \in \widetilde{\mathcal{P}}$, $\psi \in \mathcal{D}(A^2)$, $\widetilde{\psi} \in \mathcal{D}(\widetilde{A}^2)$, $(f, \psi)_X \neq 0$, and $(\widetilde{f}, \widetilde{\psi})_X \neq 0$, and concludes that $(u_{p,\alpha}(t), \psi)_X = (u_{q,\beta}(t), \widetilde{\psi})_X$ on $(0, T)$ implies $\alpha = \beta$ across $\alpha, \beta \in (0, 1) \cup (1, 2)$. In its proof (line 898), Lemma 3.3 is invoked under the remark *"note that $p_1, q_1, p_2, q_2 \neq 0$"*, where $p_2$ is a nonzero multiple of $(f, A\psi)_X$ and $q_2$ is a nonzero multiple of $(\widetilde{f}, \widetilde{A}\widetilde{\psi})_X$.
- **Note**: The hypotheses $(f, A\psi)_X \neq 0$ and $(\widetilde{f}, \widetilde{A}\widetilde{\psi})_X \neq 0$ are omitted from the statement of Theorem 1.2, and uniqueness genuinely fails when $(f, A\psi)_X = 0$. On $X = \ell^2(\mathbb{N}, \mathbb{R})$ with $A = \widetilde{A} = \mathrm{harmonicMulOp}$, $T = 1$, $\alpha = 1/2 \in (0, 1)$, $\beta = 3/2 \in (1, 2)$, $f = \frac{23}{6} e_0 - \frac{11}{2} e_1 + \frac{7}{2} e_2 - \frac{5}{6} e_3$, $\psi = e_0 + e_1 + e_2 + e_3 \in \mathcal{D}(A^2)$, and $\widetilde{f} = \widetilde{\psi} = e_0 \in \mathcal{D}(A^2)$, one has $(f, \psi)_X = (\widetilde{f}, \widetilde{\psi})_X = 1 \neq 0$ (while $(f, A\psi)_X = 0$), and explicit functions $p, q \in \widetilde{\mathcal{P}}$ satisfy $(u_{p, 1/2}(t), \psi)_X = (u_{q, 3/2}(t), \widetilde{\psi})_X$ on $(0, 1)$ despite $\alpha \neq \beta$.
- **Counterexample**: `Papers.arxiv_2606_31113.thm11_false_without_inner_apply_ne_zero` (`CrossIntervalOrder.lean`).
- **Formalized statement**: `Papers.arxiv_2606_31113.eq_of_isInClassPTilde_inner_fractionalEvolutionSol_eq` and `Papers.arxiv_2606_31113.eq_of_isInClassPTilde_mem_Ioo_union_inner_fractionalEvolutionSol_eq` (`CrossIntervalOrder.lean`), which add $\langle A\psi, f \rangle_{\mathbb{k}} \neq 0$ and $\langle B\psi', f' \rangle_{\mathbb{k}} \neq 0$.

---

### 4. Lemma 2.2 (`main.tex`, lines 530–532)

- **Compiled statement**: Lemma 2.2 states that for $\gamma > 0$ and $g, h \in L^2(0, T; X)$ with $g = J^\gamma G$ ($G \in L^2(0, T; X)$), one has $(J^\gamma)^{-1}(g, h)_X \in L^2(0, T; X)$ and $(J^\gamma)^{-1}(g, h)_X = ((J^\gamma)^{-1} g, h)_X$.
- **Note**: In addition to the scalar codomain $L^2(0, T)$ (rather than $L^2(0, T; X)$), allowing $h$ to depend on $t \in (0, T)$ violates the product rule for fractional/ordinary differentiation: already on $X = \mathbb{R}$ with $\gamma = 1$, $T = 1$, $G(t) = 1$, $g(t) = t = J^1 G(t)$, and $h(t) = t$, one has $(J^1)^{-1}(g, h)_X(t) = \frac{\mathrm{d}}{\mathrm{d}t}(t^2) = 2t \neq t = ((J^1)^{-1} g(t), h(t))_X$. All applications in the paper pair $g(t)$ with a time-independent test vector $\psi \in X$.
- **Counterexample**: `Papers.arxiv_2606_31113.lem1_1_false_of_time_varying` (`ForwardProblem.lean`).
- **Formalized statement**: `Papers.arxiv_2606_31113.memRLSobolev_inner` and `Papers.arxiv_2606_31113.rlDeriv_inner_ae` (`ForwardProblem.lean`) for a constant vector $h \in X$.

## Source & Attribution

- **Title**: *Uniqueness for an inverse problem of determining order and temporal factor of the source for time-fractional evolution equations*
- **Author(s)**: Ravshan Ashurov, Masahiro Yamamoto
- **Copyright**: Copyright © 2026 Ravshan Ashurov, Masahiro Yamamoto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.31113v1 (`arXiv:2606.31113v1`); DOI: https://doi.org/10.1088/1361-6420/aec043; *Inverse Problems*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, example, and mathematical remark in `main.tex` (`arXiv:2606.31113`, lines 1–1134) is formalized in Lean 4 inside `namespace Papers.arxiv_2606_31113` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms or unproved hypotheses.

Generalizations established in the formalization include:
- Working over arbitrary real or complex Hilbert spaces (`RCLike 𝕜`, `[InnerProductSpace 𝕜 X]`, `[CompleteSpace X]`), and allowing two distinct Hilbert spaces `X` and `Y` in the order-identification theorems (Theorem 1.1 Part 1 and Theorem 1.2).
- Extending the forward problem (Lemma 2.3), spectral remainder decompositions (Lemma 2.4, Lemma 2.5, Lemma 2.6), Inverse Problem 2 (Theorem 1.3), $\mathcal{P}_0$ identification (Corollary 1.4), zero-limit obstructions (Theorem 1.6), and orthogonal smoothing (Proposition 1.8) uniformly to all orders $0 < \alpha < 2$ (and $1/2 < \alpha < 2$ for Theorem 1.5 and Corollary 1.7).

Four statement discrepancies in the compiled source are documented with explicit counterexamples and amended theorems in `## Formalization Notes`.

## Shared Mathematical Prerequisites (`PaperLib/`)

Two paper-independent modules provide general spectral and fractional-calculus foundations:
- `PaperLib.Analysis.Spectral.CompactInverse`: positive-definite unbounded operators (`LinearPMap.IsPositiveDefinite`), compact-inverse predicates (`LinearPMap.HasCompactInverse`), discrete spectral enumeration (`LinearPMap.compactInverseEigval`, `LinearPMap.compactInverseEigProj`), Parseval and $\mathcal{D}(A)$ / $\mathcal{D}(A^2)$ characterizations, Cauchy–Schwarz eigenseries bounds, and the canonical infinite-dimensional unbounded model `LinearPMap.harmonicMulOp` on $\ell^2(\mathbb{N}, \mathbb{R})$.
- `PaperLib.Analysis.FractionalCalculus.RiemannLiouvilleL2`: negative-axis $O(\xi^{-2})$ decay and uniform $L^1$ kernel bounds for $t^{\alpha-1} E_{\alpha,\alpha}(-\lambda t^\alpha)$, causal Volterra convolution (`MeasureTheory.causalConv`) with $L^1$/$L^2$ Young inequalities, and the Riemann–Liouville fractional Sobolev space $H_\alpha(0, T; E) = J^\alpha L^2(0, T; E)$ (`MeasureTheory.MemRLSobolev`) with inverse derivative $\partial_t^\alpha = (J^\alpha)^{-1}$ (`MeasureTheory.rlDeriv`), continuity / zero-trace for $\alpha > 1/2$, and $H_{1+\sigma}$ characterization (1.2).

## Paper Module Map (`Papers/arxiv-2606.31113/`)

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2606.31113.lean` | Top-level umbrella module re-exporting all nine paper modules. |
| `Papers/arxiv-2606.31113/AdmissibleClasses.lean` | Admissible source classes $\mathcal{P}$, $\mathcal{P}_1$, $\widetilde{\mathcal{P}}$, $\widetilde{\mathcal{P}}_1$, $\widetilde{\mathcal{P}}_1^{\mathrm{min}}$, $\mathcal{P}_0$, and piecewise constant classes on $[0, T]$; inclusions and counterexamples; uniform $O(s^{m+\varepsilon})$ remainder bound (Lemma 3.1); fractional-integral asymptotics near $t = 0^+$; one-term and two-term power-asymptotic identification (Lemmas 3.2, 3.3). |
| `Papers/arxiv-2606.31113/ForwardProblem.lean` | Forward evolution problem (1.3) (`MemL2Domain`, `IsFractionalEvolutionSol`), convolution fractional-derivative commutation (Lemma 2.1), scalar-product commutation and time-varying counterexample (Lemma 2.2), and Mittag-Leffler eigenseries solution (`fractionalEvolutionSol`, Lemma 2.3, (2.3)). |
| `Papers/arxiv-2606.31113/SpectralRemainder.lean` | First-order and second-order spectral remainders $R_{p,\alpha}$ (`remOrderOne`, Lemma 2.4, (2.4)) and $S_{p,\alpha}$ (`remOrderTwo`, Lemma 2.6, (2.11)), and fractional differentiation / $H_\gamma(0, T; \mathbb{k})$ estimates (Lemma 2.5). |
| `Papers/arxiv-2606.31113/InverseProblemOne.lean` | Small-time expansion on $\mathcal{P}$, same-interval order identification (Theorem 1.1 Part 1), joint order-and-source uniqueness (Theorem 1.1 Part 2), cross-interval counterexample to Part 2 without the same-interval hypothesis, and non-vacuity witnesses. |
| `Papers/arxiv-2606.31113/CrossIntervalOrder.lean` | Two-term small-time expansion on $\widetilde{\mathcal{P}}$, cross-interval order identification (Theorem 1.2 repaired with $\langle A\psi, f \rangle_{\mathbb{k}} \ne 0$ and $\langle B\psi', f' \rangle_{\mathbb{k}} \ne 0$), four-mode counterexample when $\langle A\psi, f \rangle_{\mathbb{R}} = 0$, and witnesses. |
| `Papers/arxiv-2606.31113/InverseProblemTwo.lean` | Supremum norm `supNormOnIcc` on $C[0, T]$ and existence, uniqueness, and two-sided Lipschitz stability for Inverse Problem 2 (Theorem 1.3, (1.10)) via Bielecki-weighted Volterra contraction and fractional Gronwall inequality. |
| `Papers/arxiv-2606.31113/ZeroOrderUniqueness.lean` | Simultaneous identification in $\mathcal{P}_0$ (Corollary 1.4), higher-order $H_\gamma$ regularity of $\partial_t^\alpha R_{p,\alpha}$, extra-$H_\theta$ obstruction (Theorem 1.5), and $t \to 0^+$ zero-limit obstructions via both the evolution equation and the Volterra equation (Theorem 1.6 and Section 5 remark). |
| `Papers/arxiv-2606.31113/SobolevRegularity.lean` | Piecewise constant source vanishing (Corollary 1.7), equivalence between $p \in L^2(0, T; \mathbb{k})$ and $H_\alpha(0, T; \mathbb{k})$ scalar-product observations, and $H_{2\alpha-\varepsilon}(0, T; \mathbb{k})$ orthogonal smoothing (Proposition 1.8). |
| `Papers/arxiv-2606.31113/NonzeroInitialExample.lean` | Section 1 nonzero-initial-data PDE counterexample (`IsShiftedFractionalEvolutionSol`, `nonzero_initial_nonuniqueness_example`) on $L^2(0, 1)$ with the genuine Dirichlet Laplacian `negDirichletLaplacianL2 (TauCeti.PDE.intervalDomain 0 1)`. |

## Source-to-Lean Correspondence Summary

- **Section 1 & Section 2 Fractional Spaces and Key Lemmata**:
  - $H_\alpha(0, T; X)$, $\partial_t^\alpha = (J^\alpha)^{-1}$, (1.1) continuity/trace for $\alpha > 1/2$, (1.2): `MeasureTheory.MemRLSobolev`, `MeasureTheory.rlDeriv`, `MeasureTheory.exists_continuousOn_eq_ae_of_memRLSobolev`, `MeasureTheory.memRLSobolev_one_add_iff`.
  - Forward problem (1.3): `IsFractionalEvolutionSol`, `eq_ae_of_isFractionalEvolutionSol`.
  - Lemma 2.1: `riemannLiouvilleIntegral_causalConv_ae`, `eq_causalConv_of_riemannLiouvilleIntegral_eq_causalConv_ae`, `MeasureTheory.rlDeriv_causalConv_ae`.
  - Lemma 2.2: `lem1_1_false_of_time_varying` (counterexample), `memRLSobolev_inner`, `rlDeriv_inner_ae` (repaired for constant $h \in X$).
  - Lemma 2.3 & (2.3): `fractionalEvolutionSol`, `isFractionalEvolutionSol_fractionalEvolutionSol`, `tendsto_partialSum_fractionalEvolutionSol`, `continuousOn_fractionalEvolutionSol`.
  - Lemma 2.4 & (2.4): `remOrderOne`, `inner_fractionalEvolutionSol_eq_add_remOrderOne`, `norm_remOrderOne_le`, `norm_remOrderOne_le_of_memLp_top`.
  - Lemma 2.5: `rlDeriv_inner_fractionalEvolutionSol_ae`, `rlDeriv_self_inner_fractionalEvolutionSol_ae`, `norm_tsum_rpow_mul_mittagLeffler_inner_le`, `memRLSobolev_remOrderOne`, `eLpNorm_rlDeriv_remOrderOne_le`.
  - Lemma 2.6 & (2.11): `remOrderTwo`, `inner_fractionalEvolutionSol_eq_add_remOrderTwo`, `norm_remOrderTwo_le`, `norm_remOrderTwo_le_of_memLp_top`.
- **Section 1 & Section 3 Admissible Classes and Inverse Problem 1**:
  - Classes $\mathcal{P}, \mathcal{P}_1, \widetilde{\mathcal{P}}, \widetilde{\mathcal{P}}_1, \mathcal{P}_0$: `IsInClassP`, `IsInClassP1`, `IsInClassPTilde`, `IsInClassPTilde1`, `IsInClassPTilde1Minimal`, `IsInClassP0`, `IsInClassP1.isInClassP`, `IsInClassPTilde1Minimal.isInClassPTilde`, `isInClassPTilde1_one_add_id_not_isInClassPTilde`, `isInClassPTilde1_one_add_rpow_not_isInClassPTilde`.
  - Lemma 3.1: `norm_sub_le_mul_rpow_of_isInClassP`, `norm_sub_le_mul_rpow_on_Icc_one_of_isInClassP`, `isBigO_sub_of_isInClassP`.
  - Lemmas 3.2 & 3.3: `eq_of_rpow_smul_add_isLittleO_eq`, `eq_of_two_rpow_smul_add_isLittleO_eq`.
  - Theorem 1.1: `eq_of_isInClassP_inner_fractionalEvolutionSol_eq` (Part 1), `uniq_of_isInClassP_inner_fractionalEvolutionSol_eq` & `uniq_on_Ioo_of_isInClassP_inner_fractionalEvolutionSol_eq` (Part 2), `thm1_part2_false_without_same_interval` (counterexample without same-interval restriction).
  - Theorem 1.2: `eq_of_isInClassPTilde_inner_fractionalEvolutionSol_eq`, `eq_of_isInClassPTilde_mem_Ioo_union_inner_fractionalEvolutionSol_eq`, `uniq_of_isInClassPTilde_inner_fractionalEvolutionSol_eq`, `thm11_false_without_inner_apply_ne_zero` (counterexample without $\langle A\psi, f \rangle \ne 0$).
- **Section 1 Example (Nonzero Initial Data)**:
  - Lines 342–407: `negDirichletLaplacianL2`, `IsShiftedFractionalEvolutionSol`, `isShiftedFractionalEvolutionSol_example`, `nonzero_initial_nonuniqueness_example`.
- **Section 1 & Section 4 Zero-Order Class $\mathcal{P}_0$ and Smoothing**:
  - Corollary 1.4: `uniq_of_inner_fractionalEvolutionSol_eq_of_isInClassP0`, `uniq_of_inner_fractionalEvolutionSol_eq_of_isInClassP0_of_lt_two`.
  - Theorem 1.5: `eq_zero_on_Ioo_of_memRLSobolev_rlDeriv_inner_of_isInClassP0`, `eq_zero_at_zero_of_memRLSobolev_rlDeriv_inner`.
  - Theorem 1.6 & Remark (`main.tex:1026–1027`): `eq_zero_on_Ioo_of_tendsto_rlDeriv_inner_of_isInClassP0`, `eq_zero_at_zero_of_tendsto_rlDeriv_inner`, `tendsto_fractionalEvolutionSol_nhdsGT_zero_of_continuousOn`, `eq_zero_at_zero_of_tendsto_rlDeriv_inner_via_volterra`.
  - Corollary 1.7: `ae_eq_zero_of_isPiecewiseConstantOn_of_memRLSobolev_rlDeriv`, `eq_zero_on_Ico_of_isPiecewiseConstantIcoOn_of_memRLSobolev_rlDeriv`, `eq_zero_on_Ioo_of_isPiecewiseConstantIcoOn_of_memRLSobolev_rlDeriv`.
  - Proposition 1.8: `memRLSobolev_inner_fractionalEvolutionSol_of_inner_eq_zero`.
- **Section 1 & Section 5 Inverse Problem 2**:
  - Theorem 1.3 & (1.10): `inverseProblemTwo_exists_unique_stability`, `inverseProblemTwo_pointwise_exists_unique_stability`.
