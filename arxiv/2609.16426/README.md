# Sharp Bounds in the Ionescu--Wainger Multiplier Theorem for Canonical Fractions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Wojciech Słomian, *Sharp bounds in Ionescu--Wainger multiplier theorem for canonical fractions* (`arXiv:2609.16426`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Sharp bounds in Ionescu--Wainger multiplier theorem for canonical fractions*
- **Author(s)**: Wojciech Słomian
- **Copyright**: Copyright © 2026 Wojciech Słomian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.16426 (`arXiv:2609.16426v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Results

This formalization covers all definitions, constructions, intermediate arguments, and original theorems proved in `main.tex` (Sections 1–5) under standard Lean axioms. Prior background theorems from Kosz, Mirek, Słomian, and Zhang (`arXiv:2606.12663`, quoted as `thm:IW:upper` and `thm:IW:lower` in the Introduction for context) are not dependencies of the proof and are not re-proved here. In Section 4, the asymptotic prime-block equivalences $\log Q_K \simeq_p K \log K$ and $K \simeq_p \log N_K / \log \log N_K$ are proved unconditionally from Mathlib's Chebyshev two-sided prime bounds (`Mathlib.NumberTheory.Chebyshev`), which directly yield the lower bound without requiring the sharp Prime Number Theorem constant.

### Main Lean Declarations (`namespace Papers.arxiv_2609_16426`)

- **Main Theorem (`thm:IW:lower_new`)**: `ionescuWainger_sharp_lower_bound` (and `ionescuWainger_sharp_lower_bound_forall`) in `Papers/arxiv_2609_16426/MainTheorem.lean` — for every $p \in (1, \infty) \setminus \{2\}$, there exist $c_p \in (0, 1)$ and $C_p > 0$ depending only on $p$ such that for any Schwartz multiplier $\mathfrak{m} \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ supported in $[-1/2, 1/2]$ with $\mathfrak{m}(0) = 1$ and any scale sequence $0 < \varepsilon_N \leq N^{-2}$, infinitely many $N \in \mathbb{N}$ satisfy
  $$\|\mathcal{F}_{\mathbb{Z}}^{-1}(\Delta_{\varepsilon_N, \mathcal{R}_{\leq N}}[\mathfrak{m}]\mathcal{F}_{\mathbb{Z}}(\cdot))\|_{\ell^p(\mathbb{Z}) \to \ell^p(\mathbb{Z})} \geq C_p N^{c_p / \log\log N}.$$
- **Joint Non-Vacuity**: `nonempty_standing_hypotheses` (with explicit `canonicalTestMultiplier`) in `Papers/arxiv_2609_16426/MainTheorem.lean`.
- **One-Dimensional Lower Bound (`lem:one-dimensional-lower`)**: `one_dim_lower` and `one_dim_lower_of_theta`, together with the exact two-point operator norm `twoPointSubAvgOpNorm_eq_franchettiConst` (`eq:two-point-exact-norm`), strict Franchetti bound `one_lt_franchettiConst`, and the $\ell^2$ exact norm `zmodLpOpNorm_subAvgZMod_two_eq_one`, in `Papers/arxiv_2609_16426/OneDimBound.lean`.
- **CRT Structure & Prime-Block Asymptotics (Section 4 & `eq:kernel operator`)**: `projCanonicalZModLM_pred_eq_sub` ($P_{Q-1}^{(Q)} = I - D_Q$), `projPrimitiveZMod_eq_conv_primitiveKernel`, `projPrimitiveZMod_crtTensorProd`, `prod_subAvgZModOpNorm_le_projPrimitive`, `log_primeBlockProd_isTheta`, `blockCount_isTheta_log_div_log_log`, and `exists_exp_rate_le_pow_sub_one` in `Papers/arxiv_2609_16426/StructureCRT.lean`.
- **Transference Inequality (`eq:3:trans`, Section 3)**: `zmodLpOpNorm_projCanonical_le_ionescuWaingerOpNorm` via the band-limited Schwartz test function `bandlimitedTestSchwartz`, Poisson summation `discreteFourier_transferSeq`, support isolation `ionescuWaingerOp_transferSeq_eq`, and Riemann-sum convergence in `Papers/arxiv_2609_16426/Transference.lean`.

## Module Structure

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv_2609_16426.lean` | Umbrella export of the formalization |
| `Papers/arxiv_2609_16426/Defs.lean` | Characters, $\mathcal{R}_{\leq N}$ separation, $\Delta_{\varepsilon,\mathcal{R}_{\leq N}}$, $\mathcal{F}_{\mathbb{Z}}$, $\mathcal{F}_{\mathbb{Z}/Q\mathbb{Z}}$, $P_N^{(Q)}$, $D_Q$, $E_q$, $C_p(\theta)$ |
| `Papers/arxiv_2609_16426/SeqOperators.lean` | Mathlib `lp` lift `ionescuWaingerCLM`, kernel $\ell^1(\mathbb{Z})$ summability via Schwartz decay, and `ionescuWaingerOpNorm` |
| `Papers/arxiv_2609_16426/ZModOperators.lean` | Mathlib `Lp` with normalized counting measure on `ZMod Q` and finite-group operators |
| `Papers/arxiv_2609_16426/TwoPointOperators.lean` | Mathlib `Lp` on `(Fin 2, twoPointMeasure θ)` and `twoPointSubAvgCLM` |
| `Papers/arxiv_2609_16426/OneDimBound.lean` | Section 5: $\ell^2$ norm $= 1$, exact two-point norm $C_p(\theta) > 1$, embedding $U_q$, and `one_dim_lower` |
| `Papers/arxiv_2609_16426/StructureCRT.lean` | Section 4: $P_{Q-1}^{(Q)} = I - D_Q$, convolution kernel, CRT tensor factorization, Chebyshev asymptotics |
| `Papers/arxiv_2609_16426/Transference.lean` | Section 3: Poisson summation, support isolation, Riemann-sum convergence, transference inequality |
| `Papers/arxiv_2609_16426/MainTheorem.lean` | Theorem 1.5 (`ionescuWainger_sharp_lower_bound`) and standing-hypothesis non-vacuity |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2609_16426'
```
