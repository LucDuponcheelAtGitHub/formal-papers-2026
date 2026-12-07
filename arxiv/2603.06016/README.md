# On the Spectrum of Diophantine Exponents of Lattices (`arXiv:2603.06016v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Section 6, Lemma 6, line 728 of `weak_exp_spectrum_eng.tex` (`arXiv:2603.06016v1`) — quantifier order of $c > 0$ and $\mathbf{E} \in \mathbf{B}$**:
   Lemma 6 states that for every $\varepsilon > 0$ there exists a constant $c = c(\varepsilon) > 0$ such that for Lebesgue-almost every $\mathbf{E} \in \mathbf{B}$, every $\mathbf{x} \in \Lambda_{\mathbf{E}} \setminus (\mathbb{Z}\mathbf{v}_1 + \mathbb{Z}\mathbf{v}_2)$ satisfies $\Pi(\mathbf{x}) > c / \log^{1+\varepsilon}(1 + |\mathbf{x}|)$. The Borel–Cantelli argument in lines 735–1062 establishes that for Lebesgue-almost every $\mathbf{E} \in \mathbf{B}$ only finitely many dyadic shell events fail, yielding a positive constant $c = c(\mathbf{E}, \varepsilon) > 0$ depending on $\mathbf{E}$ rather than a uniform constant $c(\varepsilon) > 0$ across almost all of $\mathbf{B}$. Indeed, in dimension $d = 3$ with $\mathbf{v}_1 = (1, 1, 7/12)$, $\mathbf{v}_2 = (2, 1, 5/6)$, and $\mathbf{b}_1 = (1, 1, 10)$ (where $(\mathbf{v}_1, \mathbf{v}_2, \mathbf{e}_1)$ is linearly independent throughout $\mathbf{B}$), for every $c > 0$ the positive-measure sub-box of $\mathbf{e}_1$ with $e_{1,1}$ sufficiently close to $3/2$ makes the first coordinate of $-3\mathbf{v}_1 + 2\mathbf{e}_1 \in \Lambda_{\mathbf{E}} \setminus (\mathbb{Z}\mathbf{v}_1 + \mathbb{Z}\mathbf{v}_2)$ arbitrarily small while keeping $\|-3\mathbf{v}_1 + 2\mathbf{e}_1\|_\infty \le 21$, violating $\Pi(\mathbf{x}) > c / \log^{1+\varepsilon}(1 + \|\mathbf{x}\|_\infty)$ on a positive-measure subset of $\mathbf{B}$ (both for the shell box $b_{i,j} \le |x_j| \le b_{i,j} + 1$ of line 716 and the unit cube $b_{i,j} \le x_j \le b_{i,j} + 1$ used in lines 718, 946, 966, and 991).
   - Lean witnesses and amended statements (in `Papers/arxiv_2603_06016/MetricLemma.lean`): `not_exists_uniform_const_ae_unitProductCube` and `not_exists_uniform_const_ae_absShellProductCube` refute the uniform-$c$ statement in $d = 3$, and `ae_exists_pos_const_coordGeomMean_gt_unitProductCube` and `ae_exists_pos_const_coordGeomMean_gt_absShellProductCube` prove the pointwise-$c(\mathbf{E}, \varepsilon) > 0$ statement on both box formulations (which suffices directly for Lemma 5 and Theorems 1 and 2 via `exists_mem_unitProductCube_coordGeomMean_gt`).

2. **Section 7, line 1107 of `weak_exp_spectrum_eng.tex` (`arXiv:2603.06016v1`) — regular exponent of Construction A lattice $\Gamma_{\theta,\theta}$**:
   In Section 7, for $\beta \ge 0$, $a_0 = 1$, $a_{k+1} = \lfloor q_k^\beta \rfloor + 1$, and $\theta = [a_0; a_1, a_2, \ldots]$, line 1107 states $\omega(\Gamma_{\theta,\theta}) = \delta = \frac{\beta - 1}{2}$, and line 1109 then chooses $\delta \ge n / 2$ (i.e. $\beta \ge n + 1$). Under Definition 1 ($\Pi(\mathbf{x}) = |x_1 x_2|^{1/2}$ in $\mathbb{R}^2$), $\Pi((q_k\theta - p_k, q_k + \theta p_k)) \asymp (q_k^{-(\beta+1)} \cdot q_k)^{1/2} = q_k^{-\beta/2}$ while $\|(q_k\theta - p_k, q_k + \theta p_k)\|_\infty \asymp q_k$, so the value of the regular exponent is $\omega(\Gamma_{\theta,\theta}) = \frac{\beta}{2}$ (equivalently, $\theta$ has irrationality exponent $\mu(\theta) = \beta + 2$ since $q_{k+1} \asymp q_k^{\beta + 1}$, giving $\omega(\Gamma_{\theta,\theta}) = (\mu(\theta) - 2)/2 = \beta / 2$). In particular, at $\beta = 0$, the expression $(\beta - 1)/2 = -1/2 < 0$ contradicts Minkowski's bound $\omega(\Lambda) \ge 0$.
   - Lean witness and amended statement (in `Papers/arxiv_2603_06016/PlanarConstructions.lean`): `diophantineExponent_planarLattice_regularCFReal_zero_ne` proves $\omega(\Gamma_{\theta,\theta}) \ne -1/2$ at $\beta = 0$, and `diophantineExponent_planarLattice_regularCFReal` proves $\omega(\Gamma_{\theta,\theta}) = \beta / 2$ for all $\beta \ge 0$ (choosing $\beta = 2\delta = (n + 2)r + n \ge 0$ in `SpectrumProofs.lean` yields Theorem 1 without further change).

## Source & Attribution

- **Title**: *On the spectrum of Diophantine exponents of lattices*
- **Author(s)**: Oleg N. German
- **Copyright**: Copyright © 2026 Oleg N. German (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.06016 (`arXiv:2603.06016v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, remarks, lemmas, and main theorems (Theorems 1 and 2, Lemmas 1–6, the Section 3 remark on $\mathbf{L}$-hyperbolic minima, and the Section 7 planar continued-fraction constructions) of Oleg N. German, *On the spectrum of Diophantine exponents of lattices* (`arXiv:2603.06016v1`, `weak_exp_spectrum_eng.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no custom axioms.

## Module-to-Section Correspondence

| Module | Source Section(s) | Main Declarations |
|---|---|---|
| `Papers/arxiv_2603_06016/Exponents.lean` | §1 | `coordGeomMean`, `irrationalityMeasure`, `diophantineExponent`, `weakUniformExponent`, `regularExponentSpectrum`, `weakUniformExponentSpectrum` |
| `Papers/arxiv_2603_06016/HyperbolicMinima.lean` | §2 | `IsHyperbolicMinimum`, `IsHyperbolicMinimumWRT`, `IsSuccessiveHyperbolicMinimaSeq`, `diophantineExponent_eq_sSup_of_isSuccessiveHyperbolicMinimaSeq`, `weakUniformExponent_eq_sSup_of_isSuccessiveHyperbolicMinimaSeq` |
| `Papers/arxiv_2603_06016/TwoDimForms.lean` | §3 (part 1) | `formsGeomMean`, `formsDiophantineExponent`, `formsWeakUniformExponent`, `formsDiophantineExponent_eq_max` (Lemma 1) |
| `Papers/arxiv_2603_06016/TwoDimFormsShift.lean` | §3 (part 2) | `formsWeakUniformExponent_eq` (Lemma 2), `IsFormsHyperbolicMinimum`, `IsFormsHyperbolicMinimumWRT`, `IsSuccessiveFormsHyperbolicMinimaSeq`, `formsDiophantineExponent_eq_sSup_of_isSuccessiveFormsHyperbolicMinimaSeq`, `formsWeakUniformExponent_eq_sSup_of_isSuccessiveFormsHyperbolicMinimaSeq` |
| `Papers/arxiv_2603_06016/HyperbolicShift.lean` | §3 (Lemma 3) | `hyperbolicDiag`, `hyperbolicShiftLattice`, `diophantineExponent_hyperbolicShiftLattice`, `ae_isLogBadlyApproximable_hyperbolicShiftLattice` (Lemma 3) |
| `Papers/arxiv_2603_06016/MetricLemma.lean` | §6 | `unitProductCube`, `absShellProductCube`, `basisFamily`, `complementLattice`, `ae_exists_pos_const_coordGeomMean_gt_unitProductCube`, `ae_exists_pos_const_coordGeomMean_gt_absShellProductCube`, `exists_mem_unitProductCube_coordGeomMean_gt` (Lemma 6) |
| `Papers/arxiv_2603_06016/SubspaceLift.lean` | §§4–5 | `liftForms`, `liftLinearMap`, `liftedSubspace`, `liftedLattice`, `norm_liftLinearMap`, `coordGeomMean_liftLinearMap` (Lemma 4), `exists_pos_basis_liftedLattice`, `exists_unitProductCube_linearIndependent`, `diophantineExponent_complementLattice_eq_max`, `weakUniformExponent_complementLattice_eq_max` (Lemma 5) |
| `Papers/arxiv_2603_06016/PlanarConstructions.lean` | §7 (Construction A) | `planarLattice`, `regularCFReal`, `diophantineExponent_planarLattice_regularCFReal`, `weakUniformExponent_planarLattice_regularCFReal_zero` |
| `Papers/arxiv_2603_06016/PlanarWeakConstructions.lean` | §7 (Construction B, sequences) | `weakCFDigitsA`, `weakCFDigitsB`, `weakCFCombinedDen`, `weakCFSeqVec`, `weakCF_product_lower_all`, `weakCF_upper_on_seqVec` |
| `Papers/arxiv_2603_06016/PlanarWeakSpectrum.lean` | §7 (Construction B, minima & $d=2$) | `exists_successiveHyperbolicMinima_planarLattice_weakCF`, `weakUniformExponent_planarLattice_weakCF`, `regularExponentSpectrum_two`, `weakUniformExponentSpectrum_two` |
| `Papers/arxiv_2603_06016/SpectrumProofs.lean` | §§1, 7 (Main Theorems) | `regularExponentSpectrum_eq_Ici` (Theorem 1), `weakUniformExponentSpectrum_eq_Ici` (Theorem 2) |
| `Papers/arxiv_2603_06016.lean` | Top-level export | Exports all modules of the formalization |
