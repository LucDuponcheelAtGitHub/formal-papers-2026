# Commuting Analytic and Co-Analytic Toeplitz Operators on the Harmonic Bergman Space

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Commuting analytic and co-analytic Toeplitz operators on the harmonic Bergman space*
- **Author(s)**: Xianchi Tian, Jiawei Wang, and Xianfeng Zhao
- **Source**: https://arxiv.org/abs/2609.14635
- **Source Paper License**: CC0-1.0 (https://creativecommons.org/publicdomain/zero/1.0/)
- **Copyright**: Dedicated to the public domain under CC0-1.0.
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source work. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Authors**: Xianchi Tian, Jiawei Wang, Xianfeng Zhao
- **Source**: `arXiv:2609.14635v2` (`Commuting-analytic-and-coanalytic-Toeplitz-operators-on-the-harmonic-Bergman-space-v11.tex`)
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — no custom axioms or external theorem stubs.

## Overview and Scope

This formalization proves Tian–Wang–Zhao's characterization of commuting analytic and co-analytic Toeplitz operators on the harmonic Bergman space $L_h^2(\mathbb{D}, \mathrm{d}A)$, resolving the open problem posed by Choe and Lee (1999): for symbols $f, g \in L_a^2(\mathbb{D})$, the densely defined Toeplitz operators $T_f$ and $T_{\bar{g}}$ commute on $L_h^2(\mathbb{D})$ if and only if at least one of $f$ or $g$ is constant on $\mathbb{D}$.

All formal definitions, lemmas, and theorems in Sections 1–3 of the compiled manuscript are formalized on genuine analytic and harmonic Bergman spaces (`Complex.DiskBergmanSpace 2` and `Complex.DiskHarmonicBergmanSpace 2`) over the open unit disc with normalized area measure `Complex.diskAreaMeasure`. The informal closing remark noting an extension to standard weighted harmonic Bergman spaces $L_h^2(\mathbb{D}, \mathrm{d}A_\alpha)$ ($\alpha > -1$) has no formal theorem statement in the paper and is outside the scope of this formalization.

## Mathematical Components

The formalization builds on reusable analytic infrastructure in `PaperLib`:

- **Bergman Hilbert structure and projections** (`PaperLib.Analysis.Complex.DiskSpace.BergmanProjection`): Hilbert space structure on `Complex.DiskBergmanSpace 2` ($A^2(\mathbb{D})$), monomial orthonormal basis $\{\sqrt{n+1}\, z^n\}$, reproducing kernel $(1 - \bar{z} w)^{-2}$, orthogonal Bergman projection $P \colon L^2(\mathbb{D}, \mathrm{d}A) \to A^2(\mathbb{D})$, and continuous $L^1(\mathbb{D}, \mathrm{d}A) \to C(\mathbb{D})$ integral extension.
- **Harmonic Bergman spaces and projections** (`PaperLib.Analysis.Complex.DiskSpace.{HarmonicBergman,HarmonicBergmanProjection}`): Banach and Hilbert harmonic Bergman spaces `Complex.DiskHarmonicBergmanSpace p` ($b^p(\mathbb{D})$), orthogonal splitting $b^2(\mathbb{D}) = z A^2(\mathbb{D}) \oplus \overline{A^2(\mathbb{D})}$, two-sided orthonormal basis, harmonic reproducing kernel $R_z(w) = (1 - \bar{z} w)^{-2} + (1 - z \bar{w})^{-2} - 1$, orthogonal projection $Q \colon L^2(\mathbb{D}, \mathrm{d}A) \to b^2(\mathbb{D})$, identity $Qf = Pf + \overline{P(\bar{f})} - (Pf)(0)$, and compact-open continuous $L^1$ extension.
- **Fourier positive definiteness of the exponential kernel** (`PaperLib.Analysis.Fourier.ExponentialKernel`): Cauchy–Lorentz Fourier inversion of $e^{-a|t|}$ ($a > 0$) and positive definiteness of finite Hermitian quadratic forms $\sum_{i,j} \bar{c}_i c_j e^{-a|x_j - x_i|}$.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: $L_h^2(\mathbb{D})$, $T_\varphi$, Question 1.1 | [`Toeplitz.lean`](Papers/arxiv_2609_14635/Toeplitz.lean) | `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.harmonicPolySubmodule`, `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.harmonicToeplitzPoly`, `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.harmonicToeplitzL1`, `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.ToeplitzCommutes` |
| Section 2: Lemma 2.1, Lemma 2.2, Lemma 2.3 | [`Toeplitz.lean`](Papers/arxiv_2609_14635/Toeplitz.lean) | `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.lemma_projection`, `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.lemma_bergmanProj_continuous`, `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.lemma_harmonicProj_conjugation` |
| Section 3 (Part 1): WLOG normalization, Taylor-coefficient matching, kernel row system (4), symmetrized double series (8) | [`Toeplitz.lean`](Papers/arxiv_2609_14635/Toeplitz.lean) | `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.toeplitzCommutes_sub_const_iff`, `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.kernelQ`, `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.kernelV`, `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.toeplitzKernel`, `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.summable_kernelV_mul_taylorPair`, `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.coeff_toeplitz_monomial_eq`, `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.tsum_toeplitzKernel_mul_eq_zero`, `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.tsum_symm_quadratic_eq_zero` |
| Section 3 (Part 2): Finite quadratic form $S_N = \mathrm{I}_1 + \mathrm{I}_2$, positivity (9), analytic vanishing of $F(z)$ | [`QuadraticForm.lean`](Papers/arxiv_2609_14635/QuadraticForm.lean) | `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadWeightV`, `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadWeightQ`, `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadFormSum`, `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadFormTermOne`, `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadFormTermTwo`, `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadFormTermOne_le_re_quadFormSum`, `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadFormSeries`, `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.eq_zero_of_symm_quadratic_tsum_eq_zero` |
| Section 3 (Part 3) & Theorem 1.2: Conjugation symmetry on $\bar{z}^n$, coefficient vanishing, main equivalence, and witnesses | [`MainTheorem.lean`](Papers/arxiv_2609_14635/MainTheorem.lean) | `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.taylorCoeff_mul_conj_eq_zero_of_commute_monomial`, `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.commute_monomial_swap_of_commute_conjMonomial`, `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.taylorCoeff_mul_conj_eq_zero_of_toeplitzCommutes`, `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.theorem_main`, `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.theorem_main_iff_smul_one`, `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.witness_commutes_unbounded_with_const`, `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.witness_not_commutes_monomial_one` |
| Paper umbrella | [`../arxiv-2609.14635.lean`](Papers/arxiv_2609_14635/) | Re-exports `Toeplitz`, `QuadraticForm`, and `MainTheorem` |

## Verification

- Build and lint: `lake build` and `lake exe runLinter --no-build`
- Axiom and module checks: `lake exe axioms --module 'Papers.arxiv_2609_14635'` and `lake exe module-system PaperLib Papers`
