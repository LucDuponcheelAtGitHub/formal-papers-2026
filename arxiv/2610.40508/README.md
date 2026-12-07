# Differentiation and Shift Property Characterisations of the Group Fourier Transform on the Heisenberg Group

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Differentiation and Shift Property Characterisations of the Group Fourier Transform on the Heisenberg Group*
- **Author(s)**: R. Lakshmi Lavanya
- **Copyright**: Copyright © 2026 R. Lakshmi Lavanya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.40508 (`arXiv:2610.40508v2`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization inside `namespace Papers.arxiv_2610_40508` of all definitions, lemmas, propositions, theorems, and corollaries in R. Lakshmi Lavanya's preprint *Differentiation and Shift Property Characterisations of the Group Fourier Transform on the Heisenberg Group* (`arXiv:2610.40508`), proven unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The paper characterizes the group Fourier transform $f \mapsto (\pi_\lambda(f))_{\lambda \in \mathbb{R}^*}$ on the $(2n+1)$-dimensional Heisenberg group $\mathbb{H}^n$ as the unique continuous linear operator $B : L^1(\mathbb{H}^n) \to L^\infty_{\mathrm{weak}}$ satisfying the Heisenberg Dirac delta property together with either:
1. **The Heisenberg differentiation property** (`heisenberg_diff_char`, Theorem 4.2): $B(i X_j f)(\lambda) = \lambda B(f)(\lambda) Q_j$ and $B(-Y_j f)(\lambda) = B(f)(\lambda) P_j$ for Schwartz functions $f \in \mathcal{S}(\mathbb{H}^n)$; or
2. **The Heisenberg shift property** (`heisenberg_shift_char`, Theorem 5.2): $B(R_{(s e_j, 0)} f)(\lambda) = B(f)(\lambda) e^{-i s \lambda Q_j}$ and $B(R_{(i s e_j, 0)} f)(\lambda) = B(f)(\lambda) e^{-s P_j}$ for $f \in L^1(\mathbb{H}^n)$.

Unlike prior results that assumed an integral kernel a priori, the operator $B$ is only assumed to be continuous and linear from $L^1(\mathbb{H}^n)$ into the weak $L^\infty$ operator space $L^\infty_{\mathrm{weak}}$.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2610.40508.lean` | Root export | Publicly imports all 9 formalization modules |
| `Papers/arxiv-2610.40508/Krukowski.lean` | Section 1 (Definitions 1.1–1.6, Theorems 1.4, 1.7) | `IsDiracDeltaSeqR`, `HasDiracDeltaPropR`, `HasTimeDiffPropR`, `krukowski_diff_char`, `IsDiracDeltaFamilyLCA`, `HasDiracDeltaPropLCA`, `HasTimeShiftPropLCA`, `krukowski_shift_char` |
| `Papers/arxiv-2610.40508/Prelims.lean` | Section 2.1 (Group & $\pi_\lambda(f)$) | `HeisenbergHn`, `haarMeasure`, `schrodingerRep`, `norm_schrodingerRep_apply`, `adjoint_schrodingerRep`, `groupFourierTransformHn`, `groupFourierTransformHnCLM` |
| `Papers/arxiv-2610.40508/PrelimsDeriv.lean` | Section 2.2–2.4 (Vector fields, Lemma 2.1, Propositions 2.2, 2.4) | `vecX`, `vecY`, `vecT`, `opQ`, `opP`, `hasDerivAt_schrodingerRep_horizRe`, `hasDerivAt_schrodingerRep_horizIm` (Lemma 2.1), `groupFourierTransformHn_rightTrans` (Proposition 2.4), `groupFourierTransformHn_i_vecX`, `groupFourierTransformHn_neg_vecY` (Proposition 2.2) |
| `Papers/arxiv-2610.40508/KernelRep.lean` | Section 3 (Definitions 3.1–3.2, Proposition 3.3, Definition 3.4, Lemma 3.7) | `hermiteBasis`, `IsHeisenbergDiracDeltaFamily`, `plancherelMeasure`, `WeakLInftyOp`, `groupFourierTransformWeak`, `HasHeisenbergDiracDeltaProp`, `exists_kernelRep` (Lemma 3.7), `HasHeisenbergDiffProp`, `HasHeisenbergShiftProp` |
| `Papers/arxiv-2610.40508/DiffSmooth.lean` | Section 4.1–4.2 (Lemmas 4.3, 4.4) | `IsWeakVecX`, `IsWeakVecY`, `isWeakVecX_of_diffProp`, `isWeakVecY_of_diffProp`, `mollifierFun`, `smoothKernelOp`, `contDiff_smoothKernelOp`, `rawVecX_smoothKernelOp`, `rawVecY_smoothKernelOp` |
| `Papers/arxiv-2610.40508/DiffPDE.lean` | Section 4.2 (Lemma 4.5, Corollary 4.6) | `schrodingerSchwartz`, `eq_comp_schrodingerRep_of_smooth_pde` (Lemma 4.5), `smoothKernelOp_eq_comp_schrodingerRep` (Corollary 4.6) |
| `Papers/arxiv-2610.40508/DiffChar.lean` | Section 4.3 (Lemmas 4.7, 4.8, Theorem 4.2) | `exists_left_mul_schrodingerRep_of_diff` (Lemma 4.7), `diff_kernel_factor_eq_id` (Lemma 4.8), `heisenberg_diff_char` (Theorem 4.2), `heisenberg_diff_char_ae`, `groupFourierTransformWeak_diff_witness` |
| `Papers/arxiv-2610.40508/ShiftChar.lean` | Section 5 (Lemmas 5.3–5.5, Theorem 5.2) | `shiftGenSet`, `shiftProp_at_iff_ae_cov` (Lemma 5.3), `closure_shiftGenSet_eq_top` (Lemma 5.4), `exists_left_mul_schrodingerRep_of_shift` (Lemma 5.5), `heisenberg_shift_char` (Theorem 5.2), `heisenberg_shift_char_ae`, `groupFourierTransformWeak_shift_witness` |
| `Papers/arxiv-2610.40508/DiffShiftEquiv.lean` | Section 6 (Proposition 6.1) | `rightTransSchwartz`, `expIQSchwartz`, `expSPSchwartz`, `heisenbergDiffProp_iff_shiftProp` (Proposition 6.1) |

## Formalization Notes

- **Shrinking-support condition in Definition 1.5 (`IsDiracDeltaFamilyLCA`)**: In Section 1 of the preprint, Definition 1.5 omits the shrinking-support requirement $\mathrm{supp}(\delta_U) \subseteq U$ (which is present in Definition 3.1 for `IsHeisenbergDiracDeltaFamily`). Without `tsupport (δ U) ⊆ U.1`, Theorem 1.7 (`krukowski_shift_char`) fails as stated; `IsDiracDeltaFamilyLCA` includes `tsupport (δ U) ⊆ U.1` so that Theorem 1.7 holds.
- **Regular Haar measure on LCA groups (`[μ.Regular]`)**: In `Krukowski.lean`, `krukowski_shift_char` and `l1FourierTransformCLM` include the typeclass hypothesis `[μ.Regular]` on the Haar measure $\mu$, making explicit the standard Radon measure regularity assumption used for $C_c(G)$ density in $L^1(G, \mu)$ on general (possibly non-second-countable) LCA groups.
- **Nonzero dimension (`[NeZero n]`)**: The Heisenberg group results that rely on the non-abelian bracket $[X_0, Y_0] = -\partial_t$ or commutator generation of the center (`heisenberg_diff_char`, `eq_comp_schrodingerRep_of_smooth_pde`, `smoothKernelOp_eq_comp_schrodingerRep`, `exists_left_mul_schrodingerRep_of_diff`, `heisenberg_shift_char`, `eq_prod_shiftGenSet`, `closure_shiftGenSet_eq_top`, `ae_cov_of_mem_shiftGenSet`) make `[NeZero n]` ($n \ge 1$) explicit, matching the paper's convention $j = 1, \dots, n$.

## Verification

All modules compile cleanly with zero `sorry` placeholders and depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Both main characterisation theorems (`heisenberg_diff_char` and `heisenberg_shift_char`) are paired with concrete non-vacuity witnesses (`groupFourierTransformWeak_diff_witness` and `groupFourierTransformWeak_shift_witness`) demonstrating that `groupFourierTransformWeak n` is nonzero and satisfies all theorem hypotheses.
