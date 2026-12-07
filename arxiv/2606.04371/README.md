# Primitive Inhomogeneous Approximation for Fixed Non-Singular Frequencies

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xueyin Wang's paper *"Primitive inhomogeneous approximation for fixed non-singular frequencies"* (`arXiv:2606.04371`).

## Formalization Notes

Source: Xueyin Wang, *"Primitive inhomogeneous approximation for fixed non-singular frequencies"*, `arXiv:2606.04371` (`arXiv math.DS (2026)`).

None.

## Source & Attribution

- **Title**: *Primitive inhomogeneous approximation for fixed non-singular frequencies*
- **Author(s)**: Xueyin Wang
- **Copyright**: Copyright © 2026 Xueyin Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.04371 (`arXiv:2606.04371v1`); arXiv math.DS (2026), submitted 2026-06-03
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and appendices from `main.tex` (Sections 1–5 and Appendices A–B) are formalized in Lean 4.

## Section-to-Module Mapping

| Source section & label | Mathematical content | Lean declarations & module |
|:--- |:--- |:--- |
| Section 1 (`mainthm`) | Torus norm $\|\cdot\|_{\mathbb{T}^d,\infty}$, non-singular set $\Lambda^d$, joint gcd and primitive distance | `torusInfNorm`, `IsGoodScaleSequence`, `NonSingularFreq`, `gcdVec`, `primApproxDist` (`Basic.lean`); `ae_liminf_primApproxDist_eq_zero`, `ae_frequently_exists_prim_lt` (`MainTheorem.lean`) |
| Section 2 (`packing`) | Separation along good scales $N_j$ and axis-parallel cube-packing bound $C(1 + \rho^d N_j)$ | `IsSeparated` (`Basic.lean`); `isSeparated_torusMk_of_isGoodScaleSequence`, `isSeparated_fractVec_torusInfNorm`, `exists_packingConst_bound`, `card_filter_fractVec_mem_pi_Icc_le` (`PackingAndSMBC.lean`) |
| Section 2 & Appendix B (`SMBC`, `ABC`) | Second-moment Borel–Cantelli lemma on probability spaces via tail Cauchy–Schwarz | `measure_limsup_eq_one_of_secondMoment`, `measure_limsup_eq_one_of_secondMoment_range` (`PackingAndSMBC.lean`) |
| Section 3 (`counting`) | Congruence-restricted Weyl equidistribution $D_r(A, N)$, Möbius sieve $S_R(A, N)$, large-prime tail $T_R(N_j)$, and primitive discrepancy $P_b(A, N_j) / N_j \to \delta_d \operatorname{Leb}(A)$ | `deltaConst`, `ofReal_deltaConst_eq_inv_riemannZeta`, `primitiveSet`, `IsJordanMeasurable` (`Basic.lean`); `subCube`, `pullbackSet`, `divCount`, `tendsto_divCount_div` (`WeylEquidistribution.lean`); `sievedCount`, `primCount`, `largePrimeTailCount`, `tendsto_primCount_div` (`Discrepancy.lean`) |
| Section 4 (`targetsize`, `quasi`, `fulllimsup`) | Shrinking target boxes $B_j(x)$ and unions $E_j^b(\tau)$, target volume asymptotic $\delta_d(2\tau)^d$, quasi-independence across scales, and full measure of $\limsup_j E_j^b(\tau)$ | `targetRadius`, `targetBox`, `shrinkingTarget` (`Basic.lean`); `pairwiseDisjoint_targetBox_of_isGoodScaleSequence`, `tendsto_volume_real_shrinkingTarget`, `tendsto_volume_real_shrinkingTarget_inter_sub_mul`, `volume_limsup_shrinkingTarget_eq_one` (`Targets.lean`) |
| Section 5 (`fixedbprop` & proof of `mainthm`) | Primitive approximation a.e. on each translated unit cube $b + [0,1)^d$, full-space extension to $\mathbb{R}^d$, and intended-domain non-vacuity | `ae_liminf_primApproxDist_intCast_add_eq_zero`, `ae_frequently_exists_prim_intCast_add_lt`, `ae_liminf_primApproxDist_eq_zero`, `ae_frequently_exists_prim_lt`, `exists_mem_nonSingularFreq_two_ae_liminf_eq_zero` (`MainTheorem.lean`) |
| Appendix A (`fullLebLambda`) | Full Lebesgue measure of $\Lambda^d \subseteq \mathbb{R}^d$ for $d \ge 1$ | `torusPsi`, `singularTorusSet`, `volume_singularTorusSet_eq_zero`, `ae_mem_nonSingularFreq`, `volume_compl_nonSingularFreq_eq_zero` (`FullMeasure.lean`) |
