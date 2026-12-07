# Formalization of `arXiv:2609.21013v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical constructions, lemmas, propositions, and theorems of Viet-Hoang Tran, Thieu N. Vo, and Tan M. Nguyen, *A one-dimensional coherent domain with non-Prüfer integral closure* (`arXiv:2609.21013v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2609_21013`.

## Source & Attribution

- **Title**: *A one-dimensional coherent domain with non-Prüfer integral closure*
- **Author(s)**: Viet-Hoang Tran, Thieu N. Vo, Tan M. Nguyen
- **Copyright**: Copyright © 2026 Viet-Hoang Tran, Thieu N. Vo, Tan M. Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.21013 (`arXiv:2609.21013v1`, 2026-09-17); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` / `formalization.yaml` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope

- **Compiled source coverage**: Formalizes the full compiled manuscript (`main.tex`, `core.tex`, and `literature.tex` up to `\end{document}` in `main.tex`; the uncompiled file `AMS_Style.tex` is ignored).
- **Canonical carriers**: Built directly over `Mathlib`, `TauCeti`, and `PaperLib` carriers, including `IsPruferDomain` (`PaperLib.RingTheory.MultiplicativeIdeal.Prufer`), `Ring.IsFiniteConductorDomain` (`PaperLib.RingTheory.MultiplicativeIdeal.FiniteConductor`), `Ring.IsHDomain`, `Ring.IsMoriDomain`, `Ring.IsVDomain`, and `Ring.IsDWDomain` (`PaperLib.RingTheory.MultiplicativeIdeal.MoriHDomain`), `Polynomial.IsUpperToZero` and `Ring.IsUMtDomain` (`PaperLib.RingTheory.MultiplicativeIdeal.DivisorialDomain`), `TauCeti.IsCoherentRing` (`TauCeti.RingTheory.Coherent.Basic`), `ringKrullDim` (`Mathlib.RingTheory.KrullDimension.Basic`), `TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul` (`TauCeti.RingTheory.KrullDimension.Integral`), `Filter.Product` (`PaperLib.FieldTheory.IsRealClosed.Ultraproduct`), `Ultrafilter.IsFree` (`PaperLib.Order.Filter.BoundedUltralimit`), `Polynomial.contentIdeal` (`Mathlib.RingTheory.Polynomial.ContentIdeal`), and `Ideal.under` (`Mathlib.RingTheory.Ideal.Over`).

## Module Map

| Module | Mathematical Role | Compiled Source Labels |
| :--- | :--- | :--- |
| [Papers/arxiv_2609_21013.lean](Papers/arxiv_2609_21013/) | Root module re-exporting all submodules | — |
| [PlaneCurves.lean](Papers/arxiv_2609_21013/PlaneCurves.lean) | Numerical semigroups $H_n = \langle n, n+1 \rangle$, power series subalgebras $A_n = \mathbb{Q}[[t^n, t^{n+1}]]$, conductor bounds | `lem:curves`, `eq:curve-facts` (`core.tex:29-43`) |
| [CurvePresentation.lean](Papers/arxiv_2609_21013/CurvePresentation.lean) | Quotient presentation $\mathbb{Q}[[X, Y]] / (Y^n - X^{n+1}) \simeq A_n$ and direct-sum decomposition | `lem:curves`, `eq:curve-facts` (`core.tex:29-56`) |
| [UniformRelations.lean](Papers/arxiv_2609_21013/UniformRelations.lean) | Uniform $r$-generator bound on $r$-row relation kernels over $A_n$ | `lem:uniform` (`core.tex:58-83`) |
| [CoherentUltraproduct.lean](Papers/arxiv_2609_21013/CoherentUltraproduct.lean) | Ultraproducts of domains, coherence under uniform relation bounds, and divisible-ideal quotient coherence | `lem:uniform`, `eq:divisible` (`core.tex:85-93, 113-136`) |
| [UltraproductRing.lean](Papers/arxiv_2609_21013/UltraproductRing.lean) | Ultraproduct $A = \prod_{\mathcal{U}} A_n$, prime order cuts $P \subsetneq Q$, $aP = P$, $\sqrt{aA} = Q$, and $R = (A/P)_{Q/P}$ | `prop:ring`, `eq:P`, `eq:Q`, `eq:divisible`, `eq:radical` (`core.tex:95-152`) |
| [PruferOverrings.lean](Papers/arxiv_2609_21013/PruferOverrings.lean) | Krull-dimension bound $\dim E \le 1$ for overrings of one-dimensional Prüfer domains and simple-adjoin reduction | `lem:prufer-overrings`, `thm:main` (`core.tex:226-256`) |
| [CoherentNormalCriteria.lean](Papers/arxiv_2609_21013/CoherentNormalCriteria.lean) | Finite-conductor domains, Papick's criterion, Guerrieri–Loper obstruction, and contrapositives for non-Prüfer integral closure | `eq:classical-motivation` (`main.tex:91-92, 122-125`), `literature.tex:15-41, 78-89, 135-140` |
| [IrrationalObstruction.lean](Papers/arxiv_2609_21013/IrrationalObstruction.lean) | Irrational-shift element $z = \bar v / \bar u$, order separation, fiber $R[z]/\mathfrak{m}R[z] \simeq (R/\mathfrak{m})[T]$, and $\dim R[z] \ge 2$ | `lem:separation`, `eq:error` (`core.tex:156-224`) |
| [MainResults.lean](Papers/arxiv_2609_21013/MainResults.lean) | Krull–Akizuki motivation, dimension-one equivalence, main theorem (`thm:main`), star/Mori/H/$v$/DW/UMt criteria, and polynomial-ring obstructions | `eq:classical-motivation`, `thm:main`, `eq:literature-obstruction` (`main.tex:87-134`, `core.tex:243-256`, `literature.tex:12-14, 36-38, 74-82, 135-140, 177-197`) |

## Key Formalized Results

All declarations live in `namespace Papers.arxiv_2609_21013`.

- **Semigroup and curve presentation (`lem:curves`, `eq:curve-facts`)**: `mem_curveSemigroup_iff_mod_le_div`, `mem_curveSubalgebra_of_sq_le_order`, `curveDomainPresentationAlgEquiv`, `curveDomainDirectSumEquiv`.
- **Uniform relation bound and ultraproduct coherence (`lem:uniform`)**: `exists_nonempty_finset_span_ker_rowLinearMap_curveDomain`, `isCoherentRing_product_of_uniform_ker_fg`, `isCoherentRing_curveUltraproduct`.
- **Properties of $A$, $P \subsetneq Q$, and $R = (A/P)_{Q/P}$ (`prop:ring`, `eq:P`, `eq:Q`, `eq:divisible`, `eq:radical`)**: `cutP_isPrime`, `cutQ_isPrime`, `cutP_lt_cutQ`, `span_singleton_mul_cutP`, `radical_span_singleton_eq_cutQ`, `isDomain_counterexampleRing`, `isLocalRing_counterexampleRing`, `isCoherentRing_counterexampleRing`, `ringKrullDim_counterexampleRing_eq_one`.
- **Order separation and Prüfer overring bound (`lem:separation`, `eq:error`, `lem:prufer-overrings`)**: `sum_mul_elemV_pow_elemU_pow_mem_cutP`, `coeff_mem_maximalIdeal_of_aeval_obstructionElem_eq_zero`, `adjoinObstructionQuotientEquiv`, `two_le_ringKrullDim_adjoin_obstructionElem`, `prufer_ringKrullDim_overring_le_one`, `not_isPruferDomain_integralClosure_of_two_le_ringKrullDim_adjoin`.
- **Main theorem (`thm:main`)**: `not_isPruferDomain_integralClosure_counterexampleRing`, `counterexampleRing_spec`, `counterexampleRing_hyperfilterCurve_spec`, `exists_oneDim_coherent_local_domain_not_isPruferDomain_integralClosure`.
- **Motivation, normal/star criteria, and literature obstructions (`eq:classical-motivation`, `eq:literature-obstruction`, `literature.tex`)**: `isDedekindDomain_and_isPruferDomain_integralClosure_of_isNoetherianRing`, `isPruferDomain_integralClosure_iff_isCoherentRing_of_dim_le_one`, `isPruferDomain_of_isCoherentRing_of_isIntegrallyClosed`, `isNoetherianRing_of_isCoherentRing_of_isHDomain`, `isNoetherianRing_of_isCoherentRing_of_isMoriDomain`, `isPruferDomain_of_isCoherentRing_of_isVDomain`, `isDWDomain_of_ringKrullDim_le_one`, `not_fg_inf_span_singleton_of_not_isPruferDomain`, `exists_incomparable_not_fg_inf_span_singleton_of_not_isPruferDomain`, `not_isNoetherianRing_counterexampleRing`, `not_isIntegrallyClosed_counterexampleRing`, `not_isHDomain_counterexampleRing`, `not_isMoriDomain_counterexampleRing`, `not_isVDomain_counterexampleRing`, `isDWDomain_counterexampleRing`, `isDWDomain_integralClosure_counterexampleRing`, `not_module_finite_integralClosure_counterexampleRing`, `not_isCoherentRing_integralClosure_counterexampleRing`, `not_isFiniteConductorDomain_integralClosure_counterexampleRing`, `exists_isMaximal_not_isFiniteConductorDomain_integralClosure_counterexampleRing`, `exists_isMaximal_exists_incomparable_not_fg_inf_span_singleton_integralClosure_counterexampleRing`, `ker_aeval_obstructionElem_lt_map_C`, `isUpperToZero_ker_aeval_obstructionElem`, `isTClosed_map_C_maximalIdeal`, `not_isUMtDomain_counterexampleRing`, `contentIdeal_lt_top_of_aeval_obstructionElem_eq_zero`, `under_maximalIdeal_ext_adjoinObstruction`, `under_maximalIdeal_ext_adjoinObstruction_sup_span`, `ringKrullDim_polynomial_counterexampleRing_eq_three`, `ringKrullDim_polynomial_counterexampleRing_ne_add_one`.
