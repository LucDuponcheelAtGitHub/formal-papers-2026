# Majority-of-Three is Optimal (`arXiv:2606.13614v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. Every statement, inequality, and proof step in Sections 2 and 3 of `main.tex` (`arXiv:2606.13614v1`) holds as stated, with routine measurability and countable pointwise-separability hypotheses made explicit in the Lean formalization.

## Source & Attribution

- **Title**: *Majority-of-Three is Optimal*
- **Author(s)**: Divit Rawal, Nikita Zhivotovskiy
- **Copyright**: Copyright © 2026 Divit Rawal, Nikita Zhivotovskiy (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2606.13614](https://arxiv.org/abs/2606.13614) (`arXiv:2606.13614v1`, dated 2026-06-11; `stat.ML`, `cs.LG`, `math.ST`, `stat.TH`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. The definitions, lemmas, proposition, and main theorem have been translated and formalized in Lean 4, making routine measurability and countable pointwise-separability hypotheses explicit where the preprint suppresses measurability conventions. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization is proved completely in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`s, and zero megatheorems. It covers every definition, lemma, proposition, and theorem in `main.tex` (`arXiv:2606.13614v1`; Section 1 is the introduction and Appendices A–B contain the authors' AI disclosure and an informal sketch of an earlier multiscale proof of Proposition `prop:moment`), building on extended-natural VC dimension (`PaperLib.Probability.EmpiricalProcess.HalfspaceVC`), countable realizable VC bounds (`PaperLib.Probability.EmpiricalProcess.RealizableVC`), and error-set VC invariance and explicit disjoint-set realizable VC tail bounds (`PaperLib.Probability.EmpiricalProcess.DisjointVCTail`):

1. **Reusable VC infrastructure (`PaperLib.Probability.EmpiricalProcess.DisjointVCTail`)**: defines binary concept support classes `ProbabilityTheory.conceptSupportClass`, concept VC dimension `ProbabilityTheory.conceptVCDim`, and target error-set families `ProbabilityTheory.errorSetFamily`, proves exact VC-dimension and countable pointwise-separability invariance under label flipping (`ProbabilityTheory.vcDim_errorSetFamily`, `ProbabilityTheory.HasCountablePointwiseDense.errorSetFamily`) and set intersection (`ProbabilityTheory.HasVCDimLe.inter_right`, `ProbabilityTheory.HasCountablePointwiseDense.inter_right`), and proves the explicit disjoint-set realizable VC tail inequality (`ProbabilityTheory.HasVCDimLe.measureReal_exists_disjoint_gt_le`).
2. **Core definitions & inclusion probabilities (`Defs.lean`)**: defines population misclassification error `Papers.arxiv_2606_13614.errProb`, majority-of-three voting `Papers.arxiv_2606_13614.majThree`, the two-out-of-three error union bound `Papers.arxiv_2606_13614.errProb_majThree_le`, selector error sets `Papers.arxiv_2606_13614.errorSetSelector`, prefix inclusion events `Papers.arxiv_2606_13614.condEvent`, joint and conditional inclusion probabilities `Papers.arxiv_2606_13614.jointInclusionProb` and `Papers.arxiv_2606_13614.condInclusionProb`, and the weighted overlap moment functional `Papers.arxiv_2606_13614.weightedOverlapMoment`.
3. **Conditional inclusion tail bound (`ConditionalTail.lean`)**: proves `Papers.arxiv_2606_13614.condInclusionProb_tail_le` (Lemma `lem:conditioned`), bounding $\mathbb{P}_{X \sim P}(\alpha_z(X) > a) \le \frac{160}{a m}\bigl(d \log\frac{e}{a} + \log\frac{e}{p_z}\bigr)$ via conditioning on the high-probability fiber, binomial splitting of product samples, and the restricted realizable VC bound.
4. **Two-block overlap moment recursion (`OverlapMoments.lean`)**: proves the Fubini double-counting identity `Papers.arxiv_2606_13614.integral_overlap_pow_eq_weightedOverlapMoment`, the one-step weighted moment contraction `Papers.arxiv_2606_13614.weightedOverlapMoment_succ_le` ($M_k \le \frac{960}{m} M_{k-1}$), the iterated $q$-th moment bound `Papers.arxiv_2606_13614.overlap_moment_le`, and Proposition `prop:moment` (`Papers.arxiv_2606_13614.overlap_lpNorm_le`, $\|P(A(S) \cap A(T))\|_{L_q} \le 62400 \frac{d + q}{m}$).
5. **Sample splitting, main PAC bound, and intended-domain witness (`MainResult.lean`)**: formalizes the three-block sample partition `Papers.arxiv_2606_13614.splitSample₃` (`Papers.arxiv_2606_13614.measurePreserving_splitSample₃`), proves the $L_q$-norm bound `Papers.arxiv_2606_13614.majority_errProb_lpNorm_le` ($\|\mathrm{err}_P(\mathrm{Maj}(\widehat f_1, \widehat f_2, \widehat f_3))\|_{L_q} \le 561600 \frac{d + q}{n}$), proves Theorem `thm:main` (`Papers.arxiv_2606_13614.majority_pac_bound_prod` and `Papers.arxiv_2606_13614.majority_pac_bound`), and constructs a concrete non-degenerate intended-domain witness (`Papers.arxiv_2606_13614.exists_nontrivial_majority_pac_witness`) on `([0, 1], volume)` with closed left half-rays ($d = 1$) and an explicit empirical-threshold selector.

## Module Mapping

| Source item (`main.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 (`lines 110–117`): error probability, majority vote, error sets | `Defs.lean` | `Papers.arxiv_2606_13614.errProb`, `Papers.arxiv_2606_13614.majThree`, `Papers.arxiv_2606_13614.errorSetSelector` |
| Section 2 (`lines 141–145`): error-set VC invariance | `PaperLib.Probability.EmpiricalProcess.DisjointVCTail` | `ProbabilityTheory.conceptVCDim`, `ProbabilityTheory.errorSetFamily`, `ProbabilityTheory.vcDim_errorSetFamily` |
| Section 2 (`lines 150–160`): two-of-three error bound & $L_q$ norm bound | `Defs.lean`, `MainResult.lean` | `Papers.arxiv_2606_13614.errProb_majThree_le`, `Papers.arxiv_2606_13614.majority_errProb_lpNorm_le` |
| Theorem `thm:main` (`lines 118–125`, `161–166`) | `MainResult.lean` | `Papers.arxiv_2606_13614.splitSample₃`, `Papers.arxiv_2606_13614.majority_pac_bound_prod`, `Papers.arxiv_2606_13614.majority_pac_bound`, `Papers.arxiv_2606_13614.exists_nontrivial_majority_pac_witness` |
| Proposition `prop:moment` (`lines 128–135`) | `OverlapMoments.lean` | `Papers.arxiv_2606_13614.overlap_lpNorm_le` |
| Equation `\eqref{eq:pq}` & `\eqref{eq:momentfubini}` (`lines 171–183`) | `Defs.lean`, `OverlapMoments.lean` | `Papers.arxiv_2606_13614.jointInclusionProb`, `Papers.arxiv_2606_13614.integral_overlap_pow_eq_weightedOverlapMoment` |
| Equation `\eqref{eq:VC-net-explicit}` (`lines 185–191`) | `PaperLib.Probability.EmpiricalProcess.DisjointVCTail` | `ProbabilityTheory.HasVCDimLe.measureReal_exists_disjoint_gt_le` |
| Lemma `lem:conditioned` (`lines 207–300`) | `ConditionalTail.lean` | `Papers.arxiv_2606_13614.condInclusionProb`, `Papers.arxiv_2606_13614.condInclusionProb_tail_le` |
| Equations `\eqref{eq:onestepcontraction}`, `\eqref{eq:momentbound}` (`lines 304–408`) | `Defs.lean`, `OverlapMoments.lean` | `Papers.arxiv_2606_13614.weightedOverlapMoment`, `Papers.arxiv_2606_13614.weightedOverlapMoment_succ_le`, `Papers.arxiv_2606_13614.overlap_moment_le` |
