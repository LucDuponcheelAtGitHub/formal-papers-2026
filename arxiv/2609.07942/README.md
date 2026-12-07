# Universal approximation of continuous maps between topological vector spaces

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Emanuele Zappala, *Universal approximation of continuous maps between topological vector spaces* (`arXiv:2609.07942v2`, source file `universal_tvs_v2.tex`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *Universal approximation of continuous maps between topological vector spaces*
- **Author(s)**: Emanuele Zappala
- **Copyright**: Copyright © 2026 Emanuele Zappala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.07942 (`arXiv:2609.07942v2`, formalized version `arXiv:2609.07942v2`, `universal_tvs_v2.tex`); arXiv math.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled TeX Scope**: All formalizable definitions, lemmas, theorems, and remarks in lines 1–535 of `universal_tvs_v2.tex` (strictly preceding `\end{document}`) are formalized. Comments and post-`\end{document}` fragments are excluded.
- **Natural Generalizations Verified**:
  - `thm:Universal`, `thm:Universal_no-paracompact`, `lem:nonlocal_T_approx`, and `thm:Universal_NLC` are proved both for globally continuous maps $T : X \to Y$ and for maps merely continuous on the compact subset $K$ (`_of_continuousOn`).
  - `lem:nonlocal_T_approx` and `thm:Universal_NLC` do not require `ParacompactSpace Y` (unused in the proof), and `thm:Universal_no-paracompact` and `thm:Universal_NLC` separate the chart-universal `[T2Space]`-free formulations from `_exists` existential-chart variants assuming `[T2Space]`.

## Modules

| Module | Source Section | Main Declarations |
|:--- |:--- |:--- |
| [NeuralNetwork.lean](Papers/arxiv_2609_07942/NeuralNetwork.lean) | Preliminaries & Euclidean MLP / coordinate bridges (§§3–4) | `FeedForwardNet`, `FeedForwardNet.twoLayer`, `FeedForwardNet.continuous_eval`, `exists_twoLayer_feedForwardNet_norm_sub_lt`, `exists_feedForwardNet_tanh_norm_sub_lt`, `exists_feedForwardNet_relu_norm_sub_lt`, `not_exists_feedForwardNet_id_norm_sub_lt_abs`, `not_exists_feedForwardNet_const_norm_sub_lt`, `continuousLinearEquivEuclideanSpace`, `exists_feedForwardNet_sub_symm_mem_of_isCompact` |
| [TVS.lean](Papers/arxiv_2609_07942/TVS.lean) | Preliminaries (§2) & Katětov sum bridge | `balanced_iff_abs_le_one_smul_mem`, `exists_open_balanced_nhds_zero_subset`, `exists_open_balanced_convex_nhds_zero_subset`, `locallyConvexSpace_iff_exists_withSeminorms`, `iteratedAddSet`, `exists_open_balanced_iteratedAddSet_subset`, `sum_smul_mem_iteratedAddSet`, `UniformContinuousAddGroup`, `exists_uniformContinuousAddGroup_sum_smul_of_continuousOn` |
| [LocallyConvex.lean](Papers/arxiv_2609_07942/LocallyConvex.lean) | Locally convex TVSs (§3: `thm:Universal`, `lem:no_paracompact`, `thm:Universal_no-paracompact`) | `exists_seminorm_partition_of_unity_open`, `exists_seminorm_partition_of_unity`, `exists_uniformContinuousAddGroup_approx_locallyConvex_paracompact`, `universal_approximation_locallyConvex_paracompact`, `universal_approximation_locallyConvex_paracompact_tanh`, `universal_approximation_locallyConvex_paracompact_relu`, `universal_approximation_locallyConvex`, `universal_approximation_locallyConvex_exists`, `universal_approximation_locallyConvex_tanh`, `universal_approximation_locallyConvex_relu` |
| [NonLocallyConvex.lean](Papers/arxiv_2609_07942/NonLocallyConvex.lean) | Non-locally convex TVSs (§4: `lem:nonlocal_T_approx`, `thm:Universal_NLC`) | `exists_finite_open_subcover_order_le_of_isCompact`, `nonlocal_T_approx_of_continuousOn`, `nonlocal_T_approx`, `universal_approximation_nonLocallyConvex_of_continuousOn`, `universal_approximation_nonLocallyConvex`, `universal_approximation_nonLocallyConvex_exists`, `universal_approximation_nonLocallyConvex_tanh`, `universal_approximation_nonLocallyConvex_relu` |
| [Witnesses.lean](Papers/arxiv_2609_07942/Witnesses.lean) | Intended-domain witnesses (§§1, 3, 4) | `hilbertCubeL2`, `witness_universal_l2_paracompact`, `witness_universal_real_pi_no_paracompact`, `lpHalfSeqCube`, `coveringDim_lpHalfSeqCube`, `witness_nonlocal_approx_lpHalfSeq`, `witness_universal_lpHalfSeq_nonLocallyConvex` |
