# Nagy and Pollard-Hilding-Type Stability of Hilbert-Schmidt Frames

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *Nagy and Pollard-Hilding-Type Stability of Hilbert-Schmidt Frames* (`arXiv:2609.22528v1`) by Jyoti, Ruchi, and Lalit Kumar Vashisht.

## Formalization Notes

Source: Jyoti, Ruchi, Lalit Kumar Vashisht, *Nagy and Pollard-Hilding-Type Stability of Hilbert-Schmidt Frames*, `arXiv:2609.22528v1` (`LalitKV.tex`).

- **Pollard–Hilding sequence stability (Definition 2.6, `IsPollardHildingStableSeq`)**: In `LalitKV.tex`, Retherford's Pollard–Hilding stability condition is stated with universal quantification over all $k > 0$ and coefficient bound $\min\{1, 2^{1 - 1/k}\}$, under which taking $k \to 0^+$ forces $x = y$ (proved in `eq_of_literalPollardHildingStableSeq`). In `Preliminaries.lean`, `IsPollardHildingStableSeq` is formalized with existential quantification over $k > 0$ and coefficient bound $\min\{1, 2^{k-1}\}$ (matching Retherford 1964, Hilding 1948, and Theorems 4.1 and 4.4), together with a non-trivial witness `x ≠ y`.
- **Fixed exponent in Pollard–Hilding frame stability (Theorems 4.1 and 4.4)**: In `LalitKV.tex`, Theorems 4.1 and 4.4 phrase the hypothesis "for each $k > 0$, there exist constants $\lambda_1, \lambda_2 \ge 0$...", whereas the proofs, frame bounds, and Examples 4.3 and 4.5 fix a single exponent $k > 0$ and constants $\lambda_1, \lambda_2$. In `PollardHildingStability.lean`, `IsHSFrameWithBounds.of_pollardHilding_frame_perturbation` and `IsHSFrameWithBounds.of_pollardHilding_preframe_perturbation` take a fixed $k > 0$ and $\lambda_1, \lambda_2$ directly.
- **Separability and countability hypotheses**: While `LalitKV.tex` states results for separable Hilbert spaces $\mathcal{H}, \mathcal{K}$ and a countable index set $I$, the formalized definitions and theorems hold over arbitrary Hilbert (or inner product) spaces `H`, `K` and arbitrary index types `ι`.
- **Omitted proof supplied**: The proof of Theorem 4.7 (`IsHSFrameWithBounds.of_mixedPower_preframe_perturbation`), omitted by analogy in `LalitKV.tex`, is proved in full in `PollardHildingStability.lean`.

## Source & Attribution

- **Title**: *Nagy and Pollard-Hilding-Type Stability of Hilbert-Schmidt Frames*
- **Author(s)**: Jyoti, Ruchi, Lalit Kumar Vashisht
- **Copyright**: Copyright © 2026 Jyoti, Ruchi, Lalit Kumar Vashisht (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.22528v1 (`arXiv:2609.22528v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, auxiliary inequalities, perturbation stability theorems, remarks, and concrete $\ell^2(\mathbb{N})$ examples in Sections 2–4 of `LalitKV.tex` (`arXiv:2609.22528v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2609_22528`.

Hilbert–Schmidt operators $\mathcal{C}_2(\mathcal{K})$ are modeled by the canonical Hilbert space `TauCeti.HilbertSchmidtOp 𝕜 K K` (`PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt`), and Hilbert–Schmidt frames are formulated via generalized frames (`PaperLib.Analysis.GeneralizedFrame`) with constant fiber $\mathcal{C}_2(\mathcal{K})$.

## Module Map

- `Papers/arxiv_2609_22528/Preliminaries.lean`: Section 2 definitions and preliminaries — rank-one Hilbert–Schmidt operators `rankOneHS` and algebraic/trace/inner-product properties $(i)$–$(v)$, HS-frame and HS-Bessel predicates (`IsHSFrameWithBounds`, `IsHSFrame`, `IsParsevalHSFrame`, `IsHSBesselWithBound`, `IsHSBessel`), analysis/pre-frame/frame operators (`hsAnalysisOp`, `hsPreFrameOp`, `hsFrameOp`) with norm/positivity/invertibility/decomposition properties, dual and canonical dual HS-frames (`IsDualHSFrame` via `InnerProductSpace.IsDualGFramePair`, `canonicalDualHSFrame`), Young's inequality (`young_ineq`, `mul_le_eps_sq_add`, `rpow_mul_rpow_le_weighted`), Retherford's sequence stability predicates (`IsPollardHildingStableSeq`, `IsNagyStableSeq`, and `eq_of_literalPollardHildingStableSeq`), plus upstream reuse of `PaperLib.Analysis.NormedSpace.CasazzaChristensen` and `PaperLib.Analysis.GeneralizedFrame.Perturbation`.
- `Papers/arxiv_2609_22528/NagyStability.lean`: Section 3 Nagy-type perturbation stability for HS-frames — frame-operator stability (`IsHSFrameWithBounds.of_nagy_frame_perturbation`), optimal $\epsilon$-parameter minimization, global optimality, and asymptotic frame-bound recovery (`nagyOptimalEps`, `nagyOptimalParam`, `nagyOptimalParam_sq_le_max`, `IsHSFrameWithBounds.of_nagy_frame_perturbation_optimal`), and pre-frame-operator stability (`IsHSFrameWithBounds.of_nagy_preframe_perturbation`).
- `Papers/arxiv_2609_22528/PollardHildingStability.lean`: Section 4 Pollard–Hilding-type and mixed-power perturbation stability — $k$-power frame-operator stability (`IsHSFrameWithBounds.of_pollardHilding_frame_perturbation`), $k$-power pre-frame-operator stability (`IsHSFrameWithBounds.of_pollardHilding_preframe_perturbation`), mixed-power frame-operator stability (`IsHSFrameWithBounds.of_mixedPower_frame_perturbation`), and mixed-power pre-frame-operator stability (`IsHSFrameWithBounds.of_mixedPower_preframe_perturbation`).
- `Papers/arxiv_2609_22528/NagyExamples.lean`: concrete $\ell^2(\mathbb{N})$ Section 3 examples and separation results — canonical rank-one Parseval HS-frame `exBasisHSFrame`, perturbed family `exPerturbedHSFamily`, finite-sum norm identities, verification of Nagy-type stability (`exPerturbedHSFamily_satisfies_nagy`), non-equivalence of the frame-operator and pre-frame-operator Nagy criteria (`exPerturbedHSFamily_not_satisfies_nagy_preframe`), and operator-composition perturbations (`isHSFrameWithBounds_exBasis_comp_of_norm_sub_lt_one`).
- `Papers/arxiv_2609_22528/PollardHildingExamples.lean`: concrete $\ell^2(\mathbb{N})$ Section 4 examples — Pollard–Hilding frame-operator and composition pre-frame examples (`isHSFrameWithBounds_exPerturbed_pollardHilding_ge_one`, `isHSFrameWithBounds_exPerturbed_pollardHilding_lt_one`, `isHSFrameWithBounds_exBasis_comp_pollardHilding_ge_one`, `isHSFrameWithBounds_exBasis_comp_pollardHilding_lt_one`) and mixed-power frame-operator application (`isHSFrameWithBounds_exPerturbed_mixedPower` for Example 4.8).
