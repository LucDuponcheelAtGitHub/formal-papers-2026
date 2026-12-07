# Deep Belief Networks Are Exact (`arXiv:2609.05572v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gleb Smirnov, *Deep belief networks are exact* (`arXiv:2609.05572v1`, compiled source `main.tex`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no custom axioms or external theorem pillars.

## Source & Attribution

- **Title**: *Deep belief networks are exact*
- **Author(s)**: Gleb Smirnov
- **Copyright**: Copyright © 2026 Gleb Smirnov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.05572 (`arXiv:2609.05572v1`); arXiv cs.AI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Scope

All mathematical definitions, constructions, intermediate lemmas, and proofs from Sections 1–3 (, , , and the 4-layer sharing gadget diagram) of `main.tex` are formalized inside `namespace Papers.arxiv_2609_05572`:

- **Network model & basic bounds (`Defs`, `BasicLemmas`)**: Binary spin configurations $\{-1, 1\}^n$ via `ProbabilityTheory.spinVal`, inner-product bounds (`spinDot_self`, `spinDot_le_sub_two_of_ne`), finite-parameter `SigmoidBeliefNetwork n`, downward Markov kernels, product Bernoulli union bounds (`bernoulliVec_ne_prob_le`), visible distribution `visibleDist`, and strict positivity (`SigmoidBeliefNetwork.visibleDist_pos`).
- **Probability sharing homeomorphism (`SimplexHomeo`)**: Sutskever–Hinton iterated probability sharing $\Phi : (0, 1)^{2^n - 1} \to \Delta^\circ$, explicit rational inverse $\Phi^{-1}$, closed-form product and tail-sum formulas, continuity, and the homeomorphism `sharingHomeomorph`.
- **Four-layer sharing gadget & coupling (`SharingGadget`, `GadgetCoupling`)**: Explicit $(n, n+1, n+1, n)$ sigmoid belief network `sharingGadget`, downward kernel `gadgetKernel`, continuity in $p \in (0, 1)$, Step 1–5 error bounds, coupling `gadgetCoupling_spec` bounding mismatch probability by $(3n + 2)\sigma(-w)$, and `gadgetKernel_tvDist_le` bounding total variation distance by $(3n + 2)e^{-w}$.
- **Composed network & uniform convergence (`ComposedNetwork`, `UniformConvergence`)**: Top-layer initialization `initNet`, sequential attachment `appendGadget` yielding `composedNet` of depth $3(2^n - 1) + 1$ and maximal width $n + 1$ (for $n \ge 1$), uniform total variation convergence `composedNet_tvDist_le` bounded by $(n + (2^n - 1)(3n + 2))e^{-w}$, uniform supremum limit `tendsto_iSup_composedNet_tvDist`, and continuity of $\Phi_w$.
- **Theorem 1, universal approximation & necessity (`MainTheorem`)**: `visibleDist_mem_openSimplex` establishes strict positivity of every finite-parameter network; `exact_representation` establishes exact representation by a finite-parameter sigmoid belief network of maximal layer width $n + 1$ and depth $3(2^n - 1) + 1$ for every $n \ge 1$ and strictly positive $\pi \in \Delta^\circ$ via Brouwer's fixed-point theorem (`TauCeti.brouwerFixedPoint_compactConvex_continuousOn`); `exact_representation_all_dim` covers all $n \in \mathbb{N}$ with maximal layer width at most $n + 1$; `universal_approximation` rederives the Sutskever–Hinton universal approximation theorem for all probability distributions on $\{-1, 1\}^n$; and `exact_representation_nonvacuous` provides an explicit non-degenerate witness at $n = 2$.

## Module Map

- `Papers/arxiv_2609_05572.lean` — root umbrella exporting all submodules.
- `Papers/arxiv_2609_05572/Defs.lean` — core definitions for spin vectors, `SigmoidBeliefNetwork`, probability sharing, and `openCube`.
- `Papers/arxiv_2609_05572/BasicLemmas.lean` — spin inner-product bounds, enumeration lemmas, product Bernoulli union bounds, and network positivity lemmas.
- `Papers/arxiv_2609_05572/SimplexHomeo.lean` — closed-form formulas, range/inverse identities, and `sharingHomeomorph : openCube (2 ^ n - 1) ≃ₜ Convexity.openSimplex (Fin n → Bool)`.
- `Papers/arxiv_2609_05572/SharingGadget.lean` — 4-layer sharing gadget architecture, pre-activation formulas, downward Markov kernel, and continuity in $p \in (0, 1)$.
- `Papers/arxiv_2609_05572/GadgetCoupling.lean` — Step 1–5 error bounds, explicit Markov coupling `gadgetCoupling_spec`, and total variation bound `gadgetKernel_tvDist_le`.
- `Papers/arxiv_2609_05572/ComposedNetwork.lean` — top-layer initialization `initNet`, sequential gadget attachment `appendGadget`, `composedNet`, and depth/width formulas.
- `Papers/arxiv_2609_05572/UniformConvergence.lean` — Markov chain coupling, uniform `ProbabilityTheory.finTvDist` bound `composedNet_tvDist_le`, supremum convergence `tendsto_iSup_composedNet_tvDist`, and continuity of $p \mapsto \Phi_w(p)$.
- `Papers/arxiv_2609_05572/MainTheorem.lean` — strict positivity necessity, Brouwer fixed-point proof of Theorem 1 on `Convexity.openSimplex` / `Convexity.truncatedSimplex`, universal approximation, and non-vacuity witness.

## Key Declarations

- `Papers.arxiv_2609_05572.SigmoidBeliefNetwork`
- `Papers.arxiv_2609_05572.SigmoidBeliefNetwork.visibleDist`
- `Papers.arxiv_2609_05572.sharingHomeomorph`
- `Papers.arxiv_2609_05572.sharingGadget`
- `Papers.arxiv_2609_05572.gadgetCoupling_spec`
- `Papers.arxiv_2609_05572.gadgetKernel_tvDist_le`
- `Papers.arxiv_2609_05572.composedNet`
- `Papers.arxiv_2609_05572.composedNet_tvDist_le`
- `Papers.arxiv_2609_05572.tendsto_iSup_composedNet_tvDist`
- `Papers.arxiv_2609_05572.visibleDist_mem_openSimplex`
- `Papers.arxiv_2609_05572.exact_representation`
- `Papers.arxiv_2609_05572.exact_representation_all_dim`
- `Papers.arxiv_2609_05572.universal_approximation`
- `Papers.arxiv_2609_05572.exact_representation_nonvacuous`

## Formalization Notes

None.

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2609_05572'
```
