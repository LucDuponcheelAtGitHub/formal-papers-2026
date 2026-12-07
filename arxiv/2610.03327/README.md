# Open Dynamical Systems in Topologically Expansive Decreasing Lorenz Maps (`arXiv:2610.03327`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yiming Ding, Wolfgang Steiner, and Yun Sun, *"Open dynamical systems in topologically expansive decreasing Lorenz maps"* (`arXiv:2610.03327`, `revised.tex`).

## Source & Attribution

- **Title**: *Open dynamical systems in topologically expansive decreasing Lorenz maps*
- **Author(s)**: Yiming Ding, Wolfgang Steiner, Yun Sun
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2610.03327 (`arXiv:2610.03327v1`); arXiv math.DS (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

Every compiled definition, lemma, proposition, theorem, corollary, and worked example in `revised.tex` is formalized and proved in Lean 4 inside `namespace Papers.arxiv_2610_03327` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

- **Section 1 & Section 3 (Classification and circle embedding of EDLMs)**: orientation-reversing degree `(-2)` circle coverings and normalized conjugacy (Proposition 3.1, Corollary 1); upward jump and necessity of parity-sensitive decreasing-admissibility (Lemma 3.1, Proposition 3.2); address injectivity and preimage-arc nesting (Lemma 3.2, Proposition 3.3, Figure 1); Cantor–Moore quotient realization (Lemma 3.3, Propositions 3.4 and 3.5); Hubbard–Sparrow circle blow-up completion, conjugacy, and odd-period exclusion (Lemma 3.4, Proposition 3.6, Corollary 4); classification up to increasing homeomorphism, Cantor-set complement, and two-to-one precritical kneading-space correspondence (Theorems 1.1 and 1.2); and affine endpoint extension and rescaling (`affineEndpointExtend`, `affineEndpointRescale`).
- **Section 2 (Topological entropy, kneading determinant, and continuity)**: word-complexity entropy and countable-symmetric-difference invariance (Lemma 2.2); kneading determinant largest-negative-root entropy formula (Lemma 2.1, [Barnsley–Steiner–Vince 2014, Lemma 3], proved here from scratch under standard Lean axioms); and continuity of survivor topological entropy `b ↦ h_top(S_f(a, b))` on `[c, 1)` (Proposition 2.1, [Raith 1994, Cor. 1.1], proved here from scratch for EDLMs via symbolic right-continuity, left-continuity, and antitonicity, plus reflected continuity in `a`).
- **Section 4 (Negative-doubling open systems, plateaux, and Hausdorff dimension)**: DLM realization from weak-admissible pairs and negative-doubling hole correspondence (Lemma 4.1, Theorem 1.3, and the `3/8` precritical counterexample); self-admissible/weak-admissible adjustments (Lemmas 4.2–4.4, Example 4.1, and accompanying remarks); exact survivor plateaux (Theorem 1.4, Lemma 4.5, boundary-return and singleton plateau results and worked examples); entropy plateau strictly extending a survivor plateau; Furstenberg symbolic dimension formula `dim_H(π_{-2}(X)) = h_top(X) / log 2`, negative-doubling survivor dimension `η(a, b) = h_top(S_{-2}(a, b)) / log 2`, and degenerate endpoint results for `a = 0`, `b = 1`, `(0, 1/2)`, `(1/2, 1)`; Lebesgue nullity of bifurcation sets (§4.4); and the devil's staircase theorem for `η(a, ·)` on `[1/2, 1)` and reflected `η(·, b)` on `(0, 1/2]` (Theorem 1.5).
- **Section 5 (Applications in EDLMs and linear family)**: empty-hole and two-hole entropy correspondences (Corollary 2, two-hole proposition, and adjustment remark); geometric self-survival and pullback-null criterion `(P)` (§5); conditional devil's staircase corollary under `(P)` and reflected `(P)` (Corollary 3, matching the paper's `(P)` hypothesis); and unconditional verification of `(P)` and devil's staircases for the two-slope piecewise-linear EDLM family `f_{β_1, β_2}` on `1 < β_1, β_2 ≤ 2`, `0 < a < 1/2`, and reflected `b ∈ (1/2, 1)` (§5).

## Formalization Notes

- **Axioms**: All 27 modules compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms. External results cited in the paper—including Lemma 2.1 ([Barnsley–Steiner–Vince 2014, Lemma 3]), Proposition 2.1 ([Raith 1994, Cor. 1.1]), and the symbolic Hausdorff dimension formula—are proved from scratch in this repository.
- **Indexing convention**: Infinite symbolic sequences are modeled as `ℕ → Sym` (0-based indexing) rather than 1-based indexing as in the paper, with parity conditions in the alternating lexicographic order and decreasing-admissibility shifted accordingly.
- **Source paper notes**: All 33 numbered theorems, propositions, lemmas, and corollaries (together with worked examples and remarks) are formalized faithfully as stated in `revised.tex`.

## Module Map

| Module | Main Contents | Source Reference |
|:--- |:--- |:--- |
| [`Papers/arxiv_2610_03327.lean`](Papers/arxiv_2610_03327/) | Root umbrella exporting all 27 paper modules | Full paper |
| [`SymbolicDefs.lean`](Papers/arxiv_2610_03327/SymbolicDefs.lean) | Alphabet `Sym`, alternating order `altLt`/`altLe`, `omegaSpace`, `piNegTwo`, `mNegTwo`, Lemma 3.2 | §1, §2.1, §3.1–3.2 |
| [`SymbolicAdjustments.lean`](Papers/arxiv_2610_03327/SymbolicAdjustments.lean) | Self-/weak-admissibility adjustments (Lemmas 4.2–4.4), finite termination, prefix bounds, Example 4.1 | §4.1–4.2 |
| [`LorenzDefs.lean`](Papers/arxiv_2610_03327/LorenzDefs.lean) | `IsDecreasingLorenzMap`, `IsExpansiveDecreasingLorenzMap`, precritical levels, itineraries, shift identities | §1.1, §2.1 |
| [`LorenzOrder.lean`](Papers/arxiv_2610_03327/LorenzOrder.lean) | Order monotonicity, upward jump (Lemma 3.1), Proposition 3.2, `Ω(f) = Ω(k_-, k_+)` | §1.2, §3.2 |
| [`NegDoublingOpen.lean`](Papers/arxiv_2610_03327/NegDoublingOpen.lean) | `negDoublingMap`, Remark 1, left-completion convention, `completedMap`, `survivorSet`, `survivorEntropy`, `3/8` remark | §1.2, §3.2, §4, §5 |
| [`CircleCovering.lean`](Papers/arxiv_2610_03327/CircleCovering.lean) | Degree-`(-2)` circle coverings, Proposition 3.1, Corollary 1, preimage nesting dichotomy (Proposition 3.3) | §1.1, §3.1–3.2 |
| [`CantorMooreQuotient.lean`](Papers/arxiv_2610_03327/CantorMooreQuotient.lean) | Maximal collapsed intervals, Cantor–Moore quotient `Q`, Lemma 3.3 | §3.2, Fig. 1 |
| [`KneadingEntropy.lean`](Papers/arxiv_2610_03327/KneadingEntropy.lean) | `symEntropy`, word-complexity infimum formula, Lemma 2.2 | §2.2 |
| [`CircleBlowUpDefs.lean`](Papers/arxiv_2610_03327/CircleBlowUpDefs.lean) | First-visit depths, `#C_k` growth bound, `blowUpGamma`, `blowUpLength`, `blowUpLeft`/`Right` | §3.3 |
| [`CircleBlowUpBase.lean`](Papers/arxiv_2610_03327/CircleBlowUpBase.lean) | Exterior branch coordinates, strict separation, continuity and fibers of `blowUpCollapse` | §3.3 |
| [`CircleBlowUp.lean`](Papers/arxiv_2610_03327/CircleBlowUp.lean) | Unified circle lift/covering `blowUpCircleMap`, expansivity, Lemma 3.4 | §3.3 |
| [`CircleBlowUpConj.lean`](Papers/arxiv_2610_03327/CircleBlowUpConj.lean) | Fixed-point normalized conjugacy (Proposition 3.6), fiber bijection, odd-period exclusion (Corollary 4) | §3.3 |
| [`DLMRealization.lean`](Papers/arxiv_2610_03327/DLMRealization.lean) | Realization of general DLMs from weak-admissible pairs (Lemma 4.1) | §4.1 |
| [`HoleBifurcation.lean`](Papers/arxiv_2610_03327/HoleBifurcation.lean) | Negative-doubling hole correspondence (Theorem 1.3), `3/8` counterexample, symbolic bifurcation sets | §1.2, §4.2, §5.1 |
| [`CircleRealization.lean`](Papers/arxiv_2610_03327/CircleRealization.lean) | Quotient EDLM realization `realizedEDLM`, Propositions 3.4 and 3.5 | §3.2 |
| [`Plateaux.lean`](Papers/arxiv_2610_03327/Plateaux.lean) | `symPlateau`, Theorem 1.4, Lemma 4.5, boundary-return and singleton plateaux & examples | §1.2, §4.2 |
| [`EDLMClassification.lean`](Papers/arxiv_2610_03327/EDLMClassification.lean) | EDLM uniqueness & classification (Theorem 1.1), Cantor complement, kneading identification (Theorem 1.2) | §1.1, §3.4 |
| [`KneadingDeterminant.lean`](Papers/arxiv_2610_03327/KneadingDeterminant.lean) | `kneadingDet`, largest-negative-root formula (Lemma 2.1), weak-admissible continuity, entropy plateau example | §2.2, §5.1 |
| [`TwoHoles.lean`](Papers/arxiv_2610_03327/TwoHoles.lean) | Empty-hole remark, two-hole proposition, Corollary 2, adjustment remark, `paramTransfer` | §1.2, §5 |
| [`SymbolicDimension.lean`](Papers/arxiv_2610_03327/SymbolicDimension.lean) | Furstenberg dimension `dimH_image_piNegTwo`, `survivorDim`, endpoint-hole remarks | §1.2, §2.3, §4.4 |
| [`BifurcationNull.lean`](Papers/arxiv_2610_03327/BifurcationNull.lean) | `symEntropyBifurcationSet`, `geomEntropyBifurcationSet`, bifurcation-null and pullback-null `(P)` criteria | §4.4, §5 |
| [`LinearFamily.lean`](Papers/arxiv_2610_03327/LinearFamily.lean) | `piecewiseLinearEDLM`, pullback-null verification, `unitReflect`, `reflectedDLM` | §5 |
| [`PeriodicEntropyGraph.lean`](Papers/arxiv_2610_03327/PeriodicEntropyGraph.lean) | Cylinder convexity, greedy reset decomposition, SCC condensation bound | §2.2, §4.1–4.2 |
| [`EntropyContinuityBase.lean`](Papers/arxiv_2610_03327/EntropyContinuityBase.lean) | Periodic-point entropy approximation `symEntropy_eq_of_periodic_subset` | §2.2, §4.1–4.2 |
| [`SymbolicRightContinuity.lean`](Papers/arxiv_2610_03327/SymbolicRightContinuity.lean) | Symbolic right-continuity of `b ↦ symEntropy (omegaSpace a₀ b)` | §2.2, §4.1–4.2 |
| [`EntropyContinuity.lean`](Papers/arxiv_2610_03327/EntropyContinuity.lean) | Proposition 2.1 (`continuousOn_survivorEntropy_right`), left-continuity, reflected continuity | §2.2, §4.4, §5 |
| [`StaircaseAndCorollaries.lean`](Papers/arxiv_2610_03327/StaircaseAndCorollaries.lean) | `IsDevilsStaircaseOn`, Theorem 1.5, Corollary 3, piecewise-linear EDLM staircases, `affineEndpointRescale` | §1.1–1.2, §4.4, §5 |
