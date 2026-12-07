# An Elementary Proof of the Hambly–Lyons Uniqueness Theorem (`arXiv:2609.12283`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Walter Schachermayer, Josef Teichmann, and Valentin Tissot-Daguette,
*An Elementary Proof of the Hambly--Lyons Uniqueness Theorem* (`arXiv:2609.12283`).

## Formalization Notes

None.

All definitions, intermediate lemmas, propositions, and theorems in Walter Schachermayer, Josef Teichmann, and Valentin Tissot-Daguette, *An Elementary Proof of the Hambly--Lyons Uniqueness Theorem* (`arXiv:2609.12283`, `hambly_lyons_20260528.tex`, licensed under CC BY 4.0) have been formalized in Lean 4 under standard Lean axioms without mathematical discrepancies in the compiled source statements.

## Source & Attribution

- **Title**: *An Elementary Proof of the Hambly--Lyons Uniqueness Theorem*
- **Author(s)**: Walter Schachermayer, Josef Teichmann, Valentin Tissot-Daguette
- **Copyright**: Copyright © 2026 Walter Schachermayer, Josef Teichmann, Valentin Tissot-Daguette (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.12283 (`arXiv:2609.12283v2`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, intermediate lemmas, propositions, and main theorems in `arXiv:2609.12283` are formalized unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Extended & truncated tensor algebras (`PaperLib/LinearAlgebra/TensorAlgebra/`)**:
  - [`ExtendedTensor.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/TensorAlgebra/ExtendedTensor.lean): formal extended tensor algebra $T((M)) = \prod_{n=0}^\infty M^{\otimes n}$, $N$-truncated tensor algebra $T^{(N)}(M)$, Cauchy tensor product, counit, level-$1$ projection, counit-$1$ inverse, and projective-limit truncation homomorphisms.
  - [`ExtendedTensorTopology.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/TensorAlgebra/ExtendedTensorTopology.lean): word-coordinate functionals $(\cdot)^w$, deconcatenation convolution, finite-word dual submodule $T(M^*)$, projective tensor norms on $(\mathbb{R}^d)^{\otimes n}$, locally convex metrizable product topology on $T((\mathbb{R}^d))$ and $T^{(N)}(\mathbb{R}^d)$, and continuous linear dual characterization $T((\mathbb{R}^d))' = T((\mathbb{R}^d)^*)$.
- **Paper formalization (`Papers/arxiv_2609_12283/`)**:
  - [`CompactTree.lean`](Papers/arxiv_2609_12283/CompactTree.lean): compact metric trees (`IsCompactTree`), tree-like paths (`IsTreeLikePath`), quotient-map continuity and Tietze extensions for loop factorizations (Remark 3.3), the circle-free characterization (`isCompactTree_iff_no_isJordanCurve`), and vanishing complex-logarithm monodromy (`exp_lift_eq_endpoints_of_isTreeLikePath`).
  - [`StieltjesIntegral.lean`](Papers/arxiv_2609_12283/StieltjesIntegral.lean): continuous bounded-variation paths (`IsContBVOn`, `IsContBV`) and Riemann–Stieltjes integration (`stieltjesIntegral`) built on finite-horizon vector measures, including uniform partition convergence, integration by parts, Stieltjes substitution, monotone reparametrization invariance, and uniform integrand limits.
  - [`Signature.lean`](Papers/arxiv_2609_12283/Signature.lean): iterated Riemann–Stieltjes signature components (`sigWordLe`), extended and truncated path signatures (`pathSignature`, `truncPathSignature`), the signature curve (`signatureCurve`), shuffle product identity, Chen's identity (Proposition 2.1), reparametrization invariance (Proposition 2.3), Stone–Weierstrass density of finite-word linear functionals on $C(\Gamma([0,1]))$ (Proposition 2.4), and the linear one-form lemma (Lemma 2.5).
  - [`LevyAreaWinding.lean`](Papers/arxiv_2609_12283/LevyAreaWinding.lean), [`WindingFormApprox.lean`](Papers/arxiv_2609_12283/WindingFormApprox.lean), [`LevyAreaDiskIntegral.lean`](Papers/arxiv_2609_12283/LevyAreaDiskIntegral.lean), [`LevyAreaPolyApprox.lean`](Papers/arxiv_2609_12283/LevyAreaPolyApprox.lean), [`LevyAreaWindingIntegral.lean`](Papers/arxiv_2609_12283/LevyAreaWindingIntegral.lean): planar Lévy area (`levyArea`), topological winding numbers (`windingNumberBV`, `windingNumberTotal`), angular one-form representation and bivariate polynomial one-form approximation on compact subsets of $\mathbb{R}^2 \setminus \{0\}$, the planar Lebesgue winding-number integral representation (Proposition 2.6), and vanishing Lévy area on tree-like planar paths (Lemma 3.4).
  - [`TreeLikeSignature.lean`](Papers/arxiv_2609_12283/TreeLikeSignature.lean): level-$2$ signature characterization for planar loops (Lemma 3.4), inductive preservation of tree-like loop factorizations under truncated and full signature lifts (Proposition 3.5), and trivial total signature $\operatorname{Sig}_{0,1}(\gamma) = \mathbf{1}$ for tree-like paths.
  - [`SubintervalTree.lean`](Papers/arxiv_2609_12283/SubintervalTree.lean): the sub-interval lemma (Lemma 4.1), compact metric tree structure on the signature range $T_\gamma = \Gamma([0,1]) \subset T((\mathbb{R}^d))$, continuous level-$1$ factorization (Theorem 4.2), and the converse implication $\operatorname{Sig}_{0,1}(\gamma) = \mathbf{1} \implies \gamma \text{ tree-like}$.
  - [`HamblyLyons.lean`](Papers/arxiv_2609_12283/HamblyLyons.lean): the full Hambly–Lyons uniqueness theorem $\operatorname{Sig}_{0,1}(\gamma) = \mathbf{1} \iff \gamma \text{ is tree-like}$ (Theorem 5.1), path concatenation and reversal algebra, separation of based continuous bounded-variation paths modulo tree-like equivalence, and explicit planar benchmarks.
