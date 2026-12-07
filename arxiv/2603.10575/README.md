# Shadowing Phenomenon for Composition Operators on $H^2(\mathbb{D})$ (`arXiv:2603.10575v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Artur Blois, Ben-Hur Eidt, Paulo Lupatini, and Osmar R. Severiano, *Shadowing phenomenon for composition operators on the Hardy space $H^2(\mathbb{D})$*, proving all theorems, propositions, lemmas, and corollaries of the paper (`arXiv:2603.10575v2`, `Arquivo_corrigido.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Shadowing phenomenon for composition operators on the Hardy space $H^2(\mathbb{D})$*
- **Author(s)**: Artur Blois, Ben-Hur Eidt, Paulo Lupatini, Osmar R. Severiano
- **Copyright**: Copyright © 2026 Artur Blois, Ben-Hur Eidt, Paulo Lupatini, Osmar R. Severiano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.10575 (`arXiv:2603.10575v2`); DOI: https://doi.org/10.4153/s000843952610280x; Canadian Mathematical Bulletin
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every declaration in `Papers/arxiv_2603_10575/` lives inside `namespace Papers.arxiv_2603_10575` and is proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using no additional axioms or `sorry`.
- Supporting reusable Hilbert-space linear dynamics infrastructure (the right-spectrum sufficiency criterion for two-sided shadowing on a complex Hilbert space) lives in [`PaperLib/Dynamics/LinearDynamics/HilbertShadowing.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/LinearDynamics/HilbertShadowing.lean) on canonical `Mathlib` and `PaperLib` carriers, also under standard Lean axioms.
- For $p \neq 2$ and $\phi$ a hyperbolic automorphism or hyperbolic non-automorphism of type I, positive shadowing on $H^p(\mathbb{D})$ is explicitly posed in Section 4 (`Arquivo_corrigido.tex:777-779`, Question 2) as an open problem and is not claimed.
- For parabolic automorphisms (**PA**) on $H^1(\mathbb{D})$, `IsParabolic.diskHardy_not_hasPositiveShadowing` covers all $1 \le p < \infty$ (both **PA** and **PNA**), proving Theorem 4.3 and resolving Open Question 1 (`Arquivo_corrigido.tex:770-772`) in the negative.

## Module Map

| File | Mathematical content |
| :--- | :--- |
| [`Papers/arxiv_2603_10575.lean`](Papers/arxiv_2603_10575/) | Root export module re-exporting all formalization modules |
| [`ShadowingDefs.lean`](Papers/arxiv_2603_10575/ShadowingDefs.lean) | $\mathbb{N}_0$-indexed pseudo-orbits and positive shadowing (Defs. 2.1–2.2), similarity invariance (Prop. 2.3), generalized hyperbolicity (Def. 2.4) and Bernardes–Messaoudi shadowing, and Pituk's right-spectrum characterization (Theorem A) |
| [`LinearFractional.lean`](Papers/arxiv_2603_10575/LinearFractional.lean) | Linear fractional self-maps `LinearFractionalSelfMap`, Hardy composition operators `lftCompOp` and `lftDiskHardyCompOp`, `diskHardySpaceTwoEquiv`, and Möbius extensions on `OnePoint ℂ` |
| [`LinearFractionalForms.lean`](Papers/arxiv_2603_10575/LinearFractionalForms.lean) | Automorphism inverses, conjugation similarity, and Table 1 canonical forms (`parabolicForm`, `hyperbolicTypeIForm`, `hyperbolicAutForm`, `hyperbolicTypeIIForm`, `ellipticForm`, `loxodromicForm`) |
| [`LinearFractionalClassification.lean`](Papers/arxiv_2603_10575/LinearFractionalClassification.lean) | Brouwer fixed-point existence on `closedBall 0 1`, eight-way fixed-point classification, canonical conjugacy reductions, and attracting boundary fixed point for `HA` |
| [`ParabolicAndFixedPoint.lean`](Papers/arxiv_2603_10575/ParabolicAndFixedPoint.lean) | Subsections 3.1–3.2: non-shadowing with an interior fixed point (Prop. 3.1, Cor. 3.2), power-sum estimate (Lemma 3.3), and parabolic non-shadowing (Thm. 3.4) |
| [`HyperbolicAutomorphism.lean`](Papers/arxiv_2603_10575/HyperbolicAutomorphism.lean) | Subsection 3.3: spectral annulus of hyperbolic automorphism operators, explicit right inverse away from the unit circle, and positive shadowing for `HA` (Prop. 3.5) |
| [`HyperbolicNonAutomorphism.lean`](Papers/arxiv_2603_10575/HyperbolicNonAutomorphism.lean) | Subsection 3.4: Cayley and Paley–Wiener similarity `C_{φ_a} ∼ a⁻¹ C_{ψ_a} ∼ W_a`, generalized hyperbolicity of `W_a` (Thm. 3.6), and positive shadowing for `W_a` and `HNA I` (Cor. 3.7, Cor. 3.8) |
| [`HpSpaces.lean`](Papers/arxiv_2603_10575/HpSpaces.lean) | Section 4: $H^\infty(\mathbb{D})$ non-shadowing (Prop. 4.1), $H^p(\mathbb{D})$ pointwise growth estimate, and non-shadowing for interior fixed points (Thm. 4.2) and parabolic maps (Thm. 4.3 + Question 1) |
| [`MainTheorem.lean`](Papers/arxiv_2603_10575/MainTheorem.lean) | Main characterization (`hasPositiveShadowing_lftCompOp_iff`, `hasPositiveShadowing_lftDiskHardyCompOp_two_iff`) and joint witnesses for all Table 1 classes (`canonical_table_witnesses`) |

## Main Formalized Results

- **Main Theorem (`\label{Theorem}`, Theorem 2.6, `Arquivo_corrigido.tex:222-223`)**: `Papers.arxiv_2603_10575.hasPositiveShadowing_lftCompOp_iff` (on `TauCeti.HardySpace`) and `Papers.arxiv_2603_10575.hasPositiveShadowing_lftDiskHardyCompOp_two_iff` (on `Complex.DiskHardySpace 2`): `lftCompOp φ` has the ($\mathbb{N}_0$-indexed) positive shadowing property if and only if `φ.IsHA ∨ φ.IsHNAI`.
- **Table 1 Witnesses (`Arquivo_corrigido.tex:59-96`)**: `Papers.arxiv_2603_10575.canonical_table_witnesses`, paired with `hyperbolicAutForm_isHA`, `hyperbolicTypeIForm_isHNAI`, `hyperbolicTypeIIForm_isHNAII`, `parabolicForm_isPA`, `parabolicForm_isPNA`, `ellipticForm_isEA`, and `loxodromicForm_isLOX`.
- **Similarity Invariance (`\label{similar}`, Proposition 2.3, `Arquivo_corrigido.tex:141-142`)**: `Papers.arxiv_2603_10575.AreSimilar.hasPositiveShadowing_iff`.
- **Generalized Hyperbolicity (`Arquivo_corrigido.tex:156-163`)**: `Papers.arxiv_2603_10575.IsGeneralizedHyperbolic.hasPositiveShadowing` proves unconditionally that every generalized hyperbolic operator on a complex Banach space has the positive shadowing property.
- **Theorem A (`\label{Pituk}`, Pituk Theorem 1.7, `Arquivo_corrigido.tex:519-520`)**: `Papers.arxiv_2603_10575.hasTwoSidedShadowing_iff_disjoint_rightSpectrum` proves both directions of the equivalence `HasTwoSidedShadowing U ↔ Disjoint (ContinuousLinearMap.rightSpectrum ℂ U.toContinuousLinearMap) (Metric.sphere (0 : ℂ) 1)` on any complex Hilbert space (reusing `Dynamics.hasLinearShadowing_of_disjoint_rightSpectrum` from `PaperLib` for sufficiency and `HasTwoSidedShadowing.disjoint_rightSpectrum` for necessity).
- **Interior Fixed Point & Parabolic Non-Shadowing (Subsections 3.1–3.2, `Arquivo_corrigido.tex:235-340`)**: `compositionOp_not_hasPositiveShadowing_of_fixedPt` (Prop. 3.1), `not_hasPositiveShadowing_of_isEA_or_isHNAII_or_isLOX` (Cor. 3.2), `norm_sum_cpow_ge` (Lemma 3.3), `parabolicForm_not_hasPositiveShadowing`, and `IsParabolic.not_hasPositiveShadowing` (Thm. 3.4).
- **Hyperbolic Automorphisms (Subsection 3.3, `Arquivo_corrigido.tex:517-533`)**: `spectrum_lftCompOp_of_isHA`, `not_mem_rightSpectrum_hyperbolicAutForm`, and `LinearFractionalSelfMap.IsHA.hasPositiveShadowing` (Prop. 3.5).
- **Hyperbolic Non-Automorphisms of Type I (Subsection 3.4, `Arquivo_corrigido.tex:537-683`)**: `areSimilar_lftCompOp_hyperbolicTypeIForm_dilatedExpWeighted`, `isGeneralizedHyperbolic_dilatedExpWeighted` (Thm. 3.6 `\label{Teo Difícil}`), `subspaceN_subset_image_dilatedExpWeighted`, `hasPositiveShadowing_dilatedExpWeighted` (Cor. 3.7 `\label{W_a}`), and `LinearFractionalSelfMap.IsHNAI.hasPositiveShadowing` (Cor. 3.8).
- **$H^p(\mathbb{D})$ Extensions (Section 4, `Arquivo_corrigido.tex:686-779`)**: `hInfCompOp_not_hasPositiveShadowing` ($H^\infty(\mathbb{D})$, Prop. 4.1), `diskHardySpace_norm_apply_le` (`\eqref{pointwiseHp}`), `diskHardy_compOp_not_hasPositiveShadowing_of_fixedPt` (Thm. 4.2), and `IsParabolic.diskHardy_not_hasPositiveShadowing` (Thm. 4.3 `\label{Teo para H^p's}` + Question 1).

## Formalization Notes

Source analyzed: `Arquivo_corrigido.tex` (`arXiv:2603.10575v2`, Artur Blois, Ben-Hur Eidt, Paulo Lupatini, and Osmar R. Severiano, *Shadowing phenomenon for composition operators on the Hardy space $H^2(\mathbb{D})$*).

All compiled definitions, lemmas, propositions, theorems, and corollaries of `Arquivo_corrigido.tex` hold faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The notes below document parameter explicitness and scope extensions relative to the printed text.

### 1. Table 1 loxodromic parameter condition (`Arquivo_corrigido.tex:84, 99`)

- In Table 1 (`Arquivo_corrigido.tex:84`), the canonical **LOX** row prints $\phi(z) = a(z-c) + c$ with $|a| + |1 - a||c| \le 1$ without explicitly displaying $0 < |a| < 1$ (as noted in the authors' TeX comment at `Arquivo_corrigido.tex:99`, $a = 0$ yields a constant map rather than an LFT and $|a| = 1$ yields the identity or an elliptic automorphism, both excluded by the prose definition at `Arquivo_corrigido.tex:201-202`). In Lean, `loxodromicForm` includes the explicit non-degeneracy hypotheses `ha0 : a ≠ 0` and `ha1 : ‖a‖ < 1`.

### 2. Resolution of Open Question 1 (`Arquivo_corrigido.tex:770-772`) in Theorem 4.3

- Theorem 4.3 (`\label{Teo para H^p's}`, `Arquivo_corrigido.tex:727-732`) establishes failure of positive shadowing for **PA** on $H^p(\mathbb{D})$ when $1 < p < \infty$ and for **PNA** when $1 \le p < \infty$, leaving the endpoint **PA** on $H^1(\mathbb{D})$ as Open Question 1 (`Arquivo_corrigido.tex:770-772`).
- By evaluating the natural pseudo-orbit at the moving sample point $z_n = (n - 1)/(n + 1) \in \mathbb{D}$ rather than at $0$, `parabolicForm_diskHardy_not_hasPositiveShadowing` and `IsParabolic.diskHardy_not_hasPositiveShadowing` (`Papers/arxiv_2603_10575/HpSpaces.lean`) prove `¬ HasPositiveShadowing (lftDiskHardyCompOp p φ)` for every parabolic self-map (`PA` or `PNA`) and every $1 \le p < \infty$. This yields both parts of Theorem 4.3 and resolves Question 1 in the negative.

### 3. Open Question 2 (`Arquivo_corrigido.tex:777-779`)

- As noted in `Arquivo_corrigido.tex:775-779`, whether $C_\phi$ has the positive shadowing property on $H^p(\mathbb{D})$ for $1 \le p < \infty$ with $p \neq 2$ when $\phi$ is of type **HA** or **HNA I** remains an open question and is not formalized.
