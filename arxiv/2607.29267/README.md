# Khovanskii's Bezout-type Theorem for Pfaffian Functions (`arXiv:2607.29267`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the self-contained proof of Khovanskii's Bezout-type bound for Pfaffian
systems and its application to bounding the number of connected components of a Pfaffian zero set.

## Formalization Notes

This file logs boundary conditions identified while formalizing Martin Lotz and Abhiram Natarajan,
*Khovanskii's Bezout-type Theorem for Pfaffian Functions: A Self-Contained Proof, and Applications*
(`arXiv:2607.29267`, compiled from `main.tex`). Both items are
minor boundary omissions with verified counterexamples and adjusted formulations; all downstream results
and proofs hold as written under the amended hypotheses.

### 1. Lemma 2.8 (`le:composition`, `main.tex:147-153`): Missing condition `β ≥ 1 ∨ α ≥ 2`

- **Source statement**: For $g \in \mathrm{Pfaff}_{\alpha,\beta,s}(\mathcal{U}; \mathbb{R}^m)$
  and $h \in \mathrm{Pfaff}_{\alpha',\beta',s'}(\mathbb{R}^m)$ with $s' \ge 1$, Lemma 2.8 states
  that $h \circ g \in \mathrm{Pfaff}_{(\alpha'+1)\beta + \alpha - 1,\; \beta\beta',\; ms + s'}(\mathcal{U})$.
- **Note**: Definition 2.1 (`main.tex:94`) requires every Pfaffian chain to have
  chain-degree $\alpha_{\mathrm{new}} \in \mathbb{N}_{>0}$, while allowing degree $\beta \in \mathbb{N}$
  (including $\beta = 0$ for constant functions). When $\alpha = 1$ and $\beta = 0$, the claimed
  chain-degree $(\alpha' + 1)\beta + \alpha - 1$ evaluates to $0$, which is not a valid
  chain-degree under Definition 2.1.
- **Formalized counterexample**:
  `Papers.arxiv_2607_29267.lemma_composition_counterexample_alpha_one_beta_zero`
  (in `Papers/arxiv_2607_29267/PfaffianAlgebra.lean`), taking $g(x) = 0 \in \mathrm{Pfaff}_{1,0,0}(\mathbb{R}; \mathbb{R})$
  and $h(y) = e^y \in \mathrm{Pfaff}_{1,1,1}(\mathbb{R})$, proves that $h \circ g$ does not
  belong to $\mathrm{Pfaff}_{0, 0, 1}(\mathbb{R})$ under standard Lean axioms.
- **Formalization**: Assuming $\beta \ge 1 \lor \alpha \ge 2$ (`1 ≤ β ∨ 2 ≤ α`), we have
  $(\alpha' + 1)\beta + \alpha - 1 \ge 1$ for every $\alpha' \ge 1$, and both parts of Lemma 2.8
  hold without change (proved as `Papers.arxiv_2607_29267.lemma_composition_general` and
  `Papers.arxiv_2607_29267.lemma_composition_shared_chain`).

### 2. Theorem 1.2 (`thm:pfaffian-connected-components`, `main.tex:65-74` and `main.tex:551`): Missing condition `β ≥ 1`

- **Source statement**: Theorem 1.2 bounds the number of connected components of the zero set
  $\mathcal{Z}(f_1, \dots, f_m) \subseteq \mathbb{R}^n$ of Pfaffian functions of common format
  $(\alpha, \beta, s)$ (with chain depending on $k \le n$ variables) by Equation (1.1) (`eq:jones`):
  $$2^{\frac{s(s-1)}{2}+1} (\alpha + 2\beta - 1)^{n-1} \beta \left(n(\alpha + 2\beta - 2) + \alpha(\min\{k, s\} - 1) + 2\right)^s.$$
- **Note**: Definition 2.1 allows $\beta = 0$, whereas the proof (`main.tex:551`) uses
  $2 \le 2\beta$ ("The added term is a polynomial of degree $2 \le 2\beta$") and Equation (1.1)
  has an overall factor of $\beta$. When $\beta = 0$, the formula evaluates to $0$, whereas a
  constant-zero function $f_1 \equiv 0$ on $\mathbb{R}^n$ has $\mathcal{Z}(f_1) = \mathbb{R}^n$
  with $1$ connected component.
- **Formalized counterexample**:
  `Papers.arxiv_2607_29267.theorem_pfaffian_connected_components_counterexample_beta_zero`
  (in `Papers/arxiv_2607_29267/ConnectedComponents.lean`), with $n = 1, m = 1, \alpha = 1, \beta = 0, s = 0, k = 0$
  and $F_1 \equiv 0$, proves under standard Lean axioms that
  `connectedComponentsBound 1 1 0 0 0 < Nat.card (ConnectedComponents (zeroSet F))` ($0 < 1$).
- **Formalization**: Adding the assumption $1 \le \beta$ (together with the paper's standing
  assumption $n \in \mathbb{N}_{>0}$ from `main.tex:88`), Equation (1.1) holds in full generality
  (proved as `Papers.arxiv_2607_29267.theorem_pfaffian_connected_components` and
  `Papers.arxiv_2607_29267.theorem_pfaffian_connected_components_dependsOnVars`, with non-vacuity
  witness `Papers.arxiv_2607_29267.nonvacuity_theorem_pfaffian_connected_components`).
- **Minor notation slip**: In `main.tex:68`, the display defining $\mathcal{Z}(f_1, \dots, f_m)$
  prints $g_1(x) = \cdots = g_k(x) = 0$ instead of $f_1(x) = \cdots = f_m(x) = 0$; Section 5
  (`main.tex:547`) uses the intended definition $Z := \mathcal{Z}(F) = \{x \in \mathbb{R}^n \mid \forall r, F_r(x) = 0\}$.

## Source & Attribution

- **Title**: *Khovanskii's Bezout-type Theorem for Pfaffian Functions: A Self-Contained Proof, and Applications*
- **Author(s)**: Martin Lotz, Abhiram Natarajan
- **Copyright**: Copyright © 2026 Martin Lotz, Abhiram Natarajan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.29267 (`arXiv:2607.29267v1`); arXiv math.AG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, examples, remarks, intermediate lemmas, claims,
corollaries, and main theorems of `arXiv:2607.29267` (Sections 1–5 of
`main.tex`). Every declaration lives in
`namespace Papers.arxiv_2607_29267` and is proved strictly under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems and zero external conjecture
axioms.

Two minor boundary conditions omitted in the preprint statements (the `β ≥ 1 ∨ α ≥ 2` condition
in Lemma 2.8 and the `β ≥ 1` condition in Theorem 1.2) are documented in `## Formalization Notes`, each paired
with a formally verified counterexample and sharp amended theorem.

## Module Map

- `Papers/arxiv_2607_29267.lean`: Umbrella export module re-exporting all eight submodules.
- `Papers/arxiv_2607_29267/Defs.lean`: Partial derivatives, gradients, Jacobians, regular
  solutions, Pfaffian chains and functions (Definition 2.1), coordinate dependence, monotonicity
  (Remark 2.2), analyticity and smoothness (Remark 2.4), polynomial differentiation along a chain,
  and coordinate lifts/permutations.
- `Papers/arxiv_2607_29267/PfaffianAlgebra.lean`: Elementary examples and fewnomials
  (Example 2.5), chain concatenation, closure under sums, products, and partial derivatives
  (Lemma 2.6, Remark 2.7), composition (Lemma 2.8 and boundary counterexample), and affine
  invariance.
- `Papers/arxiv_2607_29267/RealBezout.lean`: Real Bezout inequality (Theorem 2.9).
- `Papers/arxiv_2607_29267/RolleDeterminant.lean`: Lifted variable map, Rolle determinant matrix,
  block determinant identity, and degree bound (Lemma 3.3).
- `Papers/arxiv_2607_29267/KhovanskiiRolle.lean`: Khovanskii–Rolle lemma (Lemma 3.1) and counting
  corollary (Corollary 3.2).
- `Papers/arxiv_2607_29267/KhovanskiiTheorem.lean`: Regular-solution perturbation (Claim 4.1),
  proper-lift induction step (Section 4), removal of properness (Claim 4.2), and Khovanskii's
  Bezout-type theorem (Theorem 1.1).
- `Papers/arxiv_2607_29267/ComponentReduction.lean`: Compact separation of connected components,
  regular-value hypersurface construction, critical-point system regularity via Sard's theorem,
  and lower bound on regular solutions (Section 5, Steps 1–4).
- `Papers/arxiv_2607_29267/ConnectedComponents.lean`: Bound on the number of connected components
  of a Pfaffian zero set (Theorem 1.2), exact integer-cast verification of Equation (1.1),
  `β = 0` boundary counterexample, and non-vacuity witnesses for Theorems 1.1 and 1.2.

## Paper-to-Lean Correspondence

| Paper Result (`main.tex`) | Lean Declaration (`Papers.arxiv_2607_29267.*`) | Module |
|---|---|---|
| Definition 2.1 (`def:pfaffian`) | `PfaffianChain`, `IsPfaffianWithChain`, `IsPfaffian`, `IsPfaffianMap` | `Defs.lean` |
| Remark 2.2 (monotonicity) | `IsPfaffian.mono` | `Defs.lean` |
| Remark 2.4 (`rem:analytic`) | `IsPfaffianWithChain.analyticOnNhd`, `IsPfaffianWithChain.contDiff_univ` | `Defs.lean` |
| Example 2.5 (`ex:1`, 1–6) | `example_polynomial`, `example_exp`, `example_tanh`, `example_sigmoid`, `example_arctan`, `example_monomial`, `example_fewnomial` | `PfaffianAlgebra.lean` |
| Lemma 2.6 (`le:pfaffalgebra`) | `lemma_pfaffalgebra_add`, `lemma_pfaffalgebra_mul`, `lemma_pfaffalgebra_pderiv` | `PfaffianAlgebra.lean` |
| Remark 2.7 (`re:1`) | `remark_linear_comb` | `PfaffianAlgebra.lean` |
| Lemma 2.8 (`le:composition`) | `lemma_composition_general`, `lemma_composition_shared_chain`, `lemma_composition_counterexample_alpha_one_beta_zero`, `isPfaffian_comp_affine` | `PfaffianAlgebra.lean` |
| Theorem 2.9 (`thm:real-bezout`) | `real_bezout_inequality`, `real_bezout_inequality_value` | `RealBezout.lean` |
| Lemma 3.1 (`lem:kho-rolle`) | `khovanskii_rolle_lemma` | `KhovanskiiRolle.lean` |
| Corollary 3.2 (`cor:kho-rolle`) | `khovanskii_rolle_corollary` | `KhovanskiiRolle.lean` |
| Lemma 3.3 (`lem:rolle-det-degree`) | `lemma_rolle_det_degree` | `RolleDeterminant.lean` |
| Claim 4.1 (`claim:regular-solutions`) | `claim_regular_solutions` | `KhovanskiiTheorem.lean` |
| Claim 4.2 (`claim:G-proper`) | `claim_remove_properness` | `KhovanskiiTheorem.lean` |
| Theorem 1.1 (`thm:khovanskii`) | `theorem_khovanskii`, `theorem_khovanskii_dependsOnVars` | `KhovanskiiTheorem.lean` |
| Section 5 Steps 1–4 (`eqn:crit-system`) | `exists_critSystem_regularSolutions_ge` | `ComponentReduction.lean` |
| Theorem 1.2 (`thm:pfaffian-connected-components`) | `theorem_pfaffian_connected_components`, `theorem_pfaffian_connected_components_dependsOnVars`, `theorem_pfaffian_connected_components_counterexample_beta_zero` | `ConnectedComponents.lean` |
| Non-vacuity witnesses | `nonvacuity_theorem_khovanskii`, `nonvacuity_theorem_pfaffian_connected_components` | `ConnectedComponents.lean` |
