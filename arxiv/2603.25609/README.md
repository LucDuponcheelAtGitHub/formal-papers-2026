# Extending Theorems of Boros and Menzer (`arXiv:2603.25609v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marek Balcerzak and Michał Popławski, *"Extending theorems of Boros and
Menzer"*, `arXiv:2603.25609v1` (2026).

## Formalization Notes

Source paper: Marek Balcerzak and Michał Popławski, *"Extending theorems of Boros and Menzer"*,
`arXiv:2603.25609v1` (2026), https://arxiv.org/abs/2603.25609.

All numbered theorems, lemmas, facts, and corollaries in `arXiv:2603.25609v1` (Theorems 1.1, 1.2,
3.1, 3.5, and 4.3; Fact 3.2; Lemmas 4.1 and 4.2; Corollaries 3.3, 5.1, and 5.4) hold as stated and
are formalized unconditionally under standard Lean axioms. Below we record two minor statement
discrepancies in auxiliary remarks of `arXiv:2603.25609v1`, together with compiling counterexamples
and sharp amended formulations in `Papers/arxiv-2603.25609/MixedLargeness.lean`.

---

### 1. Post-Theorem 4.3 Remark on `f : ℝ^k → ℝ` (`New_Boros_Menzer_20.03__1_.tex`, Section 4, line 346, `arXiv:2603.25609v1`)

#### Source statement

Immediately after the proof of Theorem 4.3, line 346 of `arXiv:2603.25609v1`
remarks:

> *"Like it was mentioned for Theorem 3.5, also Theorem 4.3 can be generalized to the case when
> $f \colon \mathbb{R}^k \to \mathbb{R}$."*

#### Note

While the multivariate generalization of Theorem 3.5 to $f \colon \mathbb{R}^k \to \mathbb{C}$
(Section 3, line 290) holds in every finite dimension $k \ge 1$
(`Papers.arxiv_2603_25609.eq_zero_euclidean_complex_of_mul_eq_zero_of_notMem_mendez`), the
conditional inequality in Theorem 4.3 does not extend to $k \ge 2$ under positive-measure, Baire
non-meagre, or Mendez mixed largeness of $D \subseteq \mathbb{R}^k \times \mathbb{R}^k$. In
dimension $k \ge 2$, a subset $P \subseteq \mathbb{R}^k$ closed under rational scalar multiplication
$r x$ ($r \in \mathbb{Q}$) can contain a nonempty open cone (hence be Borel, of positive Lebesgue
measure, and Baire non-meagre) without having null or meagre complement in $\mathbb{R}^k$, so Lemma
4.1 fails for $k \ge 2$.

Concretely, for every $k \ge 2$, consider the continuous degree-$2$ generalized monomial
\[
  f \colon \mathbb{R}^k \to \mathbb{R}, \qquad f(x_0, x_1, \dots, x_{k-1}):= x_0^2 - x_1^2,
\]
associated with the nonzero symmetric bi-additive form
$F(x, y) = x_0 y_0 - x_1 y_1$, and let
\[
  U:= \{x \in \mathbb{R}^k \mid f(x) > 0\}, \qquad D:= U \times U \subseteq \mathbb{R}^k \times \mathbb{R}^k.
\]
Then $D$ is a nonempty open subset of $\mathbb{R}^k \times \mathbb{R}^k$; hence $D$ is Borel, has
positive Lebesgue measure, is Baire non-meagre, and lies outside both Mendez $\sigma$-ideals
$\mathcal{M}(\mathbb{R}^k) \otimes \mathcal{N}(\lambda_k)$ and
$\mathcal{N}(\lambda_k) \otimes \mathcal{M}(\mathbb{R}^k)$. Moreover, $f(x) f(y) > 0$ for every
$(x, y) \in D$, yet at the standard basis vectors $e_0, e_1 \in \mathbb{R}^k$ one has
$f(e_0) f(e_1) = 1 \cdot (-1) = -1 < 0$.

#### Lean counterexample and sharp amended statements

* **Counterexample (`k ≥ 2`)**:
  `Papers.arxiv_2603_25609.euclideanDiffSq`,
  `Papers.arxiv_2603_25609.isMonomialOfDegree_two_euclideanDiffSq`, and
  `Papers.arxiv_2603_25609.exists_monomialOfDegree_two_euclidean_not_forall_tensorMul_nonneg` in
  `Papers/arxiv_2603_25609/MixedLargeness.lean`.
* **Sharp dimension characterization (`k ≤ 1`)**:
  `Papers.arxiv_2603_25609.isHomogeneousMonomial_tensorMul_nonneg_of_finrank_le_one_of_notMem_mendez`
  and `Papers.arxiv_2603_25609.forall_monomialOfDegree_even_euclidean_tensorMul_nonneg_iff_le_one`
  prove that the Mendez-ideal conditional inequality holds for all even-degree generalized monomials
  on $\mathbb{R}^k$ if and only if $k \le 1$.
* **Sharp co-negligible formulation in arbitrary dimension**:
  `Papers.arxiv_2603_25609.isGroupPolynomial_tensorMul_nonneg_of_compl_mem_mendez` proves that on
  any finite-dimensional real normed space $E$, if $f \colon E \to \mathbb{R}$ is a generalized
  polynomial and $f(x) f(y) \ge 0$ holds on a set $D \subseteq E \times E$ whose complement
  $(E \times E) \setminus D$ belongs to $\mathcal{M}(E) \otimes \mathcal{N}(\lambda_E)$ or
  $\mathcal{N}(\lambda_E) \otimes \mathcal{M}(E)$, then $f(x) f(y) \ge 0$ holds on all of
  $E \times E$.

---

### 2. Coordinate-Axis Vanishing Observation in Remark 5.2 (`New_Boros_Menzer_20.03__1_.tex`, Section 5, line 383, `arXiv:2603.25609v1`)

#### Source statement

In Section 5, Remark 5.2 (line 383 of `arXiv:2603.25609v1`), with
$\widetilde{f}(x, y) := f(x) f(y)$ for a generalized polynomial $f \colon \mathbb{R} \to \mathbb{C}$,
the text states:

> *"Clearly, if $\widetilde{f}$ nanishes [sic] on sets $\{0\} \times \mathbb{R}$ or
> $\mathbb{R} \times \{0\}$ that are meager of measure zero, then $f$ vanishes everywhere."*

#### Note

Both coordinate axes $\{0\} \times \mathbb{R}$ and $\mathbb{R} \times \{0\}$ are indeed Borel,
meagre in $\mathbb{R}^2$, of planar Lebesgue measure zero, and members of both Mendez ideals
$\mathcal{M}(\mathbb{R}) \otimes \mathcal{N}(\lambda)$ and
$\mathcal{N}(\lambda) \otimes \mathcal{M}(\mathbb{R})$
(`Papers.arxiv_2603_25609.zero_prod_univ_and_univ_prod_zero_mem_realPlaneIdeals`). However,
vanishing of $\widetilde{f}(x, y) = f(x) f(y)$ on $\{0\} \times \mathbb{R}$ (or on
$\mathbb{R} \times \{0\}$) means $f(0) f(y) = 0$ for all $y \in \mathbb{R}$, which is satisfied by
every generalized polynomial with $f(0) = 0$ — in particular by every generalized monomial of
positive degree. For example, $f(x) = x$ is a continuous generalized monomial of degree $1$ with
$\widetilde{f}(x, y) = x y = 0$ for all $(x, y) \in (\{0\} \times \mathbb{R}) \cup
(\mathbb{R} \times \{0\})$, while $f(1) = 1 \neq 0$.

#### Lean counterexample and sharp amended statements

* **Counterexample**:
  `Papers.arxiv_2603_25609.exists_monomialOfDegree_one_tensorMul_eq_zero_on_axes_ne_zero` in
  `Papers/arxiv_2603_25609/MixedLargeness.lean`.
* **Sharp slice characterization (`{c} × ℝ` and `ℝ × {c}`)**:
  `Papers.arxiv_2603_25609.forall_mem_singleton_prod_univ_tensorMul_eq_zero_iff`,
  `Papers.arxiv_2603_25609.forall_mem_univ_prod_singleton_tensorMul_eq_zero_iff`, and
  `Papers.arxiv_2603_25609.eq_zero_of_tensorMul_eq_zero_on_singleton_prod_univ_of_ne_zero` prove
  that for any $c \in \mathbb{R}$, $\widetilde{f}$ vanishes on $\{c\} \times \mathbb{R}$ (or on
  $\mathbb{R} \times \{c\}$) if and only if either $f(c) = 0$ or $f$ vanishes everywhere on
  $\mathbb{R}$ (so when $f(c) \neq 0$, slice vanishing forces $f \equiv 0$).
* **Sharp meagre, measure-zero planar zero-test set (`Set.diagonal ℝ`)**:
  `Papers.arxiv_2603_25609.diagonal_mem_realPlaneIdeals` and
  `Papers.arxiv_2603_25609.forall_mem_diagonal_tensorMul_eq_zero_iff` prove that the diagonal
  $\{(x, x) \mid x \in \mathbb{R}\} \subseteq \mathbb{R}^2$ is Borel, meagre in $\mathbb{R}^2$, of
  planar Lebesgue measure zero, and contained in both Mendez ideals, and that vanishing of
  $\widetilde{f}$ on the diagonal is equivalent to $f$ vanishing everywhere on $\mathbb{R}$.

## Source & Attribution

- **Title**: Extending theorems of Boros and Menzer
- **Authors**: Marek Balcerzak and Michał Popławski (Institute of Mathematics, Lodz University of
  Technology)
- **Copyright**: Copyright © 2026 Marek Balcerzak and Michał Popławski (retained under the license
  below)
- **Source**: https://arxiv.org/abs/2603.25609 — formalized version: `arXiv:2603.25609v1`
  (submitted 26 March 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/; full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of `CC BY 4.0`
  (https://creativecommons.org/licenses/by/4.0/legalcode), the original work and this adaptation
  are provided "as-is" and "as-available", without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2603_25609.lean` and
  `Papers/arxiv_2603_25609/*.lean`) together with `README.md` constitute an
  AI-generated formalization adapted from `arXiv:2603.25609v1`, translating its definitions,
  theorems, and proofs into machine-checked Lean 4. No endorsement by, or affiliation with, the
  original authors or copyright holders is implied.

## Mathematical Scope

All numbered definitions, facts, lemmas, theorems, and corollaries across Sections 1–5 of
`arXiv:2603.25609v1` are formalized under standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`), with zero `sorry`s and zero custom axioms or
megatheorems:

- **Generalized monomials and generalized polynomials (Section 1)**: symmetric multi-additive
  diagonalizations (`GroupPolynomial.IsHomogeneousMonomial`, `GroupPolynomial.IsMonomialOfDegree`,
  `GroupPolynomial.IsGeneralizedPolynomialOfDegLe`, `GroupPolynomial.IsGroupPolynomial`), rational
  homogeneity $f(r x) = r^m f(x)$, the iterated forward-difference characterizations
  $\Delta_y^m f(x) = m!\, f(y)$ (`EE1`) and $\Delta_y^{p+1} f(x) = 0$ (`EE3`), Choice-based
  discontinuous generalized monomials on $\mathbb{R}$, and Boros–Menzer's pure measure/category
  theorems on $\mathbb{R}^2$ (Theorems 1.1 and 1.2, together with closed positive-measure and
  $G_\delta$ non-meagre kernel reductions).
- **Fubini products of $\sigma$-ideals and Mendez ideals (Section 2)**: bundled $\sigma$-ideals
  (`Descriptive.SigmaIdeal`), the measurable-envelope Fubini product $\mathcal{I} \otimes
  \mathcal{J}$ via $\Phi_{\mathcal{J}}(B) = \{x \mid B_x \notin \mathcal{J}\}$, the Fubini and
  Kuratowski–Ulam identifications $\mathcal{N} \otimes \mathcal{N} = \mathcal{N}(\lambda_2)$ and
  $\mathcal{M} \otimes \mathcal{M} = \mathcal{M}(\mathbb{R}^2)$, Oxtoby's disjoint Borel
  measure–category decomposition $\mathbb{R} = A \sqcup B$, Mendez's two plane decompositions of
  $\mathbb{R}^2$, and all pairwise Borel non-inclusions among $\mathcal{M} \otimes \mathcal{M}$,
  $\mathcal{N} \otimes \mathcal{N}$, $\mathcal{M} \otimes \mathcal{N}$, and $\mathcal{N} \otimes
  \mathcal{M}$.
- **The alternative equation $f(x) f(y) = 0$ (Section 3)**: continuity at $0$ of the Lebesgue
  measure of finite arithmetic progression intersections $A \cap \bigcap_{k=1}^n (A + k h)$ (Fact
  3.2), progression neighborhoods around $0$ (Corollary 3.3 and its Baire Piccard–Pettis
  counterpart), one-variable zero-set rigidity under positive measure or non-meagre Baire category
  (Theorem 3.1 and Remark 3.4), and mixed measure–category vanishing when $f(x) f(y) = 0$ on a
  Borel set $D \notin \mathcal{M} \otimes \mathcal{N}$ or $D \notin \mathcal{N} \otimes \mathcal{M}$
  (Theorem 3.5, formalized both on $\mathbb{R}$ and on $\mathbb{R}^k$).
- **The conditional inequality $f(x) f(y) \ge 0$ (Section 4)**: conullity and comeagreness of
  rational cones containing Borel non-null or non-meagre subsets (Lemma 4.1), closed-range rigidity
  of arbitrary real generalized monomials outside null or meagre sets (Lemma 4.2), and global
  nonnegativity $f(x) f(y) \ge 0$ on $\mathbb{R}^2$ for even-degree generalized monomials when
  $f(x) f(y) \ge 0$ holds on a Borel set $D \notin \mathcal{M} \otimes \mathcal{N}$ or
  $D \notin \mathcal{N} \otimes \mathcal{M}$ (Theorem 4.3).
- **Summary equivalences, open problem, and remarks (Section 5)**: the $7$-way `List.TFAE`
  characterization of identically vanishing generalized polynomials $f \colon \mathbb{R} \to
  \mathbb{C}$ (Corollary 5.1), the $5$-way `List.TFAE` characterization of globally nonnegative
  $\widetilde{f}(x, y) = f(x) f(y)$ for even-degree generalized monomials $f \colon \mathbb{R} \to
  \mathbb{R}$ (Corollary 5.4), the predicate of good zero-test sets and the minimal good-set
  question (Problem 5.3), intended-domain witnesses $D \in (\mathcal{M} \otimes \mathcal{M}) \cap
  (\mathcal{N} \otimes \mathcal{N})$ outside both Mendez ideals, and counterexamples plus sharp
  repairs for the two auxiliary remarks noted in `## Formalization Notes`.

## Module Map

| Source section & items (`arXiv:2603.25609v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Reused Baire decomposition, multi-translate progressions, Novikov–Montgomery category quantifier, Oxtoby decomposition | `PaperLib.Topology.Baire.CategoryQuantifier` | `BaireMeasurableSet.exists_isGδ_subset_not_isMeagre`, `BaireMeasurableSet.exists_mem_nhds_one_forall_exists_mem_mul_pow`, `MeasurableSet.not_isMeagre_prodMk_left`, `MeasureTheory.exists_disjoint_borel_isMeagre_and_volume_zero_univ` |
| Section 2: Fubini products of $\sigma$-ideals, Mendez decompositions & non-inclusions | `PaperLib.SetTheory.Descriptive.FubiniIdeal` | `Descriptive.SigmaIdeal`, `Descriptive.SigmaIdeal.fubiniProd`, `Descriptive.SigmaIdeal.measureNull_fubiniProd_measureNull`, `Descriptive.SigmaIdeal.meagre_fubiniProd_meagre`, `Descriptive.SigmaIdeal.realMeagreNull`, `Descriptive.SigmaIdeal.realNullMeagre`, `Descriptive.SigmaIdeal.exists_disjoint_borel_strip_mendez_univ`, `Descriptive.SigmaIdeal.exists_disjoint_borel_pure_and_mendez_univ`, `Descriptive.SigmaIdeal.not_le_of_mem_realPlaneIdeals` |
| Section 1 (`EE1`–`EE3`), Section 3 (Theorem 3.1(i), Fact 3.2, Corollary 3.3), Section 4 (Lemmas 4.1, 4.2) | `Papers.arxiv_2603_25609.PolynomialFoundations` | `Papers.arxiv_2603_25609.isHomogeneousMonomial_iff_forall_fwdDiff_iter_eq_factorial_smul`, `Papers.arxiv_2603_25609.isGroupPolynomial_iff_exists_forall_fwdDiff_iter_eq_zero`, `Papers.arxiv_2603_25609.tendsto_volume_real_inter_iInter_add_mul_nhds_zero_of_measurableSet`, `Papers.arxiv_2603_25609.exists_mem_nhds_zero_forall_exists_mem_add_mul_of_measurableSet`, `Papers.arxiv_2603_25609.eq_zero_real_complex_of_measurableSet_volume_pos`, `Papers.arxiv_2603_25609.volume_compl_eq_zero_of_rat_mul_mem`, `Papers.arxiv_2603_25609.isMeagre_compl_of_rat_mul_mem`, `Papers.arxiv_2603_25609.isMonomialOfDegree_mem_isClosed_of_volume_setOf_notMem_eq_zero`, `Papers.arxiv_2603_25609.isMonomialOfDegree_mem_isClosed_of_isMeagre_setOf_notMem` |
| Section 1 (Theorems 1.1, 1.2 & Borel kernels), Section 3 (Theorem 3.1(ii), Remark 3.4), Section 5 (Borel section reductions) | `Papers.arxiv_2603_25609.CategoryRigidity` | `Papers.arxiv_2603_25609.eq_zero_real_complex_of_baireMeasurableSet_not_isMeagre`, `Papers.arxiv_2603_25609.eq_zero_real_complex_of_volume_pos_or_not_isMeagre`, `Papers.arxiv_2603_25609.exists_isClosed_subset_volume_pos`, `Papers.arxiv_2603_25609.eq_zero_of_mul_eq_zero_on_volume_pos_or_not_isMeagre`, `Papers.arxiv_2603_25609.isMonomialOfDegree_mul_nonneg_of_volume_pos_or_not_isMeagre` |
| Section 1 (discontinuous monomials), Section 3 (Theorem 3.5 & $\mathbb{R}^k$), Section 4 (Theorem 4.3 & $\mathbb{R}^k$ counterexample/repairs), Section 5 (Corollary 5.1, Remark 5.2, Problem 5.3, Corollary 5.4, witnesses) | `Papers.arxiv_2603_25609.MixedLargeness` | `Papers.arxiv_2603_25609.tensorMul`, `Papers.arxiv_2603_25609.eq_zero_real_complex_of_mul_eq_zero_of_notMem_mendez`, `Papers.arxiv_2603_25609.eq_zero_euclidean_complex_of_mul_eq_zero_of_notMem_mendez`, `Papers.arxiv_2603_25609.isHomogeneousMonomial_mul_nonneg_of_notMem_mendez`, `Papers.arxiv_2603_25609.isMonomialOfDegree_mul_nonneg_of_notMem_mendez`, `Papers.arxiv_2603_25609.vanishing_real_complex_tfae`, `Papers.arxiv_2603_25609.isHomogeneousMonomial_tensorMul_nonneg_tfae`, `Papers.arxiv_2603_25609.IsGoodZeroTestSet`, `Papers.arxiv_2603_25609.MinimalUniquenessSetQuestion`, `Papers.arxiv_2603_25609.exists_monomialOfDegree_two_euclidean_not_forall_tensorMul_nonneg`, `Papers.arxiv_2603_25609.exists_monomialOfDegree_one_tensorMul_eq_zero_on_axes_ne_zero`, `Papers.arxiv_2603_25609.exists_discontinuous_monomial_two_and_meagre_null_notMem_mendez` |
| Top-level paper umbrella | `Papers.arxiv_2603_25609` | Re-exports `PolynomialFoundations`, `CategoryRigidity`, and `MixedLargeness` |
