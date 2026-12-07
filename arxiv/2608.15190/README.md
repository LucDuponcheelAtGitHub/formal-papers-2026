# Formalization of arXiv:2608.15190v2: Nilpotency and Engel-Type Theorems for Lie Affgebras

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record compiled statements in Tarik Anowar, Ripan Saha, and Sayan Thokdar, *Nilpotency and Engel-Type Theorems for Lie Affgebras* (`arXiv:2608.15190v2`, `Affine_version_of_Engel_theorem_14-08-26.tex`), that require hypothesis refinements, sign corrections, or counterexamples under the paper's standing assumptions, together with the corresponding Lean 4 counterexamples and sharp amended theorems proved under standard Lean axioms.

---

### 1. Section 4, Proposition 4.3 (`L467–509`): Sign discrepancy and Abelianness vs. Centrality

**Compiled statement (`L467–469`)**:
> *Let $\mathfrak{a}$ be a abelian Lie affgebra with $b \in \mathfrak{a}$ such that $\{a, b\} = \{a, a\}$ for all $a \in \mathfrak{a}$. Then $b \in \mathfrak{a}$ if and only if $\lambda = \mathrm{ad}_b$, for some $b \in \mathfrak{a}$ and $\kappa = 0$. Moreover, for any other $b'(\neq b) \in \mathfrak{a}$, $b - b' \in Z(\mathfrak{g})$.*

**Discrepancies**:
1. **Sign discrepancy ($\lambda = -\mathrm{ad}_b$ vs. $\lambda = +\mathrm{ad}_b$)**: Under the paper's bracket convention $\mathrm{ad}_b(a) = [b, a]$ (`L359, L381`), the identity $\{a, b\} = \{a, a\}$ gives $[a, b] + \lambda(b - a) = 0$. Setting $a = 0$ yields $\lambda(b) = 0$ and $\lambda(a) = [a, b] = -\mathrm{ad}_b(a)$, so $\lambda = -\mathrm{ad}_b$ rather than $+\mathrm{ad}_b$ (at `L505`, the proof reverses $[b, a] = -\lambda(a)$ to write $\mathrm{ad}_b = \lambda$).
   - **Counterexample** (`Papers.arxiv_2608_15190.erratum_prop4_sign_counterexample` in `IdeafsAndCenter.lean`): On `TauCeti.heisenberg ℝ` with $b = X$, $\kappa = 0$, $\lambda = +\mathrm{ad}_X$, $s = 0$, $(0, \mathrm{ad}_X)$ is a valid generalized derivation pair, yet at $a = Y$ we obtain $\{Y, X\} = [Y, X] + \mathrm{ad}_X(X - Y) = -Z - Z = -2Z \neq 0 = \{Y, Y\}$.
2. **Global abelianness vs. centrality of $b$**: Requiring $b \in \mathfrak{Z}(\mathfrak{a})$ and $\{a, b\} = \{a, a\}$ for all $a \in \mathfrak{a}$ is equivalent to $\kappa = 0$ and $\lambda = -\mathrm{ad}_b$, and does **not** force $\mathfrak{a}$ to be globally abelian. Conversely, assuming $\mathfrak{a}$ is globally abelian and $\{a, b\} = \{a, a\}$ forces $\kappa = 0$, $\lambda = 0$, and $[\mathfrak{g}, \mathfrak{g}] = 0$ (when $2 \in \mathbb{K}^\times$).
   - **Counterexample** (`Papers.arxiv_2608_15190.erratum_prop4_abelian_converse_counterexample` in `IdeafsAndCenter.lean`): On `TauCeti.heisenberg ℝ` with $b = X$, $\kappa = 0$, $\lambda = -\mathrm{ad}_X$, $s = 0$, both $X \in \mathfrak{Z}(\mathfrak{a})$ and $\{a, X\} = \{a, a\}$ hold for all $a$, yet $\mathfrak{a}$ is non-abelian ($\{0, Y\} = -Z \neq Z = \{Y, 0\}$).

**Sharp amended theorems (`IdeafsAndCenter.lean`)**:
- `model_mem_center_and_eq_diag_iff`: $(b \in \mathfrak{Z}(\mathfrak{a}) \land \forall a,\, \{a, b\} = \{a, a\}) \iff \kappa = 0 \land \lambda = -\mathrm{ad}_b$.
- `model_sub_mem_center_of_eq_diag`: if $b, b'$ both satisfy this condition, then $b - b' \in Z(\mathfrak{g})$.
- `model_abelian_and_eq_diag_iff`: under $2 \in \mathbb{K}^\times$, $(IsAbelian(\mathfrak{a}) \land \forall a,\, \{a, b\} = \{a, a\}) \iff \kappa = 0 \land \lambda = 0 \land IsLieAbelian(\mathfrak{g})$.

---

### 2. Section 5 (`L550–643`): Product of Ideafs Need Not Be an Ideaf or Equal $s + (\mathfrak{U} + \mathfrak{V})$

**Compiled claim (`L555, L600, L639, L641`)**:
For two two-sided ideafs $\mathfrak{a} = a + \mathfrak{U}$ and $\mathfrak{b} = b + \mathfrak{V}$ of $\mathfrak{c}(\mathfrak{g}; \kappa, \lambda, s)$, the text states that $\{\mathfrak{a}, \mathfrak{b}\}$ is a left, right, and two-sided ideaf with underlying affine space $s + (\mathfrak{U} + \mathfrak{V})$.

**Discrepancies**:
1. In general, $\{\mathfrak{a}, \mathfrak{b}\}$ can fail to be a left ideaf, fail to be a right ideaf, fail to be a two-sided ideaf, and differ from $s + (\mathfrak{U} + \mathfrak{V})$. (The coset calculation in Section 5, Equations (16)–(21), shows only that $s + (\mathfrak{U} + \mathfrak{V})$ is an ideaf containing $\{\mathfrak{a}, \mathfrak{b}\}$.)
   - **Counterexample** (`Papers.arxiv_2608_15190.erratum_product_ideaf_not_ideaf_counterexample` in `IdeafsAndCenter.lean`): On the 2-dimensional abelian Lie algebra $\mathbb{R}^2$ with $\kappa = 0$, $\lambda(x_0, x_1) = (0, x_0)$, and $s = 0$, the subspace $\mathfrak{a} = \{(0, t) \mid t \in \mathbb{R}\}$ is a two-sided ideaf, yet $\{\mathfrak{a}, \mathfrak{a}\} = \{(0, 0)\}$ is neither a left ideaf nor a right ideaf nor equal to $0 + (\mathfrak{U} + \mathfrak{U}) = \mathfrak{a}$.
2. Even when $\kappa = \lambda = 0$ and $s = 0$ (classical Lie algebra case), $\{\mathfrak{a}, \mathfrak{b}\} = 0 + [\mathfrak{U}, \mathfrak{V}]$ can differ strictly from $s + (\mathfrak{U} + \mathfrak{V})$.
   - **Counterexample** (`Papers.arxiv_2608_15190.erratum_product_ideaf_not_sum_counterexample` in `IdeafsAndCenter.lean`): On 1-dimensional abelian $\mathbb{R}$ with $\kappa = \lambda = 0$, $s = 0$, and $\mathfrak{a} = \mathfrak{b} = \mathbb{R}$, $\{\mathbb{R}, \mathbb{R}\} = \{0\} \neq \mathbb{R}$.

**Sharp amended theorems (`IdeafsAndCenter.lean`)**:
- `ideafProduct_le_inf` and `isIdeaf_inf`: $\{\mathfrak{a}, \mathfrak{b}\} \le \mathfrak{a} \sqcap \mathfrak{b}$, and $\mathfrak{a} \sqcap \mathfrak{b}$ is an ideaf.
- `model_sup_isIdeaf` and `model_ideafProduct_isIdeaf_of_eq`: $s + (\mathfrak{U} \sqcup \mathfrak{V})$ is a two-sided ideaf containing $\{\mathfrak{a}, \mathfrak{b}\}$, so $\{\mathfrak{a}, \mathfrak{b}\}$ is an ideaf whenever $\{\mathfrak{a}, \mathfrak{b}\} = s + (\mathfrak{U} \sqcup \mathfrak{V})$.
- `model_ideafProduct_isIdeaf_of_zero_params`: when $\kappa = \lambda = 0$ and $s = 0$, $\{\mathfrak{a}, \mathfrak{b}\} = 0 + [\mathfrak{U}, \mathfrak{V}]$, which is a two-sided ideaf.

---

### 3. Section 7, Proposition 7.3 (`L938–950`): Quotient Absorbing Set Equivalence

**Compiled statement (`L938–940`)**:
> *For any $x \in \mathfrak{a}$, $\overline{x} \in \overline{E}$ if and only if $x \in E$.*

**Discrepancy**:
Only the forward implication ($x \in E \implies \overline{x} \in \overline{E}$) holds in general. The converse fails whenever $\mathfrak{Z}(\mathfrak{a})$ has nontrivial direction, because $\overline{x} \in \overline{E}$ only forces $\{x, y\} - x \in \mathfrak{Z}(\mathfrak{a})$ and $\{y, x\} - x \in \mathfrak{Z}(\mathfrak{a})$ rather than $\{x, y\} = x = \{y, x\}$ (at `L946–948`, the proof deduces $\{x, y\} = x$ from $\langle \{x, y\}, s_5, s_6 \rangle \in \overline{x}$).
- **Counterexample** (`Papers.arxiv_2608_15190.erratum_quotMk_absorbingSet_iff_counterexample` in `EngelTheorem.lean`): On `Model ℝ (TauCeti.heisenberg ℝ) 0 0 _ 0`, $Z = \mathfrak{Z}(\mathfrak{a})$ is a nonempty two-sided ideaf and $E = \{0\}$, so at $x = \mathrm{heisenbergZ} \in Z$ we have $\overline{x} = \overline{0} \in \overline{E}$ while $x \notin E$.

**Sharp amended theorems (`EngelTheorem.lean`)**:
- `quotMk_mem_absorbingSet`: $x \in E \implies \overline{x} \in \overline{E}$ for any nonempty ideaf.
- `quotMk_mem_absorbingSet_iff_of_direction_eq_bot`: $\overline{x} \in \overline{E} \iff x \in E$ holds when the quotient ideaf has trivial direction `⊥`.

---

### 4. Section 7, Lemma 7.5 (`L959–981`): Nilpotency Lift from $\mathfrak{a}/\mathfrak{Z}(\mathfrak{a})$

**Compiled statement (`L959–961`)**:
Under the Section 7 standing assumptions ($\mathrm{Char}(\mathbb{K}) \neq 2$, $\kappa = 2\lambda$, $[x, \lambda(y)] = 0$ for all $x, y$, and $\mathrm{ad}_s = 0$), if $\mathfrak{a}/\mathfrak{Z}(\mathfrak{a})$ is affinely nilpotent then $\mathfrak{a}$ is affinely nilpotent.

**Discrepancy**:
By the structural rigidity theorem `model_kappa_eq_two_lam_isAffinelyNilpotent_implies_lam_eq_zero`, if $\mathfrak{a}(\mathfrak{g}; 2\lambda, \lambda, s)$ over a ring with $2 \in \mathbb{K}^\times$ is affinely nilpotent, then the absorbing element $e \in E \subseteq \mathfrak{Z}(\mathfrak{a})$ satisfies $\lambda(a) + \lambda(e) + s = e$ for all $a \in \mathfrak{g}$, which forces $\lambda = 0$ (hence $\kappa = 0$) and $\mathrm{ad}_s = 0$. In contrast, $\mathfrak{a}/\mathfrak{Z}(\mathfrak{a})$ can be affinely nilpotent while $\lambda \neq 0$ (and hence $E = \emptyset$). (The proof at `L980` also invokes Note 3 above.)
- **Counterexample 1** (`Papers.arxiv_2608_15190.erratum_center_quotient_nilpotent_counterexample` in `EngelTheorem.lean`): On abelian $\mathbb{R}^2$ with $\lambda(x_0, x_1) = (x_1, 0)$, $\kappa = 2\lambda$, $s = 0$, all Section 7 hypotheses hold, $\mathfrak{Z}(\mathfrak{a}) = \mathfrak{a}$, and $\mathfrak{a}/\mathfrak{Z}(\mathfrak{a})$ is affinely nilpotent (index $0$), yet $\mathfrak{a}$ is not affinely nilpotent.
- **Counterexample 2** (`Papers.arxiv_2608_15190.erratum_proper_center_quotient_nilpotent_counterexample` in `EngelTheorem.lean`): On 3-dimensional `TauCeti.heisenberg ℝ` with $\lambda(A) = A_{0,1} Z$, $\kappa = 2\lambda$, $s = 0$, all Section 7 hypotheses hold, $\mathfrak{Z}(\mathfrak{a}) = \mathbb{R} Z$ is a proper 1-dimensional two-sided ideaf ($\mathfrak{Z}(\mathfrak{a}) \neq \top$), and $\mathfrak{a}/\mathfrak{Z}(\mathfrak{a})$ is abelian and affinely nilpotent of index $1$, yet $\mathfrak{a}$ is not affinely nilpotent.

**Sharp amended theorems (`EngelTheorem.lean`)**:
- `model_kappa_eq_two_lam_isAffinelyNilpotent_implies_lam_eq_zero`: affine nilpotency of $\mathfrak{a}(\mathfrak{g}; 2\lambda, \lambda, s)$ with $2 \in \mathbb{K}^\times$ forces $\lambda = 0$ and $\mathrm{ad}_s = 0$.
- `model_zero_zero_isAffinelyNilpotent_of_center_quotient`: when $\kappa = \lambda = 0$, $2 \in \mathbb{K}^\times$, and $\mathrm{ad}_s = 0$, affine nilpotency of $\mathfrak{a}/\mathfrak{Z}(\mathfrak{a})$ implies affine nilpotency of $\mathfrak{a}$.

---

### 5. Section 7, Lemma 7.6 (`L982–987`): Common Fixed Direction for Affinely Nilpotent Endomorphisms

**Compiled statement (`L982–984`)**:
> *Let $\mathfrak{b}$ be a subset of $\mathrm{aff}(\mathfrak{a})$ and $o \in \mathfrak{a}$ be any element. Suppose that $T_o\mathfrak{a} (\neq \{o\})$ is a finite dimensional vector space with origin $o$. If $\mathfrak{b}$ consists of affinely nilpotent endomorphisms of $\mathfrak{a}$, then there exists an element $v(\neq o) \in T_o\mathfrak{a}$ such that $\mathfrak{b}.v = \{f(o) \mid f \in \mathrm{aff}(\mathfrak{a})\}$.*

**Discrepancy**:
1. The set notation `f \in aff(a)` at `L983` is a typo for `f \in \mathfrak{b}` (cf. `L986`).
2. Even for `f \in \mathfrak{b}`, an arbitrary collection of nilpotent linear operators $\{\hat{f}\}_{f \in \mathfrak{b}}$ need not share a nonzero common kernel vector; Engel's theorem (Humphreys, *Introduction to Lie Algebras and Representation Theory*, §3.3) requires the linear parts $\{\hat{f} \mid f \in \mathfrak{b}\}$ to lie inside a Lie subalgebra $L \le \mathrm{End}(T_o\mathfrak{a})$ consisting of nilpotent operators.
   - **Counterexample** (`Papers.arxiv_2608_15190.erratum_subset_affNilpotent_common_vector_counterexample` in `EngelTheorem.lean`): On $\mathbb{R}^2$, $\mathfrak{b} = \{f_1, f_2\}$ with $f_1(x_0, x_1) = (x_1, 0)$ and $f_2(x_0, x_1) = (0, x_0)$ consists of affinely nilpotent maps of index $2$, yet no $v \neq 0$ satisfies $f_1(v) = f_1(0)$ and $f_2(v) = f_2(0)$.

**Sharp amended theorem (`EngelTheorem.lean`)**:
- `exists_ne_zero_fixed_of_lieSubalgebra_nilpotent`: if $P$ has nontrivial Noetherian direction $V$ and the linear parts of $B \subseteq (P \to_a P)$ lie in a Lie subalgebra $L \le \mathrm{End}_K(V)$ of nilpotent operators, then there exists $v \neq 0$ in $V$ such that $f(v +ᵥ o) = f(o)$ for all $o \in P$ and $f \in B$.

---

### 6. Section 7, Theorem 7.7 (`L988–993`) (and commented-out Problem 7.1, `L1008–1014`): Affine Engel Theorem

**Compiled statement (`L988–990`)**:
Theorem 7.7 asserts that if all elements of $\mathfrak{a}(\mathfrak{g}; \kappa = 2\lambda, \lambda, s)$ are affinely ad-nilpotent, then $\mathfrak{a}(\mathfrak{g}; 2\lambda, \lambda, s)$ is affinely nilpotent. (In `Affine_version_of_Engel_theorem_14-08-26.tex`, `Problem 7.1` at `L1008–1014`—asking whether the same implication holds for arbitrary generalized derivation pairs $(\kappa, \lambda)$ and $s$—is commented out in the LaTeX source rather than a compiled statement.)

**Discrepancies**:
1. Theorem 7.7 omits both a finite-dimensionality / Noetherian hypothesis on $\mathfrak{g}$ and the rigidity constraint $\lambda = 0$ (and $\mathrm{ad}_s = 0$), and fails even when every standing Section 7 assumption ($\mathrm{FiniteDimensional}$, $\mathrm{Char}(\mathbb{K}) \neq 2$, $\kappa = 2\lambda$, $[x, \lambda(y)] = 0$, $\mathrm{ad}_s = 0$) holds.
2. Since $\kappa = 2\lambda$ is a special case of arbitrary generalized derivation pairs $(\kappa, \lambda)$, the same finite-dimensional counterexample also settles the commented-out `Problem 7.1` (`L1008–1014`) negatively.
   - **Counterexample** (`Papers.arxiv_2608_15190.erratum_engel_kappa_two_lam_counterexample` in `EngelTheorem.lean`): On finite-dimensional abelian $\mathbb{R}^2$ with $\lambda(x_0, x_1) = (x_1, 0)$, $\kappa = 2\lambda$, and $s = 0$, all standing assumptions hold (`[x, λ y] = 0`, `ad_s = 0`), and every $\mathrm{ad}^{\mathrm{aff}}_a(b) = \lambda(b) + \lambda(a)$ has nilpotent linear part $\lambda$ satisfying $\lambda^2 = 0$, giving constant $(\mathrm{ad}^{\mathrm{aff}}_a)^{2+k}(b) = \lambda(a)$ for all $k \ge 0$ (so every element is affinely ad-nilpotent of index $2$), yet $\mathfrak{a}$ has empty absorbing set and is not affinely nilpotent. (In addition, the proof at `L992` applies Lemma 7.6 to $\mathrm{ad}^{\mathrm{aff}}(\mathfrak{a})$ using both `v` from left adjoint and `v` from right adjoint independently without matching them or verifying Lie closure of their linear parts.)

**Sharp amended theorems (`EngelTheorem.lean`)**:
- `model_zero_zero_engel_iff`: for `[IsNoetherian K g]` and $\mathrm{ad}_s = 0$, every element of $\mathfrak{a}(\mathfrak{g}; 0, 0, s)$ is affinely ad-nilpotent if and only if $\mathfrak{a}(\mathfrak{g}; 0, 0, s)$ is affinely nilpotent.
- `model_engel_iff_of_kappa_eq_two_lam`: for `[IsNoetherian K g]` and $2 \in \mathbb{K}^\times$, $\mathfrak{a}(\mathfrak{g}; 2\lambda, \lambda, s)$ is affinely nilpotent if and only if $\lambda = 0$, $\mathrm{ad}_s = 0$, and every element is affinely ad-nilpotent.
- `affgebra_engel_of_reconstruct`: coordinate-free characterization for any `[Affgebra K P]` with `[IsNoetherian K V]`, $2 \in \mathbb{K}^\times$, and $\kappa_o = 2\lambda_o$ at basepoint $o \in P$.
- `heisenberg_joint_engel_witness`: concrete non-abelian 3-dimensional joint witness on `TauCeti.heisenberg ℝ` with $s = Z$.

---

### Minor Typographical Note (`L528–530`)

- **Subsection 4.1, Remark 4.1 (`L528–530`)**: The set comprehension describing the equivalence class $\overline{a_1}$ prints $\forall b \in \mathfrak{a}, \exists b' \in \mathfrak{a}$ where $\forall b \in \mathfrak{b}, \exists b' \in \mathfrak{b}$ (over the sub-heap $\mathfrak{b}$) is intended; quantified over the ambient space $\mathfrak{a}$ instead of $\mathfrak{b}$, the expression spans $\mathfrak{a}$ rather than the coset $\overline{a_1}$. The intended sub-heap coset factorization over $\mathfrak{b}$ is formalized in `Subsemiheap.rel_iff_exists_br_eq` (`PaperLib/Algebra/Semiheap/Quotient.lean`) and used in `Quotient.lean`.

## Source & Attribution

- **Title**: *Nilpotency and Engel-Type Theorems for Lie Affgebras*
- **Author(s)**: Tarik Anowar, Ripan Saha, Sayan Thokdar
- **Copyright**: Copyright © 2026 Tarik Anowar, Ripan Saha, Sayan Thokdar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.15190v2 (`arXiv:2608.15190v2`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in this formalization are proved in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

The formalization covers every compiled definition, construction, lemma, proposition, theorem, corollary, and illustrative example from `Affine_version_of_Engel_theorem_14-08-26.tex` (Sections 2–7), and also addresses the commented-out `Problem 7.1` block (`L1008–1014`) in the `.tex` source. Where compiled statements in Sections 4, 5, and 7 do not hold as written under the paper's standing assumptions, explicit counterexamples on genuine carriers and sharp amended theorems are proved and documented in `## Formalization Notes`.

## Module Map

### Paper-Independent Library Additions (`PaperLib/`)

- `PaperLib/Algebra/Semiheap/Quotient.lean`: outer-associative Mal'cev characterization of heaps (`Heap.ofAssocMalcev`, `Heap.exists_heap_iff_assoc_malcev`), sub-heap congruence `Subsemiheap.rel`, normal sub-heaps `Subsemiheap.IsNormal`, quotient heaps `Subsemiheap.Quotient`, universal property `Subsemiheap.Quotient.lift`, and concrete dihedral/parity witnesses.
- `PaperLib/Algebra/Lie/LieAffgebra/Defs.lean`: heap-theoretic affine modules `Heap.AffineModule`, equivalence with `Mathlib` `AffineSpace`, associative affgebras `LieAlgebra.AssocAffgebra`, Lie affgebras `LieAlgebra.Affgebra`, endomorphism Lie affgebras `AffineMap.endAffgebra`, tangent Lie algebras `Affgebra.TangentFibre`, basepoint-change Lie isomorphisms `Affgebra.tangentLieEquiv`, morphisms `Affgebra.Hom`, equivalences `Affgebra.Equiv`, and subaffgebras `Affgebra.IsSubaffgebra`.
- `PaperLib/Algebra/Lie/LieAffgebra/Model.lean`: Leger–Luks generalized derivations `LieAlgebra.IsGeneralizedDerivation`, generalized derivation pairs `Affgebra.IsGenDerivPair`, model Lie affgebras `Affgebra.Model`, coordinate-free tangent reconstruction `Affgebra.reconstructEquiv`, uniqueness `Model.params_unique`, and characterizations of homomorphisms (`Model.isHom_iff`), isomorphisms (`Model.nonempty_equiv_iff`), and subaffgebras (`Model.isSubaffgebra_iff`, `Model.subaffgebraEquiv`).

### Paper Formalization (`Papers/arxiv_2608_15190/`)

- [`Papers/arxiv_2608_15190.lean`](Papers/arxiv_2608_15190/): root re-export module for `Papers.arxiv_2608_15190`.
- [`Defs.lean`](Papers/arxiv_2608_15190/Defs.lean): left/right/two-sided ideafs (`IsLeftIdeaf`, `IsRightIdeaf`, `IsIdeaf`, `isIdeaf_tfae`), center (`centerSet`, `centerSubspace`), `IsAbelian`, absorbing set (`absorbingSet`, `tangentAbsorbingSet`), lower affine central series (`lowerAffineSeries`), affine nilpotency (`IsAffinelyNilpotentAt`, `IsAffinelyNilpotent`), affine map nilpotency (`IsAffinelyMapNilpotentAt`, `IsAffinelyMapNilpotent`), left affine adjoint `affAd`, affine ad-nilpotency (`isAffinelyAdNilpotent`), and affine dimension (`affDim`).
- [`Quotient.lean`](Papers/arxiv_2608_15190/Quotient.lean): sub-heap congruence characterization `subspaceToSubsemiheap_rel_iff_vsub_mem`, quotient affine space `IdeafQuotient`, quotient Lie affgebra `quotientAffgebra`, projection homomorphism `quotMkHom`, and universal property `quotLiftHom`.
- [`IdeafsAndCenter.lean`](Papers/arxiv_2608_15190/IdeafsAndCenter.lean): Section 3 model ideaf characterizations (`model_isLeftIdeaf_iff`, `model_isRightIdeaf_iff`, `model_isIdeaf_iff`), Section 4 center and center-ideaf theorems (`mem_model_centerSubspace_iff_mem_center`, `model_centerSubspace_isIdeaf`, `centerSubspace_isIdeaf`, `centerQuotientAffgebra`), Section 5 product of ideafs (`ideafProduct`, `ideafProduct_le_inf`, `isIdeaf_inf`, `model_ibracket_coset_expand`), and Formalization notes 1–2 counterexamples and adjusted formulations (`model_mem_center_and_eq_diag_iff`, `model_abelian_and_eq_diag_iff`, `model_sup_isIdeaf`, `model_ideafProduct_isIdeaf_of_zero_params`).
- [`AffineNilpotency.lean`](Papers/arxiv_2608_15190/AffineNilpotency.lean): Section 6 nilpotency bridge (`lowerCentralSeries_eq_bot_of_isAffinelyNilpotentAt`, `tangentFibre_isNilpotent_of_isAffinelyNilpotent`), converse for `(g; 0, 0, s)` with `ad_s = 0` (`model_zero_zero_isAffinelyNilpotent_iff`), center remarks (`absorbingSet_subset_centerSubspace`, `ideaf_inter_centerSubspace_nonempty`), affine map nilpotency equivalence (`isAffinelyMapNilpotentAt_iff_linear_pow_eq_zero`), abelian and 3-dimensional Heisenberg examples on `TauCeti.heisenberg` (`abelian_zero_zero_isAffinelyNilpotent`, `heisenberg_zero_zero_isAffinelyNilpotent`), and `affAd` linearity/affine preservation lemmas (`model_affAd_apply_ofVal`, `affAd_map_br`, `affAd_map_haction`).
- [`EngelTheorem.lean`](Papers/arxiv_2608_15190/EngelTheorem.lean): Section 7 affine ad-nilpotency proposition, dimension invariance (`tangentLieEquiv_finrank_eq`), absorbing set vs. lower series (`absorbingSet_subset_lowerAffineSeries`), quotient projection (`map_lowerAffineSeries_hom`), rigidity (`model_kappa_eq_two_lam_isAffinelyNilpotent_implies_lam_eq_zero`), Formalization notes 3–6 counterexamples (also settling the commented-out `Problem 7.1` negatively), sharp repaired affine Engel theorems (`model_zero_zero_engel_iff`, `model_engel_iff_of_kappa_eq_two_lam`, `affgebra_engel_of_reconstruct`), and a joint non-vacuity witness on `TauCeti.heisenberg ℝ` (`heisenberg_joint_engel_witness`).
- `## Formalization Notes`: detailed account of compiled statement discrepancies, counterexamples, and amended statements.

## Statement-to-Formalization Correspondence

| Source Section / Item | Formalized Declaration(s) |
|:--- |:--- |
| Section 2 (Defs. 2.1–2.7, Rem. 2.1–2.3, Lemmas 2.1–2.2, Prop. 2.3, Corollary 1, Thm. 2.4) | `PaperLib.Algebra.Semiheap.{Defs,Basic,Quotient}`, `PaperLib.Algebra.Lie.LieAffgebra.Defs` |
| Section 2 (Gen. deriv., Thm. 2.5, Defs. 2.8–2.9, Thm. 2.6, Corollary 2, Prop. 2.7) | `PaperLib.Algebra.Lie.LieAffgebra.Model` (`IsGenDerivPair`, `Model`, `reconstructEquiv`, `isHom_iff`, `nonempty_equiv_iff`, `isSubaffgebra_iff`) |
| Section 3 (Defs. 3.1–3.3, Lemma 3.1) | `Defs.lean`: `IsLeftIdeaf`, `IsRightIdeaf`, `IsIdeaf`, `isIdeaf_tfae` |
| Section 3 (Props. 3.1–3.2, Remarks 3.1–3.2, Corollary 3) | `IdeafsAndCenter.lean`: `model_isLeftIdeaf_iff`, `model_isLeftIdeaf_kappa_lam_ad_invt`, `model_isRightIdeaf_iff`, `model_isRightIdeaf_lam_ad_invt`, `model_isIdeaf_iff` |
| Section 4 (Defs. 4.1–4.2, Prop. 4.1, Thm. 4.2) | `Defs.lean`: `centerSubspace`, `IsAbelian`; `IdeafsAndCenter.lean`: `mem_model_centerSubspace_iff_mem_center`, `model_centerSubspace_isIdeaf`, `centerSubspace_isIdeaf` |
| Section 4 (Prop. 4.3 on `{a, b} = {a, a}` — Note 1) | `IdeafsAndCenter.lean`: `model_mem_center_and_eq_diag_iff`, `model_sub_mem_center_of_eq_diag`, `model_abelian_and_eq_diag_iff`, `erratum_prop4_*` |
| Subsection 4.1 (Def. 4.3, Prop. 4.4, Remark 4.1, Quotient, Ex. 4.5) | `Quotient.lean`: `subspaceToSubsemiheap_rel_iff_vsub_mem`, `IdeafQuotient`, `quotientAffgebra`, `quotMkHom`, `quotLiftHom`; `IdeafsAndCenter.lean`: `centerQuotientAffgebra` |
| Section 5 (Product of ideafs — Note 2) | `IdeafsAndCenter.lean`: `ideafProduct`, `ideafProduct_le_inf`, `isIdeaf_inf`, `model_ibracket_coset_expand`, `model_sup_isIdeaf`, `model_ideafProduct_isIdeaf_of_zero_params`, `erratum_product_ideaf_*` |
| Section 6 (`E`, `E_o`, Def. 6.1, Thms. 6.1–6.2, Remark 6.1) | `Defs.lean`: `absorbingSet`, `tangentAbsorbingSet`, `lowerAffineSeries`, `IsAffinelyNilpotent`; `AffineNilpotency.lean`: `lowerCentralSeries_eq_bot_of_isAffinelyNilpotentAt`, `tangentFibre_isNilpotent_of_isAffinelyNilpotent`, `model_zero_zero_isAffinelyNilpotent_iff`, `ideaf_inter_centerSubspace_nonempty` |
| Section 6 (Def. 6.2, Thm. 6.3, Examples, Def. 6.3, Prop. 6.4) | `AffineNilpotency.lean`: `isAffinelyMapNilpotentAt_iff_linear_pow_eq_zero`, `abelian_zero_zero_*`, `heisenberg_zero_zero_*`, `model_affAd_apply_ofVal`, `affAd_map_*` |
| Section 7 (Def. 7.1, Prop. 7.1, Ex. 7.2, Def. 7.2, Rem. 7.1, Prop. 7.4) | `EngelTheorem.lean`: `isAffinelyAdNilpotent_of_isAffinelyNilpotent`, `heisenberg_zero_zero_isAffinelyAdNilpotent`, `tangentLieEquiv_finrank_eq`, `absorbingSet_subset_lowerAffineSeries` |
| Section 7 (Prop. 7.3 — Note 3) | `EngelTheorem.lean`: `quotMk_mem_absorbingSet`, `quotMk_mem_absorbingSet_iff_of_direction_eq_bot`, `erratum_quotMk_absorbingSet_iff_counterexample` |
| Section 7 (Lemma 7.5 — Note 4) | `EngelTheorem.lean`: `map_lowerAffineSeries_hom`, `model_kappa_eq_two_lam_isAffinelyNilpotent_implies_lam_eq_zero`, `model_zero_zero_isAffinelyNilpotent_of_center_quotient`, `erratum_*_center_quotient_nilpotent_counterexample` |
| Section 7 (Lemma 7.6 — Note 5) | `EngelTheorem.lean`: `exists_ne_zero_fixed_of_lieSubalgebra_nilpotent`, `erratum_subset_affNilpotent_common_vector_counterexample` |
| Section 7 (Theorem 7.7 & commented-out Problem 7.1 — Note 6) | `EngelTheorem.lean`: `erratum_engel_kappa_two_lam_counterexample`, `model_zero_zero_engel_iff`, `model_engel_iff_of_kappa_eq_two_lam`, `affgebra_engel_of_reconstruct`, `heisenberg_joint_engel_witness` |
