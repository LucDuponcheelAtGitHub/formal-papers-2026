# Anju & Romeo (`arXiv:2606.17796v1`) — Lean 4 Formalization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Cross-connections of the normed algebra of finite rank bounded operators on a Hilbert space*
- **Author(s)**: A. Anju, P. G. Romeo
- **Copyright**: Copyright © 2026 A. Anju, P. G. Romeo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.17796v1 (`arXiv:2606.17796v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This formalization verifies Sections 2, 3, and the sound parts of Section 4 of
`sn-article.tex` (`arXiv:2606.17796v1`) strictly under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom
axioms.

All compiled definitions, lemmas, propositions, and theorems of Sections 2–3 are formalized
faithfully in `Papers.arxiv_2606_17796`, built on the general Nambooripad cross-connection
theory in `PaperLib.GroupTheory.Semigroup.NormalCrossConnection` and canonical `Mathlib` /
`TauCeti` / `PaperLib` Hilbert-space and finite-rank ideal carriers. Four compiled claims in
Section 4 are mathematically false on infinite-dimensional Hilbert spaces (`L2NatComplex`); each
is formally disproved under standard Lean axioms (`Refutations.lean`), with dependent broken
claims omitted and sharp corrected theorems proved (`CompactOperators.lean`). Additionally, the
conjugate-linear vs. $\mathbf{K}$-linear discrepancy at lines 249 and 253 is formally resolved
(`DualCones.lean`, `Refutations.lean`).

Standing-hypothesis non-vacuity is witnessed constructively on $\ell^2(\mathbb{N}, \mathbb{C})$
by `Papers.arxiv_2606_17796.standing_hypotheses_nonvacuous`, along with nontrivial witnesses in
`CompactOperators.lean` (`l2NatComplex_properCone_witness`) and `Refutations.lean`
(`l2NatComplex_crossConnection_witness`).

---

## Module Map

- **`PaperLib/GroupTheory/Semigroup/NormalCrossConnection.lean`**:
  General Nambooripad cross-connection theory (`PreCone`, `PrincipalIdeal`, `IsLocalIso`,
  `Cone.mSet`, `NormalDual.mSet`, `IsCrossConnection`, `crossConnectionBifunctor`,
  `dualCrossConnectionBifunctor`, `LinkedCones`, `IsCrossConnectionDuality`).
- **`Papers/arxiv_2606_17796/FinDimSubspaces.lean`** (Section 2.1, lines 147–167):
  Normal category $\mathscr{F}(H)$ (`FinDimSubspaceCat 𝕜 H`), `FiniteRankLinearOp 𝕜 H`
  ($\mathcal{S}'$), `finiteRankSubalgebra 𝕜 H` ($\mathcal{S}$), normal cone semigroup isomorphism
  `coneEquivFiniteRankLinearOp : Cone (FinDimSubspaceCat 𝕜 H) ≃* (FiniteRankLinearOp 𝕜 H)ᵐᵒᵖ`,
  $H$-functor calculus, and `muTransform` ($\mu_{T^*}$).
- **`Papers/arxiv_2606_17796/BoundedNormalDual.lean`** (Section 2.1, lines 168–209):
  Bounded normal cones `BoundedCone 𝕜 H` ($B\mathscr{F}(H) \simeq \mathcal{S}^{\mathrm{op}}$ as
  regular semigroup, linear isometry, and non-unital normed algebra), bounded normal dual
  `BoundedNormalDual 𝕜 H` ($B^*\mathscr{F}(H)$), projection reduction
  `isBoundedNormalDualObj_iff_exists_starProj`, and normal-category isomorphism
  `dualCategoryIsoBoundedNormalDual` ($\mathscr{F}(H') \cong B^*\mathscr{F}(H)$).
- **`Papers/arxiv_2606_17796/DualCones.lean`** (Section 3.1, lines 240–275):
  Induced cone isomorphism `finDimToDualConeMulEquiv`, dual bounded cones `DualBoundedCone 𝕜 H`
  ($B\mathscr{F}(H') \simeq \mathcal{S}$), $\mathbf{K}$-linearity proof and conjugate-linearity
  disproof `not_conjLinear_dualBoundedConeOfOp`, $B^*\mathscr{F}(H')$ characterization
  `mkObj_dualConeOfOp_eq_starProj`, and `phiTransform` ($\varphi_T$).
- **`Papers/arxiv_2606_17796/CrossConnections.lean`** (Sections 3.1–3.2, lines 211–293):
  Subspace/operator conjugation (`conjSubspaceC`, `invConjSubspaceC`, `conjOp`, `invConjOp`,
  `conjStarProj` $Q_{C^{-1}(N)}$) and cross-connection proofs
  `isCrossConnection_gammaCrossConnection` ($\Gamma_C$) and
  `isCrossConnection_deltaCrossConnection` ($\Delta_C$).
- **`Papers/arxiv_2606_17796/LinkedCones.lean`** (Sections 3.3–3.4, lines 294–348):
  Natural isomorphism `chiTransform` ($\chi_C$), `isCrossConnectionDuality_gamma_delta`,
  cross-connection normed algebra `LinkedConeSubalgebra` ($\tilde{S}\Gamma_C$), isomorphisms
  `etaMulEquiv`, `etaLinearEquiv`, `etaNonUnitalAlgEquiv`, and unitary isometric isomorphism
  `etaUnitaryLinearIsometryEquiv` / `isometry_etaNonUnitalAlgEquiv_of_mem_unitary`.
- **`Papers/arxiv_2606_17796/CompactOperators.lean`** (Section 4, lines 350–387):
  Proper subspace normal category `ProperSubspaceCat 𝕜 H` ($\mathscr{P}(H)$), `IsOperatorCone`,
  finite-dimensional spectrum, `pointSpectrum_diff_zero_eq` ($\sigma_p(T)\setminus\{0\}$), Part 1
  and repaired Part 2 spectral Hilbert-basis theorems, `BoundedProperCone`,
  `ProperConeConvergesTo`, `FiniteRankProperCone` ($F\mathscr{P}(H) \simeq \mathcal{S}^{\mathrm{op}}$),
  isometric normed-algebra isomorphism $\phi : B\mathscr{F}(H) \cong F\mathscr{P}(H)$
  (`boundedConeToFiniteRankProperConeNonUnitalAlgEquiv` and
  `boundedConeToFiniteRankProperConeLinearIsometryEquiv`), and `l2NatComplex_properCone_witness`.
- **`Papers/arxiv_2606_17796/Refutations.lean`**:
  Standing-hypothesis non-vacuity (`standing_hypotheses_nonvacuous`), reflection witness
  `l2NatComplex_crossConnection_witness`, formal counterexamples and disproofs of the Section 4
  non-surjective cone characterization (line 352), Theorem 10 (lines 367–369), Theorem 11 Part 2
  (lines 371–373), and Theorem 12 (lines 385–387), plus the line 249 vs 253 witness
  `not_conjLinear_dualBoundedConeOfOp_l2`.
- **`Papers/arxiv_2606_17796.lean`**:
  Top-level import entry point for `Papers.arxiv_2606_17796`.

## Formalization Notes

Source: A. Anju, P. G. Romeo, *Cross-connections of the normed algebra of finite rank bounded
operators on a Hilbert space*, `arXiv:2606.17796v1` (`sn-article.tex`).

Only compiled source text (before `\end{document}` at line 447) is considered below. All
disproofs and counterexamples in `Papers.arxiv_2606_17796`
(`Papers/arxiv_2606_17796/Refutations.lean`) are verified under all standing hypotheses and
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on the
canonical infinite-dimensional complex Hilbert space `L2NatComplex = lp (fun _ : ℕ ↦ ℂ) 2`
(`standing_hypotheses_nonvacuous`).

---

### 1. Non-surjective injective operators induce no normal cone in $\mathscr{P}(H)$ (`sn-article.tex:352`, `arXiv:2606.17796v1`)

- **Compiled statement**: Section 4 (`sn-article.tex:352`) states that the semigroup
  $T\mathscr{P}(H)$ of all normal cones in the category $\mathscr{P}(H)$ of proper subspaces of
  $H$ is isomorphic to the semigroup of all non-surjective linear operators on $H$.
- **Mathematical discrepancy**: A linear endomorphism $T : H \to H$ induces a normal cone
  $\delta^T \in T\mathscr{P}(H)$ if and only if **both** $\mathrm{range}(T) \neq H$ **and**
  $\ker(T) \neq \{0\}$ (`isOperatorCone_iff`). A cone $\delta$ in $\mathscr{P}(H)$ requires a
  proper subspace $M \subsetneq H$ mapped isomorphically onto $\mathrm{range}(T)$; if $T$ is
  injective, the restriction $T|_M$ can be surjective onto $\mathrm{range}(T)$ only if $M = H$,
  which is not an object of $\mathscr{P}(H)$. In finite dimensions, non-surjectivity is
  equivalent to non-injectivity (`isOperatorCone_iff_of_finiteDimensional`), so the characterization
  holds there, but in infinite dimensions non-surjective injective operators exist.
- **Formal disproof**: `Papers.arxiv_2606_17796.not_all_nonSurjective_induce_operatorCone`
  and `Papers.arxiv_2606_17796.not_isOperatorCone_diagHarmonicL2` (in `Refutations.lean`),
  witnessed by the compact self-adjoint diagonal operator `diagHarmonicL2`
  ($x_n \mapsto \frac{1}{n+1} x_n$ on `L2NatComplex`), which has `range_ne_top_diagHarmonicL2`
  and `ker_diagHarmonicL2_eq_bot`.
- **Downstream results not formalized**: the literal formulations of Theorem 10
  (`sn-article.tex:367–369`), Theorem 11 Part 2 (`sn-article.tex:371–373`), and Theorem 12
  (`sn-article.tex:385–387`), which depend on this characterization (`sn-article.tex:352`).

---

### 2. Spectrum of a compact operator via `T P(H)` (`sn-article.tex:367–369`, `arXiv:2606.17796v1`)

- **Compiled statement**: Theorem 10 (`sn-article.tex:367–369`) claims that for a compact operator
  $T$ on an infinite-dimensional Hilbert space $H$,
  $$\sigma(T) = \{\lambda \in \mathbf{K} : \delta^{T^* - \bar{\lambda}I} \in T\mathscr{P}(H)\}.$$
- **Mathematical discrepancy**: On an infinite-dimensional Hilbert space, any compact operator $T$
  is non-surjective (`range_ne_top_of_isCompactOperator`), so $0 \in \sigma(T)$ always holds.
  However, $T^* - \bar{0}I = T^*$ belongs to $T\mathscr{P}(H)$ only if $\ker(T^*) \neq \{0\}$. When
  $T$ is compact, self-adjoint, and injective (`diagHarmonicL2`), $0 \in \sigma(T)$ holds
  (`zero_mem_spectrum_diagHarmonicL2`) while $\delta^{T^*} \notin T\mathscr{P}(H)$. Thus the
  set on the right equals $\sigma_p(T^*)^*$ rather than $\sigma(T)$, omitting $0 \in \sigma(T)
  \setminus \sigma_p(T)$ in general.
- **Formal disproof & sound replacement**:
  - `Papers.arxiv_2606_17796.exists_compact_zero_mem_spectrum_not_operatorCone` and
    `Papers.arxiv_2606_17796.not_spectrum_eq_operatorCone_adjoint` (in `Refutations.lean`).
  - The preceding Theorem 9 (`sn-article.tex:362–365`) for non-zero eigenvalues
    $\sigma_p(T) \setminus \{0\}$ is sound and proved as
    `Papers.arxiv_2606_17796.pointSpectrum_diff_zero_eq` (in `CompactOperators.lean`).
- **Downstream results not formalized**: none beyond Theorem 10 itself.

---

### 3. Spectral theorem indexing for self-adjoint compact operators (`sn-article.tex:371–373`, Part 2, `arXiv:2606.17796v1`)

- **Compiled statement**: Theorem 11 (`sn-article.tex:371–373`) assumes $\delta^{T - \lambda I}
  \in T\mathscr{P}(H)$ and defines $\mathscr{B}_\lambda$ to be an orthonormal basis for
  $(c_{\delta^{T - \lambda I}})^\perp$, claiming:
  1. $\bigcup_{\lambda \in \sigma(T)\setminus\{0\}} \mathscr{B}_\lambda$ is an orthonormal basis
     for $Z(T)^\perp$; and
  2. $\bigcup_{\lambda \in \sigma(T)} \mathscr{B}_\lambda$ is an orthonormal basis for $H$.
- **Mathematical discrepancy**: Part 1 is sound (`Papers.arxiv_2606_17796.exists_hilbertBasis_orthogonal_ker_of_isCompact_isSymmetric`),
  since every $\lambda \in \sigma(T) \setminus \{0\}$ is an eigenvalue of $T$ and thus satisfies
  $\delta^{T-\lambda I} \in T\mathscr{P}(H)$. Part 2 as written indexes over all
  $\lambda \in \sigma(T)$, presupposing $\delta^{T-\lambda I} \in T\mathscr{P}(H)$ at
  $\lambda = 0$. When $T$ is injective (`diagHarmonicL2`), $0 \in \sigma(T)$ yet
  $\delta^{T - 0I} \notin T\mathscr{P}(H)$.
- **Formal disproof & sharp repair**:
  - `Papers.arxiv_2606_17796.diagHarmonicL2_compact_selfAdjoint_zero_spectrum_not_operatorCone`
    and `Papers.arxiv_2606_17796.not_forall_mem_spectrum_operatorCone_selfAdjoint` (in
    `Refutations.lean`).
  - Sharp repair (indexing over $\sigma_p(T) = \{\lambda : \delta^{T-\lambda I} \in T\mathscr{P}(H)\}$):
    `Papers.arxiv_2606_17796.exists_hilbertBasis_of_isCompact_isSymmetric_cones` (in
    `CompactOperators.lean`).
- **Downstream results not formalized**: none beyond Theorem 11 Part 2 itself.

---

### 4. Closure $\overline{F\mathscr{P}(H)}$ in $B\mathscr{P}(H)$ vs. the Banach algebra $\mathcal{K}$ (`sn-article.tex:385–387`, `arXiv:2606.17796v1`)

- **Compiled statement**: Theorem 12 (`sn-article.tex:385–387`) asserts that on an infinite-dimensional
  Hilbert space $H$, the sequential closure $\overline{F\mathscr{P}(H)}$ of $F\mathscr{P}(H)$ in
  $B\mathscr{P}(H)$ is a Banach algebra isomorphic to the Banach algebra $\mathcal{K}$ of all
  compact operators on $H$.
- **Mathematical discrepancy**: Inside $B\mathscr{P}(H)$, cones correspond exactly to bounded
  operators that are **both** non-surjective and **non-injective** (`boundedProperConeOp_ker_ne_bot`,
  `mem_compactConeClosure_iff_isCompactOperator`). Consequently, the sequential closure
  `compactConeClosure` $\overline{F\mathscr{P}(H)} \subseteq B\mathscr{P}(H)$ realizes only
  $\{T \in \mathcal{K} : \ker(T) \neq \{0\}\}$, creating three irreducible obstructions on
  `L2NatComplex`:
  1. **Not closed under operator addition**: the compact even- and odd-coordinate diagonal
     operators `diagEvenL2` and `diagOddL2` both have nontrivial kernels and lie in
     `compactConeClosure ℂ L2NatComplex`, whereas their sum `diagHarmonicL2` is injective and
     induces no cone in `BoundedProperCone`
     (`Papers.arxiv_2606_17796.exists_compactConeClosure_add_not_boundedProperCone`,
     `Papers.arxiv_2606_17796.not_exists_add_extending_finiteRankProperCone`).
  2. **Incomplete**: the finite-rank truncations `diagTruncL2` form a Cauchy sequence in
     $F\mathscr{P}(\ell^2)$ whose operator-norm limit `diagHarmonicL2` lies outside
     `BoundedProperCone`, so neither $F\mathscr{P}(\ell^2)$ nor $\overline{F\mathscr{P}(\ell^2)}$
     is complete (`exists_cauchySeq_finiteRankProperCone_no_limit`,
     `Papers.arxiv_2606_17796.not_complete_finiteRankProperCone`,
     `Papers.arxiv_2606_17796.not_complete_compactConeClosure`).
  3. **Not isomorphic to $\mathcal{K}$ or $\mathcal{K}^{\mathrm{op}}$ even as a semigroup**: every
     element of `compactConeClosureSubsemigroup ℂ L2NatComplex` has nontrivial kernel and
     therefore admits a nonzero left annihilator (rank-one operator supported in its kernel),
     whereas `diagHarmonicL2` is injective with dense range and is a non-zero-divisor in
     $\mathcal{K}(\ell^2)$
     (`Papers.arxiv_2606_17796.isEmpty_mulEquiv_compactConeClosure_compactIdeal`,
     `Papers.arxiv_2606_17796.isEmpty_mulEquiv_compactConeClosure_compactIdeal_op`).
- **Downstream results not formalized**: none (Theorem 12 is the final theorem of the paper).

---

### 5. Scalar multiplication for dual bounded cones (`sn-article.tex:249` vs `253`, `arXiv:2606.17796v1`)

- **Compiled statement**: Line 249 defines scalar multiplication on $B\mathscr{F}(H')$ by
  $k \tau^T = \tau^{kT}$, while line 253 states that $B\mathscr{F}(H')$ is *conjugate-linear
  isomorphic* to $\mathcal{S}$.
- **Mathematical discrepancy**: Because the correspondence $T \mapsto \tau^T$ (`dualBoundedConeOfOp`)
  uses the standard $\mathbf{K}$-module scalar multiplication on $H'$ (`StrongDual 𝕜 H`) and line
  249 explicitly stipulates $k \tau^T = \tau^{kT}$ (`dualBoundedConeOfOp_smul`), over
  $\mathbf{K} = \mathbb{C}$ the map $T \mapsto \tau^T$ is $\mathbb{C}$-linear
  (`dualBoundedConeLinearIsometryEquiv`) rather than conjugate-linear.
- **Formal disproof & repair**:
  - `Papers.arxiv_2606_17796.not_conjLinear_dualBoundedConeOfOp` (in `DualCones.lean`) and
    `Papers.arxiv_2606_17796.not_conjLinear_dualBoundedConeOfOp_l2` (in `Refutations.lean`).
  - The $\mathbf{K}$-linear isometric isomorphism is formalized in
    `DualCones.lean` (`dualBoundedConeLinearIsometryEquiv`).

---

### 6. Convention note: composition order (`sn-article.tex:123`)

- Line 123 adopts left-to-right composition ($A B = B \circ A$) for functions, morphisms, and
  functors, whereas `ContinuousLinearMap.mul` (`FiniteRankLinearOp.mul`) in Lean uses
  right-to-left composition ($A * B = A \circ B$). Accordingly, semigroups of cones
  $T\mathscr{F}(H)$, $B\mathscr{F}(H)$, $\tilde{S}\Gamma_C$, and $F\mathscr{P}(H)$ correspond
  isomorphically to the opposite algebras $(\mathcal{S}')^{\mathrm{op}}$ and
  $\mathcal{S}^{\mathrm{op}}$ (`MulOpposite`).
