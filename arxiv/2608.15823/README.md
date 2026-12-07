# Fredholm Δ-Filtrations of Fredholm Groups (`arXiv:2608.15823`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Fredholm $\Delta$-Filtrations of Fredholm Groups*
- **Author(s)**: Ahmad Reza Haj Saeedi Sadegh, Jody Trout
- **Copyright**: Copyright © 2026 Ahmad Reza Haj Saeedi Sadegh, Jody Trout (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.15823 (`arXiv:2608.15823v1`; arXiv math.FA, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, and key examples from `revised.main.tex` (`arXiv:2608.15823`), built on shared canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - Perturbation classes, Banach perturbation classes, Fredholm groups `GL_P(E)`, Banach-Lie group structures, and the canonical ideals `F(E)`, `K(E)`, `S(E)`, `I(E)`, `P_q(E)` (`PaperLib.Analysis.Fredholm.Inessential`, `PaperLib.Analysis.Fredholm.PerturbationClass`, `schattenFredholmGroup`).
  - `Δ`-flags, `ℕ`-flags, induced matrix subspaces `M(n)` of dimension `n²`, matricial perturbation classes, finite-dimensional subgroups `GL(n)`, and the inductive limit `GL(∞)` (`PaperLib.Analysis.Fredholm.FlagFiltration`).
  - Shrinking Schauder bases, shrinking of the standard unit bases of `c₀(ℕ, ℝ)`, `ℓ^q(ℕ, ℝ)` (`1 < q < ∞`), and countable orthonormal bases, plus non-shrinking of the standard basis of `ℓ¹(ℕ, ℝ)` (`BasisApproximation.lean`, `MainTheorem.lean`).
  - **Proposition 4(a)–(b)** (`compact_isMatricial_of_isShrinking`, `schatten_isMatricial_of_hilbertBasis`, `schatten_isMatricial`), including a proof repair for Proposition 4(b) via finite-rank Schatten density replacing the refuted tail identity in `revised.main.tex:168-174` (see [Formalization Notes](#formalization-notes)).
  - **Approximation-property remark** (`compact_dense_finiteRank_of_isMatricial`, `not_isMatricial_compact_strictlySingular_inessential_of_not_dense_finiteRank`, `not_hasApproximationProperty_of_exists_compact_not_mem_closure_finiteRank`, `compact_isMatricial_of_superset_isMatricial`, `not_isMatricial_strictlySingular_of_not_isMatricial_compact`, `not_isMatricial_inessential_of_not_isMatricial_compact`). See [Formalization Notes](#formalization-notes) for the distinction between Grothendieck's approximation property (`TauCeti.HasApproximationProperty ℝ E`) and endomorphism-only compact approximation.
  - **Definition 5 & `GL(n)` submanifold geometry** (`FredholmDeltaFiltrationWith`, `FredholmDeltaFiltration`, `isManifold_finiteGLSubgroup`, `isSmoothEmbedding_finiteGL_ambient`, `hasTrivialNormalBundle_finiteGL_ambient`, `isSmoothEmbedding_finiteGL_step`, `hasTrivialNormalBundle_finiteGL_step`, `dense_iUnion_finiteGLSubgroup`, `finiteGLSubgroup_ssubset_succ`, `isFredholmMapOfIndex_toOffset`, `isTransverseToDeltaFlag_toOffset`), with `HasTrivialNormalBundleWith` / `HasTrivialNormalBundle` requiring global fiberwise-linear normal-bundle trivializations whose transitions with all complementary normal-bundle charts are $C^\infty$-smooth in both directions.
  - **Unconditional Neumann-ball base case, Generalized Palais–Švarc Lemma, Main Theorem, and sharpness** in `PaperLib.Analysis.Fredholm.PalaisSvarc` (`DeltaFlag.elworthy_tromba_finiteGLInfIncl_homotopyEquiv`, `DeltaFlag.finiteGLInf_unitBall_homotopyEquiv`, `DeltaFlag.stabilizedDet`, `DeltaFlag.not_connectedSpace_finiteGLInf`, `DeltaFlag.not_homotopyEquiv_fullOpAlgebra`), establishing **Lemma 6** (`generalized_palais_svarc`, `generalized_palais_svarc_banach`, `generalized_palais_svarc_normed`), **Theorem 7** (`fredholmDeltaFiltrationWith_of_natFlag`, `fredholmDeltaFiltration_of_natFlag`, `fredholmDeltaFiltration_of_isMatricial`), **Corollary 8** (`fredholmDeltaFiltration_compact_of_isShrinking`), **Corollary 9** (`fredholmDeltaFiltration_schatten_of_hilbertBasis`, `fredholmDeltaFiltration_schatten`), and the `RealL2` filtration witnesses (`realL2_compact_fredholmDeltaFiltration`, `realL2_schatten_fredholmDeltaFiltration`), together with the counterexamples in `ErrataCounterexample.lean`.

No `megatheorem` axioms, open conjectures (`RH`/`GRH`), `sorry`, or unverified external axioms are used.

## Module Architecture

- `Papers/arxiv_2608_15823/ErrataCounterexample.lean` — Genuine-carrier counterexamples on `RealL2 = ℓ²(ℕ, ℝ)` refuting the claimed Schatten tail norm identity in the proof of Proposition 4(b).
- `Papers/arxiv_2608_15823/BasisApproximation.lean` — Shrinking Schauder bases (`IsShrinking`), two-sided sandwich approximations in operator norm and Schatten `q`-norm (`1 ≤ q < ∞`), Hilbert-basis shrinking, and the `ℓ¹` counterexample.
- `Papers/arxiv_2608_15823/FredholmFiltration.lean` — Definition 5 (`FredholmDeltaFiltration`), Fredholm index-zero and transversality predicates, explicit Euclidean charts `glChartMap` on `GL(n)`, smooth embeddings, global $C^\infty$-smooth linear trivializations of normal bundles, density of `GL(∞)`, and strict filtration inclusions.
- `Papers/arxiv_2608_15823/MainTheorem.lean` — Group isomorphism `GL(E_n) ≃* GL(n)` and subgroup chain, approximation-property and shrinking-basis results, Proposition 4(a)–(b), Lemma 6, Theorem 7, Corollaries 8–9, and concrete non-vacuity witnesses on `RealL2`.
- Reusable upstream foundations in `PaperLib/Analysis/Fredholm/`:
  - `Inessential.lean` — Compact operators are strictly singular and inessential.
  - `PerturbationClass.lean` — Perturbation classes, Banach perturbation classes, Fredholm groups `GL_P(E)`, Banach-Lie group structure, and canonical ideals (`F`, `K`, `P_q`, `S`, `I`).
  - `FlagFiltration.lean` — `InductiveLimitUnion`, `DeltaFlag`, `NatFlag`, `matrixSubmodule`, `BanachPerturbationClass.IsMatricial`, `finiteGLSubgroup`, and `finiteGLInf`.
  - `PalaisSvarc.lean` — Unconditional Generalized Palais–Švarc theorem, Neumann-ball homotopy equivalence, stabilized determinant, and full-algebra sharpness counterexample.

## Source Mapping

| Source Item (`revised.main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Definition 1 (L116–125) | `ContinuousLinearMap.PerturbationClass`, `ContinuousLinearMap.BanachPerturbationClass` |
| Canonical perturbation classes (L128) | `finiteRankPerturbationClass`, `compactBanachPerturbationClass`, `schattenBanachPerturbationClass`, `strictlySingularBanachPerturbationClass`, `inessentialBanachPerturbationClass` |
| Fredholm group `GL_P(E)` & `GL_q(E)` (L130–132) | `PerturbationClass.fredholmSubgroup`, `NormedPerturbationClass.FredholmGroup`, `instLieGroupFredholmGroup`, `schattenFredholmGroup` |
| Definition 2 (L135–144) | `ContinuousLinearMap.DeltaFlag`, `ContinuousLinearMap.NatFlag` |
| Matrix subspaces `M(n)` & Definition 3 (L146–149) | `DeltaFlag.matrixSubmodule`, `DeltaFlag.finrank_matrixSubmodule`, `BanachPerturbationClass.IsMatricial` |
| Approximation property remark (L151) | `compact_dense_finiteRank_of_isMatricial`, `not_isMatricial_compact_strictlySingular_inessential_of_not_dense_finiteRank`, `not_hasApproximationProperty_of_exists_compact_not_mem_closure_finiteRank`, `compact_isMatricial_of_superset_isMatricial`, `not_isMatricial_strictlySingular_of_not_isMatricial_compact`, `not_isMatricial_inessential_of_not_isMatricial_compact` |
| Shrinking bases & `c₀`, `ℓ^q`, `ℓ¹` examples (L153) | `IsShrinking`, `isShrinking_iff_tauCeti`, `hilbertBasis_isShrinking`, `stdC0Basis_isShrinking`, `stdLqBasis_isShrinking`, `not_isShrinking_stdL1Basis` |
| Proposition 4(a) (L155) | `compact_isMatricial_of_isShrinking` |
| Proposition 4(b) (L157; proof L165–174 repaired) | `schatten_isMatricial_of_hilbertBasis`, `schatten_isMatricial` (proof discrepancy noted in [Formalization Notes](#formalization-notes)) |
| Definition 5 (L179–190) | `IsFredholmMap`, `IsFredholmMapOfIndex`, `IsTransverseToDeltaFlag`, `HasTrivialNormalBundle`, `FredholmDeltaFiltrationWith`, `FredholmDeltaFiltration` |
| Subgroup chain `GL(n) ⊂ GL(n+1) ⊂ GL(∞) ⊆ GL_F(E) ⊆ GL_P(E)` (L192–196) | `subspaceComplGLEquivUnits`, `finiteGLSubgroupEquivUnits`, `finiteGLSubgroup_chain_units`, `isManifold_finiteGLSubgroup`, `hasTrivialNormalBundle_finiteGL_ambient`, `hasTrivialNormalBundle_finiteGL_step`, `finiteGLSubgroup_ssubset_succ` |
| Lemma 6 (Generalized Palais–Švarc Lemma, L200) | `generalized_palais_svarc`, `generalized_palais_svarc_banach`, `generalized_palais_svarc_normed` |
| Theorem 7 (Main Theorem, L204) | `fredholmDeltaFiltrationWith_of_natFlag`, `fredholmDeltaFiltration_of_natFlag`, `fredholmDeltaFiltration_of_isMatricial` |
| Corollary 8 (L211) | `fredholmDeltaFiltration_compact_of_isShrinking` |
| Corollary 9 (L215) | `fredholmDeltaFiltration_schatten_of_hilbertBasis`, `fredholmDeltaFiltration_schatten` |
| Abstract example on `ℓ²` (L100–102) | `realL2_compact_fredholmDeltaFiltration`, `realL2_schatten_fredholmDeltaFiltration`, `realL2_strict_chain` |

## Formalization Notes

All discrepancies below refer to `revised.main.tex` (`arXiv:2608.15823`, Ahmad Reza Haj Saeedi Sadegh and Jody Trout, *Fredholm $\Delta$-Filtrations of Fredholm Groups*).

### 1. Schatten-norm tail identity in the proof of Proposition 4(b) (`revised.main.tex:168-174`)

#### Statement discrepancy

In the proof of Proposition 4(b) (`revised.main.tex:168-174`), given an orthonormal basis $\{e_i\}_{i=1}^\infty$ of a Hilbert space $\mathcal{E}$, the orthogonal projections $P_n$ onto $\mathrm{span}\{e_1,\dots,e_n\}$, and a positive Schatten-class operator $T \in \mathcal{P}_q(\mathcal{E})$ ($1 \le q < \infty$), the text asserts:
$$\|T(I - P_n)\|_q = \Bigl(\sum_{i=n}^{\infty} \|T e_i\|^q\Bigr)^{1/q} \to 0 \qquad (n \to \infty).$$

While Proposition 4(b) itself holds for all $1 \le q < \infty$, this norm identity is false for every $1 \le q < \infty$ with $q \neq 2$ (and for $q = 1$ the right-hand series need not even converge):

- **Counterexample for every $1 \le q < \infty$, $q \neq 2$** (`Papers.arxiv_2608_15823.schatten_tail_identity_false` in [ErrataCounterexample.lean](Papers/arxiv_2608_15823/ErrataCounterexample.lean)):
  On the separable infinite-dimensional real Hilbert space $E = \ell^2(\mathbb{N}, \mathbb{R})$ (`RealL2`) with its canonical orthonormal basis $\{e_i\}_{i \in \mathbb{N}}$ (`stdL2Basis`) and orthogonal projection $P_1$ onto $\mathrm{span}\{e_0\}$, let $u = \frac{1}{\sqrt{2}}(e_1 + e_2)$ and $T = \langle u, \cdot \rangle u$. Then $T$ is a self-adjoint positive rank-one orthogonal projection ($T \in \mathcal{P}_q(E)$ for all $1 \le q < \infty$) satisfying $T(I - P_1) = T$ and $\|T(I - P_1)\|_q = 1$, whereas
  $$\sum_{i=0}^\infty \|T e_i\|^q = \sum_{i=1}^\infty \|T e_i\|^q = 2^{1 - q/2} \neq 1, \qquad \Bigl(\sum_{i=0}^\infty \|T e_i\|^q\Bigr)^{1/q} = \Bigl(\sum_{i=1}^\infty \|T e_i\|^q\Bigr)^{1/q} = 2^{1/q - 1/2} \neq 1.$$
  Notice also that the proof of Proposition 4(b) states "By replacing $T$ with $|T| = (T^*T)^{1/2}$ we may assume, without loss of generality, that $T$ is a positive operator" and then applies $\|(I - P_n)T\|_q = \|T(I - P_n)\|_q$; the counterexample above shows that even for a rank-one orthogonal projection $T \ge 0$ (`T = |T|`), the claimed formula fails whenever $q \neq 2$.

- **Series divergence for $q = 1$** (`Papers.arxiv_2608_15823.schatten_tail_series_diverges_one` in [ErrataCounterexample.lean](Papers/arxiv_2608_15823/ErrataCounterexample.lean)):
  Taking the normalized harmonic vector $u_{\mathrm{harm}} = v / \|v\|$ with $v_0 = 0$ and $v_k = 1/k$ ($k \ge 1$) on $\ell^2(\mathbb{N}, \mathbb{R})$, the positive rank-one projection $T_{\mathrm{harm}} = \langle u_{\mathrm{harm}}, \cdot \rangle u_{\mathrm{harm}}$ lies in $\mathcal{P}_1(E)$ with $T_{\mathrm{harm}}(I - P_1) = T_{\mathrm{harm}}$ and $\|T_{\mathrm{harm}}(I - P_1)\|_1 = 1$, while both $\sum_{i=0}^\infty \|T_{\mathrm{harm}} e_i\|$ and $\sum_{i=1}^\infty \|T_{\mathrm{harm}} e_i\|$ diverge.

All counterexample theorems in [ErrataCounterexample.lean](Papers/arxiv_2608_15823/ErrataCounterexample.lean) are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

#### Repair in Lean

Proposition 4(b) (`schatten_isMatricial_of_hilbertBasis`, `schatten_isMatricial`) and Corollary 9 (`fredholmDeltaFiltration_schatten_of_hilbertBasis`, `fredholmDeltaFiltration_schatten`) remain unconditionally valid as stated and are proved in `BasisApproximation.lean` (`tendsto_sandwich_schatten`) and `MainTheorem.lean` without using the false tail identity: bounded finite-rank operators are dense in $\mathcal{P}_q(E)$ for every $1 \le q < \infty$, and any finite-rank operator $R$ is approximated in $\mathcal{P}_q$-norm by $P_n R P_n$ (using $P_n \to I$ strongly on the finite-dimensional range of $R$ and shrinking of the orthonormal basis on $E^*$), while the sandwich projections $T \mapsto P_n T P_n$ are contractive in $\|\cdot\|_q$ since $\|P_n\| \le 1$.

### 2. Approximation-property remark on non-matriciality (`revised.main.tex:151`)

At `revised.main.tex:151`, the manuscript remarks: *"For example, if $\mathcal{E}$ does not have the approximation property, then $\mathcal{K}(\mathcal{E})$ and, hence, $\mathcal{S}(\mathcal{E})$ and $\mathcal{I}(\mathcal{E})$, are clearly not matricial perturbation classes."*

By Grothendieck's characterization (`TauCeti.hasApproximationProperty_iff_forall_isCompactOperator`), a Banach space $\mathcal{E}$ has the approximation property (`TauCeti.HasApproximationProperty ℝ E`) if and only if bounded finite-rank operators $\mathcal{F}(\mathcal{F}, \mathcal{E})$ are operator-norm dense in $\mathcal{K}(\mathcal{F}, \mathcal{E})$ across **all** domain Banach spaces $\mathcal{F}$. By contrast, matriciality of $\mathcal{K}(\mathcal{E})$ implies norm-density of $\mathcal{F}(\mathcal{E}, \mathcal{E})$ in $\mathcal{K}(\mathcal{E}, \mathcal{E})$ for compact **endomorphisms** $\mathcal{E} \to \mathcal{E}$ (`compact_dense_finiteRank_of_isMatricial`); whether endomorphism-only finite-rank approximation $\mathcal{K}(\mathcal{E}) = \overline{\mathcal{F}(\mathcal{E})}$ forces Grothendieck's full approximation property in complete generality (without an auxiliary assumption such as the compact approximation property) is a well-known subtlety in Banach space theory.

Accordingly, `MainTheorem.lean` proves non-matriciality of $\mathcal{K}(\mathcal{E})$, $\mathcal{S}(\mathcal{E})$, and $\mathcal{I}(\mathcal{E})$ from the sharp hypothesis that $\mathcal{E}$ admits a compact endomorphism outside the operator-norm closure of finite-rank endomorphisms (`not_isMatricial_compact_strictlySingular_inessential_of_not_dense_finiteRank`), together with the fact that this hypothesis implies failure of Grothendieck's approximation property (`not_hasApproximationProperty_of_exists_compact_not_mem_closure_finiteRank`), while preserving the upward chain implications (`compact_isMatricial_of_superset_isMatricial`, `not_isMatricial_strictlySingular_of_not_isMatricial_compact`, `not_isMatricial_inessential_of_not_isMatricial_compact`).
