# Isomorphisms of Abelian Cayley Graphs with Their Natural Edge-Colouring

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Shirin Alimirzaei and Dave Witte Morris,
*Isomorphisms of abelian Cayley graphs with their natural edge-colouring*
([arXiv:2609.09563](https://arxiv.org/abs/2609.09563v1), staged source
`AbelianCCA.tex`, dated 2026-09-09).

## Formalization Notes

All citations refer to the compiled LaTeX source
`AbelianCCA.tex` (`arXiv:2609.09563v1`, dated 2026-09-09).

### 1. Missing negation-equivariance in the concrete gloss of chromatic isomorphism

- **Source location**: Section 1, Definition 1.1 (`AbelianCCA.tex:182`), and downstream uses in
  Theorem 1.2 (`AbelianCCA.tex:188`), Corollary 1.3 (`AbelianCCA.tex:194`), Lemma 2.2(4)(a)
  (`AbelianCCA.tex:312`), and Theorem 1.6 (`AbelianCCA.tex:225`) for infinite generating sets.
- **Note**: Definition 1.1 states that an isomorphism $\varphi$ is *chromatic* if it
  respects the natural $\{\pm s\}$-edge-colourings, and then writes: *"More concretely, there is
  a bijection $\pi \colon S_1 \to S_2$, such that $\varphi(g + s) \in \{\varphi(g) \pm \pi(s)\}$
  for all $g \in G_1$ and $s \in S_1$."* Without requiring $\pi(-s) = -\pi(s)$, a bijection
  $\pi$ can pair two distinct elements of order $2$ with an inverse pair $\{t, -t\}$ of order $> 2$.
- **Counterexamples**:
  - *Finite two-graph witness* (`Papers.arxiv_2609_09563.weakChromIso_fin_counterexample` in
    [Examples.lean](Papers/arxiv_2609_09563/Examples.lean)): Let $G_1 = \mathbb{Z}_2 \times \mathbb{Z}_2$ with
    $S_1 = \{(1, 0), (0, 1)\}$ and $G_2 = \mathbb{Z}_4$ with $S_2 = \{1, 3\}$ (both symmetric,
    generating, and omitting $0$). The $4$-cycle isomorphism sending
    $(0, 0) \mapsto 0$, $(1, 0) \mapsto 1$, $(1, 1) \mapsto 2$, $(0, 1) \mapsto 3$ satisfies the
    weak condition via $\pi(1, 0) = 1$, $\pi(0, 1) = 3$, yet
    $|\pi^\varphi_{(0,0)}(1,0)| = 4 \neq 2 = |(1,0)|$ and $\mathbb{Z}_2 \times \mathbb{Z}_2 \not\cong
    \mathbb{Z}_4$, contradicting Lemma 2.2(4)(a), Theorem 1.2, and Corollary 1.3 under the weak
    condition.
  - *Infinite single-graph witness* (`Papers.arxiv_2609_09563.weakChromIso_infinite_counterexample`
    in [Examples.lean](Papers/arxiv_2609_09563/Examples.lean)): Let $G = (\mathbb{N} \to_0 \mathbb{Z}_2) \times (\mathbb{N}
    \to_0 \mathbb{Z}_4)$ with $S = \{e_n \mid n \in \mathbb{N}\} \cup \{\pm f_k \mid k \in
    \mathbb{N}\}$. The Cayley graph $\mathrm{Cay}(G; S)$ is connected, symmetric, CCA, and
    strongly CCA, yet admits a non-affine automorphism satisfying the weak condition (combining the
    $4$-cycle map on $\langle e_0, e_1 \rangle \to \langle f_0 \rangle$ with index shifts
    $e_{n+2} \mapsto e_n$ and $f_k \mapsto f_{k+1}$).
- **Resolution**: `Papers.arxiv_2609_09563.IsChromaticIso` in [Defs.lean](Papers/arxiv_2609_09563/Defs.lean) includes
  $\pi(-s) = -\pi(s)$ (matching the edge-colouring property used in the proof of Lemma 2.2(4)(a) at
  `AbelianCCA.tex:364`). The weaker condition omitting $\pi(-s) = -\pi(s)$ is tracked separately as
  `Papers.arxiv_2609_09563.IsWeakChromaticIso`; for single-graph automorphisms with finite $S$, the
  two notions coincide
  (`Papers.arxiv_2609_09563.isChromaticIso_self_iff_isWeakChromaticIso_of_finite`).

### 2. Missing order-$2$ condition in Lemma 2.2(3)

- **Source location**: Section 2, Lemma 2.2(3) (`AbelianCCA.tex:304–306`).
- **Note**: Lemma 2.2(3) states that $\varphi \colon \mathrm{Cay}(G_1; S_1) \to
  \mathrm{Cay}(G_2; S_2)$ is a chromatic isomorphism if and only if
  $\pi^\varphi_h(s) \in \{\pm \pi^\varphi_g(s)\}$ for all $g, h \in G_1$ and $s \in S_1$. Under
  `Papers.arxiv_2609_09563.IsChromaticIso` (which enforces $\pi(-s) = -\pi(s)$), the ($\Leftarrow$)
  implication requires the additional assumption that $2s = 0 \implies 2 \pi^\varphi_0(s) = 0$
  (without it, the condition characterizes `Papers.arxiv_2609_09563.IsWeakChromaticIso`).
- **Counterexample**: The same $4$-cycle graph isomorphism
  $\mathrm{Cay}(\mathbb{Z}_2 \times \mathbb{Z}_2; \{(1, 0), (0, 1)\}) \simeq_g
  \mathrm{Cay}(\mathbb{Z}_4; \{1, 3\})$
  (`Papers.arxiv_2609_09563.weakChromIso_fin_counterexample` in [Examples.lean](Papers/arxiv_2609_09563/Examples.lean))
  satisfies $\pi^\varphi_h(s) \in \{\pm \pi^\varphi_g(s)\}$ for all $g, h \in G_1$ and $s \in S_1$,
  yet is not a chromatic isomorphism.
- **Resolution**: `Papers.arxiv_2609_09563.isChromaticIso_iff_cayleyStepFun` in
  [Preliminaries.lean](Papers/arxiv_2609_09563/Preliminaries.lean) proves the sharp equivalence including
  `∀ s ∈ S₁, 2 • s = 0 → 2 • cayleyStepFun φ 0 s = 0`, while
  `Papers.arxiv_2609_09563.isChromaticIso_self_iff_cayleyStepFun_of_finite` proves that the extra
  condition holds automatically for single-graph automorphisms with finite $S$.

### 3. Order-$4$ generator $s$ may lie in $\langle T(S, 2s) \rangle$ in the proof of Corollary 3.3

- **Source location**: Section 3, proof of Corollary 3.3 (`(2) ⇒ (3)`, `AbelianCCA.tex:743–746`).
- **Note**: Starting from $s \in S$ with $|s| = 4$ and $|G : \langle T(S, 2s) \rangle| > 2$,
  the proof picks $t \in S \setminus \langle s, T(S, 2s) \rangle$ and writes
  $\overline{G} = \overline{H} \oplus \langle \overline{s}, \overline{t} \rangle$ with
  $H \cap \langle s, t \rangle = \langle 2s \rangle$. This implicitly assumes
  $s \notin \langle T(S, 2s) \rangle$, which need not hold.
- **Counterexample** (`Papers.arxiv_2609_09563.abelianStructure_erratum_counterexample` in
  [Examples.lean](Papers/arxiv_2609_09563/Examples.lean)): Let $G = \mathbb{Z}_8 \times \mathbb{Z}_2 \times \mathbb{Z}_2$,
  $S = \{\pm(1, 0, 0), \pm(2, 0, 0), \pm(2, 1, 0), \pm(2, 0, 1)\}$, and $s = (2, 0, 0) \in S$.
  Then $|s| = 4$ and $\langle T(S, 2s) \rangle = \mathbb{Z}_8 \times \{0\} \times \{0\}$ has index
  $4 > 2$ in $G$, yet $(1, 0, 0) \in T(S, 2s)$ forces $s = 2(1, 0, 0) \in \langle T(S, 2s) \rangle$.
- **Resolution**: Since $S$ generates $G$ and $|G : \langle T(S, 2s) \rangle| > 2$, there exist
  two elements $t_1, t_2 \in S$ whose images in $G / \langle T(S, 2s) \rangle$ are both nonzero and
  distinct, giving $2t_1 = 2t_2 = 2s$ and a $2$-dimensional subspace
  $\langle \overline{t_1}, \overline{t_2} \rangle$ over $\mathbb{Z}_2$. Corollary 3.3 itself holds
  as stated (`Papers.arxiv_2609_09563.tfae_exists_not_isCCA_directSum` in
  [AbelianStructure.lean](Papers/arxiv_2609_09563/AbelianStructure.lean)).

### 4. Non-symmetric generating set in the converse of Corollary 3.3

- **Source location**: Section 3, proof of Corollary 3.3 (`(3) ⇒ (2)`, `AbelianCCA.tex:760`).
- **Note**: Definition 1.1 (`AbelianCCA.tex:178`) requires the generating set $S$ of an
  abelian Cayley graph to be symmetric ($-S = S$), whereas the converse construction defines
  $S = H \cup \{s, t\}$, which is not symmetric because $-s \notin S$ (and in the second case
  $-t \notin S$ as well, since $-a \neq a$).
- **Counterexample** (`Papers.arxiv_2609_09563.abelianStructure_converse_symm_counterexample` in
  [Examples.lean](Papers/arxiv_2609_09563/Examples.lean)): In both structural cases—for
  $G_1 = \mathbb{Z}_2 \times \mathbb{Z}_4 \times \mathbb{Z}_2$ with
  $H_1 = \mathbb{Z}_2 \times \{0\} \times \{0\}$, $s_1 = (0, 1, 0)$, $t_1 = (0, 1, 1)$, and for
  $G_2 = \mathbb{Z}_4 \times \mathbb{Z}_2 \times \mathbb{Z}_2$ with
  $H_2 = \mathbb{Z}_4 \times \{0\} \times \{0\}$, $a = (1, 0, 0) \in H_2$ of order $4$,
  $s_2 = (1, 1, 0)$, $t_2 = (1, 0, 1)$—the set $H_i \cup \{s_i, t_i\}$ generates $G_i$ yet fails
  $-S_i = S_i$ (because $-s_1 = (0, 3, 0) \notin S_1$ and $-s_2 = (3, 1, 0) \notin S_2$).
- **Resolution**: `Papers.arxiv_2609_09563.tfae_exists_not_isCCA_directSum` in
  [AbelianStructure.lean](Papers/arxiv_2609_09563/AbelianStructure.lean) uses the symmetric generating set
  $S = (H \setminus \{0\}) \cup \{\pm s, \pm t\}$; since $2(-s) = 2s = 2(\pm t)$, every element
  of $T(S, 2s)$ still lies in $\langle H, 2s \rangle$, giving the same quotient isomorphism
  $G / \langle H, 2s \rangle \cong \mathbb{Z}_2 \times \mathbb{Z}_2$ of cardinality $4 > 2$.

## Source & Attribution

- **Title**: *Isomorphisms of abelian Cayley graphs with their natural edge-colouring*
- **Author(s)**: Shirin Alimirzaei, Dave Witte Morris
- **Copyright**: Copyright © 2026 Shirin Alimirzaei, Dave Witte Morris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.09563v1 (`arXiv:2609.09563v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All formalizable definitions, lemmas, theorems, corollaries, and the dihedral
  counterexample remark (Remark 1.4) of `AbelianCCA.tex` are formalized. The two bibliographic
  remarks following Theorem 1.6 (citing Hujdurović–Kutnar–Morris–Morris on non-abelian dihedral
  groups and non-abelian extensions) are external literature commentary and are omitted.
- **Statement clarifications**: Four small statement/proof discrepancies identified during
  formalization are documented with compiling Lean counterexamples and repaired proofs in
  `## Formalization Notes`.
- **Infinite-index convention**: In the source paper, subgroup indices `|G : ⟨T(S, 2s)⟩| ≤ 2`
  include infinite groups where `AddSubgroup.index` would default to `0` in Mathlib; the
  formalization uses `ENat.card (G ⧸ AddSubgroup.closure (abelianCayleyTSet S (2 • s))) ≤ 2`
  throughout so infinite-index subgroups are never collapsed to `0`.

## Module Structure

| Module | Contents | Source Correspondence |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2609_09563/Defs.lean) | Affine bijections, Cayley connectedness, colour-preserving and chromatic isomorphisms, CCA/strong CCA, $T(S, c)$, $\pi^\varphi_g$ | Sec. 1 Defs. 1.1 & 1.5, Thm. 1.6 notation; Sec. 2 Def. 2.1 |
| [Preliminaries.lean](Papers/arxiv_2609_09563/Preliminaries.lean) | Step-map characterizations (Lemma 2.2), affine fixed-point cosets (Lemma 2.3), index-$2$ complements (Lemma 2.4), order-$4$ rigidity (Lemma 3.1) | Sec. 2 Lemmas 2.2–2.4; Sec. 3 Lemma 3.1 |
| [Compactness.lean](Papers/arxiv_2609_09563/Compactness.lean) | Propositional compactness reduction from finite generating sets (Lemma 2.5 and order-$2$ displacement reduction) | Sec. 2 Lemma 2.5; Sec. 3 Remarks 3.2(2) |
| [ChromIso.lean](Papers/arxiv_2609_09563/ChromIso.lean) | Finite-generating-set Steps 1–4, chromatic isomorphism factorization (Theorem 1.2), reverse-order & order-$2$ remarks, group-isomorphism determination (Corollary 1.3) | Sec. 1 Thm. 1.2 & Cor. 1.3; Sec. 3 Proof of Thm. 1.2 & Remarks 3.2(1)–(2) |
| [Characterization.lean](Papers/arxiv_2609_09563/Characterization.lean) | Equivalence of CCA, strong CCA, and `≤ 2` index (Theorem 1.6), two-graph affine rigidity (Corollary 1.8), unique $2$-generated non-CCA graph (Corollary 1.9) | Sec. 1 Thm. 1.6, Cors. 1.8 & 1.9; Sec. 3 proofs |
| [AbelianStructure.lean](Papers/arxiv_2609_09563/AbelianStructure.lean) | Structural classification of general and finitely generated abelian groups admitting non-CCA Cayley graphs (Corollary 3.3, Corollary 1.10) | Sec. 1 Cor. 1.10; Sec. 3 Cor. 3.3 |
| [Examples.lean](Papers/arxiv_2609_09563/Examples.lean) | Non-abelian dihedral counterexample (Remark 1.4), compiling formalization notes counterexamples, and finite/infinite non-vacuity benchmarks | Sec. 1 Rem. 1.4 and verification witnesses |

## Main Declarations

All paper declarations live in `namespace Papers.arxiv_2609_09563`:

- `IsAffineBijection`, `IsColourPreservingAut`, `IsChromaticIso`, `IsWeakChromaticIso`,
  `IsAddMulChromaticIso`, `IsCCA`, `IsStronglyCCA`, `abelianCayleyTSet`, `cayleyStepFun`,
  `cayleyStepEquiv`
- `isAffineBijection_iff_cayleyStepFun_const`, `isColourPreservingAut_iff_cayleyStepFun`,
  `isChromaticIso_iff_cayleyStepFun`, `IsChromaticIso.addOrderOf_cayleyStepFun`,
  `IsChromaticIso.cayleyStepFun_add_zsmul`, `IsChromaticIso.apply_add_zsmul`
- `IsAffineBijection.fixedPoints_eq_coset`, `index_eq_two_of_compl_eq_coset`,
  `IsChromaticIso.order_four_of_cayleyStepFun_add_ne`
- `exists_isColourPreservingAut_addEquiv_of_finite_imp`,
  `IsChromaticIso.exists_isColourPreservingAut_addEquiv_of_finite`,
  `IsChromaticIso.exists_isColourPreservingAut_addEquiv`,
  `IsChromaticIso.exists_addEquiv_isColourPreservingAut`,
  `IsColourPreservingAut.exists_affine_comp_orderTwo`,
  `IsColourPreservingAut.fix_of_addOrderOf_ne_four`, `nonempty_addEquiv_of_isChromaticIso`
- `tfae_isCCA_isStronglyCCA_index_le_two`, `tfae_forall_isChromaticIso_isAffineBijection`,
  `not_isCCA_two_gen_iff`
- `tfae_exists_not_isCCA_directSum`, `exists_not_isCCA_iff_of_fg`,
  `exists_not_isStronglyCCA_iff_of_fg`
- `isEmpty_mulEquiv_dihedralGroup`, `isEmpty_addEquiv_additive_dihedralGroup`, `dihedralCayleyIso`,
  `isAddMulChromaticIso_dihedralCayleyIso`
