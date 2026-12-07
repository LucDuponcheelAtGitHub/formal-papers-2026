# The Category of Centralizer Lattices of Groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of William Cocke, Mark L. Lewis, and Ryan McCulloch, *"The category of centralizer lattices of groups"* (`arXiv:2605.14095v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All formalization notes below refer to the compiled LaTeX source `main.tex` of William Cocke, Mark L. Lewis, and Ryan McCulloch, *"The category of centralizer lattices of groups"* (`arXiv:2605.14095v1`).

### Summary

The main theorems of the paper—Theorem A, Theorem B, Theorem C, Lemma 3.1, Lemma 4.1, Lemma 4.2, Lemma 4.3, and Corollary 1.2—hold as stated under standard Lean axioms.

Four local discrepancies occur in **Lemma 4.4 (`main.tex`, lines 356–376)**, which constructs a common order-$2^{n+1}$ cover with central order-$2$ quotients isomorphic to the generalized quaternion group $Q_{2^n}$ and the semidihedral group $SD_{2^n}$. Repairing Lemma 4.4 for $n > 3$ via a non-split central extension preserves the proof of Corollary 1.2 for all $n > 2$.

---

### 1. Boundary Condition $n > 2$ vs. $n > 3$ in Lemma 4.4

- **Source location**: `main.tex`, Lemma 4.4, lines 356–363.
- **Note**: Lemma 4.4 begins with *"Fix $n > 2$"* and claims a quotient of order $2^n$ isomorphic to a semidihedral group of order $2^n$. However, semidihedral $2$-groups exist only for $n \ge 4$ (order at least $16$); at $n = 3$, $2^{n-2} - 1 = 2^1 - 1 = 1$, so the conjugation relation $x^y = x^{2^{n-2}-1} = x$ makes the group abelian, and no quotient of an abelian group is isomorphic to $Q_8$.
- **Compiling disproof (`Papers/arxiv-2605.14095/Covers.lean`)**:
  `Papers.arxiv_2605_14095.BoundaryThreeCover` models the split group at $n = 3$, namely $(\mathbb{Z}/4\mathbb{Z}) \times (\mathbb{Z}/4\mathbb{Z})$ of order $16$, and `Papers.arxiv_2605_14095.not_nonempty_quotient_boundaryThreeCover_mulEquiv_quaternion` proves that `Nat.card BoundaryThreeCover = 16` while no normal subgroup $Z \trianglelefteq \mathrm{BoundaryThreeCover}$ yields $(\mathrm{BoundaryThreeCover} \mathbin{/} Z) \simeq_* Q_8$. (The $n = 3$ case of Corollary 1.2 already follows from Lemma 4.3 alone, because $D_8$ and $Q_8$ are the only isomorphism classes of maximal-class $2$-groups of order $8$.)

### 2. Exponent $x^{2^{2n-1}} = 1$ vs. $x^{2^{n-1}} = 1$ and Wording Slips in Lemma 4.4

- **Source location**: `main.tex`, Lemma 4.4, lines 357, 362, 365, and 373.
- **Note**:
  1. Line 357 writes the presentation $\langle x, y \mid x^{2^{2n-1}} = y^4 = 1,\, x^y = x^{2^{n-2}-1} \rangle$ (repeated as $\overline{x}^{2^{2n-1}}$ in line 373), whereas the proof (line 368) uses $\overline{x}^{2^{n-1}} = 1$ and the claimed group order is $2^{n+1}$. With exponent $2^{2n-1}$ instead of $2^{n-1}$, $(2^{n-2}-1)^2 - 1 = 2^{n-1}(2^{n-3}-1)$ is not divisible by $2^{2n-1}$, so $y^2$ fails to commute with $x$ and is not central.
  2. Line 362 writes *"the quotient $Z_Q$ is a generalized quaternion group of order $2^n$"* in place of *"the quotient $G/Z_Q$"*, and line 365 writes *"Hence neither $Z_D$ nor $Z_Q$ contain any nontrivial commutators"* in place of $Z_{SD}$ and $Z_Q$.
- **Compiling disproof (`Papers/arxiv-2605.14095/Covers.lean`)**:
  At $n = 4$, `Papers.arxiv_2605_14095.ExponentSlipFourGroup` models the universal $2$-generated finite split group with $x^{128} = y^4 = 1$ and $x^y = x^3$ (of order $64$), and `Papers.arxiv_2605_14095.ExponentSlipFourGroup.relations_and_y_sq_not_mem_center` proves that all stated relations hold while $y^2 x \neq x y^2$ and $y^2 \notin Z(\mathrm{ExponentSlipFourGroup})$.

### 3. Split Presentation $G / Z_Q$ Quotient in Lemma 4.4 ($n > 3$)

- **Source location**: `main.tex`, Lemma 4.4, lines 357–370.
- **Note**: Even after replacing $x^{2^{2n-1}} = 1$ by $x^{2^{n-1}} = 1$ and restricting to $n > 3$, the split group
  \[
    G_{\mathrm{split}} = \langle x, y \mid x^{2^{n-1}} = y^4 = 1,\, x^y = x^{2^{n-2}-1} \rangle
  \]
  has order $2^{n+1}$, and both $Z_{SD} = \langle y^2 \rangle$ and $Z_Q = \langle x^{2^{n-2}} y^2 \rangle$ are central order-$2$ subgroups avoiding nontrivial commutators, with $G_{\mathrm{split}} / Z_{SD} \simeq SD_{2^n}$. However, $G_{\mathrm{split}} / Z_Q$ is **also** isomorphic to $SD_{2^n}$ rather than $Q_{2^n}$ for every $n > 3$. In the proof on line 368, $\overline{z} = \overline{x y^2}$ indeed satisfies $\overline{z}^{2^{n-2}} = \overline{y}^2$ (because $y^2$ is central of order $2$ and $2^{n-2}$ is even for $n > 3$) and $\overline{z}^{\overline{y}} = \overline{z}^{-1}$, because in $G_{\mathrm{split}} / Z_Q$ we have $\overline{x}^{2^{n-2}} = \overline{y}^2$; hence $\overline{z}^{\overline{y}} = \overline{x}^{2^{n-2}-1}\overline{y}^2 = \overline{y}^4 \overline{x}^{-1} = \overline{x}^{-1} \neq \overline{z}^{-1}$ since $\overline{z}^{-1} = \overline{x}^{-1} \overline{y}^2$. Concretely, mapping $x \mapsto (1, 0)$ and $y \mapsto (-1, 1)$ in $(\mathbb{Z}/2^{n-1}\mathbb{Z}) \rtimes_{2^{n-2}-1} (\mathbb{Z}/2\mathbb{Z})$ sends $x^{2^{n-2}} y^2 \mapsto (2^{n-2}, 0) \cdot (-2^{n-2}, 0) = (0, 0)$ and induces an isomorphism $G_{\mathrm{split}} / Z_Q \simeq SD_{2^n}$.
- **Compiling disproof (`Papers/arxiv-2605.14095/Covers.lean`)**:
  `Papers.arxiv_2605_14095.PaperSemidihedralCover n` models $G_{\mathrm{split}}$ for $n > 3$. Theorem `PaperSemidihedralCover.quotientPaperKernelQMulEquiv` constructs an explicit isomorphism $(G_{\mathrm{split}} / Z_Q) \simeq_* \mathrm{SemidihedralGroup}\,(n - 4)$, and `PaperSemidihedralCover.not_nonempty_quotientPaperKernelQ_mulEquiv_quaternion` proves that $(G_{\mathrm{split}} / Z_Q) \not\simeq_* Q_{2^n}$ for every $n > 3$.

### 4. Repaired Common Cover for $Q_{2^n}$ and $SD_{2^n}$ ($n > 3$)

- **Amended statement (`Papers/arxiv-2605.14095/Covers.lean`)**:
  For every $n > 3$, define the non-split central extension $G_n = \mathrm{QuaternionSemidihedralCover}\;n$ of order $2^{n+1}$ generated by $a, y, z$ subject to
  \[
    a^{2^{n-1}} = y^4 = z^2 = 1, \qquad z \in Z(G_n), \qquad y^2 = a^{2^{n-2}} z, \qquad y a y^{-1} = a^{-1} z,
  \]
  constructed explicitly as a central quotient of $\bigl((\mathbb{Z}/2^{n-1}\mathbb{Z}) \times (\mathbb{Z}/2\mathbb{Z})\bigr) \rtimes (\mathbb{Z}/4\mathbb{Z})$. Then:
  1. $Z_Q = \langle z \rangle$ and $Z_{SD} = \langle y^2 \rangle$ are central subgroups of order $2$ in $G_n$ containing no nontrivial commutators (`qsdQuaternionKernel_le_center`, `qsdSemidihedralKernel_le_center`, `commutatorElement_eq_one_of_mem_qsdQuaternionKernel`, `commutatorElement_eq_one_of_mem_qsdSemidihedralKernel`).
  2. $G_n / Z_Q \simeq_* Q_{2^n}$ (`QuaternionSemidihedralCover.qsdQuaternionQuotientMulEquiv`) and $G_n / Z_{SD} \simeq_* SD_{2^n}$ (`QuaternionSemidihedralCover.qsdSemidihedralQuotientMulEquiv`).
  3. By Theorem C, $\mathcal{C}(Q_{2^n}) \simeq \mathcal{C}(G_n) \simeq \mathcal{C}(SD_{2^n})$ (`quaternionSemidihedralCentralizerLatticeIso`), completing the proof of Corollary 1.2 for all $n > 2$.

## Source & Attribution

- **Title**: *The category of centralizer lattices of groups*
- **Author(s)**: William Cocke, Mark L. Lewis, Ryan McCulloch
- **Copyright**: Copyright © 2026 William Cocke, Mark L. Lewis, Ryan McCulloch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.14095 (`arXiv:2605.14095v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This repository formalizes all compiled definitions, lemmas, theorems, commutative diagrams, and corollaries of `arXiv:2605.14095v1` in Lean 4 under standard Lean axioms, inside namespace `Papers.arxiv_2605_14095`:

- **Centralizer lattices and centralizer-respecting homomorphisms** (Sections 1–2, Definition 1.1, Definitions 2.1–2.4, Figure 1, and Theorem A): for arbitrary groups $G, H$, a surjective homomorphism $\phi : G \to H$ satisfying $\phi(\mathbf{C}_G(A)) = \mathbf{C}_H(\phi(A))$ for all subgroups $A \le G$ induces a centralizer lattice homomorphism $\mathcal{C}_\phi : \mathcal{C}(G) \to \mathcal{C}(H)$ preserving meets, joins, bounds, and the centralizer involution.
- **Categorical functoriality** (Section 3, Lemma 3.1, Definitions 3.2–3.3, Figure 2, and Theorem B): groups with centralizer-respecting homomorphisms form a universe-polymorphic category `CrhGrpCat.{u}` ($\mathbf{Groups}_{\mathbf{crh}}$), centralizer lattices with centralizer lattice homomorphisms form a category `CentralizerLatticeCat.{u}` ($\mathbf{CentLattices}$), and $\mathcal{C}$ is a covariant functor `CrhGrpCat.centralizerLatticeFunctor : CrhGrpCat.{u} ⥤ CentralizerLatticeCat.{u}`.
- **Central kernels, commutator criterion, and examples** (Section 4, Lemma 4.1, Lemma 4.2, Theorem C, Section 1 unique non-commutator application, and Figure 3): right cancellation for centralizer-respecting surjections; equivalence between $\ker(\phi) \le Z(G)$ and bijectivity of $\mathcal{C}_\phi$; equivalence between being centralizer-respecting and avoiding nontrivial commutators in $\ker(\phi)$ when $\ker(\phi) \le Z(G)$, inducing $\mathcal{C}(G) \simeq \mathcal{C}(K)$; application to groups with a unique non-commutator; and the order-$16$ semidirect quotient $(\mathbb{Z}/4\mathbb{Z}) \rtimes (\mathbb{Z}/4\mathbb{Z}) \twoheadrightarrow Q_8$.
- **Maximal-class $2$-groups** (Lemma 4.3, Lemma 4.4, and Corollary 1.2): explicit order-$2^{n+1}$ common covers linking $D_{2^n}$, $Q_{2^n}$ ($n > 2$), and $SD_{2^n}$ ($n > 3$) via central commutator-avoiding quotients, together with the Burnside–Blackburn–Taussky classification to prove that any two maximal-class $2$-groups of the same order $2^n$ ($n > 2$) have isomorphic centralizer lattices (witnessed at order $16$ by $D_{16}$, $Q_{16}$, and $SD_{16}$).

See `## Formalization Notes` for formalization notes and compiling Lean counterexamples regarding the presentation of the common cover for $Q_{2^n}$ and $SD_{2^n}$ in Lemma 4.4.

## Module Map

| Source Section / Item | Lean Module | Key Declarations (`Papers.arxiv_2605_14095.*`) |
|:--- |:--- |:--- |
| Sections 1–2, Def. 1.1, Defs. 2.1–2.4, Fig. 1, Theorem A | [`Papers/arxiv-2605.14095/Defs.lean`](Papers/arxiv_2605_14095/Defs.lean) | `IsCentralizerRespecting`, `CentralizerLatticeHom`, `CentralizerLatticeIso`, `IsCentralizerRespecting.centralizerLatticeHom`, `IsCentralizerRespecting.centralizerLatticeHom_preserves_structure`, `IsCentralizerRespecting.centralizerLatticeHom_inf_ofSet` |
| Section 3, Lemma 3.1, Defs. 3.2–3.3, Fig. 2, Theorem B | [`Papers/arxiv-2605.14095/Categories.lean`](Papers/arxiv_2605_14095/Categories.lean) | `CrhGrpCat`, `CentralizerLatticeCat`, `CrhGrpCat.centralizerLatticeFunctor`, `CrhGrpCat.not_faithful_centralizerLatticeFunctor` |
| Section 4, Lemma 4.1, Lemma 4.2, Theorem C, Sec. 1 unique non-commutator, Fig. 3 | [`Papers/arxiv-2605.14095/CentralKernel.lean`](Papers/arxiv_2605_14095/CentralKernel.lean) | `IsCentralizerRespecting.of_comp`, `IsCentralizerRespecting.ker_le_center_iff_bijective_centralizerLatticeHom`, `isCentralizerRespecting_iff_ker_commutator_eq_one`, `IsUniqueNonCommutator.centralizerLatticeIso`, `FigThreeGroup.centralizerLatticeIsoQuaternion` |
| Section 4, Lemma 4.3 & Lemma 4.4 | [`Papers/arxiv-2605.14095/Covers.lean`](Papers/arxiv_2605_14095/Covers.lean) | `DihedralQuaternionCover`, `dihedralQuaternionCentralizerLatticeIso`, `BoundaryThreeCover`, `ExponentSlipFourGroup`, `PaperSemidihedralCover`, `QuaternionSemidihedralCover`, `quaternionSemidihedralCentralizerLatticeIso` |
| Section 1, Corollary 1.2 & order-$16$ benchmark | [`Papers/arxiv-2605.14095/MaximalClassTwo.lean`](Papers/arxiv_2605_14095/MaximalClassTwo.lean) | `IsMaximalClassPGroup.nonempty_centralizerLatticeIso_of_natCard_eq_two_pow`, `IsMaximalClassPGroup.nonempty_centralizerLatticeIso_of_natCard_eq`, `IsMaximalClassPGroup.order_sixteen_three_nonisomorphic_benchmark` |
| Umbrella re-export | [`Papers/arxiv-2605.14095.lean`](Papers/arxiv_2605_14095/) | Re-exports all five modules above |
