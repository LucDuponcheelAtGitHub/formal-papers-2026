# Discrete Dualities for Some Algebras from Rough Sets (`arXiv:2601.05843v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ivo Düntsch and Ewa Orłowska, *Discrete dualities for some algebras from rough sets* (`arXiv:2601.05843v1`).

## Formalization Notes

The notes below record statement discrepancies identified between the compiled LaTeX source of Ivo Düntsch and Ewa Orłowska, *Discrete dualities for some algebras from rough sets* (`arXiv:2601.05843v1`, `DO_-_Discrete_dualities_for_algebras_from_rough_sets.tex`) and the standard mathematical definitions and theorems formalized in `Papers/arxiv-2601.05843/`. Compiling Lean 4 counterexamples for items 1–7 are provided in `Papers/arxiv-2601.05843/ErrataCounterexamples.lean`.

### 1. Domain Quantifier Typos in Pawlak Upper and Lower Approximations (Section 2, eqs. `(Up)` and `(Low)`, lines 196–197)

- **Compiled source**:
  $$\overline{Y}_\theta \coloneqq \{x \in Y : (\exists y \in Y)\, x \mathrel{\theta} y\}, \qquad \underline{Y}_\theta \coloneqq \{x \in Y : (\forall y \in Y)[x \mathrel{\theta} y \Rightarrow y \in Y]\}.$$
- **Note**: For any equivalence relation $\theta$ on $X$ and any $Y \subseteq X$, reflexivity of $\theta$ ($x \mathrel{\theta} x$) makes $(\exists y \in Y)\, x \mathrel{\theta} y$ hold for every $x \in Y$, and $(\forall y \in Y)[x \mathrel{\theta} y \Rightarrow y \in Y]$ holds tautologically; hence both literal expressions collapse to $Y$ identically (`literalUpperApprox_eq_self` and `literalLowerApprox_eq_self`). On $X = \mathrm{Fin}\, 2$ with the indiscrete equivalence relation and $Y = \{0\}$, both disagree with Pawlak's approximations and with the complex possibility/necessity operators $\langle \theta \rangle(Y)$ and $[\theta](Y)$ defined immediately below on lines 203–206 (`literalApprox_counterexample`).
- **Resolution**: `ApproximationSpace.upperApprox` and `ApproximationSpace.lowerApprox` quantify over $x, y \in X$:
  $$\overline{Y}_\theta = \{x \in X : \exists y \in Y,\; x \mathrel{\theta} y\}, \qquad \underline{Y}_\theta = \{x \in X : \forall y \in X,\; x \mathrel{\theta} y \to y \in Y\}.$$

### 2. Reversed Set Inclusion in Prose Definition of $\llbracket R \rrbracket(Y)$ (Section 3, line 311)

- **Compiled source**: Following eq. `(3.1)` ($\llbracket R \rrbracket(Y) \coloneqq \{x : (\forall y)[y \in Y \Rightarrow x \mathrel{R} y]\} = \{x : Y \subseteq R(x)\}$), the prose on line 311 writes $\llbracket R \rrbracket(Y) \coloneqq \{x \in X : R(x) \subseteq Y\}$.
- **Note**: The condition $R(x) \subseteq Y$ defines the necessity operator $[R](Y)$ rather than the sufficiency operator $\llbracket R \rrbracket(Y)$: on $X = \mathrm{Fin}\, 2$ with $R = \mathrm{Eq}$, $\{x \in X : R(x) \subseteq \emptyset\} = \emptyset \ne X$, violating co-normality $\llbracket R \rrbracket(\emptyset) = X$ (`reversed_suff_inclusion_counterexample`).
- **Resolution**: `SufficiencyDiversity.lean` and `Papers.arxiv_2601_05843.Prerequisites.Logic.NonClassical.SufficiencyAlgebra` use eq. `(3.1)`, $\llbracket R \rrbracket(Y) = \{x \in X : \forall y \in Y,\; x \mathrel{R} y\} = \{x \in X : Y \subseteq R(x)\}$.

### 3. Union Instead of Intersection in the Second Coordinate of Rough Set Meet (Section 4, eq. `(4.2)`, line 377)

- **Compiled source**:
  $$\langle \underline{Z}, \overline{Z} \rangle \land \langle \underline{Y}, \overline{Y} \rangle \coloneqq \langle \underline{Z} \cap \underline{Y}, \overline{Z} \cup \overline{Y} \rangle.$$
- **Note**: Using $\overline{Z} \cup \overline{Y}$ in the second coordinate violates the lattice absorption identity $(a \land b) \lor a = a$ whenever $\overline{b} \not\subseteq \overline{a}$, as verified on $X = \mathrm{Fin}\, 2$ with the indiscrete equivalence relation (`literal_rMeet_absorption_counterexample`).
- **Resolution**: `RoughStoneDeMorgan.lean` defines rough set meet componentwise as $\langle \underline{Z} \cap \underline{Y}, \overline{Z} \cap \overline{Y} \rangle$ (Iwiński 1987; Pomykała–Pomykała 1988; Comer 1993), under which $2^X_\theta$ forms a bounded distributive lattice.

### 4. Relative Complement from $Y$ Instead of $X$ in Rough Pseudocomplements (Section 5, eqs. `(5.1)` and `(5.2)`, lines 403–404)

- **Compiled source**:
  $$\langle \underline{Y}, \overline{Y} \rangle^* \coloneqq \langle Y \setminus \overline{Y}, Y \setminus \overline{Y} \rangle, \qquad \langle \underline{Y}, \overline{Y} \rangle^+ \coloneqq \langle Y \setminus \underline{Y}, Y \setminus \underline{Y} \rangle.$$
- **Note**: Because $Y \subseteq \overline{Y}$ for every equivalence relation $\theta$, $Y \setminus \overline{Y} = \emptyset$ identically (failing $\mathbf{0}^* = \mathbf{1}$), and $\emptyset \setminus \underline{\emptyset} = \emptyset \ne X$ (failing $\mathbf{0}^+ = \mathbf{1}$), as verified in `literal_pcompl_dpcompl_counterexample`.
- **Resolution**: `RoughStoneDeMorgan.lean` uses ambient complements in $X$: $\langle \underline{Y}, \overline{Y} \rangle^* = \langle X \setminus \overline{Y}, X \setminus \overline{Y} \rangle$ and $\langle \underline{Y}, \overline{Y} \rangle^+ = \langle X \setminus \underline{Y}, X \setminus \underline{Y} \rangle$.

### 5. Non-Strict Inequality in the RDSA Frame Condition `(RDS)` (Section 5, eq. `(RDS)`, line 455)

- **Compiled source**:
  $$(\forall x, y)[(x \le y \Rightarrow x = y) \lor (\forall z)[x \le z \Rightarrow z = y]].$$
- **Note**: Because $x \le x$ holds by reflexivity, instantiating $z = x$ in the second disjunct forces $x = y$, collapsing the condition to $x \le y \Rightarrow x = y$ (discrete antichains only) and excluding two-element chains such as $\mathrm{Fin}\, 2$ (`literal_rds1_counterexample`).
- **Resolution**: `PaperLib.Order.Lattice.DoubleStoneDuality` (`IsRDSAOrder`) and `RoughStoneDeMorgan.lean` enforce that the poset is a disjoint union of chains of length $\le 2$: in addition to ruling out chains of length $\ge 3$ and $\vee$-forks ($x < y$, $x < z$ with $y \ne z$) via `eq_or_eq_of_le_of_le` / `eq_of_lt_of_lt` (the strict-inequality version $(\forall x, y)[(x \le y \Rightarrow x = y) \lor (\forall z)[x < z \Rightarrow z = y]]$), `IsRDSAOrder` includes the dual uniqueness condition `eq_of_lt_of_lt'` ($x < z \to y < z \to x = y$) to rule out $\Lambda$-forks ($a < c$, $b < c$ with $a \ne b$), whose complex algebra fails the dual Stone identity.

### 6. Equivalence Relation $\theta$ Printed Instead of $R$ in Relational Converse (Section 7, line 540)

- **Compiled source**:
  $$\breve{R} \coloneqq \{\langle y, x \rangle : x \mathrel{\theta} y\}.$$
- **Note**: Printing $x \mathrel{\theta} y$ instead of $x \mathrel{R} y$ makes $\breve{R}$ independent of $R$ and equal to $\theta$, disagreeing with the relational converse on $R = \emptyset$ whenever $\theta$ is nonempty (`literal_relConv_counterexample`).
- **Resolution**: `RoughRelationAlgebra.lean` defines classical relational converse via `relConv R = {p : X × X | (p.2, p.1) ∈ R}`.

### 7. Non-Singleton Equivalence Classes for Componentwise Rough Composition (Section 7, line 547)

- **Compiled source**:
  $$\langle \underline{R}, \overline{R} \rangle \mathrel{;} \langle \underline{S}, \overline{S} \rangle \coloneqq \langle \underline{R} \mathrel{;} \underline{S}, \overline{R} \mathrel{;} \overline{S} \rangle.$$
- **Note**: When $\theta$ has a singleton equivalence class (such as $\{0\}$ on $X = \mathrm{Fin}\, 3$ with classes $\{0\}$ and $\{1, 2\}$), composing the rough relations generated by $\{(0, 1)\}$ and $\{(1, 0)\}$ componentwise gives $\langle \emptyset, \{(0, 0)\} \rangle$, which is not in $\mathrm{Rel}_\theta(X)$ because $\{(0, 0)\}$ is a singleton $\theta^2$-class whose lower approximation is $\{(0, 0)\} \ne \emptyset$ (`singleton_class_roughComp_counterexample`).
- **Resolution**: `RoughRelationAlgebra.lean` includes the explicit non-singleton equivalence-class hypothesis `∀ x : X, ∃ y : X, A.rel x y ∧ y ≠ x` on `roughComp` and `FullRoughRelationAlgebra.ofNonSingletonClasses` (Comer 1993).

### 8. Explicit Operations and Converse Symmetry in Rough Relation Frames (Section 7, lines 572–597)

- **Compiled source**: In Section 7, the definitions of complex relational composition $Y \mathrel{;}_{\mathcal{X}} Z$, complex converse $Y^{\smile_{\mathcal{X}}}$, and complex identity $\mathbf{1}'_{\mathcal{X}}$ on $L_X$ are not written out explicitly alongside $Y^*$ and $Y^+$ (lines 591–595), and the list of frame axioms `(R2FA_0)`–`(R2FA_{11})` (lines 575–587) omits the converse-symmetry axiom $R(x, y, z) \Rightarrow R(f(y), f(x), f(z))$ needed for `(R2A_5)` ($(a \mathrel{;} b)^\smile = b^\smile \mathrel{;} a^\smile$) in $\mathsf{Cm}(\mathcal{X})$ (Düntsch–Orłowska 2013).
- **Resolution**: `RoughRelationAlgebra.lean` defines $Y \mathrel{;}_{\mathcal{X}} Z = \{z \in X : \exists x \in Y, \exists y \in Z,\; R(x, y, z)\}$, $Y^{\smile_{\mathcal{X}}} = f[Y]$, and $\mathbf{1}'_{\mathcal{X}} = I$, and includes `rel3_convOp : ∀ {x y z}, rel3 x y z → rel3 (convOp y) (convOp x) (convOp z)` in `RoughRelationFrame`, establishing all four parts of the discrete duality theorem in Section 7.

### 9. Implicit Non-Degeneracy Hypotheses (`[Nontrivial]`) in Theorems 3.2(2), 3.4(2), and 7.1(1),(3)

- **Context**: In the paper, sufficiency frames, diversity frames, and rough relation frames are required to have nonempty universes (and nonempty identity subset $I \neq \emptyset$ for rough relation frames), while algebras are implicitly assumed non-degenerate ($\mathbf{0} \ne \mathbf{1}$) so that their canonical prime-filter/ultrafilter spaces are nonempty.
- **Resolution**: The Lean formalization makes this standard non-degeneracy hypothesis explicit via `[Nontrivial B]` in `canonicalSuffFrame_nonempty` (Theorem 3.2(2)) and `canonicalDiversityFrame_isDiversityRel` (Theorem 3.4(2)), and via `[Nontrivial L]` in `canonicalFrame_isRoughRelationFrame`, `stoneRoughRelationHom`, and `stoneRoughRelationHom_injective` (Theorem 7.1(1),(3)), guaranteeing that `PrimeFilter` and the canonical identity set `idSet L` are nonempty.

## Source & Attribution

- **Title**: *Discrete dualities for some algebras from rough sets*
- **Author(s)**: Ivo Düntsch, Ewa Orłowska
- **Copyright**: Copyright © 2026 Ivo Düntsch, Ewa Orłowska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.05843 (`arXiv:2601.05843v1`); arXiv cs.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, intermediate lemmas, representation theorems, discrete dualities, and counterexamples in Sections 1–7 of `arXiv:2601.05843v1` are formalized without `sorry` and proved solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

### Paper Modules (`Papers.arxiv_2601_05843`)

- [`Papers/arxiv-2601.05843.lean`](Papers/arxiv_2601_05843/): Root umbrella module re-exporting all formalization components.
- [`ApproximationSpace.lean`](Papers/arxiv_2601_05843/ApproximationSpace.lean): Pawlak approximation spaces $\langle X, \theta \rangle$, lower and upper approximation operators $\underline{Y}_\theta$ and $\overline{Y}_\theta$, relational frame embeddings (`IsFrameEmbedding`), and the carrier $2^X_\theta$ of rough sets (`RoughSet`) with its equivalence-class separation characterization (`RoughSet.exists_set_iff`).
- [`MonadicAlgebra.lean`](Papers/arxiv_2601_05843/MonadicAlgebra.lean): Section 2 possibility and monadic algebras, Euclidean axiom **5**, adjunction, self-conjugacy, cylindric identity, canonical ultrafilter equivalence relations, complex monadic algebras, and discrete duality between monadic algebras and approximation spaces.
- [`SufficiencyDiversity.lean`](Papers/arxiv_2601_05843/SufficiencyDiversity.lean): Section 3 relational sufficiency operators $\llbracket R \rrbracket(Y)$, complement duality with possibility operators, co-transitivity and diversity relations ($X^2 \setminus \theta$), diversity algebras, and discrete dualities for sufficiency and diversity frames.
- [`RoughStoneDeMorgan.lean`](Papers/arxiv_2601_05843/RoughStoneDeMorgan.lean): Sections 4–6 bounded distributive lattice structure on $2^X_\theta$, discrete duality for bounded distributive lattices, full regular double Stone algebra $\mathcal{P}_\theta(X)$, Comer's representation theorem for algebras of rough sets, Varlet's prime-filter chain characterization, discrete duality for regular double Stone algebras and RDSA posets, and De Morgan algebras of rough sets with discrete duality.
- [`RoughRelationAlgebra.lean`](Papers/arxiv_2601_05843/RoughRelationAlgebra.lean): Section 7 product approximation spaces $\langle X^2, \theta^2 \rangle$, rough relations $\mathrm{Rel}_\theta(X)$, full rough relation algebras $\mathcal{P}_{\theta^2}(X)$ over non-singleton equivalence classes, abstract rough relation algebras (`R2A_0`–`R2A_8`), rough relation frames (`R2FA_0`–`R2FA_{11}` with converse symmetry), and the four-part discrete duality theorem.
- [`ErrataCounterexamples.lean`](Papers/arxiv_2601_05843/ErrataCounterexamples.lean): Compiling Lean 4 counterexamples verifying the compiled-source statement discrepancies documented in `## Formalization Notes`.

### Reusable Library Modules (`PaperLib`)

- [`Papers/arxiv_2601_05843/Prerequisites/Logic/NonClassical/SufficiencyAlgebra.lean`](Papers/arxiv_2601_05843/Prerequisites/Logic/NonClassical/SufficiencyAlgebra.lean): Sufficiency algebras, diversity algebras, Boolean complement duality, and discrete Kripke-frame duality.
- [`Papers/arxiv_2601_05843/Prerequisites/Logic/NonClassical/DeMorganDuality.lean`](Papers/arxiv_2601_05843/Prerequisites/Logic/NonClassical/DeMorganDuality.lean): De Morgan frames, bundled De Morgan homomorphisms/isomorphisms, complex upper-set algebras, canonical prime-filter frames, and discrete Stone-type duality.
- [`PaperLib/Order/Lattice/DoubleStoneAlgebra.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Lattice/DoubleStoneAlgebra.lean): Double Stone algebras, equational calculus, morphisms, and Varlet's regularity characterization.
- [`PaperLib/Order/Lattice/DoubleStoneDuality.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Lattice/DoubleStoneDuality.lean): Extremal prime filters, RDSA posets, Varlet's prime-filter chain theorem, and discrete duality for regular double Stone algebras.
