# The Theory behind UMAP? (`arXiv:2603.03375v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, equivalences, Kan-extension
adjunctions, and explicit metric quotient formulas in David Wegmann, *"The Theory behind UMAP?"*
(`arXiv:2603.03375v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry` declarations and zero external `megatheorem` axioms.

## Source & Attribution

- **Title**: *The Theory behind UMAP?*
- **Author(s)**: David Wegmann
- **Copyright**: Copyright © 2026 David Wegmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.03375 (`arXiv:2603.03375v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized arXiv version**: `arXiv:2603.03375v1` (`Masterarbeit.tex` and its `\input` chapters
  `sections/{Introduction,Preliminaries,ValuedSets,EPMetAndMetRe,Discussion,CatTable}.tex`).
- **Discussion & informal commentary (`sections/Discussion.tex`)**: All mathematical definitions,
  examples, remarks, and claims in Section 5 (`WeightedGraph`, `Rem:Graph`, `Def:Conorm`,
  `Examples:Conorm`, `Def:FuzzySetUnion`, `Def:GraphUnion`, the local rescaled star extended
  pseudometric $d_i$, and `Claim:Graph` identifying the local star graph $G_i$ with the 1-skeleton
  of $\mathrm{Fin}(\mathrm{CSing}_{-\log})(X, d_i)$) are formalized in `UMAPDiscussion.lean`. As the
  source paper itself emphasizes in Section 5.4 (`sections/Discussion.tex:131–168`), McInnes et al.'s
  broader heuristic motivations regarding manifold uniformization (`Claim:Rescaling`), probabilistic
  edge-existence semantics, and stochastic gradient descent convergence are informal commentary with
  no formal theorem statements in `arXiv:2603.03375v1`.
- **Statement discrepancies**: Fourteen minor typographical or proof-level discrepancies in the
  compiled LaTeX source (including contravariant indexing in `Lem:CoequalizerFormula`, adjunction
  direction in `Def:TopRe`, products vs. coproducts in `Rem:MorphismOfLocales`, top-preservation
  of constant locale maps in `Example:MorphismsOfLocales`, norm monotonicity in `Prop:CMetRe`,
  Lipschitz infimum attainment when $d_M = \infty$ in `Def:Lipschitz`, strict vs. non-strict
  endpoint bounds at $l_Y$ in `Thm:FinEquivCM`, and the star-metric triangle inequality in
  `Claim:Graph`) are documented with formal counterexamples and companion repairs in
  [Formalization Notes](#formalization-notes) and `ErrataWitnesses.lean`.

## Module Structure

All paper declarations reside inside `namespace Papers.arxiv_2603_03375` and are re-exported by
`Papers/arxiv_2603_03375.lean`. General paper-independent category and colimit infrastructure for
extended pseudometric spaces lives in
`PaperLib/Topology/EMetricSpace/ExtendedPseudometricCat.lean`, and triangular conorms reuse
`PaperLib/Order/Lattice/{TriangularNorm,TriangularNormDuality}.lean`.

| File | Source Sections | Key Formalized Results |
| :--- | :--- | :--- |
| `CategoricalKan.lean` | Sections 2.1–2.3 | Restricted currying (`Lem:Curry`), colimit creation in full subcategories (`Lem:ColimitSubcat`), comma projections (`Def:Comma`), pointwise left Kan extension colimit and coequalizer formulas (`Thm:ColimitFormula`, `Cor:ColimitFormula`, `Lem:CoequalizerFormula`), and Yoneda subcategory Kan-extension adjunctions (`Prop:KanExtYoneda`, `Prop:KanExtYonedaSubcat`). |
| `SimplicialGeometry.lean` | Sections 2.4–2.5 | Simplex category epi-mono factorisation (`prop:factorisation-simplex`), simplicial and cosimplicial identities (`Rem:SimpCoSimpRelations`), topological standard simplices (`Def:TopSimplex`), and geometric realization coequalizer isomorphism (`Def:TopRe`, `Lem:GeomCoeq`). |
| `LocalesAndSheaves.lean` | Sections 2.6–2.7 | Frame/locale examples (`Example:Locales`), categorical characterization of locale morphisms (`Rem:MorphismOfLocales`), $-\log$ and $\exp(-\cdot)$ locale isomorphisms (`negLogDualLocaleIso`), totally connected locales (`IsTotallyConnected`), Barr's sheaves on locales (`Def:SheavesOnLocales`), bottomless sheaf equivalence (`Lem:ExtendToSheaf`, `Cor:EquivSheafStSheaf`), and `sheafFunctor : Locale ⥤ Cat` (`Def:SheafFunctor`, `Cor:SheafIso`). |
| `ValuedSets.lean` | Sections 3.1–3.2 | Classical $\mathcal{L}$-valued, fuzzy, and normed sets (`CValCat`, `CFuzCat`, `CNSetCat`, `Cor:ClassicalFuzzyNormIso`), sheaf-valued sets (`ValCat`, `FuzCat`, `NSetCat`), Barr's functor $M$ (`Def:M`), exact levels and true-level lifting (`Def:^=`, `Def:mu`, `Def:C`), and the equivalence $\mathbf{CVal}(\mathcal{L}) \simeq \mathbf{Val}(\mathcal{L})$ (`Thm:EquivCM`, `Cor:FuzzyNormIso`). |
| `SimplicialValuedSets.lean` | Section 3.3 | Simplicial classical and sheaf-valued sets (`SimpCValCat`, `USValCat`, `USValNoBotCat`), equivalence $\mathbf{CVal}(\mathcal{L})^{\Delta^{\mathrm{op}}} \simeq \mathbf{SVal}(\mathcal{L})$ (`Thm:EquivCValSVal`), valued Yoneda embedding (`Lem:ValYonedaEmb`), and simplicial Kan-extension adjunction (`Cor:SimplicialKanExt`). |
| `MetricRealization.lean` | Sections 4.1–4.2 | Coproducts, $\sim$-path quotients, coequalizers, and cocompleteness of $\mathbf{EPMet}$ (`Lem:EPMetQuot`, `Lem:EPMetCoeq`), scaled $\ell_1$ metric simplices (`Def:PseudoMetricSimplicies`), failure of $\ell_p$ degeneracies for $p > 1$ (`Rem:L1`), non-expansiveness of face/degeneracy maps (`Lem:FaceDegNonExpansive`), `metricSimplexFunctor` (`Def:T`, `Lemma:TProperties`), `metricRealizationAdj` (`Def:MetRe`), and explicit quotient formula (`Prop:MetRe`). |
| `ClassicalRealization.lean` | Sections 4.3–4.4 | Classical metric realization quotient formula (`Prop:CMetRe`), best Lipschitz constants and classical singular nerve isomorphism (`Def:Lipschitz`, `Prop:CSing`), classical Yoneda embedding (`Prop:ClassicalYoneda`), Spivak's realization $\mathrm{MetRe}_{-\log}$ (`Def:MetReSpivak`), and comparison with normed realization (`Lem:SpivakRelationship`). |
| `FiniteFuzzySets.lean` | Section 4.5 (Part 1) | Finite extended pseudometric spaces (`Def:FinEpMet`, `Rem:FinEPMetCocompleteness`), finite fuzzy and simplicial fuzzy sets (`Def:FinSFuz`), minimal non-empty level $l_X$ and stabilization (`Def:FinSFuzBounds`, `Lem:FinSFuzIso`), finite classical equivalence $\mathbf{FinCFuz} \simeq \mathbf{FinFuz}$ (`Thm:FinEquivCM`), and simplicial restriction (`Cor:RestrictedEquiv`). |
| `FiniteRealization.lean` | Section 4.5 (Part 2) | Finite metric simplices `FinMetricSimplex` (`Def:FiniteMetricSimplices`), functor $F : \Delta \times (0, 1] \to \mathbf{FinEPMet}$ (`Def:F`), finiteness of the realization quotient via $l_{S_0}$, creation of pointwise Kan-extension colimits in $\mathbf{FinEPMet}$, `finMetricRealizationAdj`, and `finMetricRealizationNatIsoQuotient` (`Def:FinMetRe`). |
| `FiniteClassicalRealization.lean` | Section 4.5 (Part 3) | Finite classical realization $\mathrm{Fin}(\mathrm{CMetRe}_{-\log})$ and explicit finite quotient isomorphism (`EPMetAndMetRe.tex:936–946`), finite classical singular nerve $\mathrm{Fin}(\mathrm{CSing}_{-\log})$ with membership $\exp(-\|\sigma\|)$ (`Prop:CSing`, `EPMetAndMetRe.tex:948–971`), and 1-skeleton finite-distance bijection (`Rem:OneSkeleton`). |
| `UMAPDiscussion.lean` | Section 5 | Undirected $W$-weighted graphs and fuzzy-set view (`Rem:Graph`), $T$-conorm characterization and Gödel/probabilistic examples (`Def:Conorm`, `Examples:Conorm`), binary fuzzy and graph unions (`Def:FuzzySetUnion`, `Def:GraphUnion`), UMAP local star extended pseudometric $d_i$, and `finClassicalSingularNerve` 1-skeleton correspondence (`Claim:Graph`). |
| `ErrataWitnesses.lean` | Sections 2–5 | Compiling counterexamples and companion repair lemmas for all fourteen items in [Formalization Notes](#formalization-notes). |

## Formalization Notes

This document records fourteen minor typographical or proof-level discrepancies encountered while
formalizing the compiled LaTeX source of David Wegmann, *"The Theory behind UMAP?"*
(`arXiv:2603.03375v1`, 2026), together with the corresponding Lean 4 statements and formal
counterexample witnesses in `Papers/arxiv_2603_03375/ErrataWitnesses.lean`.

---

### 1. Contravariant Indexing in `Lem:CoequalizerFormula` (`sections/Preliminaries.tex:145–171`)

- **Source (`arXiv:2603.03375v1`, `sections/Preliminaries.tex:145–171`)**:
  For a contravariant functor $D : \mathcal{C}^{\mathrm{op}} \to \mathbf{Set}$ and a covariant
  functor $F : \mathcal{C} \to \mathcal{E}$, the displayed coequalizer formula indexes the left
  coproduct by $(f : C \to C',\, s \in D(C))$ with summand $F(C')$ and writes the parallel pair via
  $\phi \circ \iota_{f,s} = \iota_{C', D(f)(s)} \circ F(f)$ and $\psi \circ \iota_{f,s} = \iota_{C,s}$
  (and in the proof at `sections/Preliminaries.tex:157` writes $\iota_{F(f)(s)}$ instead of
  $\iota_{D(f)(s)}$). Because $D$ is contravariant, a morphism $f : C \to C'$ induces
  $D(f) : D(C') \to D(C)$ rather than $D(C) \to D(C')$, and $F(f) : F(C) \to F(C')$ has domain
  $F(C)$ rather than $F(C')$.
- **Lean 4 Counterexample & Repair**:
  - Counterexample (`erratum1_coequalizer_contravariance`, `coequalizerContraPresheaf`): on the
    two-object poset category $\mathrm{Fin}\,2$ with $0 \to 1$ and presheaf $D(0) = \{\star\}$,
    $D(1) = \emptyset$, the type $D(0) \to D(1)$ is empty (`IsEmpty`), so no covariant map $D(f)$
    exists in that direction.
  - Repaired formulation (`CoeqDomIdx`, `colimitCostructuredArrowYonedaIsoCoequalizer`, and
    `pointwiseLeftKanExtension_map_coeq_comm` in `CategoricalKan.lean`, plus
    `erratum1_repaired_coequalizer_index`): indexing the left coproduct by
    $(f : C \to C',\, s \in D(C'))$ with summand $F(C)$ and parallel maps $\iota_{C', s} \circ F(f)$
    and $\iota_{C, D(f)(s)}$ matches the coend derivation in the paper's proof and its downstream
    applications in `Lem:GeomCoeq` and `Prop:MetRe`.

---

### 2. Constant Maps Between Closed-Interval Locales (`sections/Preliminaries.tex:543`)

- **Source (`arXiv:2603.03375v1`, `sections/Preliminaries.tex:543`)**:
  The first bullet of `Example:MorphismsOfLocales` states that the constant map
  $([c, d], \le) \to ([a, b], \le)$, $x \mapsto a$, defines a morphism of locales (i.e., its inverse
  image preserves finite meets, including the empty meet $\top$, and arbitrary joins). When $a < b$,
  this map sends $\top = d$ to $a < b = \top$, so it does not preserve the top element.
- **Lean 4 Counterexample & Repair**:
  - Counterexample (`constIccLeft_counterexample_unitInterval` in `LocalesAndSheaves.lean`,
    `erratum2_constIccLeft_not_frameHom`): on $[0, 1] \to [0, 1]$, $x \mapsto 0$ does not preserve
    $\top$ (`¬ IsFrameHom`).
  - Repaired characterization (`constIccLeft_map_top_iff` and `constIccLeft_isFrameHom_iff` in
    `LocalesAndSheaves.lean`, `erratum2_constIccLeft_isFrameHom_iff`): when $c \le d$ and $a \le b$,
    the constant map $x \mapsto a$ is a frame homomorphism if and only if $a = b$.

---

### 3. Inequality Direction in the Proof of `Rem:L1` (`sections/EPMetAndMetRe.tex:333–340`)

- **Source (`arXiv:2603.03375v1`, `sections/EPMetAndMetRe.tex:333–340`)**:
  The statement of `Rem:L1` — that for every $p \in (1, \infty)$ the degeneracy map $s^n_i$ fails to
  be non-expansive with respect to the $\ell_p$ metric on simplices — holds as stated. In the inline
  calculation, the proof evaluates the norm of a single vector $x = \frac{1}{2} e_i + \frac{1}{2} e_{i+1}$
  and writes $2^{(1/p) - 1} > 1$ for $p > 1$, whereas $\frac{1}{p} - 1 < 0$ implies $2^{(1/p) - 1} < 1$.
- **Lean 4 Counterexample & Repair**:
  - Counterexample (`rpow_two_one_sub_lt_one` in `MetricRealization.lean`,
    `erratum3_rpow_two_one_sub_lt_one`): for all $p > 1$, $2^{(1/p) - 1} < 1$.
  - Repaired proof (`topDegeneracyMap_exists_edist_lt_lp`, `topDegeneracyMap_not_nonExpansive_lp`
    in `MetricRealization.lean`, `erratum3_remL1_statement_repaired`): evaluating the $\ell_p$
    distance on the two-point pair $(\frac{1}{2} e_0 + \frac{1}{2} e_1,\, e_2)$ yields
    $\|s^1_0(x) - s^1_0(y)\|_p = 2^{1/p} > (2^{1-p} + 1)^{1/p} = \|x - y\|_p$, establishing the
    remark's conclusion for all $p \in (1, \infty)$.

---

### 4. Distance-Preservation Wording in the Proof of `Lem:FaceDegNonExpansive` (`sections/EPMetAndMetRe.tex:358–364`)

- **Source (`arXiv:2603.03375v1`, `sections/EPMetAndMetRe.tex:358–364`)**:
  The lemma statement correctly asserts that both face maps $f^n_i$ and degeneracy maps $s^n_i$ are
  non-expansive on $\Delta^{n, a}$. In the proof, lines 358–364 check $\|s^n_i(x)\|_1 = \|x\|_1$ on
  nonnegative simplex coordinates and conclude that $s^n_i$ is distance-preserving; however,
  coordinate differences $x - y$ have mixed signs, so $\ell_1$-norm preservation on $\Delta^n$ gives
   the triangle-inequality bound $\|s^n_i(x) - s^n_i(y)\|_1 \le \|x - y\|_1$ rather than equality.
- **Lean 4 Counterexample & Repair**:
  - Counterexample (`not_isometry_metricDegeneracyMap` in `MetricRealization.lean`,
    `erratum4_not_isometry_metricDegeneracyMap`, `erratum4_degeneracy_collapses_vertices`): for
    $s^0_0 : \Delta^{1, 1} \to \Delta^{0, 1}$, the vertices $e_0, e_1$ satisfy $d_1(e_0, e_1) = 2$
    while $d_1(s^0_0(e_0), s^0_0(e_1)) = 0$.
  - Repaired proof (`lipschitzWith_metricDegeneracyMap` in `MetricRealization.lean`,
    `erratum4_degeneracy_nonexpansive_repair`): proves `LipschitzWith 1` directly via the absolute
    value triangle inequality on merged coordinates, establishing `Lem:FaceDegNonExpansive` as stated.

---

### 5. Unattained Infima in Locale Covers in `Lemma:TProperties` (`sections/EPMetAndMetRe.tex:397–398, 865`)

- **Source (`arXiv:2603.03375v1`, `sections/EPMetAndMetRe.tex:397–398` and `:865`)**:
  The statements of `Lemma:TProperties` and `Def:FinMetRe` hold without change. In the proof that a
  compatible family over a cover $(a_i)_{i \in I}$ of $a$ in $([0, \infty), \ge)$ (i.e.,
  $a = \inf_{i \in I} a_i$) glues to a non-expansive map on $\Delta^{n, a}$, line 397 writes that
  $a = \inf_{i \in I} a_i$ implies $a = a_i$ for some $i \in I$ (and similarly for $(0, 1]$ covers
  at line 865). Infinite covers need not attain their infimum or supremum.
- **Lean 4 Counterexample & Repair**:
  - Counterexample (`erratum5_inf_cover_unattained`, `erratum5_unitInterval_localeCover_unattained`):
    in $\mathbb{R}_{\ge 0}$, $\inf_{k \in \mathbb{N}} \frac{1}{k + 1} = 0$ while
    $\frac{1}{k + 1} \neq 0$ for all $k \in \mathbb{N}$ (and dually $\sup_{k \in \mathbb{N}} (1 - \frac{1}{k + 2}) = 1$
    in $[0, 1]$ without attainment).
  - Repaired proof (`metricSimplexFunctor_hasUniqueCoverGluing` in `MetricRealization.lean` and
    `finMetricSimplexFunctor_hasUniqueCoverGluing` in `FiniteRealization.lean`): uses `le_iInf` over
    all $i \in I$ directly from $d_M(g(x), g(y)) \le a_i \cdot d_1(x, y)$ without assuming attainment.

---

### 6. Best Lipschitz Constant Attainment in the Proof of `Prop:CSing` (`sections/EPMetAndMetRe.tex:606–607`)

- **Source (`arXiv:2603.03375v1`, `sections/EPMetAndMetRe.tex:606–607`)**:
  The statement of `Prop:CSing` holds for arbitrary extended pseudometric spaces $M$. In the inline
  explanation on lines 606–607, the text remarks that having best Lipschitz constant $1$ means there
  exist points $x, y$ with $d_M(\sigma(x), \sigma(y)) = d_1^{n, a}(x, y)$ (with $d_M \neq 0$). On
  infinite domains, an infimum of valid Lipschitz constants can equal $1$ asymptotically without any
  distinct pair achieving equality.
- **Lean 4 Counterexample & Repair**:
  - Counterexample (`erratum6_bestLipConst_unattained`, `unattainedLipFun`): for
    $f : [0, 1] \to \mathbb{R}$, $f(x) = x - \frac{1}{2} x^2$, the best Lipschitz constant is
    `bestLipConst (Set.Icc 0 1) ℝ f = 1`, yet $|f(x) - f(y)| = |x - y| \cdot (1 - \frac{x + y}{2}) < |x - y|$
    for all $x \neq y$ in $[0, 1]$.
  - Repaired proof (`exactLevel_singularNerve_iff`, `csingObjIso` in `ClassicalRealization.lean`):
    characterizes exact-level membership directly via `bestLipConst` (`sInf` of Lipschitz constants)
    without assuming pairwise attainment.

---

### 7. Endpoint Inclusion at $l_Y$ in the Proof of `Thm:FinEquivCM` (`sections/EPMetAndMetRe.tex:904–906`)

- **Source (`arXiv:2603.03375v1`, `sections/EPMetAndMetRe.tex:904–906`)**:
  The theorem statement `Thm:FinEquivCM` ($\mathbf{FinCFuz} \simeq \mathbf{FinFuz}$) holds as
  stated. In the proof, lines 904–906 write $Y^{= a} = \emptyset$ for all $a \le l_Y$ and restrict
  the coproduct $\coprod_{a \in (0, 1]} Y^{= a}$ to $a \in (l_Y, 1]$. For a nonempty finite fuzzy
  set $Y$, elements of minimal membership strength reside strictly in $Y^{= l_Y}$, so $Y^{= a} = \emptyset$
  holds for strict inequality $a < l_Y$ and the restricted coproduct ranges over $[l_Y, 1]$.
- **Lean 4 Counterexample & Repair**:
  - Counterexample (`erratum7_finFuzzyMinLevel_exactLevel_nonempty`,
    `erratum7_finFuz_exactLevel_minLevel_nonempty`): for every finite classical fuzzy set $X$ with
    nonempty carrier and $Y = \mathrm{Fin}(M)(X)$, the exact level $Y^{= l_Y}$ is `Nonempty`.
  - Repaired proof (`isEmpty_exactLevel_of_lt_finFuzzyMinLevel`, `finCValCarrierEquivUpperLevels`,
    `finCValEquivMinLevel` in `FiniteFuzzySets.lean`, `erratum7_repair_strictly_below_empty`): proves
    $Y^{= a} = \emptyset$ for $a < l_Y$ and establishes the bijection $C(Y) \simeq \coprod_{a \in [l_Y, 1]} Y^{= a} \simeq Y^{\ge l_Y}$.

---

### 8. Identity Element Remark for Binary Fuzzy Set Union (`sections/Discussion.tex:69–75`)

- **Source (`arXiv:2603.03375v1`, `sections/Discussion.tex:69–75`)**:
  Following `Def:FuzzySetUnion` — which defines $(A, \mu_1) \cup_c (A, \mu_2)$ on classical fuzzy
  sets with identical underlying set $A$ and $(0, 1]$-valued membership maps — the unlabelled remark
  lists $A \cup_c \emptyset = A$ alongside commutativity and associativity. Because membership
  strengths in `CFuzCat` take values in $(0, 1]$ (`NonBot unitInterval`) rather than $[0, 1]$,
  $0$ is excluded from the codomain of $\mu$, so on a nonempty underlying set $A$ no classical fuzzy
  set on $A$ can act as a universal neutral element for $\cup_c$.
- **Lean 4 Counterexample & Repair**:
  - Counterexample (`erratum8_no_empty_fuzzySet_identity`, `erratum8_snorm_no_universal_identity`):
    for every triangular conorm $c$ and every nonempty carrier $X$, no $(0, 1]$-valued fuzzy set $E$
    on $X$ satisfies $A \cup_c E = A$ for all $(0, 1]$-valued fuzzy sets $A$ on $X$ (and for the
    probabilistic conorm $P(x, y) = x + y - x y$, $P(\mu_A(x), \mu_E(x)) > \mu_A(x)$ whenever
    $\mu_A(x) < 1$).
  - Companion note (`erratum8_unitInterval_zero_identity_repair`): when membership values are allowed
    in $[0, 1]$, the constant-$0$ function satisfies $c(\mu(x), 0) = \mu(x)$ by the conorm boundary
    condition; on `CFuzCat`, symmetry and associativity hold unconditionally (`fuzzySetUnionSame_comm`,
    `fuzzySetUnionSame_assoc`).

---

### 9. Sign of $\rho$ in UMAP Step 1 Edge Weight (`sections/Discussion.tex:106` vs `:145`)

- **Source (`arXiv:2603.03375v1`, `sections/Discussion.tex:106` and `:145`)**:
  In Section 5.3 Step 1 (`sections/Discussion.tex:106`), the local edge weight is printed without
  parentheses as $\exp(-d_{\mathcal{M}}(x_i, x_j) - \rho)$, whereas Section 5.4 Claim 2
  (`sections/Discussion.tex:145–151`, citing McInnes et al. Algorithm 2 / Definition 9) defines the
  local metric $d_i(x_j, x_k) = d_{\mathcal{M}}(x_j, x_k) - \rho$ so that
  $\exp(-d_i(x_i, x_j)) = \exp(-(d_{\mathcal{M}}(x_i, x_j) - \rho)) \in (0, 1]$ (giving weight $1$
  at the nearest neighbor $d_{\mathcal{M}}(x_i, x_j) = \rho$).
- **Lean 4 Counterexample & Repair**:
  - Counterexample (`erratum9_umap_step1_weight_sign`, `erratum9_umap_nearest_neighbor_weight`):
    for every $\rho > 0$ and $d \in \mathbb{R}$, $\exp(-d - \rho) < \exp(-(d - \rho))$, and at the
    nearest neighbor $d = \rho$, $\exp(-\rho - \rho) = e^{-2\rho} < 1 = \exp(-(\rho - \rho))$.
  - Repaired formulation (`umapLocalStarGraph`, `umapLocalEPMet` in `UMAPDiscussion.lean`): uses the
    parenthesized exponent $\exp(-(d_{\mathcal{M}}(x_i, x_j) - \rho))$, matching $\exp(-d_i(x_i, x_j))$
    in `Claim:Graph`.

---

### 10. Triangle Inequality of the Local Star Distance $d_i$ (`sections/Discussion.tex:142–148`)

- **Source (`arXiv:2603.03375v1`, `sections/Discussion.tex:142–148`)**:
  In Section 5.4 Claim 2, the local distance $d_i : X \times X \to [0, \infty]$ around $x_i$ (adapted
  from McInnes et al. Definition 9, which drops the triangle inequality from extended pseudometrics)
  is called an extended pseudometric and written piecewise as $d_{\mathcal{M}}(x_j, x_k) - \rho$ if
  $i = j$ or $i = k$ (with $0$ on the diagonal) and $\infty$ otherwise. Under Section 4.1's standing
  definition of extended pseudometric spaces (`sections/EPMetAndMetRe.tex:26–32`, axiom `(M3)`),
  whenever $|X| \ge 3$ and $j, l \neq i$ are distinct non-center points,
  $d_i(x_j, x_i) + d_i(x_i, x_l) < \infty = d_i(x_j, x_l)$, so the off-star $\infty$ assignment does
  not satisfy `(M3)`.
- **Lean 4 Counterexample & Repair**:
  - Counterexample (`umapLocalEDist_not_triangle_of_three_le` in `UMAPDiscussion.lean`,
    `erratum10_umapLocalEDist_not_triangle`): for every $N \ge 3$, there exist distinct $j, l \neq i$
    such that `umapLocalEDist d i ρ j i + umapLocalEDist d i ρ i l < umapLocalEDist d i ρ j l`
    (whereas for $N \le 2$, `(M3)` holds via `umapLocalEDist_triangle_of_le_two`).
  - Repaired formulation (`umapLocalStarEDist`, `umapLocalEPMet`, `edist_le_umapLocalStarEDist`,
    `umapLocal_claimGraph_edge`, `umapLocal_claimGraph_finCSing_starEdge`,
    `umapLocal_offStar_in_finCSing_vs_rawStarEdges` in `UMAPDiscussion.lean`,
    `erratum10_umapLocalStarEDist_repair`): formalizes both the raw piecewise function
    `umapLocalEDist` (whose finite-distance off-diagonal pairs coincide with the star-graph edges of
    $G_i$) and its universal shortest-path extended-pseudometric closure `umapLocalStarEDist` (the
    largest `PseudoEMetricSpace` bounded above by `umapLocalEDist`), which agrees identically with
    `umapLocalEDist` on all center-incident pairs $(x_i, x_j)$ and yields the exact edge weights
    $\exp(-(d_{\mathcal{M}}(x_i, x_j) - \rho))$ in $\mathrm{Fin}(\mathrm{CSing}_{-\log})(X, d_i^\star)_1$,
    while also making off-star pairs $(x_j, x_l)$ ($j \neq l$, $j, l \neq i$) finite-distance
    1-simplices of strength $\exp(-((d_{\mathcal{M}}(x_i, x_j) - \rho) + (d_{\mathcal{M}}(x_i, x_l) - \rho)))$
    for $N \ge 3$.

---

### 11. Products vs. Coproducts in `Rem:MorphismOfLocales` (`sections/Preliminaries.tex:537–539`)

- **Source (`arXiv:2603.03375v1`, `sections/Preliminaries.tex:537–539`)**:
  Immediately following the definition of a morphism of locales $\mathcal{L} \to \mathcal{L}'$ as a
  monotone map $f : \mathcal{L}' \to \mathcal{L}$ preserving finite meets and arbitrary joins,
  `Rem:MorphismOfLocales` writes: *"Equivalently, a morphism of locales is a functor that preserves
  finite coproducts and arbitrary products. In that case, the functor axioms correspond to
  monotonicity."* In the poset category $(\mathcal{L}, \le)$ (`sections/Preliminaries.tex:491, 493`),
  however, meets ($\wedge$) are categorical **products** and joins ($\vee$) are categorical
  **coproducts**, so a covariant inverse-image functor $\mathcal{L}' \to \mathcal{L}$ preserves
  finite **products** and arbitrary **coproducts** rather than finite coproducts and arbitrary
  products.
- **Lean 4 Counterexample & Repair**:
  - Counterexample (`zeroPointOpensLocaleHom`, `erratum11_localeHom_not_preservesProducts`): the
    locale morphism $\mathcal{O}(\{\star\}) \to \mathcal{O}(\mathbb{R})$ induced by the continuous
    point inclusion $\star \mapsto 0 \in \mathbb{R}$ sends each interval
    $U_n = (-\frac{1}{n + 1}, \frac{1}{n + 1})$ to $\top$, whereas the countable product (frame
    meet) in $\mathcal{O}(\mathbb{R})$ is $\mathrm{int}\bigl(\bigcap_{n \in \mathbb{N}} U_n\bigr) = \mathrm{int}(\{0\}) = \bot$,
    so `¬ PreservesLimitsOfShape (Discrete ℕ) (localeHomFunctor zeroPointOpensLocaleHom)`.
  - Repaired characterization (`posetFunctorEquivOrderHom`, `monotone_iff_exists_functor`,
    `localeHom_iff_preservesFiniteProducts_and_coproducts` in `LocalesAndSheaves.lean`,
    `erratum11_localeHom_repaired_iff`): proves both that functoriality on posets is equivalent to
    monotonicity and that a functor $F : \mathcal{L}' \to \mathcal{L}$ arises from a morphism of
    locales if and only if $F$ preserves finite products and arbitrary small coproducts.

---

### 12. Adjunction Direction of Singular Nerve (`sections/Preliminaries.tex:458`, `sections/EPMetAndMetRe.tex:412, 566`)

- **Source (`arXiv:2603.03375v1`, `sections/Preliminaries.tex:458`; also `sections/EPMetAndMetRe.tex:412, 566`)**:
  In `Def:TopRe`, after defining geometric realization as the left Kan extension
  $\mathrm{TopRe} := \mathrm{Lan}_y G : \mathbf{Set}^{\Delta^{\mathrm{op}}} \to \mathbf{Top}$, the
  text writes: *"Its left adjoint is called the singular nerve $\mathrm{Sing} = \mathrm{Hom}_{\mathbf{Top}}(G(-), -)$."*
  The same phrasing (*"Its left adjoint is called the singular nerve"*) recurs in `Def:MetRe`
  (`sections/EPMetAndMetRe.tex:412`) and in the prose introducing `Prop:CSing`
  (`sections/EPMetAndMetRe.tex:566`), whereas `Prop:CSing` itself (`sections/EPMetAndMetRe.tex:583`)
  correctly states that $\mathrm{CSing}$ is the **right** adjoint to $\mathrm{CMetRe}$. By
  `Prop:KanExtYonedaSubcat`, $\mathrm{TopRe} = \mathrm{Lan}_y G$ is the **left** adjoint and
  $\mathrm{Sing} = \mathrm{Hom}_{\mathbf{Top}}(G(-), -)$ is its **right** adjoint
  ($\mathrm{TopRe} \dashv \mathrm{Sing}$, not $\mathrm{Sing} \dashv \mathrm{TopRe}$).
- **Lean 4 Counterexample & Repair**:
  - Counterexample (`erratum12_sing_not_leftAdjoint`): for $X = \mathrm{TopCat.of}\,\{\star\}$ and
    $Y = \Delta[1]$, $\mathrm{Sing}(X)$ has a single simplex in each dimension so
    $\mathrm{Hom}_{\mathbf{sSet}}(\mathrm{Sing}(X), \Delta[1])$ injects into $\Delta[1]_0$ and is
    `Finite`, whereas $\mathrm{Hom}_{\mathbf{Top}}(\{\star\}, |\Delta[1]|)$ contains the infinite
    family $[\iota_{1, \mathrm{id}}(1 - \frac{1}{k + 2}, \frac{1}{k + 2})]_{k \in \mathbb{N}}$,
    refuting `Nonempty (TopCat.toSSet.{0} ⊣ SSet.toTop.{0})`.
  - Repaired formulation (`geomRealizationAdjSing` in `SimplicialGeometry.lean`,
    `erratum12_geomRealizationAdjSing`): establishes the standard adjunction
    $\mathrm{TopRe} \dashv \mathrm{Sing}$ (`SSet.toTop ⊣ TopCat.toSSet`), matching `metricRealizationAdj`
    (`MetRe ⊣ Sing`) and `classicalMetricRealizationAdj` (`CMetRe ⊣ CSing`).

---

### 13. Norm Inequality Direction in the Proof of `Prop:CMetRe` (`sections/EPMetAndMetRe.tex:530–532`)

- **Source (`arXiv:2603.03375v1`, `sections/EPMetAndMetRe.tex:530–532`)**:
  The statement of `Prop:CMetRe` holds as stated. In the proof, to show that
  $\psi(\iota_s(x)) = [\iota_{n, \|s\|, s}(x)]$ respects the generating relations
  $\iota_{S(f)(s)}(x) \sim_C \iota_s(G(f)(x))$ for $f : [m] \to [n]$ and $s \in S_n$, lines
  530–532 write
  $$\psi(\iota_{S(f)(s)}(x)) = [\iota_{m, \|S(f)(s)\|, S(f)(s)}(x)] \stackrel{(\sim)}{=} [\iota_{n, \|S(f)(s)\|, s}(T(f, \mathrm{id}_{\|S(f)(s)\|})(x))].$$
  However, a summand $\iota_{n, a, s}$ belongs to $\coprod_{s \in M(S_n)^{\le a}} \Delta^{n, a}$
  only when $\|s\|_{S_n} \le a$. For $a = \|S(f)(s)\|_{S_m}$, contravariant functoriality of the
  simplicial normed set $S$ gives $\|S(f)(s)\|_{S_m} \le \|s\|_{S_n}$ rather than
  $\|s\|_{S_n} \le \|S(f)(s)\|_{S_m}$, and strict inequality $\|S(f)(s)\|_{S_m} < \|s\|_{S_n}$
  can occur, in which case $\iota_{n, \|S(f)(s)\|, s}$ is not a valid index in the coproduct.
- **Lean 4 Counterexample & Repair**:
  - Counterexample (`strictNormDropSimpCNSet`, `erratum13_cmetRe_strict_norm_drop`): on the
    simplicial classical normed set assigning norm $0$ to constant maps $[n] \to \{0, 1\}$ and norm
    $1$ to non-constant maps, the non-constant $1$-simplex $s = (0, 1) : \mathrm{Fin}\,2 \to \mathrm{Fin}\,2$
    has norm $1$, whereas its face $S(\delta^0)(s)$ is a $0$-simplex and has norm $0 < 1$.
  - Repaired proof (`cmetRePsi`, `classicalMetricRealizationNatIsoQuotient` in
    `ClassicalRealization.lean`, `erratum13_cmetRe_repaired`): uses $\|S(f)(s)\| \le \|s\|$ to
    transport first along $(\mathrm{id}_{[m]}, * : \|s\| \ge \|S(f)(s)\|)$ from
    $[\iota_{m, \|S(f)(s)\|, S(f)(s)}(x)]$ to $[\iota_{m, \|s\|, S(f)(s)}(x)]$, and then along
    $(f, \mathrm{id}_{\|s\|})$ to $[\iota_{n, \|s\|, s}(G(f)(x))]$, establishing `Prop:CMetRe`.

---

### 14. Best Lipschitz Constant Attainment When $d_M = \infty$ (`sections/EPMetAndMetRe.tex:581`)

- **Source (`arXiv:2603.03375v1`, `sections/EPMetAndMetRe.tex:581`)**:
  Following `Def:Lipschitz`, the prose remarks: *"Also note that every Lipschitz continuous map has a best Lipschitz constant given by the infimum over all Lipschitz constants, which always exists in $[0, \infty)$ and is a Lipschitz constant itself."* On general extended pseudometric spaces where $d_M(x, y) = \infty$ is permitted, every $c > 0$ satisfies $c \cdot \infty = \infty \ge d_N(f(x), f(y))$, so the infimum of all Lipschitz constants can equal $0$ while $0 \cdot \infty = 0 < d_N(f(x), f(y))$ fails the Lipschitz inequality.
- **Lean 4 Counterexample & Repair**:
  - Counterexample (`TwoPtInf`, `TwoPtUnit`, `erratum14_bestLipConst_not_lipschitz_with_inf_edist`):
    for the identity map $f : \mathrm{TwoPtInf} \to \mathrm{TwoPtUnit}$ from the two-point space
    with off-diagonal distance $\infty$ to the two-point space with off-diagonal distance $1$, every
    $c > 0$ is a Lipschitz constant (witnessed by $c = 1$), so `bestLipConst TwoPtInf TwoPtUnit f = 0`,
    yet `0` is not a Lipschitz constant for $f$ since $1 \not\le 0 \cdot \infty = 0$.
  - Repaired lemma (`lipschitzWith_bestLipConst_of_ne_top` in `ClassicalRealization.lean`,
    `erratum14_lipschitzWith_bestLipConst_of_ne_top`): proves that `bestLipConst M N f` is a
    valid Lipschitz constant whenever the domain $M$ has finite extended distances
    ($\forall x, y \in M,\, d_M(x, y) \neq \infty$), which holds on every metric simplex
    $\Delta^{n, 1}$ in `Prop:CSing`.
