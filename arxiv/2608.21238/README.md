# $G_2$-Manifolds from 4d $\mathcal{N}=1$ Quivers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *$G_2$-Manifolds from 4d $\mathcal{N}=1$ Quivers* (`arXiv:2608.21238v1`) by
Andreas P. Braun, Oscar Lewis, Matteo Sacchi, and Sakura Schäfer-Nameki.

## Source & Attribution

- **Title**: *$G_2$-Manifolds from 4d $\mathcal{N}=1$ Quivers*
- **Author(s)**: Andreas P. Braun, Oscar Lewis, Matteo Sacchi, Sakura Schafer-Nameki
- **Copyright**: Copyright © 2026 Andreas P. Braun, Oscar Lewis, Matteo Sacchi, Sakura Schafer-Nameki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.21238 (`arXiv:2608.21238v1`); arXiv hep-th (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, and theorems in `Papers.arxiv_2608_21238` are verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or external
megatheorems.

As noted by the authors in Footnote 1 (`G2-SCFT.tex`, line 485), the "topological $G_2$-manifolds"
constructed in `arXiv:2608.21238v1` are 7-dimensional topological spaces fibered over $S^1$
described at the level of singularity structure, curve-volume trajectories, and $H_2(S, \mathbb{Z})$
monodromies, without constructing torsion-free $G_2$-holonomy metrics. The formalization covers the
algebraic, lattice-theoretic, elliptic-surface, topological mapping-torus, and 4d $\mathcal{N}=1$
quiver constructions and proofs across Sections 2–6 and Appendices A–C:

1. **Odd Unimodular $\mathrm{dP}_9$ Lattice and Root Sublattices (`Lattice.lean`)**:
   Constructs $I_{1,9}$ (`dp9Lattice : IntegralLattice (Fin 10 → ℚ)`), proves odd unimodularity,
   defines the ruling fiber $F$, section $\Sigma$, blowup classes $M_1, \dots, M_8$, canonical
   elliptic fiber $E$, zero section $\sigma_0 = M_1$, affine $E_8$ simple roots $\alpha_0, \dots,
   \alpha_8$, and box-graph roots $\beta_0, \dots, \beta_8$, and establishes canonical
   `TauCeti.IntegralLattice.Isometry` identifications of $\Lambda_{E_8}$, $\Lambda_{D_8}$,
   $\Lambda_{A_7}$, and $I_{1,9} \simeq \langle E, \sigma_0 \rangle \oplus (-E_8)$.
2. **$\mathfrak{so}(16)$ Weight Homomorphism and Prepotentials (`PrepotentialAndWeights.lean`)**:
   Constructs the $\mathrm{Spin}(16)$ weight lattice, the field-theory $E_8$ flux lattice, and the
   homomorphism $N : I_{1,9} \to \mathbb{Q}^8$ (`weightMap`), proving its surjectivity, kernel
   $\langle F, E \rangle_{\mathbb{Z}}$, anti-isometry on $E^\perp$, and bijection from
   $\Lambda_{E_8}$ onto the $E_8$ flux lattice, together with Kähler curve-volume identities and
   agreement of the geometric prepotential $-\frac{1}{6}\int J^3$ with the
   Intriligator–Morrison–Seiberg prepotential $\mathcal{F}_{\mathrm{IMS}}$ across chambers and
   domain-wall transformations.
3. **Domain-Wall Automorphisms, Weyl Reflections, and Eichler Monodromies (`Automorphisms.lean`, `Automorphisms/*.lean`)**:
   Defines the $128$-element subgroup $\mathcal{S} \subset (\mathrm{Fin}\ 8 \to \mathrm{ZMod}\ 2)$
   of even-weight binary octets, the S-duality involution $\mu_s$, and the commuting mixed-gluing
   involutions $\mu_{t,\mathbf{n}}$, classifies box-graph lifts, constructs root Weyl reflections
   $w_\alpha$ via `TauCeti.IntegralLattice.Isometry.ofCarrierEquiv`, compares
   $R_\pm \subset \Lambda_{E_8}$
   ($64$ roots) with $R_\pm^{\mathrm{aff}} \subset E^\perp$ ($128$ roots, bijective to $\mathcal{S}$)
   while proving $\langle R_+ \cup R_- \rangle_{\mathbb{Z}} = \Lambda_{E_8}$, proves the unique
   factorization $w_\alpha = \mu_{t,\mathbf{n}} \mu_s \mu_{t,\mathbf{n}}$, and realizes
   $\mathcal{M}[\mathcal{F}]$ via `TauCeti.IntegralLattice.eichlerTransvection`.
4. **$\mathrm{dP}_9$ Surfaces, Threefolds, and Mordell–Weil Groups (`SurfacesAndMordellWeil.lean`)**:
   Formalizes the rank-1 E-string Tate model (`estringTateCurve`), the bihomogeneous $(2, 2)$
   surfaces $S_0, S \subset (\mathbb{P}^1)^3$ and threefolds $X_{S_0}, X_S, \tilde{X}_S, X_S^f$,
   the Jacobian Weierstrass curve of $S$ (`surfaceSWeierstrass`) with $I_8 + 4 I_1$ discriminant
   and 2-torsion cubic factorization, the non-primitive embedding of the non-identity $I_8$ fiber
   sublattice $U \subset I_{1,9}$, and the Mordell–Weil sections, fiber translations, and Shioda
   projections on $S_0$ ($\mathrm{MW}(S_0) \simeq \Lambda_{E_8}$) and $S$ ($I_{1,9}/T \simeq
   \mathbb{Z} \times \mathbb{Z}_2$).
5. **Main Monodromy Theorem, Flavor Lattices, IR Duality, and KK Shifts (`MonodromyAndExamples.lean`)**:
   Proves Theorem 5.1 (`theorem_5_1_flux_monodromy`): injective group homomorphism
   $\mathcal{M}[\mathcal{F} + \mathcal{F}'] = \mathcal{M}[\mathcal{F}] \mathcal{M}[\mathcal{F}']$,
   explicit Eichler formula, generation by stacked $\mu_s$ and $\mu_{t,\mathbf{n}}$ walls via
   $R_+ \cup R_-$, invariant flavor sublattice $\mathcal{F}^\perp \cap \Lambda_{E_8}$, uniqueness
   via $N$, and infinite order of every non-zero flux monodromy. As singular-fibration
   automorphisms of $X_S^f$ are noted by the authors as mathematically undeveloped (Section 4,
   `G2-SCFT.tex:1420`) and Weyl reflections arise via moduli-space transport, Theorem 5.1's
   $\mathrm{Aut}(X_S^f)$ clause is formalized via membership in the induced lattice subgroup
   `geometricFluxAutomorphismSubgroup` $\le \mathrm{Isometry}(I_{1,9}, I_{1,9})$ generated by
   $\tau_{-\alpha_1} = \mathcal{M}[2\alpha_1] = (\mu_s \mu_{t,4})^2$ and $w_\beta$ for
   $(-2)$-roots $\beta \in (\Lambda_{D_8} \setminus \Lambda_{A_7}) \cap \Lambda_{E_8}$. Establishes
   canonical root-lattice isometries for the $n = 4, 3, 2, 1$ examples ($E_7$, $E_6 \oplus A_1$,
   $D_7$, $E_7$), geometric IR / Seiberg duality identities, and Appendix A KK-mode and fugacity
   shifts.
6. **Domain-Wall Trajectories and Mapping Tori (`VolumeAndMappingTorus.lean`)**:
   Constructs continuous piecewise-linear Kähler trajectories for $\mu_s^\varepsilon$ and
   $\mu_{t,\mathbf{n}}^\varepsilon$, topological and homological mapping tori (`TauCeti.MappingTorus`)
   over `UnitAddCircle` with $GL(10, \mathbb{Z})$ homotopy rigidity and circle-closing monodromy
   condition $\mathcal{M} = (\mu_1 \cdots \mu_k)^{-1}$.
7. **4d $\mathcal{N}=1$ Quivers and 5-Step Recipe (`QuiversAndRecipe.lean`)**:
   Constructs 4d $\mathcal{N}=1$ quiver gauge theories (`Mathlib` `Quiver`) for glued flux
   tubes, $(n, q)$ wheel flux tori ($4q$ gauge nodes), and general domain-wall flux tori (with
   mod-2 cyclic merging of adjacent $\mu_{t,\mathbf{n}}$ walls in `concatRootBlockBitVectors` and
   `stackWalls_alternatingWalls_concatRootBlockBitVectors`) satisfying Witten global $SU(2)$
   anomaly cancellation (even chiral doublet count at every gauged node), and proves the Section 6
   five-step flux-torus existence and uniqueness theorem (`flux_torus_five_step_recipe`).

## Formalization Notes

The formalization faithfully verifies all main results of `G2-SCFT.tex`
(`arXiv:2608.21238v1`), while recording eight local statement or typographical discrepancies in the
compiled TeX source together with their genuine-carrier counterexamples and sharp repairs:

1. **Domain of Anti-Isometry for the Weight Homomorphism $N$ (`G2-SCFT.tex:1303-1309`, Section 3.3, Eq. (3.23))**:
   - **Printed statement**: Following $N : H_2(X_{S_{II^*}}, \mathbb{Z}) \to
     \Lambda_w(\mathfrak{so}(16))$ with kernel generated by
     $F$ and $E$, Equation (3.23) writes $N(\alpha) \cdot N(\beta) = -\alpha \cdot \beta$.
   - **Counterexample & sharp repair**: Since $N(F) = 0$ while $F \cdot \Sigma = 1$,
     $N(F) \cdot N(\Sigma) = 0 \neq -1 = -(F \cdot \Sigma)$ (`weightMap_dot_counterexample`). On all
     $\alpha, \beta \in I_{1,9}$, $N(\alpha) \cdot N(\beta) = -\alpha \cdot \beta +
     \frac{1}{2}(\alpha \cdot F)(\beta \cdot E) + \frac{1}{2}(\beta \cdot F)(\alpha \cdot E)$
     (`weightMap_dot_eq`), which specializes to $N(\alpha) \cdot N(\beta) = -\alpha \cdot \beta$ on
     $E^\perp$ (and in particular on $\Lambda_{E_8}$ and $\Lambda_{D_8}$;
     `weightMap_dot_of_mem_affineE8`).

2. **$i = 1$ Index Case in Section Recovery and Trailing Root in $w_\alpha$ (`G2-SCFT.tex:1465-1468` & `1492-1494`, Section 4.1, Eqs. (4.7) & (4.11))**:
   - **Printed statements**: Equation (4.7) states that $M_1, \dots, M_8$ are recovered via
     $\sigma_\alpha := \sigma_0 + \alpha - \frac{\alpha^2}{2} E$ with
     $\alpha = -2\Sigma - 2F + M_i - M_1 + \sum_{j=1}^8 M_j$, and Equation (4.11) writes
     $w_\alpha : \Gamma \to \Gamma + \alpha \cdot \Gamma$.
   - **Counterexamples & sharp repairs**: At $i = 1$, $-2\Sigma - 2F + M_1 - M_1 + \sum_{j=1}^8 M_j =
     -E \notin \Lambda_{E_8}$ ($-E \cdot \sigma_0 = -1 \neq 0$) and $\sigma_{-E} = M_1 - E \neq M_1$
     (`mwSectionS0_zero_counterexample`); setting $\alpha^{(1)} = 0 \in \Lambda_{E_8}$ and
     $\alpha^{(i)} = M_i - M_1 - E \in \Lambda_{E_8}$ for $i \in \{2, \dots, 8\}$ recovers
     $\sigma_{\alpha^{(i)}} = M_i$ for all $i = 1, \dots, 8$ (`mwSectionS0_matterCurve_recovery`). In
     Equation (4.11), the trailing root factor $\alpha$ is restored as
     $w_\alpha(\Gamma) = \Gamma + (\alpha \cdot \Gamma)\alpha$ (`weylReflection_carrierEquiv_apply`).

3. **Exponent in Cubic Factorization and Non-Primitive $I_8$ Half-Sum (`G2-SCFT.tex:1551-1559`, Section 4.2, Eq. (4.19) & Footnote 6 Eq. (4.20))**:
   - **Printed statements**: Equation (4.19) writes
     $X^3 + f X + g = (X - 12 x_1^2)(-288 x_1^4 - 1296 x_2^4 + 12 X x_1^4 + X^2)$, and Footnote 6
     Equation (4.20) writes
     $E + M_1 - M_8 + \beta_2 + \beta_4 + \beta_6 = 2F + 2\Sigma + 2M_3 + 2M_5 + 2M_6$.
   - **Counterexamples & sharp repairs**: At $(X, x_1, x_2) = (1, 2, 0)$, the printed factor
     $12 X x_1^4$ differs from $X^3 + f X + g$ (`surfaceSWeierstrass_cubic_counterexample`); the
     exact factorization is
     $X^3 + f X + g = (X - 12 x_1^2)(X^2 + 12 x_1^2 X - 288 x_1^4 - 1296 x_2^4)$
     (`surfaceSWeierstrass_cubic_factorization`). Likewise, $(E + M_1 - M_8) + \beta_2 + \beta_4 +
     \beta_6 \neq 2F + 2\Sigma + 2M_3 + 2M_5 + 2M_6$ (`i8HalfSumVector_counterexample`); its exact
     value is $2(F + \Sigma - M_2 - M_4 - M_6 - M_8)$, whose half lies in
     $I_{1,9} \setminus \langle \beta_2, \dots, \beta_7, E + M_1 - M_8 \rangle_{\mathbb{Z}}$
     (`i8NonIdSubmodule_not_primitive`).

4. **Non-Identity Lift Fixing $E$ and $F - M_i$ (`G2-SCFT.tex:1918-1922`, Section 4.4, Item 3)**:
   - **Printed statement**: Item 3 states that fixing $F' - M_i' = F - M_i$ ($i = 1, \dots, 8$)
     together with preservation of self-intersections and intersection with $E$ uniquely forces the
     identity automorphism on $H_2(S, \mathbb{Z})$.
   - **Counterexample & sharp repair**: The non-identity involution
     $\mu_{t,4} \mu_s \mu_{t,4} \in \mathrm{Isometry}(I_{1,9}, I_{1,9})$ (`item3Counterexample`)
     preserves the intersection form, fixes $E$, and fixes $F - M_i$ for all $i = 1, \dots, 8$,
     while mapping $F \mapsto \Sigma + 4F - \sum_{j=1}^8 M_j \neq F$
     (`item3Counterexample_fixes_E_and_F_sub_M_ne_one`). The exact stabilizer is
     $\{1, \mu_{t,4} \mu_s \mu_{t,4}\}$ (`isometry_fixing_rulingFiber_sub_matterCurve_iff`).

5. **Single vs. Iterated $\Lambda_{D_8}$ Reflections and $R_\pm \subset \Lambda_{E_8}$ vs. $R_\pm^{\mathrm{aff}} \subset E^\perp$ (`G2-SCFT.tex:4588-4624` & `5947-5975`, Section 5.5 & Appendix C)**:
   - **Printed statements**: Section 5.5 (lines 4588–4593 and Footnote 8) states that
     $\{w_\beta \alpha_1 \mid \beta \in \Lambda_{D_8} \setminus \Lambda_{A_7},\ \beta^2 = -2\}$
     equals $R_+$, and Equations (5.28) and (5.31) define $R_\pm \subset \Lambda_{E_8}$ while
     Appendix C (lines 5947–5975) parameterizes $R_\pm$ bijectively by all $128$ elements of
     $\mathcal{S}$.
   - **Counterexamples & sharp repairs**: A single reflection $w_\beta(\alpha_1)$ cannot reach
     $\hat{\alpha}_2 = \Sigma + F - M_5 - M_6 - M_7 - M_8 \in R_+$
     (`not_exists_weylReflection_alpha1_eq_hatAlpha2`), whereas the subgroup generated by
     $\{w_\beta \mid \beta \in \Lambda_{D_8} \setminus \Lambda_{A_7},\ \beta^2 = -2\}$ acts
     transitively on all $128$ roots of $R_+^{\mathrm{aff}}$ (`exists_d8NonA7WeylSubgroup_map_alpha1_eq`)
     and its $\Lambda_{E_8}$-preserving subgroup acts transitively on all $64$ roots of $R_+$
     (`exists_e8D8NonA7WeylSubgroup_map_alpha1_eq`). Moreover, $\alpha \in \Lambda_{E_8}$ requires
     $\alpha \cdot \sigma_0 = 0$ ($n_1 = 0$, $64$ roots; $\Sigma - M_1 - M_2 \in E^\perp \setminus
     \Lambda_{E_8}$, `sigma_sub_m1_m2_not_mem_e8Submodule`), whereas $R_\pm^{\mathrm{aff}} =
     \{\alpha \in E^\perp \mid \alpha^2 = -2,\ \alpha \cdot F = \pm 1\}$ gives the exact
     $128$-element bijection $\mathcal{S} \simeq R_\pm^{\mathrm{aff}}$ (`affineRootPlusEquiv`,
     `affineRootMinusEquiv`), while $R_\pm \subset \Lambda_{E_8}$ already satisfies
     $\langle R_+ \cup R_- \rangle_{\mathbb{Z}} = \Lambda_{E_8}$ (`span_e8RootSet_eq_e8Submodule`).

6. **Omitted $-\sigma_0$ Term in $\varphi(s)$ and Sign in $\sigma_{s_- \boxminus s_+} \bmod T$ (`G2-SCFT.tex:5844-5846` & `5868-5870`, Appendix B.3, Eqs. (B.10) & (B.14))**:
   - **Printed statements**: Equation (B.10) writes
     $\varphi(s) = \sigma - E + \frac{1}{4}(2F + 2\Sigma - 4M_2 - 4M_3)$ for sections meeting
     $E_2 = \beta_3$, and Equation (B.14) writes
     $\sigma_{s_- \boxminus s_+} = \sigma_+ - \sigma_- \pmod{T}$.
   - **Counterexamples & sharp repairs**: Comparing against Equation (B.2), Equation (B.10) drops $-\sigma_0 - (\sigma \cdot \sigma_0) E$
     (`shiodaSectionS_formulas_and_counterexample`); restoring $-\sigma_0 - (\sigma \cdot \sigma_0 +
     1) E$ gives $\varphi(s_\pm) = \pm\frac{1}{2}(F - \Sigma)$. Similarly,
     $\sigma_{\alpha_1} - (\sigma_+ - \sigma_-) \notin T$, whereas reversing the sign to match
     $s_- \boxminus s_+$ yields $\sigma_{\alpha_1} \equiv \sigma_- - \sigma_+ \pmod{T}$
     (`mordellWeil_relations_mod_trivialS`).

7. **$\Lambda_{E_8}$ Constraint on $\Lambda_{D_8} \setminus \Lambda_{A_7}$ Weyl Reflections (`G2-SCFT.tex:4569` & `4656`, Section 5.5)**:
   - **Printed statements**: While Sections 4.2–4.3 (`G2-SCFT.tex:1588`, `1629`) and Section 5.5
     (`G2-SCFT.tex:4543`, `4564`) restrict Weyl reflections to $\beta \in \Lambda_{E_8} \setminus
     \Lambda_{A_7}$, lines 4569 and 4656 write $\beta \in \Lambda_{D_8} \setminus \Lambda_{A_7}$
     without intersecting with $\Lambda_{E_8}$.
   - **Counterexample & sharp repair**: Since $\beta_1 = M_2 - M_1 = \alpha_0 \notin \Lambda_{E_8}$,
     $\Lambda_{D_8} \not\subset \Lambda_{E_8}$; for example, $F - M_1 - M_2 \in
     \Lambda_{D_8} \setminus \Lambda_{A_7}$ has norm $-2$ but $(F - M_1 - M_2) \cdot \sigma_0 = 1
     \neq 0$, so it lies outside $\Lambda_{E_8}$ and its Weyl reflection does not fix $\sigma_0$
     (`d8NonA7_not_mem_e8Submodule_counterexample`). Restricting the Weyl-reflection generators of
     `geometricFluxAutomorphismSubgroup` to $(\Lambda_{D_8} \setminus \Lambda_{A_7}) \cap
     \Lambda_{E_8}$ matches Sections 4.2–4.3 while still generating $\mathcal{M}[\mathcal{F}]$ for
     every $\mathcal{F} \in 2\Lambda_{E_8}$ (`exists_e8D8NonA7WeylSubgroup_map_alpha1_eq`).

8. **`4q` vs. `2q` Gauge Nodes in $(n, q)$ Wheel Flux Tori (`G2-SCFT.tex:910-914` & `4503`, Section 2.3 & Figure 1)**:
   - **Printed statement**: Following line 910 (gluing $4q$ copies of the basic flux tube, or
     $2q$ mixed-glued tubes, to realize $\mathcal{F} = (-2q^{2n}, 0^{8-2n})$), line 914 writes
     "a wheel composed of $2q$ gauge nodes $\mathfrak{su}(2)$" for general $q \in \mathbb{N}$ while
     referring to Figure 1 (`\label{fig:Torusq1intro}`, $q = 1$).
   - **Counterexample & sharp repair**: Since each basic flux tube contributes weight
     `basicFluxTubeWeight` $=(-\frac{1}{2}, \dots, -\frac{1}{2})$, gluing $2q = 2$ basic flux
     tubes at $q = 1$ gives $0$-th flux coordinate $-1 \neq -2$ and cannot realize
     $\mathcal{F} = (-2^{2n}, 0^{8-2n})$ for $n \ge 1$ (`wheelFluxTorusQuiver_two_q_counterexample`).
     Matching Figure 1 (`fig:Torusq1intro`, 4 gauge nodes at $q = 1$), Figures 21 & 25
     (`G2-SCFT.tex:3342`, `4445`, `4448`), and the $4q$ $\mu_s^\varepsilon$ domain walls in Section
     5.4 (`G2-SCFT.tex:4503`), `wheelFluxTorusQuiver` uses `Fin (4 * q) ⊕ Fin 2` ($4q$ gauge
     nodes), giving exact flux $(-2q^{2n}, 0^{8-2n})$ and even chiral doublet counts
     (`even_su2ChiralDoubletCount_wheelFluxTorus`).

## Module Map

| File | Description |
| :--- | :--- |
| `Papers/arxiv_2608_21238.lean` | Umbrella module re-exporting all ten paper modules |
| `Papers/arxiv_2608_21238/Lattice.lean` | $I_{1,9}$ (`dp9Lattice`), curves, roots, and $E_8 / D_8 / A_7$ root-lattice isometries |
| `Papers/arxiv_2608_21238/PrepotentialAndWeights.lean` | $\mathfrak{so}(16)$ weight map $N$, $E_8$ flux lattice, Kähler volumes, and IMS prepotential |
| `Papers/arxiv_2608_21238/Automorphisms/DomainWalls.lean` | Even binary octets $\mathcal{S}$ and domain-wall automorphisms $\mu_s, \mu_{t,\mathbf{n}}, \mu_{t,n}$ |
| `Papers/arxiv_2608_21238/Automorphisms/BoxLifts.lean` | Box-graph lift classifications, Section 4.4 Item 3 counterexample, and Kähler form equivariance |
| `Papers/arxiv_2608_21238/Automorphisms/WeylAndRoots.lean` | Weyl reflections $w_\alpha$, $R_\pm$ vs. $R_\pm^{\mathrm{aff}} \simeq \mathcal{S}$, and $\langle R_+ \cup R_- \rangle_{\mathbb{Z}} = \Lambda_{E_8}$ |
| `Papers/arxiv_2608_21238/Automorphisms.lean` | Unique factorization $w_\alpha = \mu_{t,\mathbf{n}} \mu_s \mu_{t,\mathbf{n}}$, `wallComp`, and Eichler monodromies |
| `Papers/arxiv_2608_21238/SurfacesAndMordellWeil.lean` | Tate model, $S_0, S$, $X_S, \tilde{X}_S, X_S^f$, Jacobian Weierstrass curve, and Mordell–Weil / Shioda theory |
| `Papers/arxiv_2608_21238/MonodromyAndExamples.lean` | Theorem 5.1, infinite monodromy order, $n = 4, 3, 2, 1$ flavor lattices, IR duality, and KK shifts |
| `Papers/arxiv_2608_21238/VolumeAndMappingTorus.lean` | Continuous Kähler trajectories, `TauCeti.MappingTorus` over `UnitAddCircle`, homotopy rigidity, and closing monodromy |
| `Papers/arxiv_2608_21238/QuiversAndRecipe.lean` | 4d $\mathcal{N}=1$ quivers, Witten global $SU(2)$ anomaly cancellation, and Section 6 5-step recipe |
| `Papers/arxiv_2608_21238/formalization.yaml` | Machine-readable v0.4 formalization manifest and metadata |
| `Papers/arxiv_2608_21238/README.md` | Attribution, axiom summary, mathematical scope, and formalization notes |
