# Formalization of `arXiv:2610.15385v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Li-Hong Xie's paper *"Answer some Tkachenko's questions in factorizable semitopological groups"* (`arXiv:2610.15385v1`). All definitions, intermediate lemmas, propositions, theorems, corollaries, and remarks in the compiled source are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Proof of Lemma 3.2 (, `factorizable-semitopological-groups.tex`, line 672)**:
   - **Source statement**: In the proof that the evaluation map $E : X \times P \to [0, 1]$, $E(x, (v, m)) = v(x)$, is continuous, the text factors $E = \mathrm{ev} \circ \Phi$ through the unrestricted evaluation map $\mathrm{ev} : X \times [0, 1]^X \to [0, 1]$ and states that $\mathrm{ev}$ is continuous with respect to the product topology on $[0, 1]^X$.
   - **Note**: With respect to the product topology on $[0, 1]^X$, the unrestricted evaluation map $\mathrm{ev} : X \times [0, 1]^X \to [0, 1]$ is jointly continuous if and only if $X$ is discrete; in particular, it fails to be continuous on non-discrete countable first-countable spaces such as $\mathbb{Q}$ or $\mathbb{R}$.
   - **Counterexample & resolution**: `TopologicalSpace.continuous_unrestrictedEval_Icc_iff_discreteTopology` and `TopologicalSpace.not_continuous_unrestrictedEval_Icc_real` in [`UniversalExtension.lean`](Papers/arxiv_2610_15385/UniversalExtension.lean) formalize the equivalence with discreteness and exhibit the explicit failure on $\mathbb{R}$. The statement of Lemma 3.2 (`TopologicalSpace.exists_universal_continuousMap_Icc`) holds unchanged because restricting the domain to $X \times P$ enforces the local oscillation modulus $|v(y) - v(x)| \le 2^{-k}$ on $U_{m(x, k)}(x)$, which makes $E$ jointly continuous directly.

## Source & Attribution

- **Title**: *Answer some Tkachenko's questions in factorizable semitopological groups*
- **Author(s)**: Li-Hong Xie
- **Copyright**: Copyright © 2026 Li-Hong Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.15385 (`arXiv:2610.15385v1`); arXiv math.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

In topological algebra, a group $G$ with a topology is $(\mathbb{X}, \mathbb{O})$-factorizable if every continuous map $f : G \to X$ with $X \in \mathbb{X}$ factors as $f = h \circ p$ through a continuous surjective homomorphism $p : G \to H$ onto a group $H \in \mathbb{O}$ with $h : H \to X$ continuous. This formalization covers all results of `arXiv:2610.15385v1` across both additive and multiplicative conventions:

1. **Counterexamples to reflection preservation of countability (Section 2; Questions 7–8 / Tkachenko Problems 6.8–6.9)**:
   - On $E = \mathbb{Q}^2$, the topology $\tau$ generated at $(0, 0)$ by the cones $U_n = \{(0, 0)\} \cup \{(s, t) \in \mathbb{Q}^2 : |t| < |s| < 1/n\}$ makes $G = (E, \tau)$ a countable, second-countable, Hausdorff, semiregular, non-regular quasitopological abelian group (`ConeGroup`).
   - Its regular and Tychonoff reflections coincide with $Y = (E, \tau_c)$, which is countable and zero-dimensional but not Fréchet–Urysohn and hence neither first-countable nor second-countable (`exists_semiregular_quasitopological_non_frechet_reflections`, `ConeGroup.reflection_properties`).
   - Neither canonical reflection map is quotient, open, or $d$-open (`ConeGroup.not_isQuotientMap_weakRealAddHom`, `ConeGroup.not_isOpenMap_weakRealAddHom`, `ConeGroup.not_isDOpenMap_weakRealAddHom`), and $G$ separates semiregularization from regular reflection (`ConeGroup.semiregular_and_not_t3Space`).
2. **Factorization obstructions under reflection (Section 3; Questions 1–4 / Tkachenko Problems 6.1, 6.2, 6.4, 6.5)**:
   - Using a parameter-space Dugundji extension into $[0, 1]$ (`TopologicalSpace.exists_continuous_prod_Icc_extension`), every countable first-countable space $X$ admits a Polish abelian topological group $B = \mathbb{R}^X \times \mathbb{Z}^{X \times \mathbb{N}^+}$ (`TopologicalSpace.UniversalParamGroup`) and a continuous map $F \in C(X \times B, [0, 1])$ whose slices exhaust $C(X, [0, 1])$ (`TopologicalSpace.exists_universal_continuousMap_Icc`).
   - For $H = G \times B$ (`AmplificationGroup`), $H$ is a second-countable, Hausdorff, semiregular quasitopological abelian group that is $(\mathbb{R}, \mathbb{SCSG})$-factorizable (and $(\mathbb{R}, \mathbb{SCQG})$-factorizable) yet not $(\mathbb{R}, \mathbb{FCSG}_r)$-factorizable, while neither $\mathrm{Reg}(H)$ nor $\mathrm{Tych}(H)$ is $(\mathbb{R}, \mathbb{FCSG})$-factorizable (`exists_semiregular_quasitopological_factorization_obstruction`, `answers_tkachenko_questions_1_to_4`, `peng_wang_counterexample`).
3. **Symmetrization transfer & countable groups (Section 4; Questions 5–6 / Tkachenko Problems 6.6–6.7)**:
   - Via the symmetrization $H \mapsto H^*$ (`Symmetrized`), every quasitopological group $G$ satisfies $(\mathcal{X}, \mathbb{SG}(\mathcal{P}))$-factorizability $\iff$ $(\mathcal{X}, \mathbb{QG}(\mathcal{P}))$-factorizability whenever $\mathcal{P}$ is closed under subspaces and finite products (`SemitopologicalGroup.isClassFactorizable_isSGOf_iff_isQGOf`), giving affirmative answers to Questions 5 and 6 (`isSpaceFactorizable_real_isFCSG_iff_isFCQG`, `isSpaceFactorizable_real_isSCSG_iff_isSCQG`) and cardinal-invariant extensions (`Corollary 4.4`).
   - Quotients by normal subgroups of two-sided orbit stabilizers yield simultaneous continuous factorizations of countable families on countable semitopological and quasitopological groups (`exists_countable_family_factorization`), proving that every countable semitopological group is $(X, \mathbb{SCSG}_t)$-factorizable and every countable quasitopological group is $(X, \mathbb{SCQG}_t)$-factorizable for $X = \mathbb{R}$ and for every separable metrizable space $X$ (`isSpaceFactorizable_separable_metrizable_isSCSGTych_of_countable`, `isSpaceFactorizable_separable_metrizable_isSCQGTych_of_countable`, and `ConeGroup.isSpaceFactorizable_real_isSCQGTych_self_and_reflections`).

## Module Map

- [`Papers/arxiv_2610_15385.lean`](Papers/arxiv_2610_15385/): Top-level barrel module re-exporting all submodules.
- [`UniversalExtension.lean`](Papers/arxiv_2610_15385/UniversalExtension.lean): Factorizability classes (`Section 1`), cardinal inequalities for $d$-open maps (`Lemma 2.8`), parameter Dugundji extension (`Lemma 3.1`), universal slice parameterization (`Lemma 3.2`), and $[0, 1]$-embedding test (`Lemma 3.3`).
- [`Reflections.lean`](Papers/arxiv_2610_15385/Reflections.lean): Regular and Tychonoff reflections (`Section 1`), weak real topology $\tau_c$ (`Lemma 2.1`), and symmetrization $H^*$ (`Lemma 4.1`).
- [`ConeExample.lean`](Papers/arxiv_2610_15385/ConeExample.lean): Rational cone quasitopological group $G$, boundary accumulation, bump functions, failure of Fréchet–Urysohn and countability for $\mathrm{Reg}(G) = \mathrm{Tych}(G)$, non-quotient/open/$d$-open reflection maps, and semiregularization separation (`Lemmas 2.2–2.4`, `Proposition 2.5`, `Theorem 2.6`, `Remark 2.7`, `Corollary 2.9`, `Remark 2.10`).
- [`Amplification.lean`](Papers/arxiv_2610_15385/Amplification.lean): Amplification theorem (`Theorem 3.4`), main factorization obstruction (`Theorem 3.5`), negative answers to Questions 1–4 (`Remark 3.6`), Peng–Wang counterexample (`Remark 3.7`), and cone-group reflection factorizability (`Corollary 4.7`).
- [`PositiveFactorization.lean`](Papers/arxiv_2610_15385/PositiveFactorization.lean): Symmetry transfer (`Theorem 4.2`, `Corollaries 4.3–4.4`), two-sided orbit quotient factorization (`Proposition 4.5`), and countable-group factorizability (`Theorem 4.6`).
