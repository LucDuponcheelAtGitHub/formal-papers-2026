# From Lie--Rinehart Algebras to $F$-Manifold Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yufeng Pei and Yunhe Sheng, *"From Lie--Rinehart Algebras to $F$-Manifold Algebras"* (`arXiv:2608.12802v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Source & Attribution

- **Title**: *From Lie--Rinehart Algebras to $F$-Manifold Algebras*
- **Author(s)**: Yufeng Pei, Yunhe Sheng
- **Copyright**: Copyright © 2026 Yufeng Pei, Yunhe Sheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.12802 (`arXiv:2608.12802v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, propositions, lemmas, corollaries, remarks, and examples in the compiled preprint `arXiv:2608.12802v1` (Sections 2, 3, and 4) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Uncompiled `%`-commented draft fragments present in the LaTeX source file (such as the commented-out subsection on coisotropic submanifolds) are not part of the compiled paper and are omitted.

## Mathematical Overview

1. **Associated $F$-Manifold Algebra on $A \oplus L$ (Section 2)**:
   Given any Lie--Rinehart algebra $(A, L, [-,-]_L, \rho)$, the direct sum $A \oplus L$ equipped with the square-zero multiplication $(a + X) \bullet (b + Y) = ab + aY + bX$ and the semidirect Lie bracket $[a + X, b + Y] = \rho(X)(b) - \rho(Y)(a) + [X, Y]_L$ is an $F$-manifold algebra (`isFManifoldAlgebra_semidirectBracket`). Its Leibnizator has the closed form
   $$\mathcal{P}_{a+X}(b+Y, c+Z) = \rho(Y)(a)Z + \rho(Z)(a)Y$$
   (`leibnizator_formula`), so the Hertling--Manin identity reduces directly to the Leibniz rule for the anchor derivations. Consequently, $(A \oplus L, \bullet, [-,-])$ is a Poisson algebra if and only if $\rho(Y)(a)Z + \rho(Z)(a)Y = 0$ for all $a \in A$ and $Y, Z \in L$ (`isPoissonBracket_semidirectBracket_iff`), refuting the general Poisson claim in Loday--Vallette via $\Bbbk[x] \oplus \operatorname{Der}_{\Bbbk}(\Bbbk[x])$ (`not_isPoissonBracket_semidirectBracket_polynomial`).

2. **Symmetric Poisson Truncations (Section 3.1 & Remark 3.6)**:
   On the symmetric algebra $\operatorname{Sym}_A(L)$ carrying Huebschmann's degree-$-1$ linear Poisson bracket (`linearPoissonBracket`), the positive-degree ideal $I = \bigoplus_{n \ge 1} \operatorname{Sym}_A^n(L)$ is coisotropic (`isCoisotropicIdeal_posDegIdeal`), and the first-order truncation $\operatorname{Sym}_A(L)/I^2$ is canonically isomorphic as an $A$-algebra to $A \oplus L$ (`quotientPosDegIdealSqAlgEquiv`). For every $n \ge 1$, $\{X_1 \cdots X_n, a\} = j_n(d_L a)(X_1 \cdots X_n)$ (`linearPoissonBracket_prod_algebraMap`), so $I^n$ is a Poisson ideal if and only if $j_n(d_L a) = 0$ for all $a \in A$ (`isPoissonIdeal_posDegIdeal_pow_iff`). Over a characteristic-zero field $\Bbbk$, when $L$ is finite projective of positive constant rank $r > 0$, each contraction map $j_n$ is injective (`contractionMap_injective_of_pos_rank`), so $I^n$ is a Poisson ideal for some (equivalently every) $n \ge 1$ if and only if $\rho = 0$ (`isPoissonIdeal_posDegIdeal_pow_iff_anchor_eq_zero`). More generally, any $\mathbb{N}$-graded commutative Poisson algebra with a degree-$-1$ bracket induces a Lie--Rinehart structure and $F$-manifold algebra on $B_0 \oplus B_1$ (`gradedLieRinehartStructure`).

3. **Leibnizator Differential Formula, Trace Recovery, Rigidity & Poisson Subalgebras (Section 3.2)**:
   For $n = 2$, $j = j_2 : L^\vee \to \operatorname{Hom}_A(\operatorname{Sym}_A^2(L), L)$ represents the Leibnizator via $\mathcal{P}_a = j(d_L a)$ (`hertlingManinDefect_eq_leibnizatorSymm`, `leibnizatorSymm_mul`). When $L$ is finite projective of constant stalk rank $r$ over a characteristic-zero field $\Bbbk$, taking the projective trace yields $\operatorname{tr}(j(\alpha)) = (r + 1)\alpha$ (`symmHomTrace_leibnizatorContraction`) and recovers the anchor explicitly:
   $$\rho(X)(a) = \frac{1}{r + 1} \operatorname{Tr}\bigl(Y \mapsto \mathcal{P}_a(X, Y)\bigr)$$
   (`anchor_eq_trace_leibnizator`). When $\rho$ is injective, the Leibnizator uniquely determines the full Lie--Rinehart structure (`eq_of_leibnizator_eq_of_injective`). Moreover, $A^L \oplus L$ and $A \oplus \ker \rho$ are canonical Poisson subalgebras of $A \oplus L$ with intersection $A^L \oplus \ker \rho$ (`isPoissonSubalgebra_invariantSubalgebraSum`, `isPoissonSubalgebra_anchorKerSum`, `invariantSubalgebraSum_inf_anchorKerSum`).

4. **Examples (Section 4)**:
   - **Lie algebroids (Section 4.1)**: $C^\infty(M) \oplus \Gamma(E)$ and the tangent specialization $C^\infty(M) \oplus \mathfrak{X}(M)$, including concrete manifold witnesses on $\mathbb{R}$.
   - **Polynomial derivation algebra (Section 4.2)**: $\Bbbk[x] \oplus \operatorname{Der}_{\Bbbk}(\Bbbk[x])$, with $\mathcal{P}_x(D, D) = 2D \ne 0$, full Witt-type basis product, bracket, and Leibnizator relations for $u_r = x^r$ ($r \ge 0$) and $e_m = x^{m+1} \frac{d}{dx}$ ($m \ge -1$), including the two excluded boundary brackets $[e_{-1}, e_{-1}] = 0$ and $[e_{-1}, u_0] = 0$.
   - **Cotangent $F$-manifold algebra of a Poisson algebra (Section 4.3)**: $F_{\mathrm{cot}}(A) = A \oplus \Omega^1_{A/\Bbbk}$ with Kähler differential Koszul bracket $[a\,df, b\,dg]_\pi$, exact-form Leibnizator $\mathcal{P}_a(df, dg) = \{f, a\}\,dg + \{g, a\}\,df$, and projective trace recovery of $\{f, a\}$.
   - **Symplectic affine plane (Section 4.4)**: $\Bbbk[x, y]$ with $\{x, y\} = 1$, explicit $1$-form and full semidirect brackets, $\mathcal{P}_a(dx, dy) = (\partial_y a)\,dy - (\partial_x a)\,dx$, non-Poisson witness $\mathcal{P}_x(dx, dy) = -dx \ne 0$, and rank-$2$ trace recovery.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 2 (`sec:construction`, Defs 2.1, 2.6; Exs 2.2–2.5, 2.7; Eqns (2.1)–(2.7)) | [`Construction.lean`](Papers/arxiv_2608_12802/Construction.lean) | `LieRinehartCarrier`, `FManifoldCarrier`, `semidirectBracket` |
| Lemma 2.8 (`lem:Leibnizator-formula`), Theorem 2.9 (`thm:LR-to-FMan`), Corollary 2.10 (`cor:poisson-specialization`), Remark 2.11 (`rem:LV-poisson-claim`) | [`Construction.lean`](Papers/arxiv_2608_12802/Construction.lean) | `leibnizator_formula`, `isFManifoldAlgebra_semidirectBracket`, `isPoissonBracket_semidirectBracket_iff`, `not_isPoissonBracket_semidirectBracket_polynomial` |
| Section 3 (`prop:linear-poisson-prelim`), Section 3.1 (`posDegIdeal`, `d_L`, `j_n`) | [`SymmetricPoisson.lean`](Papers/arxiv_2608_12802/SymmetricPoisson.lean) | `linearPoissonBracket`, `isPoissonBracket_linearPoissonBracket`, `isCoisotropicIdeal_posDegIdeal`, `lieRinehartDiff`, `contractionMap` |
| Section 3.1 (`thm:first-order-truncation`, `prop:higher-truncations`, `rem:coisotropic-not-poisson`, `rem:graded-poisson`) | [`Truncations.lean`](Papers/arxiv_2608_12802/Truncations.lean) | `quotientPosDegIdealSqAlgEquiv`, `isPoissonIdeal_posDegIdeal_sq_iff`, `contractionMap_injective_of_pos_rank`, `not_isPoissonIdeal_posDegIdeal_pow_of_anchor_ne_zero`, `gradedLieRinehartStructure` |
| Section 3.2 (`prop:leibnizator-differential`, `prop:trace-formula`, `cor:faithful-rigidity`, `prop:Poisson-subalgebras`) | [`TraceRigidity.lean`](Papers/arxiv_2608_12802/TraceRigidity.lean) | `leibnizatorContraction`, `leibnizatorSymm`, `hertlingManinDefect_eq_leibnizatorSymm`, `anchor_eq_trace_leibnizator`, `eq_of_leibnizator_eq_of_injective`, `isPoissonSubalgebra_invariantSubalgebraSum`, `isPoissonSubalgebra_anchorKerSum` |
| Section 4.1 (Lie algebroids & tangent Lie algebroid) | [`Examples.lean`](Papers/arxiv_2608_12802/Examples.lean) | `lieAlgebroidBracket`, `isFManifoldAlgebra_lieAlgebroidBracket`, `tangentAlgebroidBracket`, `not_isPoissonBracket_tangentAlgebroidBracket_real` |
| Section 4.2 (Polynomial derivation algebra & Witt-type basis) | [`Examples.lean`](Papers/arxiv_2608_12802/Examples.lean) | `polyDerivBracket`, `not_isPoissonBracket_polyDerivBracket`, `wittU`, `wittE`, `polyDerivBracket_wittE_wittE`, `polyDerivBracket_wittE_neg_one_self`, `polyDerivBracket_wittE_neg_one_wittU_zero`, `leibnizator_wittU_pos` |
| Section 4.3 (Cotangent $F$-manifold algebra of a Poisson algebra) | [`Examples.lean`](Papers/arxiv_2608_12802/Examples.lean) | `cotangentFManifoldBracket`, `cotangent_bracket_smul_D`, `cotangentFManifold_leibnizator_D`, `poissonBracket_eq_trace_leibnizator` |
| Section 4.4 (Symplectic affine plane) | [`Examples.lean`](Papers/arxiv_2608_12802/Examples.lean) | `symplecticPlaneDx`, `symplecticPlaneDy`, `symplecticPlane_bracket_oneForms`, `symplecticPlane_F_bracket`, `symplecticPlane_leibnizator_dx_dy`, `not_isPoissonBracket_symplecticPlane`, `symplecticPlane_poissonBracket_eq_trace` |
| Umbrella export | [`arxiv-2608.12802.lean`](Papers/arxiv_2608_12802/) | Re-exports all five section modules |
