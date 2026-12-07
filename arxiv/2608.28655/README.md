# Formalization of `arXiv:2608.28655`: *Type of homomorphisms of complex tori*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Type of homomorphisms of complex tori*
- **Author(s)**: Juliana Coelho
- **Copyright**: Copyright © 2026 Juliana Coelho (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.28655 (`arXiv:2608.28655v1`); arXiv math.RA (2026) (dated 2026-08-20;)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2608_28655.lean` and `Papers/arxiv_2608_28655/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint by translating and formalizing its definitions, propositions, lemmas, theorems, corollaries, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical content of `arXiv:2608.28655` in Lean 4 (`v4.36.0`, `module` system) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses. All paper declarations live inside `namespace Papers.arxiv_2608_28655` and are built on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Complex tori, homomorphisms, and dual tori**: complex tori as `AddAction.orbitRel.Quotient L V` (`TauCeti.Algebra.Module.ZLattice.Quotient`, `TauCeti.Geometry.Manifold.Algebra.Quotient`); holomorphic torus homomorphisms, covering lifts, analytic/rational representations, period matrices, Hurwitz equation, and dual complex tori `Complex.DualTorusSpace V` / `Complex.dualLattice L` (`PaperLib.Geometry.Complex.ComplexTorusHom`); torus isogenies `TauCeti.IsTorusIsogeny` (`PaperLib.Geometry.Complex.TorusBundle`).
- **Determinantal divisors, Smith normal form, and Frobenius normal form**: `Matrix.detDivisor`, rectangular integer Smith normal form uniqueness and `GL`-equivalence (`PaperLib.LinearAlgebra.Matrix.DeterminantalDivisor`, `PaperLib.LinearAlgebra.Matrix.SmithNormalForm`), positive-definite Hermitian forms (`PaperLib.LinearAlgebra.SesquilinearForm.PosDef`), and Frobenius normal form of integral alternating bilinear forms (`PaperLib.LinearAlgebra.BilinearForm.FrobeniusNormalForm`).
- **Positive-dimension convention**: where 1-indexed invariants explicitly reference the last diagonal entry of a torus of complex dimension $g_1$ or $g$ ($d_{2g_1}(f)$, $\delta_{2g_1 - 1}(f)$, $d_1(f')$, or $e(H) = d_g$), the statements include `[Nontrivial V₁]` or `[Nontrivial V]` so that $g_1 \ge 1$ / $g \ge 1$.

## Module Mapping

| Source Section (`determinantal-divisors-abvar__ARXIV_.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| Section 2 | Determinantal divisors $\delta_k(A)$, divisibility chain, Cauchy–Binet & $\mathrm{GL}$-invariance, non-multiplicativity example, rectangular Smith normal form, invariant factors, matrix type, equivalence TFAE | [`DeterminantalDivisors.lean`](Papers/arxiv_2608_28655/DeterminantalDivisors.lean) |
| Section 3 | Basis-independent $\delta_k(f)$, rank $r$, invariant factors $d_k(f)$, `homType`, isomorphism invariance, Smith normal form $\mathbb{Z}$-bases & transformed period matrices | [`Homomorphisms.lean`](Papers/arxiv_2608_28655/Homomorphisms.lean) |
| Section 3 | Identity component $(\ker f)_0 \cong \ker \rho_a(f) / (\ker \rho_a(f) \cap L_1)$, rank formulas $r = 2 \dim \mathrm{im}\,\rho_a(f) = 2(g_1 - h)$, finite-kernel group structure, Stein factorization $f = g \circ p$, general $\ker f / (\ker f)_0 \cong \prod_{i=1}^r \mathbb{Z}_{d_i(f)}$ | [`KernelStructure.lean`](Papers/arxiv_2608_28655/KernelStructure.lean) |
| Section 1 & Subsections 3.1–3.2 | Compactness & connected components of $\ker f$, $\deg(f) = \delta_{2g_1}(f)$, $\lvert \pi_0(\ker f)\rvert = \delta_{2(g_1 - h)}(f)$, inverse isogeny $f'$, $e(f) = d_{2g_1}(f)$, $\deg(f) = e(f)\delta_{2g_1 - 1}(f)$, type of $f'$, primitive isogenies, rational-matrix exponent criteria, composition divisibility, intro summary theorem | [`DegreeExponent.lean`](Papers/arxiv_2608_28655/DegreeExponent.lean) |
| Subsection 3.3 | Polarizations $H$, alternating form $E = \mathrm{Im}\,H\lvert_L$, Frobenius normal form, classical type $(d_1,\ldots,d_g)$ and exponent $e(H) = d_g$, associated isogeny $\lambda_H : T \to \widehat{T}$, $d_k = d_{2k}(\lambda_H)$, $\deg(\lambda_H) = (d_1 \cdots d_g)^2$, $e(\lambda_H) = e(H)$, and type-$(2, 6)$ surface witness | [`Polarization.lean`](Papers/arxiv_2608_28655/Polarization.lean) |
| Umbrella re-export | Re-exports all five modules under `namespace Papers.arxiv_2608_28655` | [`Papers/arxiv_2608_28655.lean`](Papers/arxiv_2608_28655/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2608_28655'
lake exe axioms --module 'Papers.arxiv_2608_28655'
```
