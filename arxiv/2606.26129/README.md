# Universal Hermitian Projective Calculus for $\mathbb{C}\mathrm{H}^2$ (`arXiv:2606.26129`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Karl J. Kreder III, *Universal Hermitian Projective Calculus for $\mathbb{C}\mathrm{H}^2$: Pair, Phase, Contact, and Kernel Invariants in Complex Hyperbolic Two-Space* (`arXiv:2606.26129`).

## Source & Attribution

- **Title**: *Universal Hermitian Projective Calculus for $\mathbb{C}\mathrm{H}^2$: Pair, Phase, Contact, and Kernel Invariants in Complex Hyperbolic Two-Space*
- **Author(s)**: Karl J. Kreder III
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2606.26129 (`arXiv:2606.26129v1`); arXiv `math.DG` (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all 105 compiled definitions, lemmas, propositions, theorems, and corollaries together with the concrete $\mathbb{F}_4$ triangle example across Sections 2–22 of `main.tex` inside `namespace Papers.arxiv_2606_26129`, re-exported through `Papers/arxiv_2606_26129.lean`.

- The two inline TikZ figures (`fig:mixed-triangle` in Section 2 and `fig:heisenberg-spinal` in Section 16) are schematic illustrations of the negative/null/positive strata, complex geodesics, chains, contact planes, and spinal spheres whose algebraic and differential-geometric definitions are formalized in full.
- Section 1 (Introduction) and Section 23 (Conclusion) consist of expository overview and closing remarks without additional theorem statements.
- Section 20 uses the sign convention $H(p, q) = -H(\widehat{\xi}(p), \widehat{\xi}(q))$ relative to the Section 16 Siegel lift pairing; both are formalized (`heisenbergKernel` and `synopsisHeisenbergKernel`) together with their explicit negation identity.
- Standing domain guards: `quadrance_eq_one_of_orth` (`StrataAndPairs.lean`, Corollary 4.5 at `main.tex:981`) explicitly requires `h z z ≠ 0` and `h w w ≠ 0` per Definition 4.1 (`main.tex:916`) and Theorem 3.12 (`main.tex:850`), and `radialDist_eq_two_artanh` (`BallKernelCalculus.lean`, Proposition 18.3 at `main.tex:4085`) explicitly enforces the open-disk radial bounds `-1 < ρ` and `ρ < 1` (`main.tex:4119`).

## Module Map

| Module | Paper Sections | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2606_26129` | Umbrella | Re-exports all 13 submodules |
| `Papers.arxiv_2606_26129.Defs` | Core | Hermitian forms (`IsHermitianForm`), signature `(2, 1)` (`HasSignature21`), projective strata (`CH2`, `boundaryCH2`, `positivePoles`), pair/triple/Gram/cross-ratio/bisector primitives, `ballForm`, `siegelForm` |
| `Papers.arxiv_2606_26129.LocalFrame` | Sec. 2 | Local positive frame `V = L_x ⊕ E_x`, `SU(2)` representation dictionary, Cartan tangent split at an interior point |
| `Papers.arxiv_2606_26129.RankPairGroup` | Sec. 3 | Shared-determinant rank-pair group `G_{3,2}`, `μ_6` central quotient, residue lattice, `U(3)`/`U(2)` projection quotients, `SU(3)` scalar image lemma |
| `Papers.arxiv_2606_26129.StrataAndPairs` | Sec. 3–5 | Layer descent, field-uniform data, primitive scale weights, stratum-domain routing, orthogonality readout, pair invariant, Hermitian quadrance, null-join witness, polar spread, geodesic discriminator, unique chain |
| `Papers.arxiv_2606_26129.TripleAndCycles` | Sec. 6–9 | Hermitian triple product, Bergman distance, Cartan angular invariant, pair/triple cycles, modulus-phase decoupling, edge phases and cyclic holonomy, Gram compatibility, three-point Gram identity |
| `Papers.arxiv_2606_26129.TriangleTrigonometry` | Sec. 10 | Normalized triangle invariants, Hermitian triangle constraint, vertex polar spread, cofactor formula, Hermitian cross law, Pythagoras, cyclic spread law, ideal/chain/mixed triangles, chain tangency discriminator |
| `Papers.arxiv_2606_26129.CrossRatioAndCovariance` | Sec. 11–14 | Hermitian cross ratio and endpoint symmetries, chain cross-ratio calculus, Hermitian-unitary projective covariance, bisector polynomial, kernel equidistance, spinal spheres in the Heisenberg chart |
| `Papers.arxiv_2606_26129.HeisenbergContact` | Sec. 15–16 | Boundary contact readout and defining contrast, boundary-tangent criterion, anti-complex conjugation character, finite Heisenberg contact form and density, translation/rotation/dilation laws, standard inversion as Siegel coordinate swap |
| `Papers.arxiv_2606_26129.CRContactAtlas` | Sec. 17 | Unitary transitivity on null lines, boundary charts with omitted pole, atlas coverage and uniqueness, contact-conformal chart overlaps, atlas covariance, affine and inversion transitions, chains as CR circles |
| `Papers.arxiv_2606_26129.BallKernelCalculus` | Sec. 18–19 | Hilbert-ball kernel split, origin overlap, radial divergence and asymptotic slope, kernel automorphy and covariance, boundary limit and readout compatibility, rank-one Schur decoupling, signed two-plane Hessian block, radial pole-order scaling tower |
| `Papers.arxiv_2606_26129.FiniteIncidence` | Sec. 21 | Finite Hermitian unital over $\mathbb{F}_{q^2}$, incidence double count, order-two diagonal model, order-two counts |
| `Papers.arxiv_2606_26129.FiniteIncidenceF4` | Sec. 21 | Concrete $\mathbb{F}_4$ field realization, finite triangle calculation, concrete non-vacuity witness |
| `Papers.arxiv_2606_26129.SynopsisAndCatalogue` | Sec. 20, 22 | Intrinsic invariant package, denominator-cleared polynomial identity catalogue, signature `(2, 1)` non-vacuity witnesses |

## Formalization Notes

None. All compiled claims in `arXiv:2606.26129` (`main.tex`) hold under their standing domain hypotheses and are formalized faithfully without source-claim refutations or conditional workarounds.
