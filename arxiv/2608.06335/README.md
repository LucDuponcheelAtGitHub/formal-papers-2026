# On Number of Cyclic $n$-Roots and Disjointness of Fourier Supports (`arXiv:2608.06335`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Weiqi Zhou, *On number of cyclic $n$-roots and
disjointness of Fourier supports* (`arXiv:2608.06335`, 2026-08-12).

## Formalization Notes

Source inspected: `bspqr.tex` (compiled text of Weiqi Zhou,
*On number of cyclic $n$-roots and disjointness of Fourier supports*, `arXiv:2608.06335`,
`2026-08-12`).

All numbered theorems and propositions (`ThmMain`, `PropCRR`, `PropPQR`, `PropZPD`), explicit
examples (`ExCR`, `ExCR2`, Gaussian and Björck CAZAC sequences), and main reductions hold
unconditionally as stated. One minor scope note in the introductory remark inside the proof of
Proposition `\label{PropZPD}` is documented below.

### 1. Characteristic-$2$ Exception in the Remark on the Planar Subgroup-Difference Construction

- **Source location**: `bspqr.tex`, Section 2.3, proof of
  Proposition `\label{PropZPD}` (lines 285 and 301–309).
- **Note**: The introductory sentence of the proof of `\label{PropZPD}` (line 285) remarks
  that the final construction in the proof,
  $$x = \mathbf{1}_{\langle(1, 0)\rangle} - \mathbf{1}_{\langle(1, 1)\rangle} \quad \text{on } \mathbb{Z}_p^2,$$
  works for all cases. While this planar construction works for every odd prime $p \neq 2$
  (and extends via zero-padding $x \mapsto (x, 0)$ to $\mathbb{Z}_p^d$ for all $d \ge 2$ when
  $p \neq 2$), it fails when $p = 2$: in $\mathbb{Z}_2^2$, $(1, -1) = (1, 1)$, so
  $$\mathrm{supp}(x) = \{(1, 0), (1, 1)\} \quad \text{and} \quad \mathrm{supp}(\hat x) = \{(0, 1), (1, 1)\}$$
  intersect at $(1, 1)$. Proposition `\label{PropZPD}` itself remains completely valid for all
  primes $p$ and all $d \ge 2$ because the proof explicitly handles $p = 2$ first (line 287) via
  the two-point vector $\delta_0 - \delta_{(1, 1, 0, \dots, 0)}$.
- **Lean counterexample**: `Papers.arxiv_2608_06335.not_hasAbelianSelfDisjointSupport_zpdPlanarSubgroupDiff_two`
  in `Papers/arxiv_2608_06335/ElementaryAbelianSupport.lean` proves that `zpdPlanarSubgroupDiff 2`
  on `Fin 2 → ZMod 2` does not satisfy `HasAbelianSelfDisjointSupport`.
- **Amended Lean theorems**: `Papers.arxiv_2608_06335.hasAbelianSelfDisjointSupport_zpdPlanarSubgroupDiff`
  in `Papers/arxiv_2608_06335/ElementaryAbelianSupport.lean` proves self-disjointness of
  `zpdPlanarSubgroupDiff p` for every prime $p \neq 2$, and
  `Papers.arxiv_2608_06335.exists_abelianSelfDisjointSupport_zmod_pow` combines this with the
  $p = 2$ witness `zpdTwoVec d` (`hasAbelianSelfDisjointSupport_zpdTwoVec`) to prove
  `\label{PropZPD}` for all primes $p$ and all $d \ge 2$.

## Source & Attribution

- **Title**: *On number of cyclic $n$-roots and disjointness of Fourier supports*
- **Author(s)**: Weiqi Zhou
- **Copyright**: Copyright © 2026 Weiqi Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.06335 (`arXiv:2608.06335v2`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, examples, propositions, theorems, and proof arguments across Sections 1–3 of
`bspqr.tex` (`arXiv:2608.06335`) are formalized in **Lean with
standard axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no
additional axioms.

- **Section 1 & Section 2.1 (`CyclicFourier`)**: formalizes the normalized cyclic Fourier matrix
  $F = n^{-1/2}[\zeta_n^{jk}]_{j,k \in \mathbb{Z}_n}$, forward and inverse discrete Fourier
  transforms on $\mathbb{Z}/n\mathbb{Z}$, unitarity and Parseval identities, bi-disjointness of
  time and frequency supports (`HasBiDisjointSupport`), circulant shift $T$ and modulation $M$
  with $F T x = M \hat x$, divisor subgroups $H_d$ and orthogonal subgroups $H_d^\perp = H_{n/d}$,
  the Poisson summation identity $\widehat{\mathbf{1}}_{H_d} = \frac{d}{\sqrt{n}} \mathbf{1}_{H_d^\perp}$,
  and explicit bi-disjointness proofs for `ExCR` ($n = 30$) and `ExCR2` ($n = 6$).
- **Section 1 & Section 2.2 (`CompositeDisjointness`)**: formalizes the three-factor coprime
  subgroup-difference construction on $\mathbb{Z}_{pqr}$ (`PropPQR`), the $1 + \lfloor d / 2 \rfloor$
  mutually bi-disjoint family $u^{(k)} = T^k M^{-k} \mathbf{1}_{H_d}$ for any divisor
  $1 < d < \sqrt{2n}$, Tao's prime-order additive uncertainty obstruction, and the full
  characterization `exists_biDisjointSupport_iff_isComposite` (`ThmMain`).
- **Section 2.3 (`SingleVectorSupport`, `ElementaryAbelianSupport`)**: formalizes single-vector
  self-disjoint Fourier support $\mathrm{supp}(x) \cap \mathrm{supp}(\hat x) = \emptyset$, the
  singular principal submatrix criterion (`EqCRR4`), prime non-existence via Chebotarëv's theorem,
  prime-power singularity on $\mathbb{Z}_{p^m}$ ($m \ge 2$), product-group zero-extension
  $x \mapsto (x, 0)$, all four explicit constructions on elementary abelian $p$-groups
  $\mathbb{Z}_p^d$ ($d \ge 2$) proving `PropZPD`, and bridges to the open Caragea–Lee conjecture
  (`ZMod.FourierPrincipalMinorConjecture`) and Zhou's finite abelian disjoint support conjecture
  (`ZMod.AbelianDisjointFourierSupportConjecture`). A minor scope note regarding $p = 2$ in the
  introductory remark to the proof of `PropZPD` is documented with a compiling Lean counterexample
  in `## Formalization Notes`.
- **Sections 1 & 3 (`CyclicRootsCAZAC`, `HaagerupReduction`)**: formalizes Björck's cyclic
  $n$-root equations (`EqCycR`), bi-unimodular vectors, CAZAC sequences, the four-way Fourier
  equivalence (`EqCB`), circulant complex Hadamard matrices, odd and even Gaussian CAZAC sequences,
  Björck's length-$7$ CAZAC sequence, the bijection between leading-one CAZAC sequences and
  unimodular cyclic $n$-roots (`EqR2C`, `EqCR`), and Haagerup's compactness reduction (`EqCR2`,
  `EqCR3`, `EqXYInf`, `PropCRR`) together with finiteness of cyclic $p$-roots for every prime $p$
  and unconditional validity of the Björck–Saffari conjecture (`Matrix.BjorckSaffariConjectureAt`)
  at all prime orders.

## Module Organization

| Module | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2608_06335.CyclicFourier` | Section 1 (`EqCRR`, `EqCRR2`, `ExCR`, `ExCR2`) & Section 2.1 (`EqTM`, `EqPerp`, `EqPoisson`) | `cyclicChar`, `fourierMatrix`, `fourierTransform`, `invFourierTransform`, `HasBiDisjointSupport`, `circulantShift`, `modulationOp`, `divisorSubgroup`, `orthogonalSubgroup`, `hasBiDisjointSupport_example30`, `hasBiDisjointSupport_example6` |
| `Papers.arxiv_2608_06335.CompositeDisjointness` | Section 1 (`ThmMain`) & Section 2.2 (`PropPQR`, `ThmMain` proof) | `IsComposite`, `pqrVecU`, `pqrVecV`, `exists_biDisjointSupport_mul_three_of_coprime`, `compositeFamily`, `exists_mutually_biDisjointSupport_of_dvd`, `not_exists_biDisjointSupport_of_prime`, `exists_biDisjointSupport_iff_isComposite` |
| `Papers.arxiv_2608_06335.SingleVectorSupport` | Section 2.3 (`EqCRR3`, `EqCRR4`, prime & prime-power cases, `ConjCLMP`, product zero-extension) | `HasSelfDisjointFourierSupport`, `fourierSubmatrix`, `exists_selfDisjointFourierSupport_iff_exists_det_fourierSubmatrix_eq_zero`, `not_exists_selfDisjointFourierSupport_of_prime`, `exists_selfDisjointFourierSupport_prime_pow`, `abelianFourierTransform`, `abelianZeroExtend` |
| `Papers.arxiv_2608_06335.ElementaryAbelianSupport` | Section 2.3 (`PropZPD`, `EqAB`, finite abelian conjecture) | `zpdTwoVec`, `zpdModFourOneVec`, `zpdThreeDimVec`, `zpdPlanarSubgroupDiff`, `hasAbelianSelfDisjointSupport_zpdPlanarSubgroupDiff`, `not_hasAbelianSelfDisjointSupport_zpdPlanarSubgroupDiff_two`, `exists_abelianSelfDisjointSupport_zmod_pow`, `abelianDisjointFourierSupportConjectureFor_zmod_pow` |
| `Papers.arxiv_2608_06335.CyclicRootsCAZAC` | Section 1 (`EqCycR`, `ConjBS`) & Sections 3.1–3.2 (`EqCB`, circulant Hadamard, Gaussian & Björck sequences, `EqR2C`, `EqCR`) | `IsCyclicRootVec`, `cyclicRootVecEquivMatrix`, `IsUnimodular`, `IsBiUnimodular`, `IsCAZAC`, `isCAZAC_iff_isHadamard_circulant`, `oddGaussianSeq`, `evenGaussianSeq`, `bjorckSeq7`, `cazacLeadingOneEquivUnimodularCyclicRoot` |
| `Papers.arxiv_2608_06335.HaagerupReduction` | Section 1 (`PropCRR`) & Section 3.3 (`EqCR2`, `EqCR3`, `EqXYInf`, prime finiteness) | `IsCyclicRootCoordPair`, `IsHaagerupPair`, `cyclicRootVecEquivHaagerupPair`, `haagerup_norm_sq_mul_ge`, `exists_biDisjointSupport_of_infinite_cyclicRoots`, `finite_cyclicRootVec_of_prime`, `bjorckSaffariConjectureAt_of_prime` |
| `Papers.arxiv_2608_06335` | Umbrella export | Re-exports all six paper modules |
