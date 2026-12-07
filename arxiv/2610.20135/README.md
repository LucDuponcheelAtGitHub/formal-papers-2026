# Congruences for Odd Unimodal Sequences and a Problem of Bringmann and Lovejoy

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

* **Title:** Congruences for odd unimodal sequences and a problem of Bringmann and Lovejoy
* **Authors:** Koustav Banerjee, Manosij Ghosh Dastidar
* **arXiv:** [arXiv:2610.20135v1](https://arxiv.org/abs/2610.20135v1) (`math.NT`)
* **Root module:** `Papers.arxiv_2610_20135` ([`Papers/arxiv-2610.20135.lean`](Papers/arxiv_2610_20135/))

## Source & Attribution

- **Source paper:** Koustav Banerjee and Manosij Ghosh Dastidar, *"Congruences for odd unimodal sequences and a problem of Bringmann and Lovejoy"*, [https://arxiv.org/abs/2610.20135v1](https://arxiv.org/abs/2610.20135v1) (`arXiv:2610.20135v1`).
- **Copyright:** Original paper copyright (c) 2026 Koustav Banerjee and Manosij Ghosh Dastidar.
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`, [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Warranty disclaimer (§5):** The adapted work is provided as-is without warranties of any kind.
- **Modifications:** AI-generated Lean 4 adaptation translating the paper's combinatorial objects, generating functions, $q$-series identities, Appell--Lerch proofs, and congruence theorems into Lean 4 (`Papers.arxiv_2610_20135`); no endorsement by the original authors is implied.

## Overview of Formalized Results

All compiled mathematical definitions, lemmas, propositions, theorems, corollaries, and open conjectures from `UnimodalcongruenceBL.tex` are formalized faithfully inside `namespace Papers.arxiv_2610_20135`:

| Source Label | Lean Declaration | File | Description |
| :--- | :--- | :--- | :--- |
| Eq. (1.1) | `OddUnimodalSeq`, `OddStronglyUnimodalSeq`, `ou`, `ouStar` | `Defs.lean` | Odd unimodal and odd strongly unimodal sequences of weight `n` |
| Eq. (1.2) | `ouSeries_eq_tsum`, `ouStarSeries_eq_tsum` | `GeneratingFunctions.lean` | Generating functions for `ou(n)` and `ou*(n)` |
| Eq. (1.4), $R_{M,\ell,j}$ | `S1Set`, `S2SetEps`, `S2Set`, `RParam` | `Defs.lean` | Square-class sets $S_1, S_2^{[\varepsilon]}, S_2$ and progression offset $R_{M,\ell,j}$ |
| Theorem 1.1 | `thm_BLparity` | `StronglyUnimodalCongruences.lean` | $\mathrm{ou}^*(n)$ is odd iff $6n - 2$ is a square ($n \ge 1$) |
| Theorem 1.2 | `thm_BL62` | `BringmannLovejoy.lean` | Bringmann--Lovejoy congruence $\mathrm{ou}^*(4P^2 p_{k+1}^2 n + \cdots) \equiv 0 \pmod 4$ |
| Problem 1.3, Corollary 1.8 | `cor_GD1` | `BringmannLovejoy.lean` | Complete $M = 1$ resolution of Bringmann--Lovejoy's problem for modulus $2\ell^2$ |
| Corollary 1.7 | `cor_GD2` | `BringmannLovejoy.lean` | General modulus-$2M^2\ell^2$ sharp $0 \pmod 4$ vs. infinitely often $2 \pmod 4$ dichotomy |
| Theorem 1.4 | `thm1_i`, `thm1_ii`, `thm1_iii`, `thm1` | `OddUnimodalCongruences.lean` | Parity and modulo-$4$ congruences for $\mathrm{ou}(n)$ |
| Theorem 1.5 | `thm2` | `BringmannLovejoy.lean` | Complete modulo-$2$ and modulo-$4$ classification for $\mathrm{ou}^*(n)$ ($n$ odd) |
| Corollary 1.6 | `cor1` | `BringmannLovejoy.lean` | Progression criterion $\mathrm{ou}^*(An + B) \equiv 0 \pmod 4$ ($A$ even, $B$ odd) |
| Lemma 2.1 | `lem1` | `MixedFalseTheta.lean` | Mixed false theta representation of $\mathrm{OU}(q)$ |
| Lemma 2.2 | `lem2_odd_squares`, `lem2_gauss_phi_neg`, `lem2_euler_pentagonal` | `GeneratingFunctions.lean` | Odd-squares theta, Gauss $\varphi(-q)$, and Euler pentagonal identities |
| Lemma 2.3 | `lem4`, `lem4_of_commRing` | `QuadraticPrelims.lean` | Eta-quotient generating function for $D_3(2n + 1)$ |
| Lemma 2.4 (Eqs. (2.1)–(2.3)) | `watson_W1`, `watson_W2`, `fine_identity` | `MockThetaIdentities.lean` | Watson's and Fine's third-order mock theta identities |
| Lemma 2.5 | `dissectF0`–`dissectF3`, `lem_phi4a` | `GeneratingFunctions.lean` | $4$-dissection of $(q^2; q^2)_\infty (q^4; q^4)_\infty^6 / ((q)_\infty^2 (q^8; q^8)_\infty^4)$ |
| Lemma 2.6 | `lem3` | `GeneratingFunctions.lean` | Modulo-$4$ odd-polynomial congruence $(-q; q^2)_n^2 - (-q^2; q^4)_n$ |
| Lemma 2.7 | `lem5` | `QuadraticPrelims.lean` | Jacobi's two-square divisor-sum identity $r_2(n) = 4 \sum_{d \mid n} \chi_{-4}(d)$ |
| Lemma 2.8 | `thm_d`, `odd_cPsi_iff_mem_S2Set` | `CPsiParity.lean` | Wang's parity lemma for $c_\psi(n)$ |
| Lemma 2.9 | `lemma_CC`, `c1_modEq_two_iff_mem_S2Set` | `C1Congruences.lean` | Chen--Chen modulo-$4$ characterization $c_1(n) \equiv 2 \pmod 4 \iff 6n + 1 \in S_2^{[1]}$ |
| Lemma 2.10 | `thm_apsy` | `ApsyCongruences.lean` | Andrews--Passary--Sellers--Yee congruences $4 \mid c_\omega(8n + 4), c_\omega(8n + 6)$ |
| Lemma 4.1 | `assistlem0` | `StronglyUnimodalCongruences.lean` | Modulo-$4$ dissection recursions for $c_\omega$ |
| Lemma 4.2 | `assistlem2` | `StronglyUnimodalCongruences.lean` | $\mathrm{ou}^*(n) \equiv \pm c_\omega(n) \pmod 4$ for odd $n \ge 1$ |
| Lemma 4.3 | `lem_h`, `odd_c2_iff_mem_S2Set` | `C2Parity.lean` | Parity characterization $c_2(n)$ odd iff $24n + 5 \in S_2^{[1]}$ |
| Lemma 4.4 | `assistlem1` | `COmegaCongruences.lean` | $c_\omega(n) \equiv 2 \pmod 4 \iff 3n - 1 \in S_2$ for $n \ge 1$ |
| Conjecture A, Conjecture B | `conjectureA`, `conjectureB` | `Defs.lean` | Open congruences/non-existence conjectures of Section 5 |

## Modules

- [`Papers/arxiv-2610.20135.lean`](Papers/arxiv_2610_20135/): root export module.
- [`Defs.lean`](Papers/arxiv_2610_20135/Defs.lean): combinatorial structures `OddUnimodalSeq`, `OddStronglyUnimodalSeq`, `ou`, `ouStar`, generating series, third-order mock theta series, arithmetic divisor functions, square-class sets, and Section 5 open conjecture propositions.
- [`GeneratingFunctions.lean`](Papers/arxiv_2610_20135/GeneratingFunctions.lean): combinatorial generating functions (`ouSeries_eq_tsum`, `ouStarSeries_eq_tsum`), `lem2_*`, `lem_phi4a`, `lem3`.
- [`QuadraticPrelims.lean`](Papers/arxiv_2610_20135/QuadraticPrelims.lean): `lem5`, `lem4`, `card_X3_eq`, and `odd_D3_iff` built on `TauCeti.BinaryQuadraticForm`.
- [`SquareClassSets.lean`](Papers/arxiv_2610_20135/SquareClassSets.lean): square-class characterizations modulo $24$ and Jacobi symbol criteria for $S_1$ and $S_2$.
- [`MixedFalseTheta.lean`](Papers/arxiv_2610_20135/MixedFalseTheta.lean): mixed false theta representation `lem1`.
- [`OddUnimodalCongruences.lean`](Papers/arxiv_2610_20135/OddUnimodalCongruences.lean): `thm1_i`, `thm1_ii`, `thm1_iii`, `thm1`.
- [`OpenDiscEval.lean`](Papers/arxiv_2610_20135/OpenDiscEval.lean): ring-homomorphism commutation and analytic open-disc evaluation on $\lVert z \rVert < 1 / 32$.
- [`MockThetaAnalytic.lean`](Papers/arxiv_2610_20135/MockThetaAnalytic.lean): bilateral/partial-fraction expansions of $(z; z)_\infty f(z)$ and $(z^2; z^2)_\infty \omega(z)$ on $\lVert z \rVert < 1 / 32$.
- [`MockThetaWatsonBailey.lean`](Papers/arxiv_2610_20135/MockThetaWatsonBailey.lean): bilateral expansion of $(z^4; z^4)_\infty \psi(-z)$ via Watson's Bailey-pair transformation.
- [`MockThetaWatsonTheta.lean`](Papers/arxiv_2610_20135/MockThetaWatsonTheta.lean): Jacobi theta functions `jTheta`, Appell--Lerch functions `appellLerch{A3,M3,E,F,H1}`, shift equations, and mock theta bridges.
- [`MockThetaWatsonConst.lean`](Papers/arxiv_2610_20135/MockThetaWatsonConst.lean): removable-singularity extension and Liouville constancy `appellLerchH1_eq_const` of the master invariant `appellLerchH1`.
- [`MockThetaWatsonW2.lean`](Papers/arxiv_2610_20135/MockThetaWatsonW2.lean): analytic proof of Watson's identity `evalAt_watson_W2` on $\lVert z \rVert < 1 / 32$.
- [`MockThetaWatsonProof.lean`](Papers/arxiv_2610_20135/MockThetaWatsonProof.lean): analytic proof of Watson's identity `evalAt_watson_W1` on $\lVert z \rVert < 1 / 32$ and re-export of `appellLerchH1_eq_const` and `evalAt_watson_W2`.
- [`MockThetaIdentities.lean`](Papers/arxiv_2610_20135/MockThetaIdentities.lean): `watson_W1`, `watson_W2`, and `fine_identity` over arbitrary Hausdorff commutative topological rings.
- [`C1Congruences.lean`](Papers/arxiv_2610_20135/C1Congruences.lean): `lemma_CC` and `c1_modEq_two_iff_mem_S2Set`.
- [`C2Parity.lean`](Papers/arxiv_2610_20135/C2Parity.lean): `lem_h` and `odd_c2_iff_mem_S2Set`.
- [`CPsiParitySetup.lean`](Papers/arxiv_2610_20135/CPsiParitySetup.lean), [`CPsiParityDivisors.lean`](Papers/arxiv_2610_20135/CPsiParityDivisors.lean), [`CPsiParityInvolutions.lean`](Papers/arxiv_2610_20135/CPsiParityInvolutions.lean), [`CPsiParityR2.lean`](Papers/arxiv_2610_20135/CPsiParityR2.lean), [`CPsiParityShift.lean`](Papers/arxiv_2610_20135/CPsiParityShift.lean), [`CPsiParityWatson.lean`](Papers/arxiv_2610_20135/CPsiParityWatson.lean), [`CPsiParity.lean`](Papers/arxiv_2610_20135/CPsiParity.lean): modular/combinatorial proof of `thm_d` and `odd_cPsi_iff_mem_S2Set`.
- [`ApsyCongruences.lean`](Papers/arxiv_2610_20135/ApsyCongruences.lean): `thm_apsy`.
- [`StronglyUnimodalCongruences.lean`](Papers/arxiv_2610_20135/StronglyUnimodalCongruences.lean): `assistlem0`, `assistlem2`, and `thm_BLparity`.
- [`COmegaCongruences.lean`](Papers/arxiv_2610_20135/COmegaCongruences.lean): `assistlem1`.
- [`BringmannLovejoy.lean`](Papers/arxiv_2610_20135/BringmannLovejoy.lean): `thm2`, `cor1`, `cor_GD2`, `cor_GD1`, and `thm_BL62`.

## Formalization Notes

None.
