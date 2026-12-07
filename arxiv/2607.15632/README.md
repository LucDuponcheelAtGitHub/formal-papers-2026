# Both Directions of Fuglede's Conjecture Fail in Dimension Two

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title**: *Both directions of Fuglede's conjecture fail in dimension two*
- **Author**: Tao Zhang
- **Source**: [arXiv:2607.15632v1](https://arxiv.org/abs/2607.15632) (`arXiv:2607.15632v1`, 17 July 2026)

## Source & Attribution

- **Title**: *Both directions of Fuglede's conjecture fail in dimension two*
- **Author**: Tao Zhang
- **Copyright**: Copyright © 2026 Tao Zhang, retained under the Creative Commons Attribution 4.0
  International license.
- **Source**: [https://arxiv.org/abs/2607.15632](https://arxiv.org/abs/2607.15632)
  (`arXiv:2607.15632v1`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The original work is provided "as-is" and without warranties of any
  kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the
  [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2607_15632.lean` and
  `Papers/arxiv_2607_15632/*.lean`) together with `README.md` constitute an
  AI-generated formalization adapted and translated from the mathematical statements and proofs of
  `arXiv:2607.15632v1`. No endorsement by or affiliation with the original author or copyright
  holder is implied.

## Mathematical Scope

This directory formalizes all definitions, lemmas, propositions, theorems, and corollaries of
`arXiv:2607.15632v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside namespace `Papers.arxiv_2607_15632`, establishing explicit bounded Borel
planar counterexamples to both directions of Fuglede's spectral set conjecture in $\mathbb{R}^2$
(`EuclideanSpace ℝ (Fin 2)`):

1. **Tiling does not imply spectrality in $\mathbb{R}^2$ (Section 3 & Corollary 3.5)**: an explicit
   $60$-element subset $A_- \subseteq \mathbb{Z}_{60} \times \mathbb{Z}_{12}$ (`tileMinus`) tiles
   $\mathbb{Z}_{60} \times \mathbb{Z}_{12}$ directly with a $12$-element partner $T_-$
   (`tilePartnerMinus`), yet admits no orthogonal exponential basis (`Theorem 3.1`). By
   finite-to-infinite transference (`Proposition 2.1`), there exists $k_{\mathrm{sp}} \ge 1$ such
   that for every $k \ge k_{\mathrm{sp}}$, $\Omega_-^{(k)} = A_-[k] + [0, 1)^2 \subset \mathbb{R}^2$
   is a bounded Borel union of $60 k^2$ disjoint half-open unit squares that tiles $\mathbb{R}^2$ by
   translations while failing to be spectral in $L^2(\Omega_-^{(k)})$.
2. **Spectrality does not imply tiling in $\mathbb{R}^2$ (Section 4 & Corollary 4.5)**: an explicit
   $60$-element subset $A_+ \subseteq \mathbb{Z}_{60} \times \mathbb{Z}_{12}$ (`spectralPlus`) has
   an explicit $60$-element spectrum $\Lambda_+$ (`spectrumPlus`), yet fails to tile
   $\mathbb{Z}_{60} \times \mathbb{Z}_{12}$ (`Theorem 4.1`). At block scale $k = 97 > 8 \cdot 60
   \cdot 12 / 60 = 96$, the bounded planar set $\Omega_+^{(97)} = A_+[97] + [0, 1)^2 \subset
   \mathbb{R}^2$ (`planarSpectralPlus97`), consisting of $564{,}540$ pairwise disjoint half-open
   unit squares, is spectral with explicit Lebesgue spectrum $\Lambda_+[97] + \mathbb{Z}^2$ yet does
   not tile $\mathbb{R}^2$ by translations.
3. **Failure of Fuglede's conjecture in dimension two (Theorem 1.1)**: combining both constructions
   establishes `exists_planar_tile_not_spectral_and_spectral_not_tile` and refutes
   `MeasureTheory.FugledeConjecture 2` (`not_fugledeConjecture_two`).

## Section-to-Module Mapping

| Source section (`arXiv:2607.15632v1`) | Lean 4 module | Contents |
| --- | --- | --- |
| §§1–2, §2.1, §§3–4 carriers | `Papers/arxiv_2607_15632/Defs.lean` | Direct-sum group tiling (`IsDirectSum`, `IsGroupTile`), Pontryagin dual character sums and finite spectrality (`charSum`, `zeroSet`, `IsDualSpectrum`, `IsSpectralFinite`), rank-two self-duality (`prodZModDualEquiv`, `fourierInd`, `IsSpectrum2D`, `isSpectrum2D_comm`), layer-amplification principles (Lemmas 2.3 and 2.4), discrete block and Euclidean unit-square lifts (`blockLift`, `spectrumLift`, `torusPreimage`, `cubeLift`), the $12$-point seed graph $E \subset \mathbb{Z}_{12}^2$, and the Chinese remainder isomorphisms $\Phi, \Psi$. |
| §2 (Proposition 2.1(i)–(ii)) | `Papers/arxiv_2607_15632/TransferenceLattice.lean` | Explicit torus spectrum lift $\Lambda[k] \subset \mathbb{T}^2$, asymptotic spectral equivalence between $A \subseteq \mathbb{Z}_{n_1} \times \mathbb{Z}_{n_2}$ and $A[k] \subset \mathbb{Z}^2$, forward periodic lattice tiling, and quantitative non-tiling transference for $k > \max\{2, 8 n_1 n_2 / \lvert A \rvert\}$. |
| §2 (Proposition 2.1(iii)) | `Papers/arxiv_2607_15632/TransferenceEuclidean.lean` | Explicit Euclidean Lebesgue spectrum lift $\Lambda + \mathbb{Z}^2 \subset \mathbb{R}^2$, two-way spectral equivalence (`isSpectralZ2_iff_isSpectralSet_cubeLift`), and two-way translational tiling equivalence (`tilesZ2_iff_isTranslationalTile_cubeLift`) between nonempty finite $F \subset \mathbb{Z}^2$ and $F + [0, 1)^2 \subset \mathbb{R}^2$. |
| §3 (Theorem 3.1, Lemma 3.2, Propositions 3.3–3.4) | `Papers/arxiv_2607_15632/TileNotSpectral.lean` | Tiling complements $B_0, B_1, B_2 \subset \mathbb{Z}_{12}^2$ of $E$, six-class parity proof of no common spectrum, $5$-layer amplification $\widetilde{A}_- \subset \mathbb{Z}_{12}^2 \times \mathbb{Z}_5$, and explicit $60$-point non-spectral tile $A_- \subset \mathbb{Z}_{60} \times \mathbb{Z}_{12}$. |
| §4 (Theorem 4.1, Lemma 4.2, Propositions 4.3–4.4) | `Papers/arxiv_2607_15632/SpectralNotTile.lean` | Spectra $V_0, V_1, V_2 \subset \mathbb{Z}_{12}^2$ of $E$, quotient parity proof of no common tiling complement, $5$-layer amplification $\widetilde{A}_+ \subset \mathbb{Z}_{12}^2 \times \mathbb{Z}_5$, and explicit $60$-point non-tiling spectral set $A_+ \subset \mathbb{Z}_{60} \times \mathbb{Z}_{12}$. |
| §1, §2, §§3–4 (Theorem 1.1, Proposition 2.1, Corollaries 3.5 & 4.5) | `Papers/arxiv_2607_15632/MainTheorems.lean` | Bundled transference theorems, planar non-spectral tile family $\Omega_-^{(k)}$, explicit $564{,}540$-square planar spectral non-tile $\Omega_+^{(97)}$, Theorem 1.1, and `not_fugledeConjecture_two`. |
| Paper umbrella | `Papers/arxiv_2607_15632.lean` | Public re-export of all modules for `arXiv:2607.15632v1`. |
