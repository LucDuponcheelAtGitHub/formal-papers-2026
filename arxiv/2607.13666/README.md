# Spectral and Additive Combinatorial Methods for Cycles and Absorbing Sets in Lifted-Product Quantum LDPC Codes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Aida Abiad and Nichola Castriota**, *"Spectral and Additive Combinatorial Methods for Cycles and Absorbing Sets in Lifted-Product Quantum LDPC Codes"*, `arXiv:2607.13666v1` (2026).

## Formalization Notes

Source paper: Aida Abiad and Nichola Castriota, *"Spectral and Additive Combinatorial Methods for Cycles and Absorbing Sets in Lifted-Product Quantum LDPC Codes"*, `arXiv:2607.13666v1` (2026).

1. **Figure 1(c) caption (§2.2.1, `main.tex`, line 349, `arXiv:2607.13666v1`)**:
   - **Statement in source**: On the `(3, 3)`-regular `4 × 4` Tanner graph of Figure 1 (where `v_i` is adjacent to `c_j` for all `j ≠ i`), panel (c) highlights the full variable-node set `S = {v_1, v_2, v_3, v_4}`. While the subcaption at line 347 accurately notes that `{v_1, …, v_4}` is a `(4, 4)`-trapping set that is *not* absorbing (`e_{v_i} = 0 < 3 = o_{v_i}`), the main caption summary at line 349 states that "(c) is trapping but neither stopping nor absorbing."
   - **Note**: By Definition 2.4 (§2.2.1), a subset `S ⊆ V` is a stopping set if every check node in `N(S)` has at least two neighbors in `S`. For `S = {v_1, v_2, v_3, v_4}`, every check node `c_1, c_2, c_3, c_4` has induced degree `3 ≥ 2` in `G_S`, so `S` is a stopping set.
   - **Formal verification**: In `Papers/arxiv_2607_13666/Substructures.lean` (`namespace Papers.arxiv_2607_13666`), `fig1SetC` models `{v_1, v_2, v_3, v_4}` on `tannerGraph fig1Matrix`. We verify the accurate subcaption claims in `isTrappingSet_tannerGraph_fig1Matrix_fig1SetC` and `not_isAbsorbingSet_tannerGraph_fig1Matrix_fig1SetC`, and prove `checkInducedDeg_tannerGraph_fig1Matrix_fig1SetC` (`= 3` for all checks) and `isStoppingSet_tannerGraph_fig1Matrix_fig1SetC` (`IsStoppingSet (tannerGraph fig1Matrix) fig1SetC`).

## Source & Attribution

- **Title**: *Spectral and Additive Combinatorial Methods for Cycles and Absorbing Sets in Lifted-Product Quantum LDPC Codes*
- **Author(s)**: Aida Abiad, Nichola Castriota
- **Copyright**: Copyright © 2026 Aida Abiad, Nichola Castriota (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.13666 (`arXiv:2607.13666v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, example, remark, lemma, proposition, theorem, and corollary in `main.tex` (`arXiv:2607.13666v1`) is formalized inside `namespace Papers.arxiv_2607_13666` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or unproved conjecture hypotheses.

## Module Map

- **`Papers/arxiv_2607_13666.lean`**: Root umbrella module re-exporting all submodules.
- **`Papers/arxiv_2607_13666/TannerGraphs.lean`** (§2.1–2.2, §2.4.3, §4.3 Lemma 4.8):
  Bipartite adjacency and biadjacency block decompositions (Definition 2.1), closed-walk trace identities (Theorem 2.1, Lemma 2.2), the Halford–Chugg bipartite `4`-cycle trace formula (Lemma 4.8), biregular Tanner graphs (Definition 2.3), and LDPC parity-check matrices and code families (Definition 2.2).
- **`Papers/arxiv_2607_13666/Substructures.lean`** (§2.2.1, Figure 1):
  Stopping sets and stopping distance (Definition 2.4), `(a, b)`-trapping sets (Definition 2.5), elementary, leafless, and non-elementary trapping sets (Definition 2.6), the variable-node graph `G^{VN}` (Definition 2.7), `(a, b)`-absorbing sets (Definition 2.8), minimum-distance comparison bounds (`stoppingDistance_tannerGraph_le_hammingMinDist` and strict separation witness), and the Figure 1 hierarchy witnesses.
- **`Papers/arxiv_2607_13666/LiftedProduct.lean`** (§2.3, §3.1–3.4):
  Calderbank–Shor–Steane (CSS) quantum codes (Definition 2.9, Equation (1)), QLDPC codes and syndrome degeneracy (Definition 2.10, §2.3.3), Panteleev–Kalachev lifted-product CSS codes over finite abelian groups (Definition 3.1), generalized bicycle (GB) codes (Example 3.1), quasi-cyclic generalized hypergraph product (QC-GHP) codes and degree/biregularity preservation (Example 3.2, §3.3), and the running `[[48, 6, 8]]` GB and `[[882, 24, d]]` QC-GHP examples (Figure 2).
- **`Papers/arxiv_2607_13666/SpectralTrace.lean`** (§2.4.1–2.4.2, §4.1–4.2.1):
  Discrete Fourier transform and Parseval identity over `ZMod ℓ` (§2.4.1, Equation (2)), unitary diagonalization of circulant matrices (§2.4.2, Equation (3)), DFT block-diagonalization of `H_X` and `H_X H_Xᵀ` (Equation (4), Figure 3), the spectral trace formula for QC-GHP codes (Theorem 4.1, Equations (5)–(6), Remark 4.2), and the scalar trace formula for GB codes (Corollary 4.3, Equation (7)).
- **`Papers/arxiv_2607_13666/GHP882Spectral.lean`** (§4.2.2):
  Simultaneous Fourier diagonalization of the `7 × 7` protograph blocks `A(ω^j)` for the `[[882, 24, d]]` QC-GHP code, closed-form eigenvalues `μ_{j, m}` and the `441`-term scalar trace sum (Example 4.1), exact `k = 1` (`2646`) and `k = 2` (`21168`) moment identities via character orthogonality, and unconditional proofs of `cycleCount 4 = 0`, `egirth = 6`, and `girth = 6` (Corollary 4.4).
- **`Papers/arxiv_2607_13666/AdditiveEnergy.lean`** (§4.3):
  Difference multiplicities, additive energy, and cross-energy bridged to `Finset.addEnergy` (§4.3), Fourier–Parseval fourth-moment identities (Lemma 4.6), the closed-form `4`-cycle count for GB codes (Proposition 4.9) instantiated on the `[[48, 6, 8]]` GB code (`C_4 = 84`) and a girth-`6` GB witness, the joint Sidon characterization of girth `≥ 6` bridged to `Set.IsAddSidon` (Corollary 4.11), and additive `3`-energies for `6`-cycle trace moments (§4.3).
- **`Papers/arxiv_2607_13666/AbsorbingSets.lean`** (§4.4):
  Single-check vs. three-check triangle classification in `G^{VN}`, the Wang–Dolecek–Wesel bijection between elementary `(3, 3)`-absorbing sets and `6`-cycles in girth-`≥ 6`, column-weight-`3` Tanner graphs (Lemma 4.14), the binomial trace formula for `A_{VN}^k` (Lemma 4.15), the triangle decomposition of `N_6(G)` (Lemma 4.16), and the QC-GHP spectral `(3, 3)`-absorbing-set formula (Proposition 4.17) with biregular, GB, and `[[882, 24, d]]` specializations (`8820` single-check triangles, cubic moment `201096`, and `882` elementary `(3, 3)`-absorbing sets).
- **`Papers/arxiv_2607_13666/StoppingDistance.lean`** (§5):
  Haemers' bipartite expander mixing lemma, the DFT second-singular-value formula, the spectral quadratic stopping-set bound and root dichotomy (Proposition 5.1), and the applicability-regime analysis (Remark 5.2), establishing both vacuity in the `r₁ ≥ 2` / `[[882, 24, d]]` setting and a non-vacuous QC-GHP witness where `σ₂(H_X)² < γ / 2` forces `stoppingDistance = 2`.
