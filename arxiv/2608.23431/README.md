# Makhlin Polytopes are Demazure String Polytopes (`arXiv:2608.23431v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ghislain Fourier, *"Makhlin polytopes are Demazure string polytopes"* (`arXiv:2608.23431v1`, 2026-08-24), in `Papers.arxiv_2608_23431`.

## Source & Attribution

- **Title**: *Makhlin polytopes are Demazure string polytopes*
- **Author(s)**: Ghislain Fourier
- **Copyright**: Copyright © 2026 Ghislain Fourier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.23431v1 (`arXiv:2608.23431v1`, submitted 2026-08-24); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2608_23431.FflvDemazureStringEquivHypothesis` (`hCFL`, Theorem 2.1) — Cleusters, Fourier, and Lerner, *FFLV polytopes are string polytopes* (`arXiv:2402.01492`, Theorem 3.1), passed explicitly in `Papers.arxiv_2608_23431.phiFFLVEquiv_image_makhlinPolytope`, `Papers.arxiv_2608_23431.phiStringEquiv_image_makhlinPolytope`, `Papers.arxiv_2608_23431.makhlinPolytope_equiv_demazureStringPolytope`, `Papers.arxiv_2608_23431.phiStringZ_image_makhlinLatticePts`, `Papers.arxiv_2608_23431.makhlinSemigroupEquivStringSemigroup`, and `Papers.arxiv_2608_23431.closure_stringGeneratorSet_eq_top`.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, examples, and diagrams compiled in `main.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Unconditional** (no external `Prop` hypotheses):
  - All definitions and algebraic/combinatorial maps (`Defs.lean`).
  - Last-weight translation parity (Lemma 2.2), Makhlin–FFLV diagonal comparison (Proposition 2.3), spin-direction $\varepsilon$-coordinate identity, $B/C$ similarity identification $\Gamma_n = 2 D_n^{-1}$ (Lemma 3.3), short/off-diagonal coordinate counts $n$ and $n^2 - n$, and diagonal cancellation (Remark 4.3) (`MakhlinComparison.lean`).
  - Weighted $B/C$ similarity for string and Demazure string polytopes (Proposition 3.1), prefix projection commutation (`truncPrefix_bcSimilarityMap`), weight-lift similarity (`bcSimilarityWeight_bLiftWeight`), explicit 9-inequality rank-3 example (Example 3.2), rank-2 spin lattice count (`ncard_makhlinLatticePts_rankTwo_spin`), and the unconstrained-projection counterexample (`errata_unconstrained_projection_counterexample`) (`SimilarityAndExample.lean`).
  - Integrality and unimodularity of $U_n = D_n X_n D_n^{-1}$ (Proposition 4.1), integrality and additivity of $c_\lambda = \frac{1}{2} D_n t_{n,\mu}$ (Proposition 4.2), commutativity of Figure 1, unimodularity and additivity of $\Phi_{n,\lambda}$, and non-vacuity witness `main_theorem_hypotheses_nonvacuous` (`MainTheorem.lean`).
  - Lattice-point addition inclusions (`makhlinLatticePts_add_subset`, `stringLatticePts_add_subset`), integer map additivity (`phiStringZ_add_apply`), Makhlin semigroup generation in degrees $\omega_1, \ldots, \omega_n, 2\omega_n$ (`closure_makhlinGeneratorSet_eq_top`), lifted weight formulas (`bLiftWeight_single_one`, `bLiftWeight_single_two`), and $P_{\mathrm{Mak}}^{B_n}(2\omega_n) = 2 P_{\mathrm{Mak}}^{B_n}(\omega_n)$ (`SemigroupAndGenerators.lean`).
- **Assuming `Papers.arxiv_2608_23431.FflvDemazureStringEquivHypothesis`** (explicit `Prop` hypothesis for Theorem 2.1, the type-$C$ FFLV–string bridge):
  - Main unimodular affine equivalence (Theorem 1.1), lattice bijection (Equation (13)), semigroup isomorphism (Corollary 5.1), and Demazure string semigroup generation (Corollary 5.2).

## Formalization Notes

1. **Unconstrained prefix projection vs. zero-tail slice for Demazure string polytopes (`main.tex:152-156`, `main.tex:361-365`, `arXiv:2608.23431v1`):**
   - Section 2.1 (`main.tex:152-156`) defines the Demazure string polytope $Q_{\mathbf{i}}^X(\eta)$ as the unconstrained projection $\pi_L\bigl(Q_{\widehat{\mathbf{i}}}^X(\eta)\bigr)$ of the full string polytope onto its first $L$ coordinates, and Proposition 3.1 (`main.tex:361-365`) uses the same projection map $\pi_L$.
   - Under unconstrained coordinate projection (`DemazureString.projectedStringPolytope`), integer points from paths outside the Demazure crystal $B_w(\eta)$ can survive projection onto the first $L$ coordinates, so Theorem 1.1 fails at $n = 2$ and $\lambda = \omega_2^{B_2}$. Under standard Lean axioms, `Papers.arxiv_2608_23431.ncard_makhlinLatticePts_rankTwo_spin` proves that $P_{\mathrm{Mak}}^{B_2}(\omega_2)$ has exactly `4` integer lattice points, whereas `Papers.arxiv_2608_23431.errata_unconstrained_projection_counterexample` proves that for type $B_3$, $\widetilde{\lambda} = \omega_3^{B_3}$, and $\mathbf{w}_2 = (2, 1, 2, 0)$ (0-based Bourbaki indices), every reduced longest-element extension $\mathbf{w}_2 \mathbin{\Vert} \mathrm{tail}$ yields an unconstrained projection containing all `4` Demazure tuples together with the non-Demazure tuple `[0, 0, 0, 1]` (at least `5` integer points).
   - The formalization adopts the standard zero-tail slice $Q_{\mathbf{i}}^X(\eta) = \{x \in \mathbb{R}^L \mid (x, 0) \in Q_{\widehat{\mathbf{i}}}^X(\eta)\}$ (`DemazureString.demazureStringPolytope`), whose lattice points parametrize the Demazure crystal (`TauCeti.LSPath.mem_crystalDemazureSet_iff_stringCoord_tail_eq_zero`), and proves Proposition 3.1, Theorem 1.1, and Corollaries 5.1–5.2 under this definition.

## Indexing Conventions

- Simple roots and fundamental weights follow 0-based Bourbaki numbering `Fin n` (so Bourbaki indices $1, \ldots, n$ correspond to `0, ..., n - 1`, odd lifted indices $2i - 1$ correspond to `2 * i`, and type $B$ / $C$ short/long simple root lies at `n - 1` / `m - 1`).
- In `TauCeti.DynkinType`, `CartanMatrix.B m j i` equals $\langle \alpha_j, \alpha_i^\vee \rangle = \text{P.coroot'} \; \alpha_i \; (\text{P.root} \; \alpha_j)$, matching the paper's convention $a_{ij} = \langle \alpha_j, \alpha_i^\vee \rangle$.

## Module Map (`Papers.arxiv_2608_23431`)

- `Papers/arxiv_2608_23431/Defs.lean`: Ambient dimensions (`rankM`, `dimN`), diagonal maps (`makhlinDiagEquiv`, `makhlinHalfDiagEquiv`), FFLV-transported $B/C$ similarity (`gammaFFLVEquiv`), fundamental weight maps (`cWeightOfBWeight`, `cWeightOfBWeightR`, `bLiftWeight`, `epsCoordOfBWeight`, `epsCoordOfCWeight`), type-$C$ FFLV–string hypothesis (`FflvDemazureStringEquivHypothesis`, Theorem 2.1), composite affine map $\Phi_{n,\lambda}$ (`compositeIntMatrix`, `compositeLinearGL`, `compositeFundTranslation`, `compositeTranslation`, `phiFFLVEquiv`, `phiStringEquiv`), lattice sets (`makhlinLatticePts`, `stringLatticePts`), and semigroups (`makhlinSemigroup`, `stringSemigroup`).
- `Papers/arxiv_2608_23431/MakhlinComparison.lean`: Last-weight translation parity (Lemma 2.2), Makhlin–FFLV polytope comparison (Proposition 2.3), spin-direction identity, $\Gamma_n = 2 D_n^{-1}$ (Lemma 3.3), diagonal counts, and cancellation identities (Remark 4.3).
- `Papers/arxiv_2608_23431/SimilarityAndExample.lean`: Weighted $B/C$ similarity (Proposition 3.1), explicit rank-3 $B_5 / C_5$ highest-weight example (Example 3.2), rank-2 spin lattice count, and unconstrained-projection counterexample.
- `Papers/arxiv_2608_23431/MainTheorem.lean`: Integrality and unimodularity of $U_n$ (Proposition 4.1), integrality and additivity of $c_\lambda$ (Proposition 4.2), commutative square (Figure 1), main theorem (Theorem 1.1), and non-vacuity witness.
- `Papers/arxiv_2608_23431/SemigroupAndGenerators.lean`: Integer map `phiStringZ`, lattice bijection (Equation (13)), semigroup isomorphism $\Sigma_{\mathrm{Mak}} \simeq \Sigma_{\mathrm{Str}}$ (Corollary 5.1), generator degrees $\omega_1, \ldots, \omega_n, 2\omega_n$ (Corollary 5.2), lifted degree formulas, and $P_{\mathrm{Mak}}^{B_n}(2\omega_n) = 2 P_{\mathrm{Mak}}^{B_n}(\omega_n)$.

Reusable combinatorial polytope and crystal-theoretic machinery resides in `PaperLib.Combinatorics.LatticePolytope.*` and `PaperLib.RepresentationTheory.Crystal.*`.
