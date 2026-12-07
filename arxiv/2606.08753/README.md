# Formalization of `arXiv:2606.08753v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pawel Nurowski, *Tight-Binding Spectra of Finite Incidence Geometries:
From Spatial Localization to $SU(6)$ Flavor Symmetry* (`arXiv:2606.08753v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s, using canonical shared incidence-configuration (`Configuration.leviGraph`,
`Configuration.CyclicLine`), Kneser-graph (`SimpleGraph.kneserGraph`), cubic-surface
(`AlgebraicGeometry.standardSixTupleA`, `standardSixTupleB`, `standardResidualLine`),
projective-plane (`ℙ ℝ (Fin 3 → ℝ)`), and linear-algebra (`SimpleGraph.adjMatrix`,
`Module.End.eigenspace`) carriers.

Five localized discrepancies in the source preprint are formally disproved and sharply repaired;
see [Formalization Notes](#formalization-notes) for exact line-level citations and formal statements.

## Module Structure

- [`Papers/arxiv-2606.08753.lean`](Papers/arxiv_2606_08753/) — Umbrella module re-exporting all
  formalized sections.
- [`Defs.lean`](Papers/arxiv_2606_08753/Defs.lean) — Tight-binding Hamiltonian `tightBindingOp` on finite bipartite Levi
  graphs `Configuration.leviGraph P L`, Hermiticity, bipartite chiral symmetry (`chiralOp`,
  `chiralEigenspaceEquiv`), point/line eigenstate lifts (`bipartitePointLift`,
  `bipartiteLineLift`), flat-band decoupling (`ker_tightBindingOp_eq_sup`), standard Hermitian
  inner product (`innerProd`, `sqNorm`), general spectral completeness criterion
  (`spectrum_complete_of_finrank_sum`), graph-automorphism equivariance (`leviPermOp`), and
  non-Hamiltonicity of unequal bipartite Levi graphs (`not_exists_hamiltonian_cycle_leviGraph`).
- [`Desargues.lean`](Papers/arxiv_2606_08753/Desargues.lean) — Part I (§1, §2.1, Fig. 1 Left): canonical $K_5$ pair/triple
  Desargues $10_3$ configuration, explicit isomorphism to the Figure 1 Left TikZ Levi graph
  (`desarguesFigIso`), $S_5$ collineation group (`desarguesCollineationEquiv`) and absence of
  cyclic $\mathbb{Z}_{10}$ translational symmetry (`not_exists_orderOf_ten_pointEquiv`), all 10
  explicit point-sublattice generators (`desarguesPointGen`), normalized eigenstates, and complete
  spectral decomposition `{-3t, -2t, -t, t, 2t, 3t}` with exact multiplicities `(1, 4, 5, 5, 4, 1)`
  (`desargues_spectrum_complete`).
- [`Kantor.lean`](Papers/arxiv_2606_08753/Kantor.lean) — Part I (§1, §2.2, §3, Fig. 1 Right): Kantor cyclic $10_3$
  configuration via `Configuration.CyclicLine 10 {0, 1, 3}`, $\mathbb{Z}_{10}$ translational
  symmetry (`kantorShiftHom`), non-vanishing structure factor (`kantorStructureFactor_ne_zero`),
  exact $2 \times 2$ Bloch reduction, orthonormal 20-state Bloch basis and dispersion
  `±t |1 + e^{i 2πk/10} + e^{i 6πk/10}|` (`kantor_hasEigenvalue_iff`), Bloch sign correction
  (`kantor_bloch_literal_sign_erratum`), explicit straight-line realization in `ℙ ℝ (Fin 3 → ℝ)`
  (`kantor_realizable_in_RP2`) together with impossibility of a $\mathbb{Z}_{10}$-equivariant
  projective realization in `ℙ ℂ (Fin 3 → ℂ)` (`kantor_no_cyclic_collineation_realization`), and
  pure-gauge complex-phase unitary equivalence (`kantorGaugeOp_pureGauge_hasEigenvalue_iff`).
- [`Schlafli.lean`](Papers/arxiv_2606_08753/Schlafli.lean) — Part II (§4, §5, Fig. 2) and Part III (§8–§9): Schläfli
  double six $(12_5, 30_2)$ configuration, 42-vertex / 60-edge Levi graph, non-Hamiltonicity
  (`schlafli_no_hamiltonian_cycle`), exact automorphism group $S_6 \times \mathbb{Z}_2$
  (`schlafliLeviAutEquiv`, order 1440), coupled Schrödinger equations and reduced squared line
  matrix `[[5I_6, J_6 - I_6], [J_6 - I_6, 5I_6]]`, explicit isotropic/tensor/vector multiplets,
  exact flat-band splitting `20 = 19 + 1` with disproofs of $A_i = B_j = 0$ and 20-rectangle
  spanning (`schlafli_flatBand_lineAmplitudes_not_all_zero`,
  `schlafli_fourCycle_span_finrank_eq_nineteen`, `schlafli_flatBand_decomposition`), complete
  spectral theorem `{-√10 t, -√6 t, -2t, 0, 2t, √6 t, √10 t}` with multiplicities
  `(1, 5, 5, 20, 5, 5, 1)` (`schlafli_spectrum_complete`), $\binom{6}{3} = 20$ baryon-multiplet
  dimension match, non-Hermitian $-i\Gamma$ flat-band shift, and bridge to the cubic-surface
  double six (`schlafli_delPezzo_incidence`).
- [`CremonaRichmond.lean`](Papers/arxiv_2606_08753/CremonaRichmond.lean) — Part IIa (§6–§7) and Part III (§10):
  Cremona–Richmond $15_3$ configuration (15 pairs and 15 synthemes on `Fin 6`), generalized
  quadrangle $GQ(2,2)$ (`cremona_gq22_axiom`), Tutte 8-cage girth 8 (`egirth_cremonaLeviGraph`),
  collineation group $S_6$ (`cremonaCollineationEquiv`, order 720) vs. order-1440 full Levi graph
  automorphism group via explicit outer-automorphism duality (`cremonaDuality`,
  `card_cremonaLeviAut`, `cremona_leviAut_not_iso_permSix`), exact Kneser graph $KG(6,2)$
  reduction (`incidenceMatrix_mul_transpose_cremona`), 9-dimensional zero-diagonal symmetric
  zero-row-sum tensor parameter space (`finrank_cremonaTensorSpace`), complete 30-dimensional
  spectral theorem `{-3t, -2t, 0, 2t, 3t}` with multiplicities `(1, 9, 10, 9, 1)`
  (`cremona_spectrum_complete`), exact flat-band norm identity `‖ψ_v‖² = 4‖v‖²`
  (`cremonaPlaneFlatMode_sqNorm`, `cremona_flatBand_normalization_erratum`), and completion to the
  27 lines of the cubic surface (`cubicSurface27LinesEquiv`, `card_cubicSurface_27_lines`).

## Scope Notes

Section 11 (*Conclusions*) is a prose summary of the preceding sections and introduces no new
mathematical claims beyond those formalized above. Qualitative physical interpretations in Part III
(hadronization timescales and quark-flavor analogies) are represented through their underlying
combinatorial and representation-theoretic identities (`S_6 × ℤ_2` symmetry, $\binom{6}{3} = 20$
flat-band dimension, $-i\Gamma$ non-Hermitian shift, and the $12 + 15 = 27$ cubic-surface line
decomposition).

## Source & Attribution

- **Title**: *Tight-Binding Spectra of Finite Incidence Geometries: From Spatial Localization to $SU(6)$ Flavor Symmetry*
- **Author(s)**: Pawel Nurowski
- **Copyright**: Copyright © 2026 Pawel Nurowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.08753 (`arXiv:2606.08753v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This note records five localized mathematical discrepancies identified during the formalization of
Pawel Nurowski, *Tight-Binding Spectra of Finite Incidence Geometries: From Spatial Localization to
$SU(6)$ Flavor Symmetry* (`arXiv:2606.08753v1`, compiled source
`Cremona_Richmond.tex`). Each item is formally disproved and
repaired under standard Lean axioms; the paper's core spectral decompositions and multiplicities
remain valid.

1. **Schläfli double six $E = 0$ flat-band localization and 4-cycle basis count**
   (`Cremona_Richmond.tex:366-370`, `arXiv:2606.08753v1`).
   - **Compiled claim**: For $E = 0$, the coupled eigenvalue equations are stated to force all 12
     line amplitudes to vanish ($A_i = B_j = 0$), confining the entire 20-dimensional zero-energy
     null space to the 30 intersection points and spanning it by 20 linearly independent 4-cycle
     (rectangle) modes $|p_{ij}\rangle - |p_{kj}\rangle + |p_{km}\rangle - |p_{im}\rangle$.
   - **Discrepancy**: Setting $E = 0$ in Eq. (1) yields $A_i + B_j = 0$ for all $i \neq j$, whose
     general solution is $A_i = c$, $B_j = -c$ ($c \in \mathbb{C}$), not $A_i = B_j = 0$. The
     nonzero line-localized antisymmetric singlet $\sum_{i=1}^6 |l_i\rangle - \sum_{j=1}^6 |L_j\rangle$
     lies in $\ker(\hat{H})$ with $A_i = 1 \neq 0$ and $B_j = -1 \neq 0$. Moreover, the $12 \times 30$
     incidence matrix has rank $11$ (not $12$), so the point-localized kernel $\ker_{\mathcal{P}}(\hat{H})$
     and the span of all 4-cycle modes both have dimension $19$ rather than $20$.
   - **Formal disproof and repair**:
     - `Papers.arxiv_2606_08753.schlafli_flatBand_lineAmplitudes_not_all_zero` (disproof of
       $A_i = B_j = 0$),
     - `Papers.arxiv_2606_08753.schlafli_fourCycle_span_finrank_eq_nineteen` (disproof of 20
       linearly independent 4-cycle modes; exact dimension is $19$),
     - `Papers.arxiv_2606_08753.schlafli_flatBand_decomposition` (sharp repair:
       $\ker(\hat{H}) = \ker_{\mathcal{P}}(\hat{H}) \oplus \ker_{\mathcal{L}}(\hat{H})$ has total
       dimension $20 = 19 + 1$, spanned by $19$ linearly independent 4-cycle point modes together
       with the unique line-localized antisymmetric singlet).

2. **Real projective straight-line realizability of Kantor's cyclic $10_3$ configuration**
   (`Cremona_Richmond.tex:231`, `arXiv:2606.08753v1`).
   - **Compiled claim**: Section 3 states that the cyclic $10_3$ configuration (defined in Fig. 1
     and Section 2.2 by lines $\{n, n+1, n+3\} \bmod 10$) cannot be drawn in $\mathbb{R}\mathbb{P}^2$
     with straight lines.
   - **Discrepancy**: The cyclic $\{0, 1, 3\} \bmod 10$ configuration admits explicit straight-line
     realizations in $\mathbb{Q}\mathbb{P}^2 \subset \mathbb{R}\mathbb{P}^2$ with 10 distinct
     points, 10 distinct lines, and zero accidental collinearities. (Schröter's 1889 theorem
     concerns the unique non-realizable $10_3$ configuration $(10_3)_4$, which is not cyclic.)
     What genuinely fails is the existence of a $\mathbb{Z}_{10}$-equivariant projective realization
     generated by an order-10 collineation (in either $\mathbb{R}\mathbb{P}^2$ or
     $\mathbb{C}\mathbb{P}^2$).
   - **Formal disproof and repair**:
     - `Papers.arxiv_2606_08753.kantor_realizable_in_RP2` (explicit integer-coordinate realization
       in `ℙ ℝ (Fin 3 → ℝ)` with exact incidence and no extra collinearities),
     - `Papers.arxiv_2606_08753.kantor_no_cyclic_collineation_realization` (sharp repair: no
       projective collineation `[T] ∈ PGL(3, ℂ)` of order dividing 10 generates a realization of
       Kantor's cyclic $10_3$ configuration).

3. **Sign pairing in Kantor's Bloch wave eigenstates**
   (`Cremona_Richmond.tex:221-223`, `arXiv:2606.08753v1`).
   - **Compiled claim**: Line 221 correctly derives $B_k = \mp e^{i\theta_k} A_k$ for
     $E_k = \pm t|f_k|$, but line 223 writes
     $|\psi_k^\pm\rangle = \frac{1}{\sqrt{20}} \sum_{n=0}^9 e^{i 2\pi k n/10}(|p_n\rangle \pm e^{i\theta_k}|l_n\rangle)$
     with $\pm$ instead of $\mp$.
   - **Discrepancy**: With the $+$ sign on lines, the state satisfies
     $\hat{H}|\psi_k^{\text{lit},+}\rangle = (-t|f_k|)|\psi_k^{\text{lit},+}\rangle \neq (+t|f_k|)|\psi_k^{\text{lit},+}\rangle$
     for all $t > 0$ and $k \in \{0, \dots, 9\}$ (since $f_k \neq 0$).
   - **Formal disproof and repair**:
     - `Papers.arxiv_2606_08753.kantor_bloch_literal_sign_erratum`,
     - `Papers.arxiv_2606_08753.tightBindingOp_kantorBlochState_true` and
       `Papers.arxiv_2606_08753.tightBindingOp_kantorBlochState_false` (repaired $\mp$ sign).

4. **Automorphism group of the Cremona–Richmond Levi graph (Tutte 8-cage)**
   (`Cremona_Richmond.tex:386`, `arXiv:2606.08753v1`).
   - **Compiled claim**: Line 386 identifies the 30-vertex, 45-edge bipartite Levi graph as the
     Tutte 8-cage and states that its global automorphism group is isomorphic to $S_6$.
   - **Discrepancy**: The bipartition-preserving collineation group of the incidence geometry
     $GQ(2,2)$ is indeed isomorphic to $S_6$ (order $720$), whereas the full graph automorphism
     group of the Tutte 8-cage includes bipartition-reversing dualities induced by the outer
     automorphism of $S_6$ (via the 6 synthematic totals / 1-factorizations of $K_6$) and therefore
     has order $1440 \neq 720$.
   - **Formal disproof and repair**:
     - `Papers.arxiv_2606_08753.cremonaCollineationEquiv` and
       `Papers.arxiv_2606_08753.card_cremonaCollineation` ($\operatorname{Collineation}(GQ(2,2)) \cong S_6$, order $720$),
     - `Papers.arxiv_2606_08753.card_cremonaLeviAut` ($|\operatorname{Aut}(\text{Tutte 8-cage})| = 1440$) and
       `Papers.arxiv_2606_08753.cremona_leviAut_not_iso_permSix` (disproof of $\operatorname{Aut}(\text{Tutte 8-cage}) \cong S_6$).

5. **Normalization prefactor of the Cremona–Richmond plane-localized flat-band states**
   (`Cremona_Richmond.tex:405`, `arXiv:2606.08753v1`).
   - **Compiled claim**: For a traceless vector $\vec{v} \in \mathbb{C}^6$, line 405 writes the
     plane-localized $E = 0$ eigenstate with the fixed prefactor $\frac{1}{\sqrt{20}}$:
     $|\Psi_{E=0,\Pi}^{(\vec{v})}\rangle = \frac{1}{\sqrt{20}} \sum_{1 \le a < b \le 6} (v_a + v_b) |\pi_{\{a,b\}}\rangle$.
   - **Discrepancy**: While $\Phi(\vec{v}) = \sum_{1 \le a < b \le 6} (v_a + v_b)|\pi_{\{a,b\}}\rangle$
     is an exact zero-energy eigenstate for every traceless $\vec{v}$, its squared norm is
     $\|\Phi(\vec{v})\|^2 = 4\|\vec{v}\|^2$. Thus $\left\|\frac{1}{\sqrt{20}}\Phi(\vec{v})\right\|^2 = \frac{1}{5}\|\vec{v}\|^2$,
     which equals $1$ if and only if $\|\vec{v}\|^2 = 5$ (for the standard basis vector
     $e_0 - e_1$ it equals $\frac{2}{5} \neq 1$).
   - **Formal disproof and repair**:
     - `Papers.arxiv_2606_08753.cremonaPlaneFlatMode_sqNorm` ($\|\Phi(\vec{v})\|^2 = 4\|\vec{v}\|^2$),
     - `Papers.arxiv_2606_08753.cremona_flatBand_normalization_erratum` and
       `Papers.arxiv_2606_08753.cremona_flatBand_normalization_counterexample`.
