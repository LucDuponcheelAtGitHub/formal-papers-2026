# Dynamical Gibbs-non-Gibbs Transitions for Finite-Alphabet Models on Trees

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record a minor formula discrepancy encountered while formalizing
Sebastian Bergmann, Christof Külske, and Niklas Schubert, *"Dynamical Gibbs-non-Gibbs transitions
for finite-alphabet models on trees"*, `arXiv:2608.14802v1` (August 14, 2026). Spin states
`{1, 2, 3}` in the source text correspond to `0, 1, 2 : Fin 3` in the Lean 4 modules.

### 1. Lemma 6 (`\label{lem: Time evolved recursion maps quotient coordinates}`, `main.tex:2339–2352`)

#### Source statement (`arXiv:2608.14802v1`)

In Subsection 4.1 (`main.tex:2333–2335`), quotient
coordinates on `(0, ∞)^3` are defined by normalizing by the second coordinate:
$$
(x, y) := \left(\frac{v_1}{v_2}, \frac{v_3}{v_2}\right).
$$
Lemma 6 (`\label{lem: Time evolved recursion maps quotient coordinates}`, `main.tex:2339–2352`)
states that for the constant spin conditioning `η ≡ k` with `k ∈ {1, 2, 3}`, the time-dependent
homogeneous recursion `g_t^{[k]}` in quotient coordinates `(x, y)` is represented on `(0, ∞)^2` by
$$
\widetilde{g}_t^{[1]}(x, y) = (m_t g_1, g_2), \qquad
\widetilde{g}_t^{[2]}(x, y) = (m_t g_1, m_t g_2), \qquad
\widetilde{g}_t^{[3]}(x, y) = (g_1, m_t g_2),
$$
where
$$
g_1(x, y) := \left(\frac{\theta x + y + 1}{x + y + \theta}\right)^2, \qquad
g_2(x, y) := \left(\frac{x + \theta y + 1}{x + y + \theta}\right)^2, \qquad
m_t := \frac{1 - e^{-\frac{3}{2} t}}{1 + 2 e^{-\frac{3}{2} t}}.
$$

#### Discrepancy and amended formula

Under the symmetric three-state spin-flip semigroup `P_t`,
$$
P_t(a, k) =
\begin{cases}
\frac{1}{3}(1 + 2 e^{-\frac{3}{2} t}), & a = k, \\
\frac{1}{3}(1 - e^{-\frac{3}{2} t}), & a \neq k,
\end{cases}
$$
so for `j ≠ k` the transition ratio `P_t(j, k) / P_t(k, k)` equals `m_t`. Because the quotient map
`(v_1 / v_2, v_3 / v_2)` divides every component by the **second** coordinate `g_t^{[k]}(v)_2`, the
spin-flip prefactors in the three branches `k = 1, 2, 3` are:

- For `k = 2`: `(P_t(1, 2) / P_t(2, 2), P_t(3, 2) / P_t(2, 2)) = (m_t, m_t)`, matching the printed
  formula `\widetilde{g}_t^{[2]}(x, y) = (m_t g_1, m_t g_2)`.
- For `k = 1`: `(P_t(1, 1) / P_t(2, 1), P_t(3, 1) / P_t(2, 1)) = (m_t^{-1}, 1)`, giving
  `\widetilde{g}_t^{[1]}(x, y) = (m_t^{-1} g_1, g_2)` rather than `(m_t g_1, g_2)`.
- For `k = 3`: `(P_t(1, 3) / P_t(2, 3), P_t(3, 3) / P_t(2, 3)) = (1, m_t^{-1})`, giving
  `\widetilde{g}_t^{[3]}(x, y) = (g_1, m_t^{-1} g_2)` rather than `(g_1, m_t g_2)`.

In particular, for `t > 0` we have `m_t ∈ (0, 1)` and `m_t^{-1} > 1`. Note that under the printed
map `(g_1, m_t g_2)` at `k = 3`, starting from `l_{\mathrm{free}}` (`(x, y) = (1, 1)`) moves the
orbit into `(1, m_t) ⊂ \{y < x\}`, i.e., toward the `p_1`-/`p_2`-dominant region rather than into
the `p_3`-dominant chamber `\mathcal{C}_3 = \{y > \max(1, x)\}`; under the repaired map
`(g_1, m_t^{-1} g_2)`, the first iterate is `(1, m_t^{-1})` with `m_t^{-1} > 1`, which enters
`\mathcal{C}_3` and converges to the `p_3`-dominant time-evolved fixed point `l_+^{(3)}(t)` by
`2 ↔ 3` spin symmetry, exactly as asserted in Proposition 3 and Proposition 2(a).

#### Lean 4 formalization and compiling counterexamples

In `Papers/arxiv_2608_14802/PottsBasinDeformation.lean` (`namespace Papers.arxiv_2608_14802`):

- **Amended quotient recursion and conjugacy**:
  `pottsQuotRecursion` defines the repaired map (`((pottsM t)⁻¹ * g_1, g_2)` for `k = 0`,
  `(pottsM t * g_1, pottsM t * g_2)` for `k = 1`, and `(g_1, (pottsM t)⁻¹ * g_2)` for `k = 2`), and
  `toQuotientCoords_timeDepHomRecursion` proves exact conjugacy with `timeDepHomRecursion` on
  `simplexRelInterior (Fin 3)` for all `θ > 0`, `t > 0`, and `k : Fin 3`.
- **Compiling counterexamples to the printed `k = 1` and `k = 3` formulas**:
  `pottsQuotRecursionPrinted` encodes the printed formula, and
  `toQuotientCoords_timeDepHomRecursion_ne_printed_zero` (`k = 0`, spin `1`) and
  `toQuotientCoords_timeDepHomRecursion_ne_printed_two` (`k = 2`, spin `3`) evaluate both maps on
  `v = pottsFreeFixed = (1/3, 1/3, 1/3) ∈ simplexRelInterior (Fin 3)` at `θ = 5 > 4` and
  `t = (2 / 3) * Real.log 2 > 0` (`m_t = 1 / 4`), where the true quotient images are `(4, 1)` and
  `(1, 4)` whereas the printed formulas evaluate to `(1 / 4, 1)` and `(1, 1 / 4)`.
- **Downstream Proposition 3**:
  `tendsto_iterate_pottsQuotRecursion_of_saddle_or_free` and
  `tendsto_iterate_timeDepHomRecursion_of_saddle_or_free` establish Proposition 3 for both
  `k = 1` (spin `2`) and `k = 2` (spin `3`) from both `l_-^{(1)}` and `l_{\mathrm{free}}`.

## Source & Attribution

- **Title**: *Dynamical Gibbs-non-Gibbs transitions for finite-alphabet models on trees*
- **Author(s)**: Sebastian Bergmann, Christof Külske, Niklas Schubert
- **Copyright**: Copyright © 2026 Sebastian Bergmann, Christof Külske, Niklas Schubert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.14802 (`arXiv:2608.14802v1`, August 14, 2026); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, lemmas, propositions, corollaries, remarks,
theorems, and appendices of `arXiv:2608.14802v1` in Lean 4 inside
`namespace Papers.arxiv_2608_14802` (exported by `Papers/arxiv_2608_14802.lean`) under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional
megatheorem or conjecture hypotheses.

One minor formula discrepancy in the quotient-coordinate representation of Lemma 6 (`m_t⁻¹` vs
`m_t` in the `k = 1` and `k = 3` branches when normalizing by `v_2`) is documented with compiling
counterexamples and its repaired conjugacy theorem in `## Formalization Notes`.

## Mathematical Overview & Module Map

For three-state Potts models (`q = 3`), source spin indices `{1, 2, 3}` are represented on `Fin 3`
by `0 ↔ spin 1`, `1 ↔ spin 2`, and `2 ↔ spin 3`.

| Module | Mathematical content (`arXiv:2608.14802v1`) | Key Lean declarations |
|:--- |:--- |:--- |
| `TreeContraction.lean` | Metric `s`-tree contractions (Definition 2) and depth-`n` inhomogeneous tree compositions | `maxTupleDist`, `IsTreeContractionWith`, `IsTreeContractionOnWith`, `treeCompLevel`, `treeCompOutput` |
| `TreeContractionDecay.lean` | Exponential decay of boundary-data influence for inhomogeneous `s`-tree contractions (Appendix A, Lemma 11) | `dist_treeCompOutput_le`, `tendsto_dist_treeCompOutput_atTop_zero`, `dist_finsetTreeContraction_le` |
| `BoundaryLawRecursion.lean` | Simplex geometry, homogeneous/inhomogeneous and time-dependent recursions (`f`, `F`, `H_t^{[k]}`, `G_t^{[k]}`, `g_t^{[k]}`), symmetric spin-flip semigroup `P_t`, and global `ℓ¹` Lipschitz bound on root marginals `R_{t,k}` (Table 2; Appendix B, Lemma 12) | `simplex`, `IsPosSymmetricTransfer`, `IsHomBoundaryLaw`, `homRecursion`, `inhomRecursion`, `spinFlipProb`, `spinFlipFieldMap`, `timeDepInhomRecursion`, `timeDepHomRecursion`, `rootMarginal`, `abs_relativeRootWeight_sub_le`, `abs_rootMarginal_sub_le` |
| `TreeMarkovMeasure.lean` | Connected finite subtrees, outer boundaries, and Kolmogorov projective-limit construction of the infinite-volume tree-indexed Markov chain `μ^l` on `(d + 1)`-regular trees (§2.1) | `outerBoundary`, `closureFinset`, `IsConnectedFinset`, `connMarkovWeight`, `connMarkovClosedMeasure`, `isProjectiveMeasureFamily_treeMarkovMarginal`, `treeMarkovMeasure`, `treeMarkovMeasure_real_cylinder_closureFinset` |
| `TreeMarkovGoodness.lean` | Independent spin-flip evolution `μ^l_t = π_t ∘ₘ μ^l`, two-layer local expectation/cylinder identities, good/bad configurations, quasilocal Gibbsianness (Definition 1), and single-site reduction + uniform convergence to continuous quasilocal specification kernels (Remark 2) | `spinFlipKernel`, `timeEvolvedTreeMeasure`, `integral_timeEvolvedTreeMeasure_of_isLocalOn`, `IsGoodConfig`, `IsBadConfig`, `IsQuasilocallyGibbs`, `isGoodConfig_iff_singleSite`, `tendstoUniformly_ballSingleSiteCondProb`, `continuous_quasilocalSingleSiteKernel` |
| `BoundaryMessages.lean` | Inward conditioning-dependent boundary messages `l^t_{xy}[ζ_K]`, two-layer finite-volume conditional probability formula, and recursive root-marginal identity (§3.1) | `inhomRecursionFinset`, `timeDepInhomRecursionFinset`, `boundaryMessage`, `boundaryMessage_outerBoundary_of_isConnectedFinset`, `singleSiteCondProb_timeEvolvedTreeMeasure_eq_twoLayer`, `singleSiteCondProb_timeEvolvedTreeMeasure_eq_rootMarginal` |
| `StabilityNorms.lean` | Tangent differentials `Df(l)` and `DF(z)`, complexified spectral radius and `f`-stability, Lyapunov norm equivalence (Remark 1), canonical `(Q, l)`-reversible Hilbert norm `‖·‖_l` with `‖Df(l)‖_l = λ`, diagonal bound `‖DF(l, …, l)‖_{max → l} ≤ λ` (Lemma 3), and local `d`-tree contraction of `F` (Lemma 2) | `homRecursionDiff`, `inhomRecursionDiff`, `homSpectralRadius`, `IsFStable`, `isFStable_iff_exists_lyapunov_norm`, `adaptedNorm`, `adaptedOpNorm_homRecursionDiff`, `adaptedTupleOpNorm_inhomRecursionDiff_const_le`, `exists_radius_isTreeContractionOnWith_adaptedInhomRecursion` |
| `TimeDependentContraction.lean` | Tangent differential `DH_t^{[k]}`, `1 + o(1)` Lipschitz control in `‖·‖_l`, uniform simplex drift estimate, long-time `d`-tree contraction (Lemma 4), ball invariance (Lemma 5), and Proposition 1 | `spinFlipEpsMax`, `spinFlipFieldMapDiff`, `spinFlipFieldMapDiff_apply`, `adaptedOpNorm_spinFlipFieldMapDiff_le`, `exists_thresholds_isTreeContractionOnWith_adaptedTimeDep`, `exists_time_mapsTo_adaptedBall_adaptedTimeDep`, `exists_radius_time_isTreeContractionOnWith_adaptedTimeDep` |
| `LongTimeRecovery.lean` | Exponential decay of boundary-condition influence on incoming root messages and Theorem 1 (long-time recovery of quasilocal Gibbsianness for `f`-stable boundary laws on `(d + 1)`-regular trees, instantiated on concrete Cayley trees, Ising, and Potts models) | `adaptedNorm_boundaryMessage_sub_le`, `exists_time_sSup_boundaryMessageAdaptedOscSet_le`, `exists_time_tendsto_boundaryMessageL1OscSet_zero`, `exists_quasilocallyGibbs_of_isFStable`, `exists_continuous_quasilocalKernel_of_isFStable`, `exists_quasilocallyGibbs_regularTreeGraph` |
| `PottsFixedPoints.lean` | Three-state ferromagnetic Potts recursion on `d = 2` trees, exhaustive classification of normalized fixed points (`l_{\mathrm{free}}`, `l_-^{(i)}`, `l_+^{(i)}`), and tangent eigenvalue analysis across `θ > 0` (Lemma 1 & Appendix C) | `pottsTransfer`, `pottsFixedMinus`, `pottsFixedPlus`, `pottsFreeFixed`, `mem_simplex_and_homRecursion_pottsTransfer_eq_iff`, `IsPottsFSaddle`, `IsPottsFStable`, `isPottsFSaddle_iff_eq_pottsFixedMinus`, `isPottsFStable_iff_of_four_lt`, `isPottsFStable_iff_of_lt_four` |
| `PottsBasinDeformation.lean` | Quotient coordinates `(v_1/v_2, v_3/v_2)`, conjugacy and amended Lemma 6, Voronoi characterization and forward invariance of strictly `p_i`-dominant chambers (Lemma 7), monotone diagonal squeeze (Lemma 8), unique diagonal fixed point (Lemma 9), and orbit convergence from `l_-^{(1)}` and `l_{\mathrm{free}}` (Proposition 3) | `toQuotientCoords`, `pottsQuotRecursion`, `toQuotientCoords_timeDepHomRecursion`, `pottsDominantChamber_eq_voronoi_inter`, `mapsTo_pottsQuotRecursion_pottsQuotChamber2`, `existsUnique_pottsDiagMap_fixedPoint`, `pottsTimeEvolvedLim`, `tendsto_iterate_timeDepHomRecursion_of_saddle_or_free` |
| `PottsTrappingContinuation.lean` | Complexified spectra and `IsFStable` classification of Potts fixed points, uniform trapping radius (Corollary 1 & Remark 4), smooth implicit-function continuation `l_+^{(i)}(t) → l_+^{(i)}` (Lemma 10), and uniform exponential root-marginal separation (Proposition 2 & §4.3) | `isFStable_pottsFixedPlus`, `isFStable_pottsFreeFixed_of_lt_four`, `not_isFStable_pottsFixedMinus`, `exists_pottsTrappingRadius`, `exists_pottsParamFixedPointBranch`, `exists_pottsTimeEvolvedLim_continuation`, `exists_pottsTotalBadnessTrapping` |
| `PottsTotalBadness.lean` | Annular homogeneous message propagation, `S_3` spin-permutation equivariance, uniform root-marginal `liminf` separation, Theorem 2 (loss without recovery / persistent total badness for `θ > 4` from `l_-^{(i)}` or `l_{\mathrm{free}}`), and complete Potts regime dichotomy (Table 1) | `boundaryMessage_ballFinset_annulus_eq_iterate`, `boundaryMessage_ballFinset_mem_trapping`, `singleSiteCondProb_pottsTransfer_comp_perm`, `exists_pottsRootMarginalSeparation`, `exists_forall_isBadConfig_potts_of_saddle_or_free`, `exists_forall_isBadConfig_potts_regularTree`, `pottsLongTimeDichotomy_regularTree` |
