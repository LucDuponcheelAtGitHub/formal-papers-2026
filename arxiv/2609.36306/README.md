# A note on Rainwater's theorem (`arXiv:2609.36306v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Preiss, *"A note on Rainwater's Theorem"* (`arXiv:2609.36306v1`,
submitted 2026-09-28; source file `Remark_on_Rainwaters_Theorem.tex`),
placed strictly inside `namespace Papers.arxiv_2609_36306`.

## Formalization Notes

All references below are to David Preiss, *"A note on Rainwater's Theorem"* (`arXiv:2609.36306v1`,
submitted 2026-09-28; source file `Remark_on_Rainwaters_Theorem.tex`).

### 1. Nonemptiness of $N$ in Theorem `T-4` and Corollary `T-5`

- **Compiled locations**:
  - `Remark_on_Rainwaters_Theorem.tex:396-405`.
  - `Remark_on_Rainwaters_Theorem.tex:457-466`.
- **Note**: Whereas all earlier separation theorems in `arXiv:2609.36306v1` (`rn`, `r1`,
  `rl0`, `T-0`–`T1`) and the band formulation $\mu = \mu_a + \mu_s$ of the classical
  Glicksberg–König–Seever theorem (Rudin `[Ru, 9.4.4]`, with $\mu_a = 0$ and $\mu_s = \mu$ when
  $N = \emptyset$) hold for arbitrary $N \subseteq \mathcal{M}_s(X)$, Theorem `T-4` and Corollary
  `T-5` rewrite the absolutely continuous component via a *probability* measure $\lambda \in
  \mathcal{P}(N)$ (on the set $N$ itself) without requiring $N \ne \emptyset$ (or allowing
  $\lambda = 0$). On a nonempty Polish space such as $X = \mathbb{R}$, when $N = \emptyset$:
  1. $N = \emptyset$ is analytic (image of $\mathbb{N}^{\mathbb{N}}$ under the constant empty
     usco map $\sigma \mapsto \emptyset$, and also `MeasureTheory.AnalyticSet ∅`) and satisfies
     $(\star)$ (`satisfiesStar_of_separable_metric`).
  2. $\mathcal{P}(\emptyset) = \emptyset$, since every Baire probability measure $\lambda$ on
     $\emptyset$ satisfies $1 = \lambda(\emptyset) = 0$ (and in the proof of Theorem `T-4` at
     lines 412–414, $\widehat{N} = \emptyset$ leaves $\mathcal{U} = \emptyset$).
  Hence for any $\mu \in \mathcal{M}(\mathbb{R})$ (in particular $\mu = \delta_0$), no $\lambda \in
  \mathcal{P}(\emptyset)$ exists, so the conclusions of Theorem `T-4` and Corollary `T-5` fail
  literally when $N = \emptyset$.
- **Lean counterexamples**:
  - `Papers.arxiv_2609_36306.thm_T_4_not_of_empty` (`Papers/arxiv_2609_36306/PolishDecomposition.lean`)
    constructs $X = \mathbb{R}$, $N = \emptyset \subseteq \mathcal{M}_s(\mathbb{R})$, and $\mu =
    \delta_0$, proving `IsAnalyticUsco N`, `SatisfiesStar N`, and the negation of the unguarded
    conclusion of Theorem `T-4`.
  - `Papers.arxiv_2609_36306.cor_T_5_not_of_empty` (`Papers/arxiv_2609_36306/PolishDecomposition.lean`)
    constructs $X = \mathbb{R}$, $N = \emptyset \subseteq \mathcal{M}(\mathbb{R})$, and $\mu =
    \delta_0 \in \mathcal{M}(\mathbb{R})$, proving `N ⊆ nonnegMeasures ℝ`, `IsAnalyticUsco N`,
    `μ ∈ nonnegMeasures ℝ`, and the negation of the unguarded conclusion of Corollary `T-5`.
- **Amended formalization**: `thm_T_4` and `thm_T_4_zSigma` (`Decomposition.lean`), as well as
  `cor_T_5`, `cor_T_5_of_analyticSet`, and `cor_T_5_zSigma` (`PolishDecomposition.lean`), carry the
  explicit hypothesis `(hN_ne : N.Nonempty)` and prove the full decomposition under standard Lean
  axioms (`nonvacuity_witness_real` also exhibits a non-degenerate witness on $\mathbb{R}$).

## Source & Attribution

- **Title**: *A note on Rainwater's Theorem*
- **Author(s)**: David Preiss
- **Copyright**: Copyright © 2026 David Preiss (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.36306 (`arXiv:2609.36306v1`, `arXiv:2609.36306v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem and lemma is proved **under standard Lean axioms** (`propext`, `Classical.choice`,
  `Quot.sound`) with zero `sorry`s.
- All compiled definitions, lemmas, observations, corollaries, theorems, and remarks from Sections
  1–3 of `Remark_on_Rainwaters_Theorem.tex` are formalized on canonical shared carriers (`TauCeti.baire`,
  `TopologicalSpace.zeroSets`, `MeasureTheory.SignedMeasure`, `WeakBilin`, `Sion.minimax'`,
  `MeasureTheory.AnalyticSet`, `UpperHemicontinuous`, `MeasureTheory.Measure.infinitePi`).
- **Scope note on nonemptiness & metric generality**: Theorem `T-4` (`thm_T_4`, `thm_T_4_zSigma`) and
  Corollary `T-5` (`cor_T_5`, `cor_T_5_of_analyticSet`, `cor_T_5_zSigma`) carry an explicit
  `(hN_ne : N.Nonempty)` hypothesis because when `N = ∅` there are no probability measures
  `ξ ∈ probMeasures N` (see `thm_T_4_not_of_empty`, `cor_T_5_not_of_empty`, and
  `## Formalization Notes`). Moreover, `cor_T_5`, `cor_T_5_of_analyticSet`, and `cor_T_5_zSigma`
  are proved for arbitrary separable metric spaces (in particular, all complete separable metric
  spaces), as completeness is not needed for condition $(\star)$ or $\mathrm{Baire}(X) =
  \mathrm{Borel}(X)$. Finally, `lemma_s1` includes `BddAbove (Set.range ε)` so that the real-valued
  `Filter.limsup ε Filter.atTop` denotes a finite real tolerance $\varepsilon \ge 0$ matching
  Definition `defsep` rather than `Real.sInf ∅ = 0`.

## Module Map

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv_2609_36306.lean` | Root module re-exporting all submodules |
| `Papers/arxiv_2609_36306/ZeroSetRegularity.lean` | $Z_\sigma$ sets, universal finite Baire zero-set regularity, disjoint zero-set separation |
| `Papers/arxiv_2609_36306/BaireMeasures.lean` | Signed Baire measures, weak* topology `WeakSignedMeasure`, `nonnegMeasures`, `probMeasures`, `SitsOn` |
| `Papers/arxiv_2609_36306/WithDensityBaire.lean` | Continuous $C_b(X, \mathbb{R})$ action `withDensityBaire`, total variation of $h\mu$, dual supremum formulas |
| `Papers/arxiv_2609_36306/EpsSeparated.lean` | $\varepsilon$-separation (`IsEpsSeparated`), $L^2(\lvert\mu\rvert)$ + Mazur union stability (`lemma_s1`) |
| `Papers/arxiv_2609_36306/RainwaterCompact.lean` | Minimax separation (`lemma_rn`), `thm_r1`, condition $(\star)$ (`SatisfiesStar`), `thm_rl0` |
| `Papers/arxiv_2609_36306/BaireBarycenter.lean` | Baire probability barycenters (`baireMeasureBarycenter`, `baireBarycenter`), $\overline{\mathrm{conv}}\, M$ compactness |
| `Papers/arxiv_2609_36306/ConvexlyAnalytic.lean` | Cylinder boxes, `IsUsco` / `UpperHemicontinuous`, `IsAnalyticUsco` / Polish / `AnalyticSet`, `IsConvexlyAnalytic`, `obs_a1` |
| `Papers/arxiv_2609_36306/Separation.lean` | `cor_T_0`, `cor_T_1`, `cor_T_2`, `thm_T1`, and their $Z_\sigma$ refinements |
| `Papers/arxiv_2609_36306/Decomposition.lean` | Glicksberg–König–Seever decomposition (`thm_T_4`, `thm_T_4_zSigma`) |
| `Papers/arxiv_2609_36306/PolishDecomposition.lean` | Separable-metric specialization (`cor_T_5`, `cor_T_5_of_analyticSet`, `cor_T_5_zSigma`), $N = \emptyset$ counterexamples, non-vacuity witnesses |

## Paper-to-Lean Correspondence

| Paper item (`Remark_on_Rainwaters_Theorem.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 1 preliminaries (`L56-84`): Baire sets, $Z_\sigma$, $\mathcal{M}_s(X) \supset \mathcal{M}(X) \supset \mathcal{P}(X)$, `sits on`, $\perp$, $h\mu$, $\lvert\mu\rvert(f)$, $\Vert\mu\Vert$, weak* topology | `IsZSigma`, `WeakSignedMeasure`, `nonnegMeasures`, `probMeasures`, `SitsOn`, `mutuallySingular_of_sitsOn_disjoint`, `withDensityBaire`, `isLUB_evalBCF_abs_le`, `isLUB_evalBCF_unitBall` |
| Lemma `rn` (`L90-116`) | `lemma_rn` |
| Theorem `r1` & singleton remark (`L121-139`) | `thm_r1`, `thm_r1_singleton` |
| Condition `sm` $(\star)$ & three cases (`L145-154`) | `SatisfiesStar`, `satisfiesStar_of_subset_nonnegMeasures`, `satisfiesStar_singleton`, `satisfiesStar_of_separable_metric` |
| Theorem `rl0` (`L159-191`) | `thm_rl0` |
| Section 2 (`L207-229`): usco, analytic sets, $\mathcal{N}_{\sigma_1,\dots,\sigma_k}$, $\mathcal{N}_\sigma$ | `IsUsco`, `isUsco_iff_upperHemicontinuous`, `uscoImage`, `IsAnalyticUsco`, `IsAnalyticUsco.of_polishSpace`, `isAnalyticUsco_iff_exists_polishSpace`, `IsAnalyticUsco.of_analyticSet`, `baireCylPrefix`, `baireCylBox`, `IsUsco.uscoImage_baireCylBox` |
| Definition `ca0` & Polish criterion (`L231-241`) | `IsConvexlyAnalytic`, `IsConvexlyAnalytic.of_polishSpace`, `IsConvexlyAnalytic.of_isCompact_convex` |
| Section 2 barycenters & $\overline{\mathrm{conv}}\, M$ (`L243-254`) | `baireMeasureBarycenter`, `baireBarycenter`, `continuous_baireBarycenter`, `closure_convexHull_eq_baireBarycenter`, `isCompact_closure_convexHull_weakSignedMeasure` |
| Observation `a1` (`L258-271`) | `obs_a1`, `isConvexlyAnalytic_uscoImage_closure_convexHull` |
| Definition `defsep` (`L280-284`) | `IsEpsSeparated` |
| Lemma `s1` (`L286-314`) | `lemma_s1` |
| Corollary `T-0` (`L316-349`) | `cor_T_0`, `cor_T_0_zSigma` |
| Corollary `T-1` (`L353-369`) | `cor_T_1`, `cor_T_1_zSigma` |
| Corollary `T-2` (`L371-385`) | `cor_T_2`, `cor_T_2_zSigma` |
| Theorem `T1` (`L388-392`) | `thm_T1`, `thm_T1_zSigma` |
| Theorem `T-4` (`L396-455`) | `thm_T_4`, `thm_T_4_zSigma` |
| Corollary `T-5` (`L457-473`) | `cor_T_5`, `cor_T_5_of_analyticSet`, `cor_T_5_zSigma` |
| Concluding Remark (`L475-478`) | `exists_zSigma_subset_null_diff`, `cor_T_0_zSigma`–`cor_T_5_zSigma` |
| Counterexamples & non-vacuity witnesses | `thm_T_4_not_of_empty`, `cor_T_5_not_of_empty`, `nonvacuity_witness_real`, `nonvacuity_signed_noncompact_real` |
