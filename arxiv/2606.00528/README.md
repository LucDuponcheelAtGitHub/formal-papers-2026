# Formalization of *Perturbation-resilient inertial Krasnosel'skiĭ-type hybrid retractions for generalized nonexpansive mappings* (`arXiv:2606.00528v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record a definitional statement discrepancy identified while formalizing Markjoe O. Uba,
*"Perturbation-resilient inertial Krasnosel'skii-type hybrid retractions for generalized
nonexpansive mappings"*, `arXiv:2606.00528v3` (`Inertial_Bregman-Fejer__Arxiv_v3.tex`).

---

### 1. Generalized Nonexpansive Retraction Condition (Lines 189–193)

- **Source location (`arXiv:2606.00528v3`)**:
  - `Inertial_Bregman-Fejer__Arxiv_v3.tex`, Section 2, lines
    189–193; downstream occurrences in Lemma 2.3 (lines 204–206),
    Lemma 2.4 (lines 219–221), and Theorem 3.2 (lines 259–280).
- **Mathematical note**:
  Lines 189–193 define a retraction $R_D : \mathfrak{E} \to D$ to be *generalized nonexpansive*
  if
  \[
    \phi(R_D x, R_D y) \le \phi(x, y) \qquad \text{for all } x, y \in \mathfrak{E}.
  \]
  In the cited literature (Kohsaka and Takahashi 2007; Ibaraki and Takahashi 2010), a retraction
  $R_D : \mathfrak{E} \to D$ is *generalized nonexpansive* if it satisfies the fixed-point
  decrease inequality matching lines 208–212 (`T` generalized nonexpansive):
  \[
    \phi(R_D x, z) \le \phi(x, z) \qquad \text{for all } x \in \mathfrak{E},\ z \in D.
  \]
  While the global condition $\phi(R_D x, R_D y) \le \phi(x, y)$ implies $\phi(R_D x, z) \le
  \phi(x, z)$ for $z \in D$ (since $R_D z = z$), the converse fails in non-Hilbert uniformly
  smooth and uniformly convex Banach spaces. Consequently, under the literal line 191 definition,
  both directions of Lemma 2.3, the conclusion of Lemma 2.4, and
  the sunny generalized nonexpansive retract conclusion of Theorem 3.2 fail.

  Under the standard Kohsaka–Takahashi condition (`IsSunnyGenNonexpRetractionOnto`), all results
  in Sections 2 and 3 hold as proved in `DualityAndRetractions.lean` and
  `InertialHybridRetraction.lean`.
- **Formalized counterexample (`Papers/arxiv_2606_00528/RetractionErrata.lean`)**:
  Let $\mathfrak{E} = \ell^4_2 = (\mathbb{R}^2, \|\cdot\|_4)$, which is finite-dimensional,
  reflexive, uniformly smooth, and uniformly convex, and let
  $D = \{(x_0, 0) : x_0 \in \mathbb{R}\}$ (`axisZero`).
  1. $D$ is nonempty and closed, $J(D) = \{x^* \in (\ell^4_2)^* : x^*(e_1) = 0\}$ is closed and
     convex, and $D$ is the fixed-point set of the continuous generalized nonexpansive reflection
     $T(x_0, x_1) = (x_0, -x_1)$ (`reflectSecond`).
  2. Any retraction $R$ onto $D$ satisfying the literal line 191 inequality also satisfies the
     standard Kohsaka–Takahashi condition (`IsPaperLiteralSunnyGenNonexpRetraction.toIsSunnyGenNonexpRetractionOnto`)
     and therefore agrees pointwise with the unique $\phi$-projection `phiProj D`
     (`eq_phiProj_of_isSunnyGenNonexpRetractionOnto`), which satisfies $R(1, 1) = (1, 0)$ and
     $R(0, 1) = (0, 0)$.
  3. Evaluating $\phi$ gives $\phi(R(1, 1), R(0, 1)) = \phi((1, 0), (0, 0)) = 1$, whereas
     $\phi((1, 1), (0, 1)) = \sqrt{2} - 1 < 1$, providing a counterexample to the literal inequality
     (`counterexample_lem_retract_characterization` and `counterexample_lem_common_retract`).
  4. Running the algorithm of Theorem 3.2 with $T_k = T$, $\Gamma = \{T\}$,
     $\varepsilon_k = 0$, $\alpha_k = 0$, $\beta_k = 0$, and $v_0 = (0, 1)$ gives
     $\mathscr{C}_2 = \{v \in \ell^4_2 : \langle e_1, Jv \rangle \le 0\}$, whose unique
     $\phi$-projection also maps $(1, 1) \mapsto (1, 0)$ and $(0, 1) \mapsto (0, 0)$ and thus
     fails the literal line 191 condition (`counterexample_thm_main_literal`).

## Source & Attribution

- **Title**: *Perturbation-resilient inertial Krasnosel'skii-type hybrid retractions for generalized nonexpansive mappings*
- **Author(s)**: Markjoe O. Uba
- **Copyright**: Copyright © 2026 Markjoe O. Uba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.00528 (`arXiv:2606.00528v3`, staged TeX file `Inertial_Bregman-Fejer__Arxiv_v3.tex`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2606_00528.lean` and `Papers/arxiv_2606_00528/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the results of Markjoe O. Uba (`arXiv:2606.00528v3`, `Inertial_Bregman-Fejer__Arxiv_v3.tex`) in **Lean under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms and no conditional open-conjecture hypotheses:

1. **Preliminaries on Normalized Duality, $\phi$, and Retractions (Section 2)**: We formalize Alber's Lyapunov functional $\phi(x, y) = \|x\|^2 - 2\langle x, Jy\rangle + \|y\|^2$, prove Alber's bijectivity theorem for the normalized duality map $J$ on smooth, strictly convex, reflexive real Banach spaces and uniform continuity of $J$ on bounded balls of uniformly smooth spaces, establish the Kamimura–Takahashi consistency lemma (Lemma 2.1), and prove the Kohsaka–Takahashi and Ibaraki–Takahashi retraction lemmas (Lemma 2.2, Lemma 2.3, Lemma 2.4) under the standard generalized nonexpansiveness condition $\phi(R_D x, z) \le \phi(x, z)$ for $z \in D$ (see `## Formalization Notes` for a counterexample showing that the literal global inequality $\phi(R_D x, R_D y) \le \phi(x, y)$ on lines 189–193 fails in $\ell^4_2$).
2. **Inertial Hybrid Retraction Theorem (Section 3)**: We formalize the vanishing-error $\phi$-Fejér property (Definition 3.1), the inertial Krasnosel'skiĭ-type hybrid retraction scheme (Equation (3.2)), and every step of Theorem 3.2 showing that every constraint set $\mathscr{C}_k$ is a nonempty closed sunny generalized nonexpansive retract and that $v_k \to R_{F(\Gamma)} v_0$ strongly (`inertialHybridRetraction_main`).
3. **Banach-Space Bregman Geometry and Inertial Bregman Hybrid Theorem (Section 4)**: We formalize admissible Bregman generators (Definition 4.1), prove all three parts of Lemma 4.2 (bijectivity and bounded-ball uniform continuity of $\nabla f$ and $(\nabla f)^{-1} = \nabla f^*$, unique existence and Pythagorean inequality for $P_D^f$, and bounded-sequence Bregman convergence consistency), establish the primal-dual identity (Equation (4.2)) and convexity of $V_f(x, \cdot)$, prove the inertial Bregman-projection convergence theorem (Theorem 4.4, `bregmanHybrid_main`), and verify the cut-orientation asymmetry of Remark 4.5 including a concrete non-convex right-argument Bregman cut in $\mathbb{R}^2$.
4. **Illustrative Examples (Section 5)**: We prove all three examples:
   - Section 5.1 (Proposition 5.1): the real-line perturbed shrinkage family (`scalarExample_main`) together with the explicit non-summable harmonic instantiation $\eta_k = 1/k$ (`scalarExample_harmonic_nonSummable`, `scalarExample_harmonic_concrete_witness`).
   - Section 5.2 (Lemma 5.2): reflexivity, uniform convexity, uniform smoothness, and admissibility of the power-type generator $f_r(x) = \frac{1}{r}\sum_{j=1}^d |x_j|^r$ on finite-dimensional $\ell^r_d$ for $1 < r < \infty$ (`isAdmissibleBregmanGenerator_powerGenerator`).
   - Section 5.3 (Proposition 5.3): continuity, fixed-point set $\mathrm{Fix}(T) = \bigcap_{i=1}^m \mathscr{C}_i$, strict Bregman-Fejér inequality (Equation (5.2)), and strong convergence for the averaged Bregman projection operator (`averagedBregmanOp_main`), plus an explicit non-Hilbert $\ell^4_2$ feasibility witness (`exists_averagedBregmanOp_l4_fin_two_witness`).

Section 1 (background motivation) and Section 6 (Conclusions) contain no new mathematical theorem statements.

## Module Structure & Source Correspondence

| Module | Source Location (`Inertial_Bregman-Fejer__Arxiv_v3.tex`) | Principal Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2606_00528/Defs.lean` | §1 (Eq. (1.1), Eq. (1.2)), §2 (Eq. (2.1), Definition 2.5), §3 (Definition 3.1), §4 (Definition 4.1, Definition 4.3) | `phi`, `IsSunnyGenNonexpRetractionOnto`, `IsSunnyGenNonexpRetract`, `IsPaperLiteralSunnyGenNonexpRetract`, `IsGenNonexpansive`, `SatisfiesNSTCondition`, `HasVanishingPhiFejerError`, `IsAdmissibleBregmanGenerator`, `bregmanProj`, `bregmanV`, `HasVanishingBregmanFejerError` |
| `Papers/arxiv_2606_00528/DualityAndRetractions.lean` | §2 (Lemma 2.1, Lemma 2.2, Lemma 2.3, Lemma 2.4) & §3 (`J` uniform continuity) | `dualityMap_bijective`, `dualityMapInv`, `uniformContinuousOn_dualityMap_closedBall`, `tendsto_norm_sub_zero_of_tendsto_phi`, `retraction_pythagorean_and_uniqueMin`, `isSunnyGenNonexpRetract_iff_isClosed_convex_image_dualityMap`, `isSunnyGenNonexpRetract_commonFixedPoints` |
| `Papers/arxiv_2606_00528/InertialHybridRetraction.lean` | §3 (Eq. (3.2), Theorem 3.2, Steps 1–5) | `inertialHybridC`, `inertialHybridV`, `inertialHybridW`, `inertialHybridY`, `inertialHybridC_props`, `phi_inertialHybridV_nested`, `tendsto_norm_T_inertialHybridW_sub`, `inertialHybridRetraction_main` |
| `Papers/arxiv_2606_00528/BanachBregmanDuality.lean` | §4 (Lemma 4.2 (1)–(3), Eq. (4.1), Eq. (4.2), Remark 4.5) | `fderiv_bijective_of_isAdmissible`, `bregmanDualGrad`, `hasFDerivAt_fenchelConjReal`, `bregmanDivergence_pythagorean`, `tendsto_bregmanDivergence_zero_iff_norm_sub_tendsto_zero`, `bregmanV_eq_bregmanDivergence`, `convexOn_bregmanV_right`, `not_convex_right_bregmanCut_euclidean_fin_two`, `isClosed_left_bregmanCut`, `convex_left_bregmanCut` |
| `Papers/arxiv_2606_00528/InertialBregmanHybrid.lean` | §4 (Eq. (4.4), Theorem 4.4, Steps 1–5) | `bregmanHybridC`, `bregmanHybridV`, `bregmanHybridW`, `bregmanHybridY`, `bregmanHybridC_props`, `bregmanDivergence_bregmanHybridV_nested`, `tendsto_norm_T_bregmanHybridW_sub`, `bregmanHybrid_main` |
| `Papers/arxiv_2606_00528/ScalarExample.lean` | §5.1 (Proposition 5.1) | `scalarShrink`, `scalarPerturbed`, `satisfiesNSTCondition_scalarPerturbed`, `hasVanishingPhiFejerError_scalarPerturbed`, `scalarExample_main`, `scalarExample_harmonic_nonSummable`, `scalarExample_harmonic_concrete_witness` |
| `Papers/arxiv_2606_00528/PowerGenerator.lean` | §5.2 (Eq. (5.1), Lemma 5.2) | `piLp_surjective_inclusionInDoubleDual`, `uniformConvexSpace_piLp`, `isUniformlySmooth_piLp`, `powerGenerator`, `powerGradCLM`, `powerDualGrad`, `bregmanDivergence_powerGenerator_ge`, `isAdmissibleBregmanGenerator_powerGenerator` |
| `Papers/arxiv_2606_00528/AveragedBregmanExample.lean` | §5.3 (Proposition 5.3, Eq. (5.2)) | `averagedBregmanOp`, `continuous_bregmanProj_powerGenerator`, `continuous_averagedBregmanOp`, `bregmanDivergence_averagedBregmanOp_le`, `fixedPoints_averagedBregmanOp`, `averagedBregmanOp_main`, `exists_averagedBregmanOp_l4_fin_two_witness` |
| `Papers/arxiv_2606_00528/RetractionErrata.lean` | §2 lines 189–193 counterexamples for Lemma 2.3, Lemma 2.4, Theorem 3.2 | `dualityMap_piLp_eq`, `axisZero`, `reflectSecond`, `counterexample_lem_retract_characterization`, `counterexample_lem_common_retract`, `counterexample_thm_main_literal` |
| `Papers/arxiv_2606_00528.lean` | Paper umbrella re-exporting all modules | Re-exports all modules above |
