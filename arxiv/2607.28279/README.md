# On Sirakov's Equal-Frequency Uniqueness Conjecture (`arXiv:2607.28279`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint *"On Sirakov's equal-frequency uniqueness conjecture"* by Hong-Ge Chen, Yong Liu, Juncheng Wei, and Wen Yang (`arXiv:2607.28279`). All declarations reside in `namespace Papers.arxiv_2607_28279` and are exported via `Papers/arxiv-2607.28279.lean`.

## Formalization Notes

- **Title**: *On Sirakov's equal-frequency uniqueness conjecture*
- **Author(s)**: Hong-Ge Chen, Yong Liu, Juncheng Wei, Wen Yang
- **Source**: https://arxiv.org/abs/2607.28279 (`arXiv:2607.28279v1`)

None.

## Source & Attribution

- **Title**: *On Sirakov's equal-frequency uniqueness conjecture*
- **Author(s)**: Hong-Ge Chen, Yong Liu, Juncheng Wei, Wen Yang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2607.28279 (`arXiv:2607.28279`); arXiv math.AP (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, variational identities, and endpoint-sharpness remarks in `Weak-coupling_uniqueness-revised5.tex` (`arXiv:2607.28279`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorem axioms and zero unproved conjecture hypotheses.

Every result is stated on canonical whole-space Sobolev spaces $H^1(\mathbb{R}^N) = W^{1,2}(\mathbb{R}^N)$ (`TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) 2`):

1. **Main uniqueness theorems**:
   - **Radial classification (`theorem1_1`, `weakCoupling_pos_radial_eq_syncSol`, `existsUnique_pos_radial_cubicSystemSol`)**: For $N \in \{2, 3\}$, $0 < \mu_1 \le \mu_2$, and $0 < \beta < \mu_1$ (and more generally $0 < \beta < \min\{\mu_1, \mu_2\}$), the coupled stationary cubic nonlinear Schrödinger system
     $$-\Delta u + u = \mu_1 u^3 + \beta u v^2, \qquad -\Delta v + v = \mu_2 v^3 + \beta u^2 v \quad \text{in } \mathbb{R}^N$$
     admits a unique positive radial weak solution in $H^1(\mathbb{R}^N) \times H^1(\mathbb{R}^N)$, given by
     $$(u, v) = \left(\sqrt{\frac{\mu_2 - \beta}{\mu_1 \mu_2 - \beta^2}}\,w,\; \sqrt{\frac{\mu_1 - \beta}{\mu_1 \mu_2 - \beta^2}}\,w\right),$$
     where $w = \text{`kwongProfile hN`}$ is the unique positive radial weak solution of $-\Delta w + w = w^3$ in $\mathbb{R}^N$.
   - **Whole-space classification modulo simultaneous translation (`cor1_3`, `cor1_3_existsUnique`, `weakCoupling_pos_classification_mod_translation`)**: Every positive weak solution $(u, v) \in H^1(\mathbb{R}^N) \times H^1(\mathbb{R}^N)$ in the weak-coupling range is the simultaneous spatial translate by a unique $x_0 \in \mathbb{R}^N$ of the synchronised radial state.
2. **External analytical ingredients proved under standard Lean axioms**:
   - Scalar ground-state existence and orbital uniqueness for $-\Delta w + w = w^3$ (`kwong_fixedFreq_uniqueness_proof` from `PaperLib`, wrapped on $H^1(\mathbb{R}^N)$ as `existsUnique_pos_radial_cubicNLS` and `existsUnique_translateH1_kwongProfile_of_isWeakCubicNLS`).
   - Elliptic $C^2$/$C^\infty$ regularity bootstrap, strong minimum principle positivity, and exponential decay at infinity (`Regularity.lean`, built on `TauCeti` elliptic regularity and maximum principles).
   - Busca–Sirakov cooperative method of moving planes establishing radial symmetry and strict radial decrease about a common center (`MovingPlanes.lean`, `coupled_movingPlanes_radial`).
3. **Endpoint sharpness**:
   - At the decoupled lower endpoint $\beta = 0$ ($\mu_1, \mu_2 > 0$), positive radial uniqueness holds (`decoupled_pos_radial_unique`), whereas uniqueness up to simultaneous translation fails (`decoupled_not_unique_mod_simultaneous_translation`).
   - At the isotropic upper endpoint $\mu_1 = \mu_2 = \beta = \mu > 0$, positive radial uniqueness fails (`isotropic_endpoint_radial_not_unique`), and the one-parameter family $\mu^{-1/2}(\cos\vartheta\,w, \sin\vartheta\,w)$ ($\vartheta \in (0, \pi / 2)$) classifies all positive radial solutions (`isotropic_endpoint_pos_radial_classification`) and, up to simultaneous translation, all positive $H^1$ solutions (`isotropic_endpoint_pos_classification_mod_translation`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2607.28279/Basic.lean` | $H^1(\mathbb{R}^N)$ carriers, `translateH1`, $L^4$ Sobolev integrability, `IsRadialW1p` (including Haar-averaging radial profile characterization), `IsPosW1p`, `IsWeakCubicSystemSol`, `IsWeakCubicNLS`, `energyFunctional`, common-potential parameters (`normDet`, `normScale₁`, `normScale₂`, `normDelta`, `normEps`, `normTheta₁`, `normTheta₂`), `commonPotP`, `commonPotV`, `IsWeakCommonPotSol`, `lemma3_1_params`, `lemma3_1` |
| `Papers/arxiv-2607.28279/Regularity.lean` | De Giorgi–Schauder $C^2$ and $C^\infty$ elliptic bootstrap, strong minimum principle positivity, vanishing at infinity, and exponential decay (`exists_classical_pos_smooth_of_isWeakCubicSystemSol`, `exists_classical_pos_smooth_of_isWeakCommonPotSol`) |
| `Papers/arxiv-2607.28279/MovingPlanes.lean` | Cooperative moving-planes common-center radial symmetry and strict radial decrease (`coupled_movingPlanes_radial`) |
| `Papers/arxiv-2607.28279/PohozaevFunctional.lean` | Radial Pohozaev weights (`pohWeightA`, `pohWeightB`, `pohWeightC`), functionals (`pohCompJ`, `pohG`, `pohPotP`, `pohSumJ`, `pohCorrK`), derivative cancellation (`lemma4_1`, `pohCorrK_contDiffOn_and_hasDerivAt`), origin/infinity asymptotics, and strict positivity (`pohCorrK_pos_and_pohSumJ_pos`) |
| `Papers/arxiv-2607.28279/RadialAsymptotics.lean` | Canonical radial profile `radialProfile`, origin Taylor expansions to $O(r^4)$ / $O(r^3)$ and radial ODE exponential decay (`lemma3_2`, `lemma3_2_sub_isBigO`, `lemma3_2_deriv_isBigO`), and system Pohozaev properties (`lemma4_2`, `lemma4_3`, `prop4_4`) |
| `Papers/arxiv-2607.28279/RatioAnalysis.lean` | Component ratio `ratioEta` and auxiliary quotient `ratioZ` (`ratioX`, `ratioD`), equal-origin uniqueness (`lemma5_1`), origin concavity and radial flux identity (`lemma5_2`), quotient derivatives and asymptotics (`lemma5_3`), exclusion of ordered origin values (`not_lt_origin_of_isWeakCommonPotSol`, `lemma5_4`), and radial synchronization (`prop5_5`) |
| `Papers/arxiv-2607.28279/SynchronizedState.lean` | Scalar ground state `kwongProfile` (`existsUnique_pos_radial_cubicNLS`, `existsUnique_translateH1_kwongProfile_of_isWeakCubicNLS`), synchronised pair (`syncSol₁`, `syncSol₂`, `syncSol_isPosRadialSol`, `syncSol_weakCoupling_spec`), moving-planes $H^1$ bridge (`exists_translateH1_pos_radial_of_isWeakCubicSystemSol`), and endpoint sharpness at $\beta = 0$ and $\mu_1 = \mu_2 = \beta = \mu > 0$ |
| `Papers/arxiv-2607.28279/Uniqueness.lean` | Euler–Lagrange variational characterization (`isWeakCubicSystemSol_iff_eulerLagrange`), main theorems (`theorem1_1`, `weakCoupling_pos_radial_eq_syncSol`, `existsUnique_pos_radial_cubicSystemSol`, `pos_radial_cubicSystemSol_smooth_classical`, `cor1_3`, `cor1_3_existsUnique`, `weakCoupling_pos_classification_mod_translation`), and intended-domain benchmarks |

## Source-to-Lean Correspondence

| Source item (`Weak-coupling_uniqueness-revised5.tex`) | Lean declaration(s) |
|:--- |:--- |
| System (1.1) and energy functional $\mathcal{E}(u, v)$ | `IsWeakCubicSystemSol`, `energyFunctional`, `isWeakCubicSystemSol_iff_eulerLagrange` |
| Scalar equation (1.4) and synchronised state (1.2), (1.3) | `IsWeakCubicNLS`, `existsUnique_pos_radial_cubicNLS`, `kwongProfile`, `syncSol₁`, `syncSol₂`, `syncSol_isPosRadialSol` |
| Theorem 1.1 (radial uniqueness in weak coupling) | `theorem1_1`, `weakCoupling_pos_radial_eq_syncSol` |
| Remark after Theorem 1.1 (existence, radial uniqueness, $C^\infty$ regularity) | `existsUnique_pos_radial_cubicSystemSol`, `pos_radial_cubicSystemSol_smooth_classical`, `exists_classical_pos_smooth_of_isWeakCubicSystemSol` |
| Corollary 1.2, (1.5) (uniqueness modulo simultaneous translation) | `cor1_3`, `cor1_3_existsUnique`, `weakCoupling_pos_classification_mod_translation`, `coupled_movingPlanes_radial`, `exists_translateH1_pos_radial_of_isWeakCubicSystemSol` |
| Lemma 2.1, (2.1)–(2.5) (common-potential normalisation) | `normDet`, `normScale₁`, `normScale₂`, `normDelta`, `normEps`, `normTheta₁`, `normTheta₂`, `commonPotP`, `commonPotV`, `IsWeakCommonPotSol`, `lemma3_1_params`, `lemma3_1` |
| Lemma 2.2, (2.6)–(2.8) (origin Taylor expansion and exponential decay) | `radialProfile`, `lemma3_2`, `lemma3_2_sub_isBigO`, `lemma3_2_deriv_isBigO` |
| Lemma 3.1, (3.1)–(3.4) (component Pohozaev derivative identity) | `pohWeightA`, `pohWeightB`, `pohWeightC`, `pohCompJ`, `pohG`, `lemma4_1` |
| Lemma 3.2, (3.6), (3.7) (corrected Pohozaev derivative identity) | `pohPotP`, `pohSumJ`, `pohCorrK`, `pohCorrK_contDiffOn_and_hasDerivAt`, `lemma4_2` |
| Lemma 3.3, (3.9), (3.10) (Pohozaev asymptotics at $0^+$ and $\infty$) | `pohCorrK_asymptotics_zero`, `pohCompJ_tendsto_zero`, `pohWeightA_mul_P_sq_tendsto_zero`, `pohCorrK_tendsto_zero`, `lemma4_3` |
| Proposition 3.4, (3.11) (positivity $\mathscr{K} > 0$ and $\mathscr{J} > 0$) | `pohCorrK_pos_and_pohSumJ_pos`, `prop4_4` |
| Lemma 4.1, (4.1) (uniqueness from equal center values) | `lemma5_1` |
| Lemma 4.2, (4.2)–(4.5) (ratio concavity at $0$ and radial flux identity) | `ratioEta`, `lemma5_2` |
| Lemma 4.3, (4.6)–(4.10) (auxiliary quotient $Z$ identities and limits) | `ratioX`, `ratioD`, `ratioZ`, `lemma5_3` |
| Lemma 4.4, (4.11)–(4.15) (nonexistence of $y_2(0) > y_1(0)$) | `not_lt_origin_of_isWeakCommonPotSol`, `lemma5_4` |
| Proposition 4.5, (4.16) (radial component synchronization $y_1 = y_2$) | `prop5_5` |
| Remark around (5.1) (endpoint sharpness at $\beta = 0$ and $\mu_1 = \mu_2 = \beta = \mu$) | `decoupled_sync_isPosRadialSol`, `decoupled_pos_radial_unique`, `decoupled_not_unique_mod_simultaneous_translation`, `isotropic_family_isPosRadialSol`, `isotropic_endpoint_radial_not_unique`, `isotropic_endpoint_pos_radial_classification`, `isotropic_endpoint_pos_classification_mod_translation` |
