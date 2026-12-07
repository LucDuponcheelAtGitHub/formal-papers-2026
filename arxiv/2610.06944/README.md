# Equilibria of Inverse-Square Repulsion on the Line Are Arithmetic Progressions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (with standard axioms) of Alper Ferudun, *Equilibria of Inverse-Square
Repulsion on the Line Are Arithmetic Progressions* (`arXiv:2610.06944v1`, October 3, 2026).

## Source & Attribution

- **Title**: *Equilibria of Inverse-Square Repulsion on the Line Are Arithmetic Progressions*
- **Author(s)**: Alper Ferudun
- **Copyright**: Copyright © 2026 Alper Ferudun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.06944 (`arXiv:2610.06944v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2610.06944v1` (October 3, 2026).
- **Coverage**: All definitions, theorems, propositions, lemmas, and formalizable mathematical
  remarks in `arXiv:2610.06944v1` are formalized faithfully on genuine Lean carriers (`Set ℝ`,
  `ℤ → ℝ`, `Kernel ℤ ℤ`, `Measure (ℕ → ℤ)` via `TauCeti.Probability`):
  - **Definition 1.1 (`def:eq`, `eq:E1`, `eq:E2`) & single-point finiteness remark**:
    `IsLocallyFiniteSet`, `IsSEquilibrium`, `finite_Icc_and_ncard_le_of_summable_at_one_point`,
    `isLocallyFiniteSet_of_summable_at_one_point`, and
    `summable_at_all_points_of_summable_at_one_point`.
  - **Theorem 1.2 (`thm:main`)**: `arithmetic_progression_of_isSEquilibrium`,
    `increasing_enumeration_arithmetic_progression_of_isSEquilibrium`,
    `isSEquilibrium_arithmetic_progression`, and `isSEquilibrium_iff_arithmetic_progression`.
  - **Remark 1.3(c) (`rem:scope`)**: `arithmetic_progression_not_isSEquilibrium_of_le_one`
    (for $s \le 1$, no arithmetic progression satisfies the total-force finiteness condition).
  - **Section 2 (`lem:order`, `lem:ratio`, `lem:harmonic`, `lem:comparison`, `rem:max`)**:
    unboundedness and unique-up-to-shift increasing enumeration, the gap ratio equation
    $2 r_s^{-s} + (1 + r_s)^{-s} = 1$ (with numerical bounds $1.5386 < r_2 < 1.5387$),
    harmonicity of consecutive gaps for divided-difference conductances $c(n, j)$, the
    comparison bound $c(n, j) \le K_s |a_j - a_n|^{-s-1}$ (with $K_2$ and $(1 + r_2)(2 + r_2)$
    estimates), and the maximum/minimum principles for consecutive gaps.
  - **Section 3 (`sec:networks`, `eq:green`, `lem:dirichlet`, `lem:liouville`, `lem:doob`)**:
    long-range countable reversible electrical networks `IsNetwork`, Green's identity with
    unconditional summability, the Dirichlet principle bounding the no-return probability via
    finite-support energies, the martingale-convergence Liouville theorem for positive harmonic
    functions on recurrent irreducible networks, and the Doob $h$-transform `doobNetwork`
    preserving return probabilities and transforming energies.
  - **Section 4 (`prop:energy`, `eq:split`, `eq:int1`, `eq:int2`, `eq:S1`, `eq:inner`, `eq:S1-s`,
    `eq:S1-2`, `eq:count`, `eq:S2`)**: explicit piecewise-linear cutoff functions `cutoffFn` and
    `cutoffSeq`, near-pair and far-pair double-sum energy estimates for both $1 < s < 2$ and
    $s = 2$, and $\mathcal{E}_{c^*}(f_R) \to 0$ as $R \to \infty$.
  - **Section 5 (`rem:doob`, `rem:generalF`)**: the general-sequence quantitative energy bounds
    (`energy_doob_cutoff_le_of_ratio_bound_lt_two`,
    `energy_doob_cutoff_le_of_ratio_bound_two_of_ncard_le`,
    `energy_doob_cutoff_le_of_ratio_bound_two`), recurrence of both the original gap network $c$
    and its Doob transform $c^*$ (`isRecurrentWalk_gapNetwork`), and divided-difference
    harmonicity and maximum/minimum principles for general strictly decreasing force laws
    $F : \mathbb{R} \to \mathbb{R}$ on $(0, \infty)$ (`generalForceConductance`,
    `gapSeq_eq_of_isMax_generalForce`, `gapSeq_eq_of_isMin_generalForce`).

## Module Map

| Module | Contents | Source Sections |
|:--- |:--- |:--- |
| [`Equilibrium.lean`](Papers/arxiv_2610_06944/Equilibrium.lean) | `IsLocallyFiniteSet`, `IsSEquilibrium`, single-point finiteness, increasing enumeration, one-sided forces & force balance | §1 (`def:eq`), §2 (`lem:order`, `sec:gaps`) |
| [`Gaps.lean`](Papers/arxiv_2610_06944/Gaps.lean) | `gapRatioBound`, `gapConductance`, `gapConductanceConst`, harmonicity, comparison estimates, max/min principles, general force laws | §2 (`lem:ratio`, `lem:harmonic`, `lem:comparison`, `rem:max`), §5 (`rem:generalF`) |
| [`Networks.lean`](Papers/arxiv_2610_06944/Networks.lean) | `IsNetwork`, `networkKernel`, `networkWalkLaw`, `networkEnergy`, Green's identity, Dirichlet principle, Liouville theorem, Doob transform | §3 (`sec:networks`, `eq:green`, `lem:dirichlet`, `lem:liouville`, `lem:doob`) |
| [`Cutoff.lean`](Papers/arxiv_2610_06944/Cutoff.lean) | `cutoffFn`, `cutoffSeq`, support localization, integral comparison estimates, Jensen/near-pair/far-pair sum bounds | §4 (`prop:energy` Steps 1–4, `eq:int1`–`eq:S2`) |
| [`Energy.lean`](Papers/arxiv_2610_06944/Energy.lean) | `gapNetwork_*`, general-sequence & equilibrium Doob energy bounds, $\mathcal{E}_{c^*}(f_R) \to 0$, `thm:main` & converse, `rem:scope`(c) | §4 (`prop:energy`, `thm:main`), §1 (`rem:scope`), §5 (`rem:doob`) |
| [`../arxiv-2610.06944.lean`](Papers/arxiv_2610_06944/) | Umbrella module re-exporting all five submodules | Complete paper |

## Fidelity Table

| Source Result | Lean Declaration(s) | Module | Verification | Notes |
|:--- |:--- |:--- |:--- |:--- |
| Def. 1.1 (`def:eq`, `eq:E1`–`eq:E2`) | `IsLocallyFiniteSet`, `IsSEquilibrium` | `Equilibrium.lean` | Standard axioms | Includes nontriviality (`Set.Nontrivial X`), local finiteness, summability, zero net force |
| §1 single-point finiteness remark | `finite_Icc_and_ncard_le_of_summable_at_one_point`, `isLocallyFiniteSet_of_summable_at_one_point`, `summable_at_all_points_of_summable_at_one_point` | `Equilibrium.lean` | Standard axioms | Exact $1 + M^s \sum_{y \ne x_0} |y - x_0|^{-s}$ bound |
| Lem. 2.1 (`lem:order`) | `IsSEquilibrium.not_bddAbove`, `IsSEquilibrium.not_bddBelow`, `IsSEquilibrium.exists_increasing_enumeration`, `increasing_enumeration_unique_shift` | `Equilibrium.lean` | Standard axioms | Unique up to integer index shift |
| §2 force balance | `gapSeq`, `leftForce`, `rightForce`, `leftForce_eq_rightForce` | `Equilibrium.lean` | Standard axioms | $F_n^- = F_n^+ < \infty$ |
| Lem. 2.2 (`lem:ratio`) | `gapRatioBound`, `one_lt_gapRatioBound`, `gapSeq_ratio_bounds`, `gapRatioBound_two_bounds` | `Gaps.lean` | Standard axioms | $1.5386 < r_2 < 1.5387$ verified rigorously |
| Lem. 2.3 (`lem:harmonic`, `eq:harmonic`) | `gapConductance`, `gapConductance_symm`, `gapConductance_pos_of_ne`, `gapConductance_two_of_ne`, `tsum_gapConductance_mul_sub_eq_zero` | `Gaps.lean` | Standard axioms | Exact divided differences; $s = 2$ formula $(D + D') / (D^2 D'^2)$ |
| Lem. 2.4 (`lem:comparison`, `eq:cbound`) | `gapConductanceConst`, `min_dist_next_ge_of_ratio_bound`, `min_dist_next_ge`, `gapConductance_le_of_ratio_bound`, `gapConductance_le`, `gapConductance_two_le`, `summable_gapConductance`, `tsum_gapConductance_mul_gapSeq` | `Gaps.lean` | Standard axioms | General ratio-bounded & equilibrium bounds; $(1 + r_2)(2 + r_2) \in (8.983, 8.984)$ verified |
| Rem. 2.5 (`rem:max`) | `gapSeq_eq_of_isMax`, `gapSeq_eq_of_isMin` | `Gaps.lean` | Standard axioms | Maximum and minimum principles for `gapSeq` |
| §3 networks & `eq:green` | `IsNetwork`, `networkKernel`, `networkWalkLaw`, `networkEnergy`, `networkEnergyReal`, `summable_green_identity`, `green_identity` | `Networks.lean` | Standard axioms | Built directly on `TauCeti.Probability` Markov chain trajectory measures |
| Lem. 3.1 (`lem:dirichlet`) | `dirichlet_no_return_le_energyReal`, `dirichlet_no_return_le_energy`, `isRecurrentWalk_of_sInf_energyReal_eq_zero` | `Networks.lean` | Standard axioms | Exact $\pi(x_0) P_{x_0}[X_t \ne x_0 \ \forall t \ge 1] \le \mathcal{E}_c(f)$ |
| Lem. 3.2 (`lem:liouville`) | `eq_of_isRecurrentWalk_of_isNetworkHarmonic_of_nonneg`, `eq_of_isRecurrentWalk_of_isNetworkHarmonic` | `Networks.lean` | Standard axioms | Martingale convergence + recurrence |
| Lem. 3.3 (`lem:doob`) | `doobNetwork`, `isNetwork_doobNetwork`, `isNetworkHarmonic_inv_doobNetwork`, `returnProb_doobNetwork_eq`, `isRecurrentWalk_doobNetwork_iff`, `networkEnergyReal_mul_eq_doobNetwork` | `Networks.lean` | Standard axioms | Parts (a)–(d) proved in full generality |
| Prop. 4.1 (`prop:energy`) & Rem. 5.1 (`rem:doob`) | `cutoffFn`, `cutoffSeq`, `near_sum_le_of_ratio_bound_lt_two`, `near_sum_le_of_ratio_bound_two`, `far_sum_le_of_ratio_bound`, `energy_doob_cutoff_le_of_ratio_bound_lt_two`, `energy_doob_cutoff_le_of_ratio_bound_two_of_ncard_le`, `energy_doob_cutoff_le_of_ratio_bound_two`, `energy_doob_cutoff_le_lt_two`, `energy_doob_cutoff_le_two`, `tendsto_energy_doob_cutoff_zero` | `Cutoff.lean`, `Energy.lean` | Standard axioms | General ratio-bounded sequence bounds (`rem:doob`, without requiring `IsNetwork`) + equilibrium bounds (`prop:energy`) for $1 < s < 2$ and $s = 2$ |
| Thm. 1.2 (`thm:main`) | `isRecurrentWalk_gapNetwork`, `one_div_gapSeq_eq_const_of_isSEquilibrium`, `gapSeq_eq_const_of_isSEquilibrium`, `increasing_enumeration_arithmetic_progression_of_isSEquilibrium`, `arithmetic_progression_of_isSEquilibrium`, `isSEquilibrium_arithmetic_progression`, `isSEquilibrium_iff_arithmetic_progression` | `Energy.lean` | Standard axioms | Both forward classification ($1 < s \le 2$) and converse ($s > 1$) |
| Rem. 1.3(c) (`rem:scope`) | `arithmetic_progression_not_isSEquilibrium_of_le_one` | `Energy.lean` | Standard axioms | Divergence of total force for $s \le 1$ |
| Rem. 5.4 (`rem:generalF`) | `generalForceConductance`, `summable_and_tsum_generalForceConductance_mul_sub_eq_zero`, `gapSeq_eq_of_isMax_generalForce`, `gapSeq_eq_of_isMin_generalForce` | `Gaps.lean` | Standard axioms | Divided-difference harmonicity and max/min principles for general strictly decreasing force laws $F$ |
