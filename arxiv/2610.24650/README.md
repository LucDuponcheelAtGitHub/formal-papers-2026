# Void probabilities for perturbed lattices under mixing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2610.24650` (*Void probabilities for perturbed lattices under
mixing* by Daniela Flimmel).

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *Void probabilities for perturbed lattices under mixing*
- **Author(s)**: Daniela Flimmel
- **Copyright**: Copyright © 2026 Daniela Flimmel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.24650 (`arXiv:2610.24650v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, proposition, theorem, corollary, remark, and proof in the compiled
manuscript (`void_probabilities_v3__1_.tex`, Sections 1–4) is formalized in **Lean under standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external
megatheorem axioms, and zero unproven conjecture assumptions:

- **Perturbed lattices, void probabilities, Fubini disintegration & $\alpha$-mixing (Section 2)**:
  Strictly stationary random fields $\mathbf{p} = \{p_i : i \in \mathbb{Z}^d\}$ on
  $\mathbb{R}^d$, random counting measures $\Xi = \sum_{i \in \mathbb{Z}^d} \delta_{i + p_i + U}$
  with independent uniform shift $U \sim \mathrm{Unif}([0, 1)^d)$, stationarized and independently
  perturbed specializations, spatial stationarity of $\Xi$, Fubini disintegration of
  $\mathcal{P}(B) = \mathbb{P}(\Xi(B) = 0)$ over $[0, 1)^d$, Rosenblatt $\alpha$-mixing
  coefficients $\alpha_{k,\ell}(r)$, and site hitting probabilities $q_i(u, B) =
  \mathbb{P}(i + p_i + u \in B)$.
- **General void-probability bound & lattice-cube unions (Section 3 & Section 4, Theorem 1 &
  Proposition 1)**:
  Modular residue pigeonhole separation on $\mathbb{Z}^d$ combined with sequential
  $\alpha_{1,\infty}(r)$ mixing estimates yielding
  $\mathcal{P}(B) \le \exp(-c_d \varepsilon M / r^d) + (M / r^d)\alpha_{1,\infty}(r)$ for all
  $r \ge 1$, and moment-free tightness specialization to finite unions of unit lattice cubes
  $B = \bigcup_{k \in I} (k + [0, 1)^d)$.
- **Growing observation sets with nonempty interior & mixing-rate corollaries (Section 3 &
  Section 4, Theorem 2, Corollary 1 & Remark 1)**:
  Inner lattice-cube approximation of dilated bounded Borel sets $t K$ with nonempty interior,
  stretched-exponential decay $O(\exp(-c_2 t^{d/(d+1)}))$ under exponential $\alpha$-mixing,
  logarithmic-corrected polynomial decay $O(t^{-p}(\log t)^{1 + p/d})$ and $O(t^{-\eta})$
  ($\eta < p$) under polynomial $\alpha$-mixing, and exponential-in-volume decay under
  finite-range ($m$-dependent) perturbation fields.
- **Independent perturbations & periodized densities (Subsection 3.1, Proposition 2, Corollary 2 &
  Remark 2)**:
  Infinite-product representation $\mathcal{P}(B) = \int_{[0, 1)^d} \prod_{i \in \mathbb{Z}^d}
  (1 - q_i(u, B))\,du$, exponential bound via total hitting mass $\sum_{i \in \mathbb{Z}^d}
  q_i(u, B)$, Tonelli periodized density identity $g(x) = \sum_{i \in \mathbb{Z}^d} f(x - i)$,
  exponential-in-volume decay $\mathcal{P}(B) \le e^{-c |B|}$ when $c = \operatorname*{ess\,inf}_{x
  \in [0, 1)^d} g(x) > 0$, and sufficient conditions via lower bounds on $[0, 1)^d$ or continuous
  positive densities on $[0, 1]^d$.

## Section-to-Module Mapping

| Paper Section (`arXiv:2610.24650`) | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Section 2 (, void probabilities, , ) & Eq. | `Papers.arxiv_2610_24650.Defs` | `TauCeti.latticePoint`, `le_dist_latticePoint_of_mod_eq`, `IsStationaryField`, `perturbedLattice`, `IsPerturbedLattice`, `IsIndepPerturbedLattice`, `IsStationarizedLattice`, `voidProbField`, `voidProbField_eq_toReal_voidProb`, `voidProbField_eq_lintegral`, `voidProbField_eq_integral`, `IsPerturbedLattice.isStationaryRandomMeasure`, `IsPerturbedLattice.voidProbField_vadd`, `ProbabilityTheory.alphaMixing`, `fieldSubSigma`, `latticeSetEDist`, `latticeSetDist`, `fieldAlpha`, `hitProb` |
| Section 3 & Section 4 | `Papers.arxiv_2610_24650.GeneralBound` | `generalVoidConst`, `voidProb_le_of_good_sites_const`, `voidProb_le_of_good_sites`, `cubeTightRadius`, `cubeVoidConst`, `voidProb_biUnion_latticeCube_le_of_marginal`, `voidProb_biUnion_latticeCube_le` |
| Section 3 & Section 4 (, , Remark 1) | `Papers.arxiv_2610_24650.GrowingSets` | `innerCubeThreshold`, `growingSetVoidConst`, `voidProb_smul_le_of_nonempty_interior_const`, `voidProb_smul_le_of_nonempty_interior`, `voidProb_smul_le_of_exp_mixing`, `voidProb_smul_isBigO_of_poly_mixing`, `voidProb_smul_isBigO_rpow_of_poly_mixing`, `voidProb_smul_le_of_finite_range`, `voidProb_biUnion_latticeCube_le_of_finite_range` |
| Subsection 3.1 (, , Remark 2) | `Papers.arxiv_2610_24650.Independent` | `summable_hitProb`, `multipliable_one_sub_hitProb`, `voidProb_eq_integral_tprod_of_indep`, `voidProb_le_integral_exp_neg_tsum_of_indep`, `periodizedDensity`, `periodizedDensityEssInf`, `tsum_hitProb_eq_setLIntegral_periodizedDensity`, `voidProb_le_exp_neg_mul_volume_of_hasPDF`, `voidProb_le_exp_neg_mul_volume_of_density`, `voidProb_le_exp_neg_mul_volume_of_density_ge_on_unitCube`, `exists_pos_voidProb_le_exp_neg_mul_volume_of_continuousOn_unitCube` |
| Intended-domain witnesses | `Papers.arxiv_2610_24650.Witnesses` | `isStationarizedLattice_canonical`, `isIndepPerturbedLattice_canonical`, `uniformProdSpace`, `uniformProdMeasure`, `isIndepPerturbedLattice_uniformProd`, `exists_joint_witness_indep_mixing`, `movingAvgDisp`, `isPerturbedLattice_movingAvg`, `fieldAlpha_movingAvg_eq_zero_of_gt`, `not_isIndepPerturbedLattice_movingAvg`, `exists_joint_witness_dependent_mixing` |
| Top-level paper export | `Papers.arxiv_2610_24650` | Re-exports all five paper modules |
