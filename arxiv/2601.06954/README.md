# Arithmetic Complexity of Solutions of the Dirichlet Problem (`arXiv:2601.06954`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Holger Boche, Volker Pohl, and H. Vincent Poor**, *Arithmetic Complexity of Solutions of the Dirichlet Problem*, `arXiv:2601.06954` (*Applied and Computational Harmonic Analysis*, DOI [`10.1016/j.acha.2026.101939`](https://doi.org/10.1016/j.acha.2026.101939)), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Arithmetic Complexity of Solutions of the Dirichlet Problem*
- **Author(s)**: Holger Boche, Volker Pohl, H. Vincent Poor
- **Copyright**: Copyright © 2027 Holger Boche, Volker Pohl, H. Vincent Poor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.06954 (`arXiv:2601.06954v1`); DOI: https://doi.org/10.1016/j.acha.2026.101939
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

The paper determines the exact position in the Zheng–Weihrauch arithmetic hierarchy of real numbers of the two classical approaches to solving the Dirichlet problem on the open unit disk $\mathbb{D} \subset \mathbb{C}$:

1. **Dirichlet's variational principle (Section 6):** For every Turing-computable continuous boundary function $f \in \mathcal{C}_c(\partial\mathbb{D})$ with finite Dirichlet energy $\mathrm{E}(f) < \infty$, the minimal interior Dirichlet energy $\underline{\mathrm{E}}(f) = \min_{u \in \mathcal{M}(f)} \mathrm{E}(u)$ belongs to $\Sigma_1$, and conversely every strictly positive $\alpha \in \Sigma_1$ is attained as $\underline{\mathrm{E}}(f_*) = \alpha$ for some $f_* \in \mathcal{C}_c(\partial\mathbb{D})$ (**Theorem 3**). Consequently, there exist computable boundary functions $f \in \mathcal{C}_c(\partial\mathbb{D})$ with $\mathrm{E}(f) < \infty$ whose minimal Dirichlet energy $\underline{\mathrm{E}}(f)$ and $H^{1/2}$ norm are non-computable and which fail to lie in $H^{1/2}_c(\partial\mathbb{D})$ (**Corollary 4**, **Remark 11**), admitting neither computable decreasing sequences of upper bounds (**Corollary 5**) nor computable minimizing sequences $(F_n)$ in $\mathcal{C}_c(\overline{\mathbb{D}}) \cap \mathcal{M}(f_*)$ with computable energies (**Theorem 6**).
2. **Radial boundary values of the Poisson integral (Section 7):** For every computable angle $\theta \in \Delta_1$ and every weakly computable real number $\alpha \in \mathbf{C}_2$, there exists a continuous Sobolev-computable boundary function $f_* \in H^{1/2}_c(\partial\mathbb{D}) \cap \mathcal{C}(\partial\mathbb{D})$ with $\lim_{r \to 1^-} (\mathrm{P}_r f_*)(e^{i\theta}) = f_*(e^{i\theta}) = \alpha$, whereas for every $f \in L^2_c(\partial\mathbb{D}) \cap \mathcal{C}(\partial\mathbb{D})$ the boundary value $f(e^{i\theta})$ lies in $\Delta_2$ (**Theorem 7**). In particular, continuous functions in $H^{1/2}_c(\partial\mathbb{D})$ need not be Banach–Mazur computable (**Corollary 8**), and their boundary values at computable points need not admit any computable monotonically increasing or monotonically decreasing approximating sequence (**Corollary 9**).

## Module Layout

### Paper Package (`namespace Papers.arxiv_2601_06954`)

- `Papers/arxiv_2601_06954/Defs.lean` — Sections 2–5 and Appendix A: disk/circle carriers, real Fourier series and Parseval's identity, $H^{1/2}(\partial\mathbb{D})$, boundary and interior Dirichlet energies, Definitions 1–12, Pour-El–Richards Banach computability structures and effective separability for $\mathcal{C}(\partial\mathbb{D})$, $L^2(\partial\mathbb{D})$, and $H^{1/2}(\partial\mathbb{D})$, Banach–Mazur computability, Propositions 1 and 2 ($\Delta_1 = \Sigma_1 \cap \Pi_1$, $\Delta_2 = \Sigma_2 \cap \Pi_2$), strict hierarchy separations ($\Delta_1 \subsetneq \Sigma_1, \Pi_1$ and $\Sigma_1 \cup \Pi_1 \subsetneq \mathbf{C}_2$), the complete $n$-level Zheng–Weihrauch hierarchy, Poisson integral formulas, and Dirichlet's variational principle.
- `Papers/arxiv_2601_06954/DiskComputability.lean` — Canonical Pour-El–Richards Banach computability structure $\mathcal{C}_c(\overline{\mathbb{D}})$ on $C(\overline{\mathbb{D}}, \mathbb{R})$ generated by real bivariate monomials, effective separability, computability preservation by the Poisson integral $\mathcal{C}_c(\partial\mathbb{D}) \to \mathcal{C}_c(\overline{\mathbb{D}})$, and uniform computability of sampled radial Fourier coefficients.
- `Papers/arxiv_2601_06954/InteriorEnergySigma1.lean` — Dyadic polygonal and Riemann lower approximations of radial polar-Fourier modes proving that every $g \in \mathcal{C}_c(\overline{\mathbb{D}}) \cap \mathcal{C}^1(\mathbb{D})$ with finite interior Dirichlet energy satisfies $\mathrm{E}(g) \in \Sigma_1$.
- `Papers/arxiv_2601_06954/DirichletMinimization.lean` — Section 6: Theorem 3 (Parts 1 and 2), Corollary 4, Remark 11, Corollary 5, Theorem 6 and its computable-energy-sequence variant, non-effective convergence in Dirichlet energy (`equ:ConvergenceInEnergy`), and intended-domain joint non-vacuity witness.
- `Papers/arxiv_2601_06954/PoissonIntegral.lean` — Section 7: logarithmic cosine packets and uniform $H^{1/2}$ bounds, Theorem 7 (Parts 1 and 2), Corollary 8, strict inclusion $H^{1/2}_c(\partial\mathbb{D}) \cap \mathcal{C}(\partial\mathbb{D}) \subsetneq L^2_c(\partial\mathbb{D}) \cap \mathcal{C}(\partial\mathbb{D})$, Corollary 9 (Parts 1 and 2), and intended-domain joint non-vacuity witness at $\theta = \pi / 3$.

### Reusable `PaperLib` Foundations (`namespace PaperLib`)

- `PaperLib/Analysis/Fourier/CircleRealFourier.lean` — Real trigonometric modes, Euler–Fourier coefficients, real Parseval's identity, $L^2$ partial-sum convergence, and uniform/Hilbert density of rational trigonometric polynomials on $\mathbb{T}_{2\pi}$.
- `PaperLib/Analysis/Fourier/CircleHalfSobolev.lean` — Extended-valued boundary Dirichlet energy, the real Hilbert Sobolev space $H^{1/2}(\mathbb{T}_{2\pi})$, embedding into complex $H^{1/2}$, and continuous lacunary series of infinite Dirichlet energy.
- `PaperLib/Analysis/Complex/DiskPoissonIntegral.lean` — Polar Poisson kernel, harmonic Fourier series, Dirichlet-problem existence and uniqueness on $\mathbb{D}$, uniform radial boundary convergence, Fourier coefficient norm bounds, and radial Fourier coefficients of the Poisson integral.
- `PaperLib/Analysis/Complex/DiskDirichletPrinciple.lean` — Interior Dirichlet energy on $\mathbb{D}$, polar-Fourier Parseval decomposition on $\mathcal{C}^1(\mathbb{D})$, Dirichlet's variational principle, uniqueness of the harmonic minimizer, and Pythagorean Dirichlet orthogonality.
- `PaperLib/Computability/ComputableAnalysis/ComputableRat.lean` — Primitive recursive integer and natural-number arithmetic, computable maps and sequences into $\mathbb{Q}$, canonical Gödel coding of $\mathbb{Q}$, and uniform closure under field, lattice, sum, and extremum operations.
- `PaperLib/Computability/ComputableAnalysis/ComputableReal.lean` — Effective convergence, computable real subfield of $\mathbb{R}$, and uniform closure of computable single and double sequences of reals.
- `PaperLib/Computability/ComputableAnalysis/Trigonometric.lean` — Computability of $\pi$ (with irrationality), $\sin$, $\cos$, $\tan$, and $\log$ on positive computable reals and sequences.
- `PaperLib/Computability/ComputableAnalysis/BanachStructure.lean` — Pour-El–Richards axiomatic Banach computability structures (Axioms 1–3), effective generating sets, effective separability, and canonical structures generated by dense sequences.
- `PaperLib/Computability/ComputableAnalysis/SemiComputableReal.lean` — First-level Zheng–Weihrauch classes $\Delta_1, \Sigma_1, \Pi_1, \mathbf{C}_1, \mathbf{C}_2$, $\Delta_1 = \Sigma_1 \cap \Pi_1$, Weihrauch–Zheng characterization of $\mathbf{C}_2$, Specker–Turing separation $\Delta_1 \subsetneq \Sigma_1, \Pi_1$, and Ambos-Spies–Weihrauch–Zheng finite-injury separation $\Sigma_1 \cup \Pi_1 \subsetneq \mathbf{C}_2$.
- `PaperLib/Computability/ComputableAnalysis/ZhengWeihrauch.lean` — Second-level classes $\Delta_2, \Sigma_2, \Pi_2$, minimax theorem $\Delta_2 = \Sigma_2 \cap \Pi_2$, and the general $n$-level Zheng–Weihrauch hierarchy $(\Sigma_n, \Pi_n, \Delta_n)$.

## Source-to-Lean Correspondence

| Source Item | Lean Declaration (`Papers.arxiv_2601_06954`) |
|---|---|
| §2 Fourier series & Parseval (`equ:FourierCoef`–`equ:Parseval`) | `fourierCoeff_eq_intervalIntegral`, `tendsto_fourierPartialSum_l2`, `parseval_identity` |
| §2 $H^{1/2}(\partial\mathbb{D})$ & Dirichlet energy (`equ:H12_norm`, `equ:DirichletEnergy`) | `HalfSobolevCircle`, `halfSobolevCircle_norm_sq`, `boundaryDirichletEnergy`, `dirichletEnergy`, `norm_fderiv_sq_eq_grad_sq` |
| §3 Definitions 1–5 | `IsComputableRationalSeq`, `EffectivelyConverges`, `IsComputableNumber`, `IsComputableNumberSeq`, `IsBanachMazurComputable` |
| §3 Axioms 1–3, Definitions 6–7, Remarks 5–7 | `continuousCircleComputability`, `l2CircleComputability`, `halfSobolevCircleComputability`, `isComputableContinuous_iff`, `isComputableHalfSobolev_iff`, `isEffectivelySeparable_circleSpaces`, `isBanachMazurComputable_of_computableContinuous` |
| §3 / §6 $\mathcal{C}_c(\overline{\mathbb{D}})$ | `continuousDiskComputability`, `isEffectivelySeparable_continuousDisk`, `isComputableContinuousDisk_poissonIntegral` |
| §4 Proposition 1 (`prop:Delta1isUnion`) & Remark 9 | `prop1_delta1_eq_sigma1_inter_pi1`, `remark9_delta1_ssubset_sigma1_and_pi1` |
| §4 Definition 9 & Remark 10 | `remark10_semiComputable_ssubset_weaklyComputable` |
| §4 Proposition 2 (`prop:Delta2isUnion`) | `prop2_delta2_eq_sigma2_inter_pi2` |
| Appendix A Definition 12 & Remark | `appendixA_zhengWeihrauch_hierarchy` |
| §5 Dirichlet problem & Dirichlet's principle (`equ:DirProblem`–`equ:MinEnergy`) | `classical_dirichlet_problem`, `classical_dirichlet_principle` |
| §6 Theorem 3 (`thm:MinEnergInSigma1`) | `thm3_minDirichletEnergy_mem_sigma1`, `thm3_exists_computableContinuous_minDirichletEnergy_eq` |
| §6 Corollary 4 (`cor:NonComputableMinimum`) & Remark 11 (`rem:NotH12computable`) | `cor4_exists_computableContinuous_noncomputable_minEnergy` |
| §6 Corollary 5 (`cor:NoSequenceOfUpperBounds`) | `cor5_exists_no_computable_decreasing_upper_bounds`, `no_computable_decreasing_seq_to_minDirichletEnergy` |
| §6 Theorem 6 & `equ:ConvergenceInEnergy` | `thm6_no_computable_minimizing_sequence`, `not_mem_delta1_dirichletEnergy_of_computable_admissible`, `thm6_no_computable_energy_minimizing_sequence`, `non_effective_dirichletEnergy_convergence` |
| §7 Theorem 7 (`thm:MainThm2`) | `thm7_exists_computableHalfSobolev_continuous_eval_eq`, `thm7_eval_mem_delta2_of_computableL2_continuous`, `thm7_eval_mem_delta2_of_computableHalfSobolev_continuous` |
| §7 Corollary 8 (`cor:NotBanachMazurComputable`) & space inclusion | `cor8_exists_computableHalfSobolev_not_banachMazurComputable`, `computableHalfSobolev_inter_continuous_ssubset_l2` |
| §7 Corollary 9 | `cor9_no_computable_monotone_approx`, `no_computable_monotone_approx_of_eval_not_mem_semiComputable` |
