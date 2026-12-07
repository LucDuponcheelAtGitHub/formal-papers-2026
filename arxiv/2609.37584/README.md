# Formation of Shear Bands through Discrete Localized Plastic Increments (`arXiv:2609.37584v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Heiner Olbermann and Hidde Schönberger, *Formation of shear bands through discrete localized plastic increments*, `arXiv:2609.37584v1` (2026-09-29).

## Formalization Notes

The notes below record two minor statement discrepancies identified while formalizing Heiner Olbermann and Hidde Schönberger, *Formation of shear bands through discrete localized plastic increments*, `arXiv:2609.37584v1` (2026-09-29), together with compiling counterexamples and proved repairs.

---

### 1. Jump-Time Summation Endpoint in Energy Inequality (EI) (Section 2, Definition 2.4)

- **Compiled location**: `OlbermannSchonberger26.tex`, lines 666–676 (Definition 2.4, Eq. (EI)) and lines 732–762 (Remark 2.5, item b).
- **Statement in preprint**: A left-continuous piecewise constant path $p : [0, T] \to \mathcal{P}$ is called a *constrained energetic solution* if for all $t \in [0, T]$,
  $$\mathcal{J}(t, p(t)) + \sum_{s \in J(p) \cap [0, t]} \mathcal{T}(s, p(s), p(s^+)) \leq \mathcal{J}(0, p(0)) + \int_0^t \partial_s \mathcal{J}(s, p(s)) \, \mathrm{d}s.$$
- **Note**: Because $p$ is *left-continuous*, at a jump time $t \in J(p)$ the value $p(t) = p(t^-)$ is the pre-jump state, whereas the transition cost $\mathcal{T}(t, p(t), p(t^+))$ is incurred only upon passing to the right limit $p(t^+)$ for times $s > t$. Including $s = t$ in the sum $\sum_{s \in J(p) \cap [0, t]}$ adds $\mathcal{T}(t, p(t), p(t^+)) > 0$ at $t$ before the jump takes effect on $\mathcal{J}(t, p(t))$, contradicting Remark 2.5(b) (Eq. (2.4), lines 732–762, whose telescoping proof over $t \in (t_i, t_{i+1}]$ sums strictly over $t_i < t$, i.e. $s \in J(p) \cap [0, t)$).
- **Counterexample and formalization**:
  - Formalized in [`SettingBasic.lean`](Papers/arxiv_2609_37584/SettingBasic.lean): `ConstrainedEnergeticSolution` replaces $J(p) \cap [0, t]$ with $J(p) \cap [0, t)$ (equivalently $s < t$), under which Remark 2.5(b) (`constrainedEnergeticSolution_ei_iff_forall_jump_mem_Acal`) and Theorem 2.6 (`existence_rimp`, in [`ExistenceRimpConvergence.lean`](Papers/arxiv_2609_37584/ExistenceRimpConvergence.lean)) hold as stated.
  - Theorem `erratum1_counterexample` ([`SettingBasic.lean`](Papers/arxiv_2609_37584/SettingBasic.lean)) constructs an explicit rate-independent elasto-plastic system `erratum1System` on $\Omega = B_1(0) \subset \mathbb{R}^2$ satisfying the discreteness hypothesis Eq. (2.3) with $\gamma_0 = \sqrt{2}\pi > 0$ and $f \equiv 0$, together with a single-jump path `erratum1Path` jumping at $t = 1/2$ that satisfies global stability (S), Remark 2.5(b) (Eq. (2.4)), and the repaired `ConstrainedEnergeticSolution`, while violating the literal closed-interval inequality `ConstrainedEnergeticSolutionOriginal` at $t = 1/2$.

---

### 2. Reflected Shear Direction in the Half-Space and Mixed-Neumann Image Formulas (Sections 5 and 6.2)

- **Compiled location**: `OlbermannSchonberger26.tex`, Section 5 lines 1392–1403 (half-space energy-change and minimizer-characterization formulas) and Section 6.2 lines 1773–1794 (mixed-Neumann corrector quadratic form and self-energy bound).
- **Statement in preprint**: For $\Omega = \mathbb{R}^2_+ = (0, \infty) \times \mathbb{R}$ with homogeneous Neumann condition on $\{0\} \times \mathbb{R}$ and $R(x_1, x_2) = (-x_1, x_2)$, the preprint writes
  $$w_{\nu, y}(x) = v_\nu(x - y) + v_\nu(x_1 + y_1, x_2 - y_2),$$
  and deduces $\mathcal{J}_0(\mathbbm{1}_{B_\delta(y)} \nu) = \frac{\mu}{2}|B_\delta(0)|\left(\frac{1}{2} + \frac{\delta^2}{8 y_1^2}(\nu_1^2 - \nu_2^2)\right)$ (and the corresponding terms $-\nu \cdot \nabla V_{-y_1, y_2}(y) \nu$ and $+\frac{\delta^2}{8 y_1^2}(\nu_1^2 - \nu_2^2)$ in Section 6.2).
- **Note**: Because $v_\nu(x) = \nu \cdot V(x)$ with $V(R z) = R V(z)$, even reflection across $\{x_1 = 0\}$ transforms $v_\nu(R x - y) = \nu \cdot V(R(x - R y)) = (R\nu) \cdot V(x - R y) = v_{R\nu}(x - R y)$ where $R\nu = (-\nu_1, \nu_2)$, rather than $v_\nu(x - R y)$. Without reflecting $\nu \mapsto R\nu$, the normal derivative $\partial_{x_1} w_{\nu, y}$ fails to vanish on $\{0\} \times \mathbb{R}$ whenever $\nu_1 \neq 0$ (e.g. for $\nu = e_1$, where $v_{e_1}(x - y) + v_{e_1}(x - R y)$ is odd in $x_1$ and vanishes on $\{x_1 = 0\}$ rather than having zero normal derivative). With the true image solution $w_{\nu, y}(x) = v_\nu(x - y) + v_{R\nu}(x - R y)$, the cross-term at $y$ evaluates to $-\nu \cdot \nabla v_{R\nu}(y - R y) = -\frac{\delta^2}{8 y_1^2}$, which is *independent* of $\nu \in \mathbb{S}^1$ (replacing $+\frac{\delta^2}{8 y_1^2}(\nu_1^2 - \nu_2^2)$ by $-\frac{\delta^2}{8 y_1^2}$, and reflecting $\nu \mapsto R\nu$ in the reflected corrector term of Section 6.2 to $-(R\nu) \cdot \nabla V_{R y}(y)\nu$). For $\nu_1 \neq 0$, $-\frac{\delta^2}{8 y_1^2} < \frac{\delta^2}{8 y_1^2}(\nu_1^2 - \nu_2^2)$, so the repaired self-energy $\mathcal{J}_0$ is strictly *lower* than in the preprint's formula. All main theorems (Theorem 5.1 and Theorem 6.4) remain completely true because both formulas agree at the optimal direction $\nu = \pm e_2$, while the preprint's proofs already bounded $-\nu_1^2 + \nu_2^2 \le 1$ (working with $|\sigma(p)(x)| + \frac{\mu \gamma_0 \delta^2}{16 x_1^2}$, which matches the repaired functional identically).
- **Counterexample and formalization**:
  - Formalized in [`HalfSpaceKernel.lean`](Papers/arxiv_2609_37584/HalfSpaceKernel.lean) (`halfSpaceDisp`, `weakNeumann_halfSpaceDisp`, `halfSpaceJ0_eq`) and [`BoundedNeumannSetup.lean`](Papers/arxiv_2609_37584/BoundedNeumannSetup.lean) (`neumannUpdateGrad`, `antiPlaneJ0_halfBoundedNeumann_eq`, `antiPlaneJ0_halfBoundedNeumann_bounds`).
  - Theorem `not_weakNeumann_halfSpaceDispTeX` ([`HalfSpaceSetup.lean`](Papers/arxiv_2609_37584/HalfSpaceSetup.lean)) proves that at $\nu = e_1$, $y = \delta e_1$ ($\delta > 0$), the unreflected candidate `halfSpaceDispTeX` has a strictly nonzero weak Neumann boundary pairing against an explicit smooth compactly supported test function.
  - On $\mathbb{R}^2_+$, theorem `halfSpaceJ0_lt_texFormula` ([`HalfSpaceSetup.lean`](Papers/arxiv_2609_37584/HalfSpaceSetup.lean)) proves that at $\nu = e_1$, $y = \delta e_1$ ($\delta, \mu > 0$), the true self-energy equals $\mathcal{J}_0(\mathbbm{1}_{B_\delta(\delta e_1)} e_1) = \frac{3}{16}\mu |B_\delta(0)| < \frac{1}{4}\mu |B_\delta(0)|$, whereas the literal preprint formula evaluates to $\frac{5}{16}\mu |B_\delta(0)| > \frac{1}{4}\mu |B_\delta(0)|$.
  - On the bounded domain $\Omega = B_{10}(0) \cap \mathbb{R}^2_+$ ($\delta = \mu = 1$), theorem `erratum2_boundedNeumann_counterexample` ([`BoundedNeumannSetup.lean`](Papers/arxiv_2609_37584/BoundedNeumannSetup.lean)) proves that at $\nu = e_1$, $y = e_1$, the true mixed-Neumann self-energy (including the $O(\delta^2 / \mathrm{dist}(e_1, \partial O)^2) = O(1/81)$ harmonic corrector) is strictly less than the literal Section 6.2 lower bound $\frac{5}{16}|B_1(0)|$.

## Source & Attribution

- **Title**: *Formation of shear bands through discrete localized plastic increments*
- **Author(s)**: Heiner Olbermann, Hidde Schönberger
- **Copyright**: Copyright © 2026 Heiner Olbermann, Hidde Schönberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.37584v1 (`arXiv:2609.37584v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, proposition, theorem, example, and remark in `OlbermannSchonberger26.tex` (`arXiv:2609.37584v1`) is formalized in `Papers/arxiv-2609.37584/` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- All declarations live inside `namespace Papers.arxiv_2609_37584` and are re-exported by [`Papers/arxiv-2609.37584.lean`](Papers/arxiv_2609_37584/).
- Two minor statement discrepancies in `arXiv:2609.37584v1` are documented in `## Formalization Notes`, together with compiling counterexamples (`erratum1_counterexample`, `not_weakNeumann_halfSpaceDispTeX`, `halfSpaceJ0_lt_texFormula`, `erratum2_boundedNeumann_counterexample`) and proved adjusted formulations.

## Module Overview

### Section 2 — Constrained Quasistatic Elasto-Plasticity & `(RIMP)` Convergence
- [`ElasticSetting.lean`](Papers/arxiv_2609_37584/ElasticSetting.lean): Symmetric and deviatoric matrix carriers (`SymMatrix`, `SymDevMatrix`), uniformly positive-definite elasticity tensors (`ElasticityTensor`), compact convex yield sets (`YieldSet`), `W^{1,1}(0, T; ·)` Bochner regularity (`HasW11DerivOn`), and `ElastoPlasticSystem`.
- [`ReducedEnergy.lean`](Papers/arxiv_2609_37584/ReducedEnergy.lean): Elastic energy `Ecal`, dissipation `Dcal`/`DcalI`, Lax–Milgram reduced displacement minimizer `reducedMinimizer`, reduced energy `Jcal`, stress field `stress`, zero-force self-energy `J0`, fundamental theorem of calculus for `t ↦ Jcal S t p`, Lemma 2.9 (`energyChange_eq`), and Remark 2.10 (`self_mem_stepMinimizers_iff_stress`).
- [`SettingBasic.lean`](Papers/arxiv_2609_37584/SettingBasic.lean): Discreteness hypothesis (`SatisfiesIdiscrete`, Eq. (2.3)), cascade iterates `BcalSeq` / `AcalSeq` / `Acal`, effective transition cost `Tc`, repaired `ConstrainedEnergeticSolution` (Definition 2.4), equivalence with Remark 2.5(b) (`constrainedEnergeticSolution_ei_iff_forall_jump_mem_Acal`), and the Section 2 counterexample `erratum1_counterexample`.
- [`ExistenceRimp.lean`](Papers/arxiv_2609_37584/ExistenceRimp.lean): Uniform time grid `rimpGridTime`, discrete time-incremental minimization solutions `IsRimpSolution`, left-continuous interpolants `rimpInterpolant`, compactness existence of discrete solutions (`exists_isRimpSolution`), and uniform Gronwall / `BV`-variation bounds (`rimp_eVariationOn_bound`).
- [`ExistenceRimpConvergence.lean`](Papers/arxiv_2609_37584/ExistenceRimpConvergence.lean): Helly-type subsequence extraction and weak* `BV([0, T]; P)` convergence of `(RIMP)` interpolants to a constrained energetic solution (`existence_rimp`, `exists_isRimpSolution_and_converges`, Theorem 2.6), plus verification of the discreteness hypothesis Eq. (2.3) for Examples 2.1–2.3 (`satisfiesIdiscrete_stzIncrements`, `satisfiesIdiscrete_quantizedIncrements_inter`, `satisfiesIdiscrete_dislocationIncrements`).

### Section 3 — Anti-Plane Shear Reduction & Localized Plastic Increments
- [`AntiPlane.lean`](Papers/arxiv_2609_37584/AntiPlane.lean): Mixed Dirichlet–Neumann subspace `DirichletSubspace`, localized circular plastic increments `ballPlasticIncrement` and `antiPlaneIncrements`, Lax–Milgram displacement update `displacementUpdate`, Weyl harmonicity outside the support of `p`, quadratic self-energy identity, and mean-value energy-change formula.

### Section 4 — Full-Space Shear-Band Formation & Thickening
- [`FullSpaceKernel.lean`](Papers/arxiv_2609_37584/FullSpaceKernel.lean): Eshelby single-inclusion displacement `eshelbyDisp` and gradient `eshelbyGrad` on `ℝ²`, `W^{1,2}` weak divergence-free property, and self-energy `J₀ = μ |B_δ(0)| / 4`.
- [`FullSpaceSetup.lean`](Papers/arxiv_2609_37584/FullSpaceSetup.lean): Square and triangular lattices (`squareLattice`, `triLattice`), full-space stress operator `fullSpaceStress`, energy-change functional `fullSpaceEnergyChange`, and minimizer characterization.
- [`FullSpaceBandEstimates.lean`](Papers/arxiv_2609_37584/FullSpaceBandEstimates.lean): Endpoint and off-endpoint stress comparisons for horizontal finite bands on `Λ_s` and `Λ_t`.
- [`FullSpaceBand.lean`](Papers/arxiv_2609_37584/FullSpaceBand.lean): Theorem 4.1 (`shearBand_fullSpace`) and Remark 4.2 (`exists_pos_fullSpaceStress_gap`).
- [`FullSpaceRotation.lean`](Papers/arxiv_2609_37584/FullSpaceRotation.lean): Orthogonal frame covariance of the Eshelby kernel and Remark 4.3 (`shearBand_fullSpace_dir`) for general lattice shear directions `ν`.
- [`FullSpaceRowSeries.lean`](Papers/arxiv_2609_37584/FullSpaceRowSeries.lean), [`FullSpaceTriEstimates.lean`](Papers/arxiv_2609_37584/FullSpaceTriEstimates.lean), [`FullSpacePartialBand.lean`](Papers/arxiv_2609_37584/FullSpacePartialBand.lean): Exact doubly-infinite and single-row stress summations for full bands on `Λ_s` and `Λ_t`.
- [`FullSpaceThickening.lean`](Papers/arxiv_2609_37584/FullSpaceThickening.lean): Proposition 4.4 (`no_fattening_quad_lattice`) showing stability against band thickening on the square lattice, and Theorem 4.5 (`thickening_bands_triLattice`) proving adjacent band nucleation on the triangular lattice.

### Section 5 — Half-Space Boundary-Initiated Shear Bands
- [`HalfSpaceKernel.lean`](Papers/arxiv_2609_37584/HalfSpaceKernel.lean): Repaired reflected Eshelby displacement `halfSpaceDisp` (`v_ν(x - y) + v_{R ν}(x - R y)`) and gradient `halfSpaceGrad` on `ℝ²₊`, weak homogeneous Neumann condition on `{0} × ℝ`, and exact self-energy formula `halfSpaceJ0_eq`.
- [`HalfSpaceSetup.lean`](Papers/arxiv_2609_37584/HalfSpaceSetup.lean): Half-space lattice `halfSpaceLattice`, Section 5 counterexamples (`not_weakNeumann_halfSpaceDispTeX`, `halfSpaceJ0_lt_texFormula`), half-space stress operator `halfSpaceStress`, and minimizer characterization.
- [`HalfSpace.lean`](Papers/arxiv_2609_37584/HalfSpace.lean): Theorem 5.1 (`shearBand_halfSpace`) and Remark 5.2 (`exists_pos_halfSpaceStress_gap`).

### Section 6 & Appendix A — Bounded Domains & Auxiliary Series
- [`PlanarHarmonic.lean`](Papers/arxiv_2609_37584/PlanarHarmonic.lean): Interior gradient bound `‖∇h(x)‖ ≤ 2 M / dist(x, ∂Ω)` for bounded planar harmonic functions and `W^{1,2}_0(Ω)` weak maximum principle.
- [`BoundedCorrector.lean`](Papers/arxiv_2609_37584/BoundedCorrector.lean): Harmonic Dirichlet corrector `dirichletCorrector` (`V_y`), Lemma 6.1 (`norm_dirichletCorrectorGrad_le`, `antiPlaneJ0_pureDirichlet_bounds`), and reflection symmetries.
- [`BoundedDirichlet.lean`](Papers/arxiv_2609_37584/BoundedDirichlet.lean): Theorem 6.2 (`partialShearBand_boundedDirichlet`), Remark 6.3 (`partialShearBand_boundedDirichlet_discreteAngles`) on non-symmetric domains with finitely many admissible shear directions, and concrete ball witness (`partialShearBand_boundedDirichlet_witness_ball`).
- [`BoundedNeumannSetup.lean`](Papers/arxiv_2609_37584/BoundedNeumannSetup.lean): Mixed Dirichlet–Neumann subspace `halfBoundedNeumannSubmodule` on `O ∩ ℝ²₊`, even-reflection characterization (`evenReflect`), repaired image representation (`neumannUpdateGrad`), repaired Section 6.2 corrector quadratic form and self-energy bounds, and Section 6.2 counterexample (`erratum2_boundedNeumann_counterexample`).
- [`BoundedNeumannEstimates.lean`](Papers/arxiv_2609_37584/BoundedNeumannEstimates.lean), [`BoundedNeumann.lean`](Papers/arxiv_2609_37584/BoundedNeumann.lean): Boundary-initiated band stress unfolding, perturbative endpoint/off-endpoint argmin characterization, Theorem 6.4 (`partialShearBand_boundedNeumann`, `partialShearBand_boundedNeumann_eq`), and concrete ball witness (`partialShearBand_boundedNeumann_witness_ball`).
- [`AppendixSeries.lean`](Papers/arxiv_2609_37584/AppendixSeries.lean): Appendix A cotangent/hyperbolic series identities (`hasSum_int_sq_sub_div_sq_add_sq`, `hasSum_int_odd_sq_sub_div_sq_add_sq`, Lemma A.1) and finite partial-sum bounds (`sum_Icc_aTerm_nonpos_of_one_le_abs`, `sum_range_triBandKernel_pos`, Lemmas A.2 and A.3).
