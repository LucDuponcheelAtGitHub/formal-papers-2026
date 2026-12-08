# A Priori Integral Persistent Excitation in Conservative Polynomial ODEs with Higher-Order Interactions (`arXiv:2607.00091v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aleksandr Semenov and Alexander Fradkov, *A Priori Integral Persistent
Excitation in Conservative Polynomial ODEs with Higher-Order Interactions* (`arXiv:2607.00091v1`).

## Scope

All compiled definitions, assumptions, lemmas, propositions, theorems, corollaries, and proofs in
`arXiv:2607.00091v1` are formalized with zero `sorry`s in `Papers/arxiv_2607_00091/` and its two
supporting `PaperLib` library modules under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms or megatheorems:

- `Papers/arxiv_2607_00091/{Basic,ParamNondegeneracy,EmpiricalRieszMeasure,EmpiricalMeasure,SingularAndErgodic,ExitTime,MainAssembly,NovikovYakovenkoMultiplicity,MainTheorem,ThreeWaves,ThreeWavesFlow,ThreeWavesApplication}`
- `PaperLib.Analysis.ODE.LiouvilleVolume`: completeness of $C^1$ flows from proper
  differentiable first integrals and Liouville's volume-preservation theorem for divergence-free
  $C^1$ flows.
- `PaperLib.Analysis.ODE.NovikovYakovenko`: unconditional proof under standard Lean axioms of
  the Novikov–Yakovenko hyperplane intersection bound for autonomous polynomial ODEs (via Hilbert's
  Basis Theorem in a universal polynomial ring, rescaling to the unit cube, Grönwall energy
  uniqueness, and iterated Rolle estimates), its compact-set uniform corollary, explicit low-degree
  base cases ($d = 0$ and $n = 1, d = 1$), and three hypothesis-sharpness counterexamples.

## Module Map

- [`Basic.lean`](Papers/arxiv_2607_00091/Basic.lean): affine regressor $\phi_z(t)$, finite-horizon Gram average $G_T$,
  matrix and scalar affine integral persistent excitation (Definition 1, Equations (1)–(2)),
  equivalence lemma (Lemma 1, Appendix A), polynomial vector fields, observability matrix $M(x)$
  and determinant $Q(x) = \det M(x)$, standing hypotheses `ConservativePolyODESystem`
  (Assumption 2), and sets $Z$, $W_\delta$, $H(a,b)$, $U_\varepsilon(H)$.
- [`ParamNondegeneracy.lean`](Papers/arxiv_2607_00091/ParamNondegeneracy.lean): linearly parameterized polynomial vector
  fields (Equation (4)) and Lebesgue measure-zero degenerate parameter locus (Proposition 3,
  Appendix B).
- [`EmpiricalRieszMeasure.lean`](Papers/arxiv_2607_00091/EmpiricalRieszMeasure.lean): continuous-time trajectory
  averages, uniform density extension on $C(K, \mathbb{R})$, and flow-invariant Riesz–Markov–Kakutani
  empirical limit measures $\nu_x$ along conservative polynomial flows.
- [`EmpiricalMeasure.lean`](Papers/arxiv_2607_00091/EmpiricalMeasure.lean): nullity of $\nu_x$ on the
  constant-$Q$ locus for $\mu$-a.e. non-constant trajectories, Novikov–Yakovenko level-set nullity
  $\nu_x(\{|Q| = \delta\}) = 0$, and simultaneous full-measure sublevel limits
  `exists_simultaneous_sublevel_ergodicSet` over all real $\delta > 0$ (Proposition 8, Appendix C).
- [`SingularAndErgodic.lean`](Papers/arxiv_2607_00091/SingularAndErgodic.lean): polynomiality of $Q(x)$, containment of
  hyperplane-trapped trajectories in $Z$, $\lambda(Z) = \mu(Z) = 0$ and $\mu(W_\delta) \to 0$
  (Lemma 7, Appendix C), and existence of the full-measure invariant ergodic set $X_0 \subseteq K$
  with simultaneous limits over all $\delta > 0$ (`exists_fullMeasure_invariant_ergodicSet`,
  Proposition 8, Appendix C).
- [`ExitTime.lean`](Papers/arxiv_2607_00091/ExitTime.lean): uniform separation of Lie derivatives outside $W_\delta$
  (Lemma 9, Appendix C) and uniform exit-time bounds from hyperplane neighborhoods (Lemma 10,
  Appendix C).
- [`MainAssembly.lean`](Papers/arxiv_2607_00091/MainAssembly.lean): unit-block good/bad-block sojourn assembly
  (Appendix D, Steps 1–7) and deduction of affine IPE from hyperplane nonsticking (Corollary 5,
  Equation (6)).
- [`NovikovYakovenkoMultiplicity.lean`](Papers/arxiv_2607_00091/NovikovYakovenkoMultiplicity.lean): multiplicity-counted
  Novikov–Yakovenko hyperplane intersection bound (Proposition 11,
  `novikovYakovenko_hyperplane_intersections_multiplicity`, and compact-set uniform corollary
  `novikovYakovenko_compact_uniform_intersections_multiplicity`), upgrading the distinct-root bound
  in `PaperLib.Analysis.ODE.NovikovYakovenko` via local vanishing-order bounds under standard Lean
  axioms.
- [`MainTheorem.lean`](Papers/arxiv_2607_00091/MainTheorem.lean): Euclidean `Metric.infDist` identification for
  `hyperplaneNbhd`, uniform boundary intersection bounds (Lemma 12: both distinct-root
  `uniform_boundary_intersections` and multiplicity-counted
  `uniform_boundary_intersections_multiplicity`), unit-block sojourn inequality
  (Appendix D, Steps 3–6), main nonsticking theorem (Theorem 4, `main_nonsticking`,
  `main_nonsticking_infDist`), and combined affine IPE corollary (Corollary 5,
  `main_nonsticking_and_affine_ipe`).
- [`ThreeWaves.lean`](Papers/arxiv_2607_00091/ThreeWaves.lean): real 6-dimensional three-wave interaction polynomial ODE
  (Equations (7)–(8)), zero divergence, Manley–Rowe first integrals $I_{13}^\kappa, I_{23}^\kappa$
  (Proposition 6, Equation (9)), sharpness counterexample at $\kappa = (0, 1, 1)$, compact
  invariant spectral bands $K_\kappa$ (Equation (10)), and exact verification $Q(z_*, \kappa^0) \ne 0$
  at $z_* = (1,2,3,4,5,6)$ and $\kappa^0 = (1/3, 1/3, 1/3)$ (Equations (12)–(13)).
- [`ThreeWavesFlow.lean`](Papers/arxiv_2607_00091/ThreeWavesFlow.lean): complex–real ODE equivalence
  (`triad_complex_iff_real`, `triad_complex_ode_iff_real_ode`), completeness and global flow
  `triadFlow` across the six non-explosive nonzero octants together with finite-time blowup witness
  `triad_blowup_explosive_octant` at $\kappa = (1, 1, -1)$, Liouville Lebesgue-measure preservation
  (Proposition 6), positive finite band volume, `ConservativePolyODESystem 6` instantiation
  (`triadConservativeSystem` and concrete witness `triadTestConservativeSystem`), and generic
  parametric nondegeneracy (`triad_param_nondegeneracy`).
- [`ThreeWavesApplication.lean`](Papers/arxiv_2607_00091/ThreeWavesApplication.lean): application of Theorem 4 and
  Corollary 5 to the three-wave model for Lebesgue-almost all coupling parameters and initial
  conditions (Section 5.1), plus the concrete 6D instantiation at $\kappa^0 = (1/3, 1/3, 1/3)$.

### Supporting Library Modules

- `PaperLib.Analysis.ODE.LiouvilleVolume`: completeness of $C^1$ vector fields on Banach spaces
  from proper differentiable first integrals, Liouville's Jacobian determinant differential equation,
  and Haar/Lebesgue measure preservation for divergence-free $C^1$ flows.
- `PaperLib.Analysis.ODE.NovikovYakovenko`: unconditional proof under standard Lean axioms of
  the Novikov–Yakovenko (1999) hyperplane intersection bound, compact-set uniform corollary,
  explicit degree-0 and 1D-affine base cases, and sharpness counterexamples.

## Formalization Notes

Source: Aleksandr Semenov and Alexander Fradkov, *A Priori Integral Persistent Excitation in
Conservative Polynomial ODEs with Higher-Order Interactions* (`arXiv:2607.00091v1`).

1. **Three-wave coupling signs and spectral band hypotheses (Proposition 6 and Section 5.1)**:
   - **Nonzero coupling parameters ($\kappa_1, \kappa_2, \kappa_3 \ne 0$)**:
     Because the Manley–Rowe invariants $I_{13}^\kappa$ and $I_{23}^\kappa$ (Equation (9)) divide
     by $\kappa_1, \kappa_2, \kappa_3$, `triad_first_integrals` requires $\kappa_i \ne 0$ for
     $i \in \{1, 2, 3\}$. `not_triad_first_integrals_zero_param` gives an explicit global solution at
     $\kappa = (0, 1, 1)$ showing that the totalized expression is not conserved when $\kappa_1 = 0$.
   - **Non-explosive octants vs. mixed-sign blowup**:
     Global completeness (`triad_isCompleteVectorField`), the global flow `triadFlow`, and Liouville
     Lebesgue-measure preservation (`triad_measurePreserving`) are proved across all six non-explosive
     nonzero octants ($\kappa_1 \kappa_3 > 0 \lor \kappa_2 \kappa_3 > 0$). In the remaining two
     mixed-sign octants $(+,+,-)$ and $(-,-,+)$, `triad_blowup_explosive_octant` exhibits an
     explicit solution at $\kappa = (1, 1, -1)$ that blows up as $t \uparrow 1$. For the invariant
     spectral band $K_\kappa$, `triad_band_isCompact`, `triad_band_volume_pos`, and
     `triadConservativeSystem` cover all three compact-band octants $(+,+,+)$, $(-,+,+)$, and
     $(+,-,+)$ where $K_\kappa$ can be nonempty (while `triad_band_eq_empty_of_neg_kappa2` shows
     $K_\kappa = \emptyset$ when $\kappa_3 < 0$, $\kappa_1 < 0 \lor \kappa_2 < 0$, and $a_1, a_2 > 0$).
   - **Band-gap conditions**:
     `triad_band_volume_pos` assumes the sharp octant gap condition for positive band volume,
     whereas the main three-wave applications `triad_band_nonsticking_and_affine_ipe` and
     `triad_ae_param_nonsticking_and_affine_ipe` require no auxiliary band-gap inequality (matching
     Section 5.1 directly, taking $X_0 = \emptyset$ if $\mathrm{vol}(K_\kappa) = 0$).
2. **Simultaneous full-measure ergodic limits over all $\delta > 0$ (Proposition 8, Equation (14))**:
   In the source paper's proof of Proposition 8, the Birkhoff–Khinchin theorem is applied pointwise
   across all real $\delta > 0$. To avoid an uncountable intersection of full-measure sets,
   `EmpiricalRieszMeasure.lean`, `EmpiricalMeasure.lean`, and `exists_fullMeasure_invariant_ergodicSet`
   intersect Birkhoff–Khinchin sets only over a countable dense subset of $C(K, \mathbb{R})$ and
   $\mathbb{Q}_{>0}$, construct the flow-invariant Riesz–Markov–Kakutani empirical limit measure
   $\nu_x$ for $\mu$-a.e. $x \in K$, and apply the Novikov–Yakovenko identity principle to an
   $(n+1)$-dimensional augmented polynomial ODE to show $\nu_x(\{y \in K : |Q(y)| = \delta\}) = 0$
   for every real $\delta > 0$. Consequently, on the full-measure invariant set $X_0 \subseteq K$,
   the genuine limit $b(\delta) = \lim_{T \to \infty} \frac{1}{T} \int_0^T \mathbf{1}_{W_\delta}(\Phi^t x)\,\mathrm{d}t$
   exists simultaneously for all real $\delta > 0$ and satisfies $\lim_{\delta \downarrow 0} b(\delta) = 0$,
   matching Proposition 8 and Equation (14) verbatim.
3. **Multiplicity-counted Novikov–Yakovenko bound (Proposition 11)**:
   In `PaperLib.Analysis.ODE.NovikovYakovenko`, `ODE.novikovYakovenko_hyperplane_intersections`
   bounds the cardinality of distinct intersection times `Z.ncard`. To faithfully capture the
   multiplicity-counted bound of Proposition 11 without modifying the pinned `PaperLib` dependency,
   `Papers/arxiv_2607_00091/NovikovYakovenkoMultiplicity.lean` proves
   `novikovYakovenko_hyperplane_intersections_multiplicity`,
   `novikovYakovenko_compact_uniform_intersections_multiplicity`, and
   `MainTheorem.lean` exports `uniform_boundary_intersections_multiplicity`, bounding
   $\sum_{t \in Z} \mu(t)$ where $\mu(t)$ (`intersectionMultiplicity`) is the order of vanishing of
   $t \mapsto a \cdot \Gamma(t) + b$ along the trajectory.

## Source & Attribution

- **Title**: *A Priori Integral Persistent Excitation in Conservative Polynomial ODEs with Higher-Order Interactions*
- **Author(s)**: Aleksandr Semenov, Alexander Fradkov
- **Copyright**: Copyright © 2026 Aleksandr Semenov, Alexander Fradkov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.00091 (`arXiv:2607.00091v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Related formalizations

- **Companion Lean formalization (Aleksandr Semenov, Alexander Fradkov)** ([https://github.com/Sashkasem/IPE_proof_lean](https://github.com/Sashkasem/IPE_proof_lean)) — Original Lean formalization referenced in arXiv:2607.00091; this Lean 4 package is an independent AI-generated formalization from the paper.
