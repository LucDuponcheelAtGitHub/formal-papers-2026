# Geometry of BPS Attractor, Hessian, and Spectral Flows (`arXiv:2606.29190v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Qiang Wang, *Geometry of BPS Attractor, Hessian,
and Spectral Flows* (`arXiv:2606.29190v3`).

**Scope and Axiom Status:** All declarations in `Papers.arxiv_2606_29190` compile with `0` `sorry`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Several central claims
in `arXiv:2606.29190v3` — specifically the spectral network lift-projection duality (`Theorem 1.2`),
the literal sign-free `|m| = 1` and finite cluster-mutation `|m| > 1` claims in `Lemma 6.2`,
the inductive step `Lemma 6.3`, and the classical-limit commutativity step in `Corollary 8.1` —
do not hold as stated and are formally refuted in Lean on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers, paired with explicit joint hypothesis non-vacuity theorems. Downstream claims
depending directly on these refuted statements (`Theorem 1.3`, and the `m >= 2` wall-crossing
derivations in Sections 7.2, 7.5, and 7.6) are omitted rather than wrapped in vacuous conditional
hypotheses. All logically independent sound definitions, Kähler and symplectic flow identities
(`Proposition 1.1` via `TauCeti.SmoothTwoForm.IsKahler`, dissipative and Hamiltonian Hessian flows,
Appendix A flat-coordinate orthogonality, and straight-line tropical trajectories), the all-orders
`|m| = 1` quantum pentagon identity under quadratic-refinement signs across regular quantum
parameters, split attractor tree bounds, Section 7.6 noncrossing-partition Narayana identities, and
tropical disk multiple-cover resummations are formalized and proved in full.

## Source & Attribution

- **Title:** *Geometry of BPS Attractor, Hessian, and Spectral Flows*
- **Author:** Qiang Wang
- **Copyright:** Copyright © 2026 Qiang Wang, retained under the source license below.
- **Source:** https://arxiv.org/abs/2606.29190 (`arXiv:2606.29190v3`, submitted 2026-07-21, updated
  2026-07-22)
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/; full legal code at
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** The source work is provided "as-is" without warranties of any kind,
  as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** The Lean 4 source files (`Papers/arxiv_2606_29190.lean` and
  `Papers/arxiv_2606_29190/*.lean`) and `Papers/arxiv_2606_29190/README.md` constitute an
  AI-generated Lean 4 formalization adapted from `arXiv:2606.29190v3`. Mathematical definitions,
  theorem statements, proofs, and formal counterexample analyses were translated and authored in
  Lean 4 under the project license (`Apache-2.0`). No endorsement by or affiliation with the
  original author or copyright holder is implied.

## Module Overview

- `Papers/arxiv_2606_29190.lean`: Root module re-exporting all six formalization modules.
- `Papers/arxiv_2606_29190/Defs.lean`: Phase-rotated central charges, walls of marginal stability,
  Riemannian split attractor and Hessian vector fields via `TauCeti.Manifold.mgradient`,
  `IsHermitianMetric` alongside `TauCeti.SmoothTwoForm.IsKahler`, special Kähler potentials,
  split attractor trees, the Section 7.6 Cecotti–Vafa Narayana index formula, tropical disk
  terms, faithful positive-cone quantum torus predicates, and coupled rank-2 spectral network
  lift predicates (`IsSU2StokesWallLift`, `SU2LiftProjectionClaim`).
- `Papers/arxiv_2606_29190/KahlerFlows.lean`: Holomorphic rigid central charges, wall additivity,
  Kähler orthogonality (`Proposition 1.1` on `TauCeti.SmoothTwoForm.IsKahler` and
  `IsHermitianMetric`, plus `isHermitianMetric_complexPlane`), dissipative gradient Hessian flow,
  symplectic Hamiltonian characteristic Hessian flow, flat-coordinate identities (Appendix A),
  and straight-line tropical trajectories.
- `Papers/arxiv_2606_29190/CompletedQuantumTorus.lean`: Non-nilpotent completed positive-cone
  quantum torus `CompletedConeQT m qHalf` over `ℂ` (`ℕ × ℕ → ℂ` under twisted Cauchy convolution),
  bigraded quotient `HeisenbergParamTrunc4C`, `ℂ`-algebra projection `coneTruncHom`, and central-unit
  `zpow`/product lemmas.
- `Papers/arxiv_2606_29190/QuantumTorusRefutations.lean`: Monotone-convergent infinite-product
  quantum dilogarithm `coneDilog`, `coneQuantumDilogRep`, `coneQuantumDilogRep1`, `q`-recurrence
  `rayDilogLimitCoeff_recurrence`, refutations of `Lemma 6.2` (`|m|=1` unsigned and `|m|>1`
  finite mutation sequence) and `Lemma 6.3` (`InductiveSplittingClaimV3`), and split attractor
  tree depth/leaf bounds.
- `Papers/arxiv_2606_29190/QuantumPentagon.lean`: Noncommutative `q`-binomial theorem on
  `PaperLib`'s `QAnalogue.qBinom` and `QAnalogue.qPochhammer` (`qBinom_mul_qPochhammer`,
  `qBinom_add_pow`), regular-parameter series `coneSeriesDilog` with infinite-product convergence
  for `‖q‖ < 1` (`tendsto_coneAffineUnit_prod_of_norm_lt_one`), and all-orders `|m| = 1` quantum
  pentagon identities across regular `qHalf : ℂˣ` (`coneSeriesDilog_pentagon_m_eq_one`,
  `coneSeriesDilog_pentagon_m_eq_neg_one`, `coneSeriesDilog_pentagon_of_pairing_eq_one`,
  `coneSeriesDilog_pentagon_of_pairing_eq_neg_one`, `coneDilog_pentagon_m_eq_one`,
  `coneDilog_pentagon_m_eq_neg_one`) under the quadratic-refinement sign `-U_{Γ₁ + Γ₂}`.
- `Papers/arxiv_2606_29190/SpectralNetworks.lean`: Rank-2 and branch-point-anchored Airy spectral
  network refutations of `Theorem 1.2`, `Corollary 8.1` commutativity refutations on
  `PaperLib`'s `QuantumTorus`, Section 7.6 Narayana noncrossing-partition identification via
  `TauCeti.NoncrossingPartition` plus small-value discrepancy checks, and tropical disk
  multiple-cover resummation (`exp_tsum_tropicalDiskTerm_height_one`).

## Source Correspondence

| Source Location (`main.tex`, `v3`) | Mathematical Content | Lean Declaration(s) |
| :--- | :--- | :--- |
| §1.3, Prop. 1.1 (`main.tex:50-60`), §4 (`main.tex:137-165`) | Ambient Kähler orthogonality $V_{\mathrm{HF}} = I V_{\mathrm{SAF}}$, 2D $I$-invariant span, wall transversality | `hfVectorField_eq_complex_safVectorField`, `prop_1_1_orthogonality`, `prop_1_1_orthogonality_of_isKahler`, `safVectorField_mem_wall_ker`, `prop_1_1_span_invariant`, `prop_1_1_span_finrank_two`, `isHermitianMetric_complexPlane`, `nonvacuity_kahler_wall` |
| §1.3, Thm. 1.2 (`main.tex:63-65`), §5 (`main.tex:167-228`) | Spectral network lift-projection duality (refuted) and coupled lift non-uniqueness | `disprove_theorem1_2_su2`, `disprove_su2LiftProjection_seibergWitten`, `mem_su2SpectralNetwork_of_isSU2StokesWallLift`, `disprove_su2_lift_uniqueness`, `disprove_theorem1_2_su2_lift_uniqueness`, `airyBranchAnchoredNetwork_fst_eq_univ`, `disprove_airy_lift_projection`, `nonvacuity_theorem1_2_hypotheses` |
| §1.3, Thm. 1.3 (`main.tex:67-74`, `main.tex:289-290`) | Global KS wall-crossing invariance via Lemma 6.2, Lemma 6.3, and Theorem 1.2 | Omitted (depends directly on refuted Theorem 1.2, Lemma 6.2, and Lemma 6.3) |
| §2.1 (`main.tex:83-90`) | Special Kähler potential, holomorphic rigid central charge, marginal stability wall additivity | `specialKahlerPotential`, `rigidCentralCharge`, `rigidCentralCharge_mdifferentiableAt`, `marginalStabilityWall`, `marginalStabilityWall_add_and_norm` |
| §3.1–3.2 (`main.tex:96-128`), §6.1 & §6.5 (`main.tex:231-257`) | Split attractor flow $V_{\mathrm{SAF}} = -\nabla\lvert Z\rvert$ and binary split attractor trees | `safVectorField`, `SplitAttractorTree`, `SplitAttractorTree.node_depth_gt_left`, `SplitAttractorTree.node_depth_gt_right`, `SplitAttractorTree.leafCount_le_two_pow_depth` |
| §3.2–3.3, §4 (`main.tex:103-165`) | Gradient Hessian dissipation and symplectic Hamiltonian characteristic flow $V_{\mathrm{charHF}} = -J V_{\mathrm{HF}}$ | `hfVectorField`, `characteristicHFVectorField`, `kahlerSymplecticForm_saf_hf_eq_norm_sq`, `hfVectorField_lieDeriv_nonpos`, `hfVectorField_lieDeriv_eq_zero_iff`, `characteristicHFVectorField_lieDeriv_zero`, `characteristicHFVectorField_isHamiltonian`, `characteristicHFVectorField_add` |
| §6.5, Lemma 6.2 (`main.tex:259-273`, `|m|=1`) | Literal sign-free `|m|=1` refutations, convergence for `‖q‖ < 1`, and repaired all-orders quadratic-refined `|m|=1` pentagon | `disprove_lemma6_2_rank1`, `disprove_lemma6_2_rank1_swapped_order`, `nonvacuity_lemma6_2_rank1_hypotheses`, `tendsto_coneAffineUnit_prod_of_norm_lt_one`, `coneSeriesDilog_pentagon_m_eq_one`, `coneSeriesDilog_pentagon_m_eq_neg_one`, `coneSeriesDilog_pentagon_of_pairing_eq_one`, `coneSeriesDilog_pentagon_of_pairing_eq_neg_one`, `coneDilog_pentagon_m_eq_one`, `coneDilog_pentagon_m_eq_neg_one` |
| §6.5, Lemma 6.2 (`|m|>1`, `main.tex:267`) & Lemma 6.3 (`main.tex:275-287`) | Positive-cone quantum torus, refutation of finite `|m|>1` mutation-sequence splitting and inductive step | `CompletedConeQT`, `QuantumDilogConeRep`, `coneQuantumDilogRep`, `disprove_lemma6_2_mutation_sequence`, `disprove_lemma6_2_mutation_sequence_swapped`, `disprove_lemma6_3_indstep`, `nonvacuity_lemma6_2_hypotheses`, `nonvacuity_lemma6_3_hypotheses` |
| §7.6 (`main.tex:421-429`) | Cecotti–Vafa Narayana index formula via `TauCeti.NoncrossingPartition` and boundary checks | `h1NarayanaFormula`, `h1Narayana_dvd`, `h1NarayanaFormula_eq_natDiv`, `h1NarayanaFormula_eq_card_noncrossingPartition`, `h1NarayanaFormula_zero_one`, `h1NarayanaFormula_one_one`, `h1NarayanaFormula_one_zero_ne_one`, `h1NarayanaFormula_two_one_ne_three` |
| §8.1 (`main.tex:434-443`) | Piecewise-linear straight-line tropical characteristic Hessian flow | `tropical_characteristicHF_straight_line` |
| §8.3 (`main.tex:468`) & §8.4, Cor. 8.1 (`main.tex:470-492`) | Refutation of classical-limit operator/automorphism commutativity; height-1 and height-2 binomial multiplicities | `disprove_corollary8_1_classical_commutativity`, `disprove_corollary8_1_automorphism_commutativity`, `cor81ClaimedMultiplicity_height_one`, `cor81ClaimedMultiplicity_height_two` |
| §8.4, Eqs. (8)–(9) (`main.tex:475-492`) | Tropical disk multiple-cover convergence and height-1 closed-form resummation | `tropicalDiskTerm`, `summable_tropicalDiskTerm`, `tsum_tropicalDiskTerm_height_one`, `exp_tsum_tropicalDiskTerm_height_one` |
| Appendix A (`main.tex:536-552`) | Flat complex coordinate Cauchy–Riemann orthogonality | `app_A_coordinate_orthogonality` |

## Formalization Notes

### Ambient vs. Wall Tangent Vectors in Proposition 1.1

In `Proposition 1.1` (`main.tex:59`), the prose writes `"a complex line in the tangent bundle of \CW_\vartheta(\gamma)"` while the proof (`main.tex:137-161`) applies the complex structure $I$ of the ambient Kähler Coulomb branch $\mathcal{M}$ to obtain $V_{\mathrm{HF}} = I V_{\mathrm{SAF}}$ and $g(V_{\mathrm{SAF}}, V_{\mathrm{HF}}) = 0$. Because the wall potential $f(u) = \mathrm{Im}(e^{-i\vartheta} Z(u))$ vanishes identically along the real-codimension-one wall $\mathcal{W}_\vartheta(\gamma)$, its gradient $V_{\mathrm{HF}} = -\nabla f$ is normal to $T_u(\mathcal{W}_\vartheta)$, whereas $V_{\mathrm{SAF}}$ lies in $\ker(df_u) = T_u(\mathcal{W}_\vartheta)$. In `KahlerFlows.lean`, `prop_1_1_orthogonality`, `prop_1_1_span_invariant`, and `prop_1_1_span_finrank_two` formalize the ambient 2-dimensional $I$-invariant plane inside $T_u M$, `safVectorField_mem_wall_ker` records the tangency $df_u(V_{\mathrm{SAF}}) = 0$ to the wall, and `Defs.lean` / `KahlerFlows.lean` pair `TauCeti.SmoothTwoForm.IsKahler` with `IsHermitianMetric` (`isHermitianMetric_complexPlane`) on general complex Riemannian manifolds.

### Spectral Network Definitions in Section 5 and Theorem 1.2

`Theorem 1.2` (`main.tex:63-65`, `main.tex:167-228`, `arXiv:2606.29190v3`) asserts that for any $4\mathrm{d}$ $\mathcal{N}=2$ theory of class $\mathcal{S}$ at phase $\vartheta$, the base projection $\mathrm{pr}_{\mathcal{B}}(\mathcal{W}_\vartheta)$ of the spectral network equals the union of characteristic Hessian flow lines along walls of marginal stability, and its proof (`main.tex:215-228`) asserts a unique lift of base trajectories to $\Sigma_u$. Section 3.4 (`main.tex:131-135`) and Section 5.3 (`main.tex:194-197`) write $\arg(\lambda_i(z; u) - \lambda_j(z; u)) = \vartheta$ for holomorphic 1-forms $\lambda_i$ without contracting against a curve tangent vector $\dot z(t)$, and the proof shifts between fixed-$u$ WKB curves on $C$ and paths lifting $u(t) \in \mathcal{B}$. `Defs.lean` and `SpectralNetworks.lean` analyze all three standard readings under joint hypothesis non-vacuity witness `Papers.arxiv_2606_29190.nonvacuity_theorem1_2_hypotheses`:

- Along any base trajectory $c(t)$ on $(a,b)$ ($a < 0 < b$) lying on the wall ray $e^{i\vartheta}\mathbb{R}_{>0}$, smooth differentiable coupled Stokes-wall lifts $p$ solving `IsSU2StokesWallLift ϑ c p a b` (with $(c(t), p(t)) \in \mathcal{W}_\vartheta$ via `Papers.arxiv_2606_29190.mem_su2SpectralNetwork_of_isSU2StokesWallLift` and $e^{-i\vartheta} \cdot 2y\,p'(t) \in \mathbb{R}_{>0}$ along $y^2 = p(t)^2 - c(t)$) fail `Set.EqOn` uniqueness on $(a, b)$ even when sharing the initial point $p(0)$ (`Papers.arxiv_2606_29190.disprove_su2_lift_uniqueness`, instantiated directly against the coupled lift-uniqueness conjunct of `SU2LiftProjectionClaim su2LinearCentralCharge` in `Papers.arxiv_2606_29190.disprove_theorem1_2_su2_lift_uniqueness`), and $\mathrm{pr}_{\mathcal{B}}(\mathcal{W}_\vartheta)$ contains all of $\mathcal{B} \setminus \Delta$ (`Papers.arxiv_2606_29190.su2SpectralNetwork_fst_inter_compl_zero`).
- Under the local ODE trajectory formulation (`main.tex:222-228, 298`) where $(u(t), z(t))$ satisfies $(\lambda_i - \lambda_j)(\dot z(t)) \in e^{i\vartheta}\mathbb{R}_{>0}$, for every Seiberg–Witten period pair $(a, a_D)$ with $\mathrm{Im}(a_D(u_0)/a(u_0)) \neq 0$, a local constant-$u_0$ WKB solution projects into the open complement of the wall union (`Papers.arxiv_2606_29190.disprove_su2LiftProjection_seibergWitten`, instantiated at $a(u)=iu$, $a_D(u)=u$, $u_0 = 1$ in `Papers.arxiv_2606_29190.disprove_theorem1_2_su2`).
- Even for branch-point-anchored WKB primary $\mathcal{S}$-walls on the irreducible Airy cover $y^2 = z - u$, $\mathrm{pr}_{\mathcal{B}}(\mathcal{W}_\vartheta^{\mathrm{Airy}}) = \mathbb{C}$ (`Papers.arxiv_2606_29190.airyBranchAnchoredNetwork_fst_eq_univ`), contradicting the wall union (`Papers.arxiv_2606_29190.disprove_airy_lift_projection`).

Dependent downstream claims omitted (depend directly on `Theorem 1.2`): `Theorem 1.3` (whose proof invokes Theorem 1.2 via `main.tex:286`) and the qualitative and numerical spectral network projection comparisons in Sections 7.2–7.4 (`main.tex:317-380`) and Appendix B (`main.tex:554-725`).

### Positive-Cone Quantum Torus Completion and Lemma 6.2–6.3 Analysis

Section 6.5 (`main.tex:259-273`, `arXiv:2606.29190v3`) splits `Lemma 6.2` into the strict `|m| = 1` pentagon identity (`main.tex:262-266`) and a cluster mutation sequence of length `|m|` for `|m| > 1` (`main.tex:267`). Under `main.tex:232` ($\mathbf{E}(x) = \prod_{n=0}^\infty (1 - q^{n+1/2} x)^{-1}$ and $U_{\gamma_1} U_{\gamma_2} = q^{\langle \gamma_1, \gamma_2 \rangle / 2} U_{\gamma_1 + \gamma_2}$, without quadratic-refinement signs):

- At $m = 1$ (`main.tex:264`), the literal sign-free identity $\mathbf{E}(U_{\Gamma_1}) \mathbf{E}(U_{\Gamma_2}) = \mathbf{E}(U_{\Gamma_2}) \mathbf{E}(U_{\Gamma_1 + \Gamma_2}) \mathbf{E}(U_{\Gamma_1})$ fails at bidegree $(1,1)$ in `CompletedConeQT 1 qHalfHalfUnit` ($2/9 \neq 14/9$, `Papers.arxiv_2606_29190.disprove_lemma6_2_rank1`), and reversing the outer factors also fails at bidegree $(2,1)$ ($128/135 \neq 38/135$, `Papers.arxiv_2606_29190.disprove_lemma6_2_rank1_swapped_order`), under joint hypothesis non-vacuity `Papers.arxiv_2606_29190.nonvacuity_lemma6_2_rank1_hypotheses`. In `QuantumPentagon.lean`, restoring the quadratic-refinement sign $-U_{\Gamma_1 + \Gamma_2}$ repairs the `|m| = 1` identity to all orders across arbitrary regular `qHalf : ℂˣ` (`∀ k, ((qHalf : ℂ)^2)^(k+1) ≠ 1`), both in `CompletedConeQT 1 qHalf` and `CompletedConeQT (-1) qHalf` (`Papers.arxiv_2606_29190.coneSeriesDilog_pentagon_m_eq_one`, `Papers.arxiv_2606_29190.coneSeriesDilog_pentagon_m_eq_neg_one`), for arbitrary pairing-`±1` cone charges (`Papers.arxiv_2606_29190.coneSeriesDilog_pentagon_of_pairing_eq_one`, `Papers.arxiv_2606_29190.coneSeriesDilog_pentagon_of_pairing_eq_neg_one`), and via infinite-product convergence for `‖(qHalf : ℂ)^2‖ < 1` (`tendsto_coneAffineUnit_prod_of_norm_lt_one`, plus `Papers.arxiv_2606_29190.coneDilog_pentagon_m_eq_one` and `Papers.arxiv_2606_29190.coneDilog_pentagon_m_eq_neg_one` at `q = 1/4`).
- For $|m| > 1$ (`main.tex:267`), `QuantumTorusRefutations.lean` proves at $m = 2$ in `CompletedConeQT 2 qHalfHalfUnit` (under joint hypothesis non-vacuity `Papers.arxiv_2606_29190.nonvacuity_lemma6_2_hypotheses`) that no finite sequence of signed integer powers $\prod_{i=0}^{L-1} \mathbf{E}(\sigma_i U_{\gamma_i})^{e_i}$ of intermediate cone dilogarithms ($\gamma_i \notin \{0, \Gamma_1, \Gamma_2\}$) can equate $\mathbf{E}(U_{\Gamma_1}) \mathbf{E}(U_{\Gamma_2})$ with $\mathbf{E}(U_{\Gamma_2}) \bigl(\prod_i \mathbf{E}(\sigma_i U_{\gamma_i})^{e_i}\bigr) \mathbf{E}(U_{\Gamma_1})$ because the bidegree-$(1,1)$ coefficients yield the impossible integer parity equation $1 = 16 + 6K$ (`Papers.arxiv_2606_29190.disprove_lemma6_2_mutation_sequence`; reversed outer factors yield $16 = 1 + 6K$, `Papers.arxiv_2606_29190.disprove_lemma6_2_mutation_sequence_swapped`; and the explicit three-factor specialization fails as $1/9 \neq 28/9$ and $16/9 \neq 13/9$ in `Papers.arxiv_2606_29190.disprove_lemma6_2_three_factor` and `Papers.arxiv_2606_29190.disprove_lemma6_2_swapped_order`).
- `Lemma 6.3` (`main.tex:275-287`, `arXiv:2606.29190v3`) asserts by induction on tree depth $k$ that at a depth-$k+1$ split attractor tree node $T$ with pairing $m = \langle \Gamma_1, \Gamma_2 \rangle \neq 0$, the ordered leaf product factors via the finite local mutation sequence $\Phi(\mathbf{E}(U_{\Gamma_1}), \mathbf{E}(U_{\Gamma_2}))$ of Lemma 6.2 and invokes Theorem 1.2 (`main.tex:286`) on the spectral network side. At base depth $k = 0$ ($T_1 = \mathrm{leaf}(1,0)$, $T_2 = \mathrm{leaf}(0,1)$, depth $1$, $m = 2$, where the depth-$0$ inductive hypothesis holds trivially) in `CompletedConeQT 2 qHalfHalfUnit`, any finite signed integer-power intermediate product $\prod_i \mathbf{E}(\sigma_i U_{\gamma_i})^{e_i}$ reduces to the parity contradiction in `Papers.arxiv_2606_29190.disprove_lemma6_2_mutation_sequence` (`Papers.arxiv_2606_29190.disprove_lemma6_3_indstep`; joint hypothesis non-vacuity: `Papers.arxiv_2606_29190.nonvacuity_lemma6_3_hypotheses`).

Dependent downstream claims omitted (depend directly on `Lemma 6.2` and `Lemma 6.3`): `Theorem 1.3` (`main.tex:67-74`, `main.tex:289-290`), the $SU(2)$ $N_f = 4$ dyon recursion indices in Section 7.2 (`main.tex:344-352`), the Kronecker $3$-quiver $m = 3$ calculation in Section 7.5 (`main.tex:387-402`), and the wall-crossing derivation in Section 7.6 (`main.tex:421-426`).

### Argyres–Douglas $H_1$ Narayana Formula in Section 7.6

Section 7.6 (`main.tex:421-429`) states the Cecotti–Vafa Narayana formula $\Omega(n,m) = \frac{1}{n+m}\binom{n+m}{n}\binom{n+m}{n+1}$ (`h1NarayanaFormula`, `main.tex:424`). `SpectralNetworks.lean` proves that `h1NarayanaFormula n m` equals the canonical noncrossing-partition Narayana number counting partitions of `Fin (n + m)` into `n + 1` blocks (`h1NarayanaFormula_eq_card_noncrossingPartition`, using `TauCeti.NoncrossingPartition`) and confirms `h1NarayanaFormula 0 1 = 1` and `h1NarayanaFormula 1 1 = 1`. However, `h1NarayanaFormula 1 0 = 0 ≠ 1` (`h1NarayanaFormula_one_zero_ne_one`) and `h1NarayanaFormula 2 1 = 1 ≠ 3` (`h1NarayanaFormula_two_one_ne_three`), diverging from the prose verification values $\Omega(1,0) = 1$ and $\Omega(2,1) = 3$ at `main.tex:429`.

### Classical-Limit Commutativity in Corollary 8.1 (Section 8.4)

In Section 8.4 (`main.tex:470-492`, `arXiv:2606.29190v3`), `Corollary 8.1` (`main.tex:473-491`) treats Eq. (9) as a consistency check while retaining the claim (`main.tex:479, 489`) that in the classical/tropical limit the wall-crossing automorphisms commute so that the ordered product collapses to the single exponential in Eq. (9). `SpectralNetworks.lean` shows that while Laurent monomials in `QuantumTorus (1 : ℝˣ)` commute, the induced Poisson/tropical wall-crossing derivations $D_\alpha = \{x^\alpha, \cdot\}$ for the $A_2$ simple roots $\alpha_1 = (1,0)$ and $\alpha_2 = (0,1)$ satisfy $(D_{\alpha_1} \circ D_{\alpha_2})(x^{\alpha_1}) = -x^{2\alpha_1 + \alpha_2} \neq 0 = (D_{\alpha_2} \circ D_{\alpha_1})(x^{\alpha_1})$ (`Papers.arxiv_2606_29190.disprove_corollary8_1_classical_commutativity`), and the corresponding birational cluster scattering automorphisms $\theta_{\alpha_1}, \theta_{\alpha_2}$ on $(0,1)^2$ satisfy $(\theta_{\alpha_1} \circ \theta_{\alpha_2})(1/3, 1/3) = (2/9, 3/7) \neq (1/6, 1/2) = (\theta_{\alpha_2} \circ \theta_{\alpha_1})(1/3, 1/3)$ (`Papers.arxiv_2606_29190.disprove_corollary8_1_automorphism_commutativity`), while establishing the positive convergence (`summable_tropicalDiskTerm`) and height-1 resummation (`exp_tsum_tropicalDiskTerm_height_one`). Dependent downstream claims omitted (depend directly on `Corollary 8.1`): the global $SU(N)$ tropical scattering diagram product factorization identity in `Corollary 8.1` (`main.tex:473-491`).
