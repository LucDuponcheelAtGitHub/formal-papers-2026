# Comparative Evaluation of SDP, SOCP, and QC Convex Relaxations for Large-Scale Market-Based AC Optimal Power Flow

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ata Keskin, *"Comparative Evaluation of SDP, SOCP, and QC Convex Relaxations for Large-Scale Market-Based AC Optimal Power Flow"*, `arXiv:2602.14136v1` (`2026-02-15`).

## Formalization Notes

The notes below record minor sign, indexing, and complex-conjugation discrepancies encountered while
formalizing Ata Keskin, *"Comparative Evaluation of SDP, SOCP, and QC Convex Relaxations for
Large-Scale Market-Based AC Optimal Power Flow"*, `arXiv:2602.14136v1` (`2026-02-15`,
https://arxiv.org/abs/2602.14136), in Lean 4 under standard Lean axioms. In each case, both the
literal formulation and its repaired counterpart (or exact scope) are formalized alongside a
concrete counterexample on a meshed power network satisfying the standing assumptions of the paper.

### 1. DC Active Power Flow Linearization Sign (`\label{p_vwt_dc}`, Section 4.1)

- **Source location**: `arXiv:2602.14136v1`, Section 4.1 (`main.tex`, lines 181, 187,
  equation `\label{p_vwt_dc}`, and Appendix A, line 1054).
- **Note**: Substituting flat unit voltage magnitudes $|V_{vt}| = |V_{wt}| = 1$ and zero
  series conductance $G_{vw} = 0$ into the polar active power flow equation `\label{p_vwt_polar}`
  (`main.tex`, line 166),
  $$p_{vwt} = |V_{vt}|^2 G_{vw} - |V_{vt}||V_{wt}|\bigl(G_{vw}\cos(\theta_{vt} - \theta_{wt}) + B_{vw}\sin(\theta_{vt} - \theta_{wt})\bigr),$$
  yields $p_{vwt} = -B_{vw}\sin(\theta_{vt} - \theta_{wt})$, whose first-order small-angle
  approximation at $\theta_{vt} - \theta_{wt} = 0$ is $p_{vwt} = -B_{vw}(\theta_{vt} - \theta_{wt})$
  rather than $+B_{vw}(\theta_{vt} - \theta_{wt})$. Because a purely inductive line with positive
  series reactance $X_{vw} > 0$ has series admittance $Y_{vw} = (j X_{vw})^{-1} = -j / X_{vw}$ and
  negative susceptance $B_{vw} = -1 / X_{vw} < 0$, the minus sign ensures positive active power
  transfer $-B_{vw}(\theta_{vt} - \theta_{wt}) = (\theta_{vt} - \theta_{wt}) / X_{vw}$ from higher
  to lower phase angle.
- **Lean verification and repair (`MarketACOPF.lean`)**:
  - Exact lossless identity and derivative: `Papers.arxiv_2602_14136.acActiveFlow_lossless_unit`,
    `Papers.arxiv_2602_14136.hasDerivAt_acActiveFlow_zero`.
  - Meshed 3-bus lossless inductive counterexample:
    `Papers.arxiv_2602_14136.erratum_dc_active_flow_sign` on
    `Papers.arxiv_2602_14136.meshedThreeBusLosslessNet`.
  - Both `Papers.arxiv_2602_14136.IsLiteralDCOPFFeasible` and the sign-consistent
    `Papers.arxiv_2602_14136.IsSignConsistentDCOPFFeasible` are formalized, together with the
    cubic Taylor remainder bound `Papers.arxiv_2602_14136.acComplexPowerFlow_dc_taylor_bound`.

### 2. Off-Diagonal Reference-Bus Imaginary Constraints in Complex and Chordal Shor SDP

- **Source location**: `arXiv:2602.14136v1`, Section 4.2 (`main.tex`, lines 259–260,
  equation `\label{shor_complex_ref1}`) and Section 4.4 (`main.tex`, lines 513–514, equation
  `\label{chordal_ref1}`).
- **Note**: On a rank-one lifted matrix $\mathbf{W}_t = \mathbf{V}_t \mathbf{V}_t^{\mathrm{H}}$
  with normalized reference bus $V_{r^* t} = 1$, the off-diagonal entry is
  $W_{r^* v t} = V_{r^* t}\overline{V_{vt}} = \overline{V_{vt}}$. Requiring
  $\mathrm{Im}(W_{r^* v t}) = 0$ and $\mathrm{Im}(W_{v r^* t}) = 0$ for all $v \in \mathcal{V}$
  therefore constrains every bus voltage $V_{vt}$ to have zero imaginary part (collinear phase
  angles in $\{0, \pi\}$), forcing zero active power flow $p_{r^* w t} = 0$ on every lossless line
  incident to $r^*$. By contrast, the real-valued Shor SDP formulation (`\label{shor_real_ref1}`,
  Section 4.3, lines 378–379) zeros out $W_{(2r^*+1)(2v)t} = V^q_{r^* t} V^d_{vt}$ and
  $W_{(2r^*+1)(2v+1)t} = V^q_{r^* t} V^q_{vt}$, which constrains only the reference-bus imaginary
  component $V^q_{r^* t} = 0$. (In `\label{chordal_ref1}`, lines 513–514 also index $\eta(r^*, v)$
  over all $v \in \mathcal{V}$, whereas the clique selector $\eta$ on line 495 is defined only on
  diagonal pairs and graph edges.)
- **Lean verification and repair (`ShorSDP.lean`, `RealShorSDP.lean`, `ChordalSDP.lean`)**:
  - Lossless reference-line flow vanishing and meshed 3-bus ACOPF counterexample:
    `Papers.arxiv_2602_14136.isLiteralComplexShorFeasible_zero_active_flow_of_lossless`,
    `Papers.arxiv_2602_14136.erratum_shor_complex_ref_im`, and
    `Papers.arxiv_2602_14136.isChordalSDPFeasible_zero_active_flow_of_edge_im_zero`.
  - Both `Papers.arxiv_2602_14136.IsLiteralComplexShorFeasible` and the repaired
    `Papers.arxiv_2602_14136.IsComplexShorFeasible` /
    `Papers.arxiv_2602_14136.IsChordalSDPFeasible` (retaining $W_{r^* r^* t} = 1$ and fixing the
    global phase gauge at voltage reconstruction via `Papers.arxiv_2602_14136.unitPhaseAlign`)
    are formalized, yielding exact equivalence with `Papers.arxiv_2602_14136.IsRealShorFeasible`
    (`Papers.arxiv_2602_14136.exists_isComplexShorFeasible_iff_exists_isRealShorFeasible`).

### 3. Intermediate Rectangular Imaginary-Part Sign

- **Source location**: `arXiv:2602.14136v1`, Section 4.3 (`main.tex`, lines 343, 351–354,
  equations `\label{p_vwt_intermediate}` and `\label{q_vwt_intermediate}`) and Section 4.5
  (`main.tex`, line 607, equation `\label{s_vwt_rectangular}`).
- **Note**: For $V_{vt} = V^d_{vt} + j V^q_{vt}$ and $V_{wt} = V^d_{wt} + j V^q_{wt}$,
  $\mathrm{Im}(V_{vt}\overline{V_{wt}}) = V^q_{vt} V^d_{wt} - V^d_{vt} V^q_{wt}$, which has the
  opposite sign to $V^d_{vt} V^q_{wt} - V^q_{vt} V^d_{wt}$ written on lines 343, 351, and 607.
  Likewise, expanding $(G_{vw} - j B_{vw})(|V_{vt}|^2 - V_{vt}\overline{V_{wt}})$ gives
  $-B_{vw}\mathrm{Im}(V_{vt}\overline{V_{wt}})$ in $p_{vwt}$ and
  $-G_{vw}\mathrm{Im}(V_{vt}\overline{V_{wt}})$ in $q_{vwt}$ rather than $+$ in
  `\label{p_vwt_intermediate}`–`\label{q_vwt_intermediate}`. Because the shorthand
  $W^{\mathrm{Im}}_{vwt} = W_{(2v)(2w+1)t} - W_{(2v+1)(2w)t}$ equals
  $-\mathrm{Im}(V_{vt}\overline{V_{wt}})$, the two sign flips cancel in
  `\label{p_vwt_rectangular}`–`\label{q_vwt_rectangular}` and
  `\label{shor_real_p_vwt}`–`\label{shor_real_q_vwt}` (lines 358–360, 366–367), so the final
  real-valued Shor SDP flow equations hold as written.
- **Lean verification and repair (`MarketACOPF.lean`, `RealShorSDP.lean`, `JabrSOCP.lean`)**:
  - Meshed 3-bus ACOPF counterexamples:
    `Papers.arxiv_2602_14136.erratum_rectangular_intermediate_sign` and
    `Papers.arxiv_2602_14136.erratum_jabr_s_rectangular_sign`.
  - Amended identities and exact cancellation in the real Shor formulation:
    `Papers.arxiv_2602_14136.mul_conj_im`, `Papers.arxiv_2602_14136.acComplexPowerFlow_rect_re`,
    `Papers.arxiv_2602_14136.acComplexPowerFlow_rect_im`,
    `Papers.arxiv_2602_14136.jabrComplexS_eq_rect`,
    `Papers.arxiv_2602_14136.realShorActiveFlow_realRankOneLift`, and
    `Papers.arxiv_2602_14136.realShorReactiveFlow_realRankOneLift`.

### 4. Conjugate Transpose in Complex Schur-Complement PSD Completion (Section 4.4 and Algorithm 2)

- **Source location**: `arXiv:2602.14136v1`, Section 4.4 (`main.tex`, lines 564–565) and
  Appendix C, Algorithm 2 `\label{alg:psd_completion}` (`main.tex`, lines 1181–1182).
- **Note**: In the Appendix C overview equations `\label{completion_ST}`–`\label{completion_TS}`
  (`main.tex`, lines 1142–1143), the off-diagonal completion blocks are written using
  $\mathbf{W}_{UT}$ and $\mathbf{W}_{US}$, which for a Hermitian matrix equal the conjugate
  transposes $\mathbf{W}_{TU}^{\mathrm{H}}$ and $\mathbf{W}_{SU}^{\mathrm{H}}$. In Section 4.4
  (lines 564–565) and Algorithm 2 (lines 1181–1182), these factors are written with the plain
  transpose $\mathbf{W}_{TU}^\top$ and $\mathbf{W}_{SU}^\top$. Over $\mathbb{R}$ the plain and
  conjugate transposes coincide, whereas over $\mathbb{C}$ with non-real bus voltages the
  plain-transpose update need not be Hermitian or positive semidefinite.
- **Lean verification and repair (`ChordalCompletion.lean`)**:
  - Counterexample on the 4-bus meshed chordal diamond network with unit-modulus complex voltages
    $V = (1, 1, 1, i)^\top$:
    `Papers.arxiv_2602_14136.not_isHermitian_diamondPlainTransposeCompletion` and
    `Papers.arxiv_2602_14136.not_posSemidef_diamondPlainTransposeCompletion`.
  - Conjugate-transpose completion and real-entry agreement:
    `Papers.arxiv_2602_14136.reversePEOCompletion`,
    `Papers.arxiv_2602_14136.posSemidef_reversePEOCompletion`,
    `Papers.arxiv_2602_14136.reversePEOCompletion_diamondComplexWitness`, and
    `Papers.arxiv_2602_14136.plainTransposeUpdate_eq_conjTransposeUpdate_of_im_eq_zero`.

### 5. Multi-Period Minimum-Uptime Window Indexing (`\label{cons:min_uptime}`, Appendix A)

- **Source location**: `arXiv:2602.14136v1`, Appendix A (`main.tex`, lines 1027–1028,
  equation `\label{cons:min_uptime}`).
- **Note**: Together with the start-up lower bound $\phi_{st} - u_{st} + u_{s,t-1} \ge 0$
  (`\label{cons:phi_def}`, line 1027), equation `\label{cons:min_uptime}` writes
  $\sum_{i = t - T^{\mathrm{up}}_s}^{t - 1} \phi_{si} \le u_{st}$ for $t \ge T^{\mathrm{up}}_s$.
  Because period $t$ is excluded from the upper limit and periods $1 \le t < T^{\mathrm{up}}_s$ are
  omitted, a unit starting at $t < T^{\mathrm{up}}_s$ can shut down before completing
  $T^{\mathrm{up}}_s$ periods, while a unit starting at $t_0 \ge 1$ with
  $t_0 + T^{\mathrm{up}}_s < |\mathcal{T}|$ is forced to stay online at period
  $t_0 + T^{\mathrm{up}}_s$ ($T^{\mathrm{up}}_s + 1$ consecutive periods rather than
  $T^{\mathrm{up}}_s$).
- **Lean verification and repair (`MarketACOPF.lean`)**:
  - Early start-up under-enforcement and interior start-up over-enforcement counterexamples on
    multi-period horizons (`Fin 4` with $T^{\mathrm{up}} = 3$ and `Fin 5` with
    $T^{\mathrm{up}} = 2$): `Papers.arxiv_2602_14136.erratum_min_uptime_under_enforces` and
    `Papers.arxiv_2602_14136.erratum_min_uptime_over_enforces`.
  - Repaired Rajan–Takriti backward-window formulation $\sum_{i = \max(1, t - T^{\mathrm{up}}_s + 1)}^{t} \phi_{si} \le u_{st}$
    for all $t \ge 1$ and exact binary equivalence:
    `Papers.arxiv_2602_14136.IsRepairedMinUptime` and
    `Papers.arxiv_2602_14136.hasMinOnlineDuration_iff_exists_repairedMinUptime`.

## Source & Attribution

- **Title**: *Comparative Evaluation of SDP, SOCP, and QC Convex Relaxations for Large-Scale Market-Based AC Optimal Power Flow*
- **Author(s)**: Ata Keskin (Technical University of Munich)
- **Copyright**: Copyright © 2026 Ata Keskin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.14136 (`arXiv:2602.14136v1`, submitted `2026-02-15`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

All declarations in `Papers.arxiv_2602_14136` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized pillars and no unproven conjecture hypotheses.

The formalization covers all mathematical definitions, convex formulations, matrix-completion and voltage-reconstruction algorithms, graph-theoretic results, relaxation inclusions, social-welfare upper bounds, exactness recovery theorems, and strictness counterexamples across Sections 1–6, Figure 1, Algorithms 1–2, and Appendices A–C of `arXiv:2602.14136v1`:

- **Market-based ACOPF, DC approximation, and multi-period penalties (Section 3, Section 4.1, Appendix A)**: transmission networks with complex series admittances $Y_{vw} = G_{vw} + j B_{vw} = (R_{vw} + j X_{vw})^{-1}$, block-bid buyer/seller clearing, social welfare linearity and bid-capacity boundedness, polar and rectangular AC power flow identities, conservative second-order cone thermal limits $\| (p_{vwt}, q_{vwt}) \|_2 \le \overline{I}_{vw} \underline{V}_v$, small-angle DC linearization with cubic Taylor error bound, normalized soft-balance penalty coefficients, and multi-period minimum-uptime unit commitment.
- **Chordal graph extension, clique merging, and Hermitian PSD matrix completion (Section 4.4, Figure 1, Appendices B–C)**: minimum-degree vertex ordering, symbolic Cholesky elimination producing a chordal supergraph with a certified perfect elimination ordering (Algorithm 1), maximum-weight spanning tree characterization of the running intersection property on the intersection-weighted clique graph, equivalence of tree-edge and all-pairs clique overlap consistency, clique averaging, Molzahn clique-merging variable-count reduction $\gamma(A) = |A|(|A|+1)/2$ and $\Delta_{ij} = \gamma(C_i \cup C_j) - (\gamma(C_i) + \gamma(C_j) + \gamma(C_i \cap C_j))$ (with Figure 1's $7 \times 7$ overlapping $6$-clique merge giving $\Delta = -29$ and general shifted $(n-1)$-blocks giving $1 - (n-2)(n-1) < 0$), chordal positive semidefinite completion theorem, reverse-PEO Schur-complement completion via the Moore–Penrose pseudoinverse (Algorithm 2), and the worst-case arithmetic complexity bound $\sum_{v \in \mathcal{V}} k_v^3 \le |\mathcal{V}| \omega^3$.
- **Complex, real, and chordal Shor SDP relaxations (Sections 4.2–4.4)**: rank-one voltage lifting in $\mathbb{C}^{n \times n}$ and $\mathbb{R}^{2n \times 2n}$, Hermitian/symmetric dominant-eigenvector voltage reconstruction with reference-bus phase alignment, rank-one ACOPF exactness across complex, real, and chordal reconstructions, exact dispatch equivalence between complex and real Shor SDP, and exact dispatch equivalence between clique-indexed chordal SDP and full complex Shor SDP on any junction tree.
- **Jabr's SOCP relaxation and radial exactness (Section 4.5)**: equivalence of the standard second-order cone, rotated quadratic cone $c_{vwt}^2 + s_{vwt}^2 \le u_{vt} u_{wt}$, and $2 \times 2$ Hermitian PSD submatrix formulations, spanning-tree polar voltage reconstruction on acyclic (radial) networks, radial ACOPF exactness when rotated quadratic inequalities hold with equality, strictness of cone inequality vs. equality on radial networks, and strictness of cycle-phase consistency on meshed networks.
- **Quadratic Convex (QC) relaxation and quasi-Monte Carlo bound estimation (Section 4.6)**: domain-bounded convex envelopes for univariate square, bilinear McCormick products, cosine, and piecewise sine relations over arbitrary intervals $[\underline{\theta}, \overline{\theta}] \subseteq [-\pi/2, \pi/2]$, admissible angle/trigonometric bound bundles, quasi-Monte Carlo empirical angle-difference bound estimation with Jabr SOCP fallback when zero samples are thermally feasible, and proof that finite-sample empirical bounds tighten the feasible region without guaranteeing a valid outer relaxation of ACOPF.
- **Market relaxation hierarchy, global optimality certificates, and meshed chordal benchmark (Sections 1, 3, 4.5, 5, 6, Appendix A)**: projection of Shor SDP matrices onto Jabr SOCP edge variables, strictness of $\text{Shor SDP} \subsetneq \text{Jabr SOCP}$ in directed line-flow space on meshed networks, coupled market-clearing formulations and dispatch convexity, nearest-integer commitment rounding, tolerance-relaxed flow consistency and physical current/thermal accuracy metrics, the optimal social-welfare chain
  $$W^*(\text{Binary ACOPF}) \le W^*(\text{Continuous ACOPF}) \le W^*(\text{Chordal SDP}) = W^*(\text{Complex Shor}) = W^*(\text{Real Shor}) \le W^*(\text{Jabr SOCP})$$
  together with $W^*(\text{QC}) \le W^*(\text{Jabr SOCP})$ unconditionally and $W^*(\text{Continuous ACOPF under } \text{bds}) \le W^*(\text{QC})$ whenever `bds` provides admissible angle and trigonometric bounds in $[-\pi/2, \pi/2]$, global ACOPF optimality under rank-one Shor SDP or radial exact Jabr SOCP, joint satisfiability of all ten market formulations on a concrete 4-bus meshed chordal diamond network, and strict DCOPF welfare overestimation relative to ACOPF and convex relaxations when AC voltage-magnitude and reactive/nonlinear flow limits bind.

**Scope note on solver-framework and empirical sections**: Sections 5 and 6 report Python/CVXPY/MOSEK Fusion API engineering choices and numerical runtime, memory, and welfare experiments on sampled ARPA-E subnetworks. External solver execution and dataset benchmarking are outside formal theorem scope; their mathematical ingredients (continuous commitment relaxation and nearest-integer rounding, tolerance-based flow consistency, current/thermal violation metrics, relaxation welfare ordering, and DCOPF welfare overestimation due to neglected AC voltage-magnitude and reactive/nonlinear flow constraints) are formalized directly.

## Section-to-Module Mapping

| Source Section (`arXiv:2602.14136v1`) | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Section 3, Section 4.1, Appendix A | `Papers/arxiv_2602_14136/MarketACOPF.lean` | `PowerNetwork`, `MarketParticipants`, `MarketDispatch`, `socialWelfare`, polar/rectangular AC flows, SOCP thermal cone, DCOPF & cubic Taylor bound, soft penalties, multi-period minimum uptime |
| Section 4.4 (graph/matrix theory), Figure 1, Appendices B & C | `Papers/arxiv_2602_14136/ChordalCompletion.lean` | `minDegreeOrdering`, `symbolicCholesky` (Algorithm 1), RIP overlap equivalence, `cliqueAveragedMatrix`, `cliqueMergeDelta` (Figure 1), `chordal_posSemidef_completion_iff` (Theorem 1), `reversePEOCompletion` (Algorithm 2), $\sum_v k_v^3 \le n \omega^3$ |
| Section 4.2 | `Papers/arxiv_2602_14136/ShorSDP.lean` | `complexRankOneLift`, `IsComplexShorFeasible`, `IsLiteralComplexShorFeasible`, `shorReconstructVoltage`, `isConservativeACOPFFeasible_of_rankOne_complexShor` |
| Section 4.3 | `Papers/arxiv_2602_14136/RealShorSDP.lean` | `realRankOneLift`, `IsRealShorFeasible`, `realShorReconstructVoltage`, `isConservativeACOPFFeasible_of_rankOne_realShor`, `exists_isComplexShorFeasible_iff_exists_isRealShorFeasible` |
| Section 4.4 (clique tree & power-flow SDP) | `Papers/arxiv_2602_14136/ChordalSDP.lean` | `cliqueTreeWeight`, `isJunctionTree_on_maximalCliques_iff_max_cliqueTreeWeight`, `CliqueSelector`, `IsChordalSDPFeasible`, `chordalReconstructVoltage`, `isConservativeACOPFFeasible_of_rankOne_chordalSDP`, `exists_isChordalSDP_iff_isComplexShor_of_isJunctionTree` |
| Section 4.5 | `Papers/arxiv_2602_14136/JabrSOCP.lean` | `IsJabrStandardSOC`, `IsJabrRotatedQuad`, `jabrHermitianBlock`, `IsJabrSOCPFeasible`, `jabrTreeReconstructVoltage`, `IsJabrExactQuadFeasible.radial_conservativeACOPFFeasible`, `jabrCycleWitness_strict_meshed_relaxation` |
| Section 4.6 | `Papers/arxiv_2602_14136/QCRelaxation.lean` | `InSinEnvelope`, `InCosEnvelope`, `InSqEnvelope`, `InMcCormickEnvelope`, `IsAdmissibleQCBounds`, `IsQCRelaxationFeasible`, `qmcEmpiricalBounds`, `qmcLocalWithJabrFallback`, `qmcEmpiricalBounds_not_strict_relaxation` |
| Sections 1, 3, 4.5, 5, 6, Appendix A | `Papers/arxiv_2602_14136/RelaxationHierarchy.lean` | `shorToJabrVariables`, `jabrCycleWitness_not_complexShorFeasible`, coupled market formulations, `MarketDispatch.roundCommitment`, `currentPhasorDiscrepancy`, `optimalMarketWelfare_hierarchy`, `optimalMarketWelfare_acopf_le_qc`, `optimalMarketWelfare_qc_le_jabr`, `diamondACDispatch_jointly_feasible_all_ten`, `exists_dcopf_strictly_exceeds_jabr_and_acopf` |
| Umbrella | `Papers/arxiv_2602_14136.lean` | Re-exports all eight modules under `Papers.arxiv_2602_14136` |

## Source Formalization Notes

Minor sign, reference-bus indexing, complex-conjugation, and minimum-uptime window discrepancies identified in `arXiv:2602.14136v1` — together with concrete meshed-network counterexamples and amended formulations — are documented in `## Formalization Notes`.
