# Static Output Feedback Stabilization of Linear Systems with Multiple Delays

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Danilo Braghini, Eduardo S. Tognetti, Matthew M. Peet
- **Paper**: *Static Output Feedback Stabilization of Linear Systems with Multiple Delays*, `arXiv:2605.16631v1`, DOI `10.1109/CDC57313.2025.11312976`
- **Lean Namespace**: `Papers.arxiv_2605_16631`

## Module Map

| Module | Contents | Source Reference |
| --- | --- | --- |
| `Defs.lean` | Hilbert spaces `L2Vec`, `RL2`, positivity/coercivity predicates, `FourPIParams`, bounded linear realization `FourPIParams.toCLM`, `IsFourPI` | Section 4, Definition 2 |
| `PIEDefs.lean` | PIE operators `{pieT, pieA, pieB, pieC}`, Sobolev history `IsSobolevHistory`, $W^{1,2}_{\mathrm{loc}}$ PIE/DDE solutions & exponential stability | Eqns. (1)–(2), (5)–(6), Defs. 4–5 |
| `FourPIAlgebra.lean` | Bivariate kernel transposition `swapPoly2` and adjoint closure `IsFourPI.adjoint` | Section 4.1, Definition 2 |
| `FourPIVolterra.lean` | Fubini integration-by-parts identities for Volterra kernels over `[-1, 0]` | Section 4.1 |
| `FourPIComposition.lean` | Composition closure `IsFourPI.comp` and closed-loop identity `pie_closed_loop_op_eq` | Section 4.1, Eqn. (7) |
| `DualSemigroup.lean` | Dense adjoint range (`dense_range_adjoint_of_injective`) and $P$-weighted Lumer–Phillips dual $C_0$-semigroup construction (`dual_semigroup_of_lpi`) | Section 4.3, Lemma 8 support |
| `PIEPencil.lean` | Injectivity of `pieT K m` and `(pieT K m).adjoint` (`pieT_injective`, `pieT_adjoint_injective`) and closed-loop pencil invertibility (`exists_isUnit_piePencil`) | Section 4.3, Lemma 8 support |
| `LyapunovStability.lean` | Coercive operator invertibility (`OpCoercive.isUnit_of_selfAdjoint`), Bochner IBP, Lyapunov LPI (`lyapunov_pie_stability`), primal-dual duality (`dual_pie_inner_identity`), general & multi-delay PIE state-feedback LPIs (`state_feedback_stabilization_lpi`, `pie_state_feedback_stabilization_lpi`) | Section 4.3, Lemmas 7–8, Eqn. (8)–(9) |
| `ODEProjection.lean` | Finite-dimensional Projection Lemma (`ode_projection_lemma`, `ode_projection_lemma_basis`) | Section 3, Lemma 1, Eqns. (3)–(4) |
| `ProjectionAndSOF.lean` | Right annihilators (`IsRightAnnihilator`), 4-PI Projection Lemma (`fourPI_projection_lemma`), augmented SOF operator `sofBlockPhi`, `sof_stabilization_lpi_step` | Section 5, Def. 9, Lemma 10, Theorem 11, Eqns. (10)–(12) |
| `TransportPDE.lean` | Weak/test-function method of characteristics (`transport_char_eq`) for 1D advection on `L_2[-1, 0]` | Section 4.2, Lemma 3 (`\label{LemPIEDDE}`, converse machinery) |
| `DDEEquivalence.lean` | Fundamental state map `ddeFundamentalState` and forward DDE-to-PIE equivalence `dde_to_pie_sol` | Section 4.2, Lemma 3 (`\label{LemPIEDDE}`, forward direction) |
| `PIEConverse.lean` | Delay channel reconstruction `pieChannelFun`, converse PIE-to-DDE reconstruction `pie_to_dde_sol`, stability transfer `pie_exp_stable_implies_dde` | Sections 4.2–4.3, Lemma 3 (`\label{LemPIEDDE}`, converse) & Lemma 6 |
| `SOFStabilization.lean` | Full SOF PIE stabilization (`sof_pie_stabilization`) and multi-delay DDE stabilization (`dde_sof_stabilization`) | Sections 5.2–5.3, Theorem 11 & Corollary 12 |
| `Section6Examples.lean` | Exact matrix, delay, 4-PI parametrization, and closed-loop operator identities (`ex1_pie_system`–`ex4_pie_system`) | Section 6, Examples 1–4 |
| `WitnessFubini.lean` | Primal and dual Fubini integration-by-parts identities (`witness_ibp_identity`, `witness_dual_ibp_identity`) on `unitMeasure` | Analytical witness support |
| `FeasibilityWitness.lean` | Analytical intended-domain feasibility witnesses (`witness_lemma8_delayed`, `witness_sof_pie_stabilization`, `witness_dde_sof_stabilization`) | Non-vacuity witnesses for Lemma 8, Theorem 11 & Corollary 12 |
| `ErrataCounterexamples.lean` | Machine-checked counterexamples (`lem3_forward_unscaled_counterexample`, `lem3_converse_multidelay_counterexample`, `lem8_singular_T_counterexample`, `literal_def9_right_annihilator_trivial`, `sof_V_S_fails_literal_def9`, `sof_U_R_fails_literal_def9`) | `## Formalization Notes` |

## Scope & Verification Notes

- All mathematical definitions, lemmas, propositions, theorems, and corollaries in the compiled LaTeX source (`Braghini_CDC2025_SOF_Sep7.tex`, Sections 2–6, Equations (1)–(12), Results 1–12) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `MeasureTheory.Lp`, `WithLp`, `ContinuousLinearMap`, `ContinuousLinearMap.adjoint`, `Matrix`, `Polynomial`, `TauCeti.MeasureTheory.Function.Lp.Translation`, and `TauCeti.Analysis.Semigroups.Generation.LumerPhillips`.
- **Formalization notes**: Three mathematical discrepancies in the source preprint—(1) the delay-scaling omission and missing multi-delay channel compatibility in Lemma 3 (`\label{LemPIEDDE}`, Section 4.2), (2) failure of literal Lemma 8 (`\label{stage1}`, Section 4.3) for arbitrary singular 4-PI $\mathcal{T}$ (repaired in `state_feedback_stabilization_lpi` via injectivity of $\mathcal{T}, \mathcal{T}^*$ and a resolvent point $\mu > -\alpha$, and proved with zero extra regularity hypotheses for every multi-delay DDE PIE system in `pie_state_feedback_stabilization_lpi`), and (3) the placement of coercivity on the left operator in Definition 9 (`\label{def:anihilator}`, Section 5.1)—are documented with machine-checked counterexamples and exact amended theorems in [Formalization Notes](#formalization-notes).
- **Section 6 numerical experiments**: `Section6Examples.lean` formalizes the system data, 4-PI parametrizations, reported controller gains $L$, and exact closed-loop identities $\mathcal{A} + \mathcal{B} L \mathcal{C} = \mathcal{A}_{\mathrm{cl}}$ for Examples 1–4. The numerical semidefinite-programming solutions computed via PIETOOLS/MOSEK and time-domain simulations in PIESIM (`Figures/*.pdf`) are outside the deductive scope; instead, `FeasibilityWitness.lean` provides exact closed-form analytical witnesses on the same genuine infinite-dimensional unstable delayed system ($K = m = n_u = n_y = 1$, $\tau_1 = 1$, $A = [1]$, $A_1 = [1/5]$, $B = [1]$, $C = [1]$, $C_1 = [1/10]$) jointly verifying every hypothesis of Lemma 8 (`witness_lemma8_delayed`), Theorem 11 (`witness_sof_pie_stabilization`), and Corollary 12 (`witness_dde_sof_stabilization`).

## Formalization Notes

This note documents mathematical discrepancies observed between the compiled text of Danilo Braghini, Eduardo S. Tognetti, and Matthew M. Peet, *Static Output Feedback Stabilization of Linear Systems with Multiple Delays* (`arXiv:2605.16631v1`, `Braghini_CDC2025_SOF_Sep7.tex`), and the formal statements proved in Lean 4, together with machine-checked counterexamples in `ErrataCounterexamples.lean`.

### 1. Lemma 3 (`\label{LemPIEDDE}`, Section 4.2)

### 1a. Missing delay scaling factor $\tau_i$ in the forward map

- **Source statement** (`arXiv:2605.16631v1`, Section 4.2): In the forward equivalence, the paper maps a DDE solution $x(t)$ with $u \in L_2[0, \infty)$ to
  $$\mathbf{x}(t) = \bigl(x(t),\, \dot{x}(t + s\tau_1),\, \dots,\, \dot{x}(t + s\tau_K)\bigr), \qquad t \ge 0,\; s \in [-1, 0].$$
- **Note**: Because the PIE parametrization in Equation (6) defines
  $$(\mathcal{T}\mathbf{x}(t))_i(s) = x(t) - \int_s^0 \mathbf{x}_{2, i}(t, \theta)\, d\theta, \qquad (\mathcal{A}\mathbf{x}(t))_i(s) = \tau_i^{-1} \mathbf{x}_{2, i}(t, s),$$
  differentiating $\phi_i(t, s) := x(t + s\tau_i)$ with respect to $s$ yields $\partial_s \phi_i(t, s) = \tau_i \dot{x}(t + s\tau_i)$. Whenever $\tau_i \neq 1$, the unscaled tuple $(x(t), \dot{x}(t + s\tau_1), \dots, \dot{x}(t + s\tau_K))$ satisfies $\partial_t (\mathcal{T}\mathbf{x}(t))_{2, i} = \dot{x}(t + s\tau_i) \neq \tau_i^{-1} \dot{x}(t + s\tau_i) = (\mathcal{A}\mathbf{x}(t))_{2, i}$ in Equation (5).
- **Counterexample**: `lem3_forward_unscaled_counterexample` (`ErrataCounterexamples.lean`) exhibits $K = m = n_u = n_y = 1$, $A = A_1 = C = C_1 = 0$, $B = [1]$, $\tau_1 = 2$, compactly supported step input $u(t) = \mathbf{1}_{(-\infty, 2]}(t)$ with $u \in L_2[0, \infty)$, $x(t) = \min(t, 2)$, and $y(t) \equiv 0$, proving `IsDDESol` holds while the unscaled $\mathbf{x}_{\mathrm{lit}}(t)$ (which equals $(t, 1)$ on $t \in [0, 1]$) fails `IsPIESol` ($1 \neq 1/2$ in the distributed inner product).
- **Amended formalization**: `ddeFundamentalState` and `dde_to_pie_sol` (`DDEEquivalence.lean`, with $W^{1,2}_{\mathrm{loc}}$ `IsPIESol` in `PIEDefs.lean` holding for all $u \in L_{2,\mathrm{loc}}[0, \infty)$) include the chain-rule factor $\tau_i$, defining $\mathbf{x}_{2, i}(t, s) = \tau_i \dot{x}(t + s\tau_i)$.

### 1b. Missing channel-overlap compatibility in the multi-delay converse ($K > 1$)

- **Source statement** (`arXiv:2605.16631v1`, Section 4.2): In the converse equivalence, for any PIE solution $\mathbf{x}(t) = (x(t), \partial_s \phi_1(t, s), \dots, \partial_s \phi_K(t, s))$, the paper asserts that $x(t)$ satisfies the DDE (Equation (1)) with initial condition $x_0(t) = \phi_K(0, t/\tau_K)$ for $t \in [-\tau_k, 0]$ (meaning $[-\tau_K, 0]$).
- **Note**: For $K > 1$ distinct delays (say $0 < \tau_1 < \tau_2$), Equation (5) propagates each channel $\phi_i(t, s)$ independently via $\partial_t \phi_i(t, s) = \tau_i^{-1} \partial_s \phi_i(t, s)$ for $t + s\tau_i \le 0$. Without an overlap-compatibility hypothesis requiring $\phi_i(0, r/\tau_i) = \phi_j(0, r/\tau_j)$ on $[-\min(\tau_i, \tau_j), 0]$, the formula $x_0(r) = \phi_K(0, r/\tau_K)$ does not yield a DDE solution reproducing $x(t)$, and no single DDE history $x_0 \in W^m[-\tau_K, 0]$ can match both $x(t)$ and the initial PIE channels.
- **Counterexample**: `lem3_converse_multidelay_counterexample` (`ErrataCounterexamples.lean`) constructs a $C^1$ PIE solution for $K = 2$, $\tau = (1, 2)$, $A = B = C = C_1 = C_2 = 0$, $A_1 = [1]$, $A_2 = [0]$, with $\phi_1(0, s) = 0$ and $\phi_2(0, s) = s^2$: it satisfies `IsPIESol` with $x(t) \equiv 0$, yet $x_0^{\mathrm{lit}}(r) = \phi_2(0, r/2)$ fails `IsDDESol`, and no `(x₀, dx₀, x, dx)` exists satisfying `IsDDESol` together with $x(t) = \mathbf{x}_1(t)$ and channel matching.
- **Amended formalization**: `pie_to_dde_sol` (`PIEConverse.lean`) explicitly assumes channel-overlap compatibility `hcompat` on $[-\min(\tau_i, \tau_j), 0]$ (as well as maximal-delay coverage `hτ_cov`).

### 2. Lemma 8 (`\label{stage1}`, Section 4.3)

- **Source statement** (`arXiv:2605.16631v1`, Section 4.3): Given $\mathcal{A}, \mathcal{B}, \mathcal{T} \in \Pi_4$, suppose there exist $\mathcal{P} = \mathcal{P}^* \succcurlyeq \delta I$, $\mathcal{Z} \in \Pi_4$, and $\delta, \alpha > 0$ satisfying Equation (9):
  $$\mathcal{A}\mathcal{P}\mathcal{T}^* + \mathcal{T}\mathcal{P}\mathcal{A}^* + \mathcal{B}\mathcal{Z}\mathcal{T}^* + \mathcal{T}\mathcal{Z}^*\mathcal{B}^* \preccurlyeq -2\alpha \mathcal{T}\mathcal{P}\mathcal{T}^*.$$
  The lemma asserts that the primal closed-loop PIE $\partial_t(\mathcal{T}\mathbf{x}(t)) = (\mathcal{A} + \mathcal{B}\mathcal{K})\mathbf{x}(t)$ with $\mathcal{K} = \mathcal{Z}\mathcal{P}^{-1}$ is exponentially stable with decay rate $\alpha$.
- **Note**: For arbitrary 4-PI operators $\mathcal{T}, \mathcal{A}, \mathcal{B} \in \Pi_4$ without regularity hypotheses on $\mathcal{T}$ and the closed-loop pencil, Equation (9) establishes exponential stability only for the adjoint (dual) system $(\mathcal{T}^*, (\mathcal{A}+\mathcal{B}\mathcal{K})^*)$ and fails to guarantee exponential stability of the primal PIE whenever $\mathcal{T}$ has a nontrivial kernel whose components drive $\mathcal{T}\mathbf{x}(t)$. On the other hand, for every multi-delay DDE PIE operator $\{\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C}\}$ of Equation (6), $\mathcal{T}$ and $\mathcal{T}^*$ are injective (though $\mathcal{T}$ is *not* boundedly invertible whenever $K, m \ge 1$) and the pencil $\mu\mathcal{T} - (\mathcal{A}+\mathcal{B}\mathcal{K})$ is invertible for sufficiently large $\mu > 0$.
- **Counterexample**: `lem8_singular_T_counterexample` (`ErrataCounterexamples.lean`) exhibits $m = 2$, $n = 0$ ($\mathbb{R}L_2^{2, 0}$), $\mathcal{T} = \mathrm{diag}(1, 0)$, $\mathcal{A} = \begin{pmatrix}-1 & 1 \\ 0 & 0\end{pmatrix}$, $\mathcal{B} = 0$, $\mathcal{P} = I$, $\mathcal{Z} = 0$, $\delta = 1$, and $\alpha = 1/2$. All 4-PI and Equation (9) hypotheses hold ($\mathcal{A}\mathcal{P}\mathcal{T}^* + \mathcal{T}\mathcal{P}\mathcal{A}^* + 2\alpha\mathcal{T}\mathcal{P}\mathcal{T}^* = \mathrm{diag}(-1, 0) \preccurlyeq 0$), yet for every feedback operator $\mathcal{K}$ the smooth trajectory $\mathbf{x}(t) = (1 - e^{-t}, 1)$ solves `IsPIESol` with $\mathcal{T}\mathbf{x}(0) = 0$ and $\mathcal{T}\mathbf{x}(1) = (1 - e^{-1}, 0) \neq 0$, giving a counterexample to `IsPIEExpStable`.
- **Amended formalization**:
  - `state_feedback_stabilization_lpi` (`LyapunovStability.lean`) assumes only injectivity of $\mathcal{T}$ and $\mathcal{T}^*$ together with a resolvent point $\mu > -\alpha$ for the pencil $\mu\mathcal{T}\mathcal{P} - (\mathcal{A}\mathcal{P} + \mathcal{B}\mathcal{Z})$ (without requiring bounded invertibility of $\mathcal{T}$). Using the $P$-weighted Lumer–Phillips dual $C_0$-semigroup construction (`dual_semigroup_of_lpi` in `DualSemigroup.lean`), Bochner integration by parts (`dual_pie_inner_identity`), and density of $\mathrm{range}(\mathcal{T}^*)$ (`dense_range_adjoint_of_injective`), it concludes `IsPIEExpStable` for both the dual and primal closed-loop PIEs at decay rate $\alpha$.
  - `pie_state_feedback_stabilization_lpi` (`LyapunovStability.lean`) discharges injectivity of `pieT K m` and `(pieT K m).adjoint` and closed-loop pencil invertibility automatically via `PIEPencil.lean` (`pieT_injective`, `pieT_adjoint_injective`, `exists_isUnit_piePencil`), establishing Lemma 8 with zero extra regularity hypotheses beyond $\tau_k > 0$ and Equation (9) for every multi-delay DDE PIE system. It is instantiated non-trivially on the unstable infinite-dimensional delayed system in `witness_lemma8_delayed` (`FeasibilityWitness.lean`).

### 3. Definition 9 (`\label{def:anihilator}`, Section 5.1)

- **Source statement** (`arXiv:2605.16631v1`, Section 5.1): Definition 9 defines $\mathcal{S} \in \Pi_{n,l}^{m,k}$ to be a right annihilator of $\mathcal{R} \in \Pi_{q,n}^{p,m}$ if $\mathcal{R}(\mathcal{S}\mathbf{x}) = 0$ for all $\mathbf{x} \in \mathbb{R}L_2^{k,l}$ and $\mathcal{R}^* \mathcal{R} \succcurlyeq \epsilon I$ for some $\epsilon > 0$.
- **Note**: Placing coercivity on $\mathcal{R}^*\mathcal{R}$ rather than $\mathcal{S}^*\mathcal{S}$ forces $\epsilon \|\mathcal{S}\mathbf{x}\|^2 \le \langle \mathcal{R}(\mathcal{S}\mathbf{x}), \mathcal{R}(\mathcal{S}\mathbf{x}) \rangle = 0$, hence $\mathcal{S} = 0$. Furthermore, for the operators $\mathcal{V}, \mathcal{S}$ and $\mathcal{U}, \mathcal{R}$ constructed in the proof of Theorem 11, coercivity holds on the annihilators ($\mathcal{S}^*\mathcal{S} \succcurlyeq I$ and $\mathcal{R}^*\mathcal{R} = I$) while neither $\mathcal{V}^*\mathcal{V}$ nor $\mathcal{U}^*\mathcal{U}$ is coercive whenever $m > 0$.
- **Counterexamples**: `literal_def9_right_annihilator_trivial`, `sof_V_S_fails_literal_def9`, and `sof_U_R_fails_literal_def9` (`ErrataCounterexamples.lean`).
- **Amended formalization**: `IsRightAnnihilator` (`ProjectionAndSOF.lean`) captures $\mathcal{R}(\mathcal{S}\mathbf{x}) = 0$ on 4-PI operators—the exact condition required by Lemma 10 (`fourPI_projection_lemma`) and Theorem 11 (`sof_stabilization_lpi_step`, `sof_pie_stabilization`).

## Source & Attribution

- **Title**: *Static Output Feedback Stabilization of Linear Systems with Multiple Delays*
- **Authors / Creators**: Danilo Braghini, Eduardo S. Tognetti, Matthew M. Peet
- **Copyright**: Copyright © 2026 Danilo Braghini, Eduardo S. Tognetti, Matthew M. Peet (original paper copyright (c) 2026 the author(s))
- **Source Preprint**: `arXiv:2605.16631v1`, <https://arxiv.org/abs/2605.16631>, DOI `10.1109/CDC57313.2025.11312976`
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work and this adapted formalization are provided as-is without warranties of any kind (see CC BY 4.0 Section 5 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation Notice**: This directory and [Papers/arxiv_2605_16631.lean](Papers/arxiv_2605_16631/) contain an AI-generated Lean 4 formalization and accompanying documentation adapted from the preprint above, adding formalized proofs, repaired hypotheses documented in `## Formalization Notes`, analytical feasibility witnesses, and counterexamples.
- **No Endorsement**: No endorsement of this adaptation by the original authors is implied.
