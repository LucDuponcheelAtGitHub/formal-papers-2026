# Universal Experiment Design for Set-membership Identification (`arXiv:2607.00844v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Experiment Design for Set-membership Identification: From Prior Knowledge to Universal Inputs* (`arXiv:2607.00844v1`).

## Source & Attribution

- **Title**: Experiment Design for Set-membership Identification: From Prior Knowledge to Universal Inputs
- **Authors**: Amir Shakouri, Henk J. van Waarde, M. Kanat Camlibel
- **Copyright**: Copyright © 2026 Amir Shakouri, Henk J. van Waarde, M. Kanat Camlibel (retained under CC BY 4.0).
- **Source**: [arXiv:2607.00844](https://arxiv.org/abs/2607.00844) (`arXiv:2607.00844v1`, `math.OC`, 2026)
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Warranty Disclaimer**: As provided under Section 5 of CC BY 4.0, both the original work and this adapted work are offered as-is without warranties of any kind.
- **Adaptation Notice**: This directory and its root module [Papers/arxiv-2607.00844.lean](Papers/arxiv_2607_00844/) are an AI-generated Lean 4 formalization and accompanying documentation adapted from the `arXiv:2607.00844v1` LaTeX preprint. Discrepancies identified during formalization are logged in [Formalization Notes](#formalization-notes) and proved in [Errata.lean](Papers/arxiv_2607_00844/Errata.lean) and [ErrataNetwork.lean](Papers/arxiv_2607_00844/ErrataNetwork.lean).
- **Non-Endorsement**: No endorsement of this adaptation by the original authors or their affiliated institutions is implied.

## Verification Scope

All 15 modules under `Papers.arxiv_2607_00844` compile with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or open-conjecture hypotheses.

Every result compiled in `main.tex` (covering `preliminaries.tex`, `UED.tex`, `UED_noisy.tex`, `i-o.tex`, `examples.tex`, `appendix.tex`, and the TikZ partition of `fig:1` in `UED_noisy.tex:146-168`) is formalized faithfully. Repairable discrepancies in `arXiv:2607.00844v1` (ambient Chebyshev radius/center monotonicity, multi-input data-matrix rank in `lem:contruction`, boundedness/non-isolation hypothesis in `prop:impossible_noisy`, numerical bounds in `ex:help`, `ex:UED_noisy_unique`, `eq:ex1_nonzero`, and Example 2's Kronecker SVD indexing, `σ_{8N}` singular-value dimensions, subsystem `γ_pk` floor for `N ≥ 2`, minimal horizon `T = 8N + 3`, and certified constants) are formally disproved in [Errata.lean](Papers/arxiv_2607_00844/Errata.lean) and [ErrataNetwork.lean](Papers/arxiv_2607_00844/ErrataNetwork.lean) and repaired in the main modules; see [Formalization Notes](#formalization-notes) for full details.

## Module Map

| Module | Contents & Paper Correspondence |
| --- | --- |
| [Papers/arxiv-2607.00844.lean](Papers/arxiv_2607_00844/) | Root export umbrella re-exporting all 15 submodules |
| [Defs.lean](Papers/arxiv_2607_00844/Defs.lean) | Euclidean/spectral/pair norms, ambient & intrinsic Chebyshev radius/center, trajectories, behaviors, consistent systems, universal inputs, Hankel matrices, annihilating polynomials, $M_{A,B}^{(k)}$, $M_A^{(k)}$, $D_A^{(k)}$, $\tilde{D}_A^{(k)}$, $\sigma_{\mathcal{D}}$, $\gamma_{\text{pk}}$, $\delta_{\text{pk}}$ (`preliminaries.tex`, `UED.tex`, `UED_noisy.tex`, `appendix.tex`) |
| [MatrixTools.lean](Papers/arxiv_2607_00844/MatrixTools.lean) | Norm bounds on $D_A^{(k)}$, $\tilde{D}_A^{(k)}$, $M_A^{(k)}$, $M_{A,B}^{(k)}$, Hankel/shift-selector identities, annihilating-polynomial invertibility, Lemma `lem:Omega_Gamma_Theta` |
| [SingularValueTools.lean](Papers/arxiv_2607_00844/SingularValueTools.lean) | Singular-value perturbation and product inequalities: Horn's inequalities `lem:horn(c)`–`(d)` and Grcar's inequalities `lem:grcar(a)`, `(c)` (`appendix.tex`) |
| [QMITools.lean](Papers/arxiv_2607_00844/QMITools.lean) | Quadratic matrix inequalities (`qmiSet`, `qmiSchur`, `qmiCenter`), `lem:exp_qmi`, `lem:radcent_qmi`, and Lemma `lem:noisy_rad_lower(a)`–`(b)` (`appendix.tex`) |
| [ConstructionTools.lean](Papers/arxiv_2607_00844/ConstructionTools.lean) | Spectral eigenvalue-avoidance and reachability constructions for non-PE inputs: `lem:contruction_m=1` and repaired multi-input `lem:contruction` (`appendix.tex`) |
| [NoiselessUEDOpen.lean](Papers/arxiv_2607_00844/NoiselessUEDOpen.lean) | Section III.A (`UED.tex`): Willems' fundamental lemma (`prop:Willems`), `prop:inf_noise-free_int`, openness of controllable pairs, `prop:ctrl_nec`, `th:single-input-noiseless`, `ex:PE_not_univ` (`uExPE`), `th:GM_noiseless`, `th:PE_nec_ball` |
| [NoiselessUEDGeneral.lean](Papers/arxiv_2607_00844/NoiselessUEDGeneral.lean) | Section III.B (`UED.tex`): `prop:data_best`, `cor:inf_noise-free_general`, `th:GM_noiseless_generalized`, Example `ex:3` (`uEx3`), `rem:uncont`, `cor:GM_noiseless_generalized_prime`, `cor:Willems_generalized` |
| [NoisyUEDOpen.lean](Papers/arxiv_2607_00844/NoisyUEDOpen.lean) | Section IV.A (`UED_noisy.tex`): `lem:open_design_noisy`, `th:open_design_noisy`, `th:open_enabling_noisy(a)`–`(b)`, `th:helping_in_exp`, `ex:help0` and `fig:1` partition (`help0SigmaPkPrime`, `help0SigmaPkDoublePrime`), and repaired `ex:help` (`14 * ε ≤ |u₁|`) |
| [NoisyUEDExact.lean](Papers/arxiv_2607_00844/NoisyUEDExact.lean) | Section IV.B (`UED_noisy.tex`): repaired `prop:impossible_noisy`, `prop:data_best_noisy`, `ex:UED_noisy_unique`, `th:GM_noisy_generalized`, `th:ctrl_nec_noisy_unique`, and revisited Example (`exUnique_revisited_universal`, scaled GM sufficient condition) |
| [InputOutput.lean](Papers/arxiv_2607_00844/InputOutput.lean) | Section V (`i-o.tex`): ARX $(P, Q)$ models, state-space lifting (`arxToSS`), trajectory and universal-input equivalence, non-openness of lifted image |
| [ExamplesOrbital.lean](Papers/arxiv_2607_00844/ExamplesOrbital.lean) | Section VI.A (`examples.tex`): discretized Clohessy–Wiltshire relative orbital motion model, exact `[F G] M_{A,B} D_A H_5(u)` identity, two-impulse universal input `ex1U` |
| [NetworkKronecker.lean](Papers/arxiv_2607_00844/NetworkKronecker.lean) | Section VI.B (`examples.tex`): $N$-agent Kronecker network definitions (`ex2NetworkA`, `ex2NetworkB`), minimal-polynomial preservation, and multiplicity-$N$ Kronecker SVD identities (`σ_i(I_N ⊗ X) = σ_{⌊i/N⌋}(X)`) |
| [ExamplesNetwork.lean](Papers/arxiv_2607_00844/ExamplesNetwork.lean) | Section VI.B (`examples.tex`): certified uniform bounds `ex2DPk ≤ 144`, `ex2MuPk ≤ 3`, `1 / 200 ≤ gammaPk`, repaired sufficient condition `ex2Network_isUniversalInput_of_ineq` (with `σ_{8N}` indices and subsystem `gammaPk ex2SingleSigmaPk`), explicit universal input at minimal horizon `T = 8N + 3` (`8003` for `N = 1000`) |
| [Errata.lean](Papers/arxiv_2607_00844/Errata.lean) | Standard-Lean-axioms disproofs of repairable discrepancies in `preliminaries.tex`, `appendix.tex`, `UED_noisy.tex`, and `examples.tex` §6.1 |
| [ErrataNetwork.lean](Papers/arxiv_2607_00844/ErrataNetwork.lean) | Standard-Lean-axioms disproofs of repairable discrepancies in `examples.tex` §6.2 and `appendix.tex:563` (`N ≥ 2` and `N = 1000`) |

## Formalization Notes

This document records the repairable mathematical, indexing, and numerical discrepancies identified in `arXiv:2607.00844v1` (*"Experiment Design for Set-membership Identification: From Prior Knowledge to Universal Inputs"* by Amir Shakouri, Henk J. van Waarde, and M. Kanat Camlibel). Every mathematical discrepancy below is proved false under its literal source statement via a zero-`sorry` Lean 4 theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2607_00844` (`Errata.lean` and `ErrataNetwork.lean`), paired with the corresponding sharp repair in the main formalization modules.

---

### 1. Intrinsic vs. Ambient Chebyshev Radius and Centers (`preliminaries.tex:63, 68, 70`)

- **Source statement (`arXiv:2607.00844v1`, `preliminaries.tex:63, 68, 70`)**: Equations `(cheb)` and `(cent)` define $\operatorname{rad}\mathcal{X} \coloneqq \inf_{C \in \mathcal{X}} \sup_{X \in \mathcal{X}} \|C - X\|$ and $\operatorname{cent}\mathcal{X} \coloneqq \{C \in \mathcal{X} \mid \|C - X\| \le \operatorname{rad}\mathcal{X} \ \forall X \in \mathcal{X}\}$ with $C$ restricted to $\mathcal{X}$, and claim that $\operatorname{cent}\mathcal{X}$ is nonempty for bounded nonempty $\mathcal{X}$ (`preliminaries.tex:70`), while later arguments (e.g., `UED_noisy.tex:29, 127`) invoke subset monotonicity $\operatorname{rad}(\Sigma_{\mathcal{D}} \cap \Sigma_{\text{pk}}) \le \operatorname{rad}\Sigma_{\text{pk}}$.
- **Discrepancy**: With $C$ constrained to $\mathcal{X}$, (a) $\operatorname{cent}\mathcal{X}$ can be empty even for nonempty bounded $\mathcal{X}$, and (b) $\operatorname{rad}$ is not monotone under set inclusion.
- **Formal counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2607_00844.erratum_intrinsicChebCenters_empty`: for the nonempty bounded set $\mathcal{X} = \{X \in \mathbb{R}^{1 \times 1} \mid -1 < X_{00} < 1,\, X_{00} \neq 0\}$, `intrinsicChebRadius X = 1` yet `intrinsicChebCenters X = ∅`.
  - `Papers.arxiv_2607_00844.erratum_intrinsicChebRadius_not_mono`: for $\mathcal{X} = \{-1, 1\} \subseteq \mathcal{Y} = [-1, 1]$ in $\mathbb{R}^{1 \times 1}$, `intrinsicChebRadius X = 2 > 1 = intrinsicChebRadius Y`.
- **Repair (`Defs.lean`, `QMITools.lean`)**: The main formalization uses the ambient Chebyshev radius and center (`chebRadius`, `chebERadius`, `chebCenters`, `sysChebRadius`, `sysChebERadius`) taking $C$ over the full ambient matrix space, which satisfies subset monotonicity (`chebERadius_mono`, `sysChebERadius_mono`) and all downstream bounding lemmas (`qmiSet_chebRadius_eq`, `qmiCenter_mem_chebCenters`, `th_helping_in_exp`).

### 2. Multi-Input Construction Lemma (`lem:contruction`, `appendix.tex:182`)

- **Source statement (`arXiv:2607.00844v1`, `appendix.tex:173-183`)**: Under the hypotheses of Lemma `lem:contruction` (`(A, \zeta)` controllable, $u_{[0,T-1]}$ not PE of order $n+1$ with nonzero $\eta \in \operatorname{lker} \mathcal{H}_{n+1}(u)$, $\sum_{i=0}^n \lambda^i \eta_i^\top \neq 0$ for eigenvalues $\lambda$ of $A$, and $B = \sum_{i=0}^n A^i \zeta \eta_i^\top$), the literal conclusion asserts $\exists x_{[0,T]} \in \mathfrak{B}_T(A,B,u)$, $\operatorname{rank}\mathcal{H}_1(x_{[0,T-1]}) < n$.
- **Discrepancy**: For multi-input systems ($m \ge 2$), the state Hankel matrix $\mathcal{H}_1(x_{[0,T-1]})$ alone can have full row rank $n$ for every trajectory; what drops rank is the stacked data matrix $[\mathcal{H}_1(x_{[0,T-1]})^\top \ \mathcal{H}_1(u_{[0,T-1]})^\top]^\top$ (matching the $m = 1$ version `lem:contruction_m=1` at `appendix.tex:49-51`), which suffices for the proof of Theorem `th:PE_nec_ball` (`appendix.tex:185`).
- **Formal counterexample (`Errata.lean`)**:
  - `Papers.arxiv_2607_00844.erratum_lem_construction`: for $n = 1, m = 2, T = 4$, $A = [1]$, $\zeta = [1]$, $\eta_0 = [1, 0]^\top$, $\eta_1 = [0, -1]^\top$, and $u = [[1,0], [0,1], [1,0], [0,1]]$, all hypotheses of `lem:contruction` hold yet every compatible state trajectory satisfies $\operatorname{rank}\mathcal{H}_1(x_{[0,3]}) = 1 \not< 1$.
- **Repair (`ConstructionTools.lean`, `NoiselessUEDOpen.lean`)**: `lem_construction` proves `∃ x, (u, x) ∈ restrictedBehavior A B 0 T ∧ (dataMatrix u x).rank < Fintype.card n + Fintype.card m`, which directly powers `isUniversalInput_iff_isPE_of_ball` (Theorem `th:PE_nec_ball`).

### 3. Inner QMI Set Under $\sigma_{\mathcal{D}} = 0$ (`appendix.tex:390`)

- **Source proof step (`arXiv:2607.00844v1`, `appendix.tex:390`)**: The proof of Lemma `lem:noisy_rad_lower(a)` cites an argument asserting that $\sigma_{\mathcal{D}} = 0$ implies the inner QMI set $\mathcal{Z}_{n+m}(N_{\text{in}})$ is unbounded.
- **Discrepancy**: $\mathcal{Z}_{n+m}(N_{\text{in}})$ can be empty (and therefore vacuously bounded) when $\sigma_{\mathcal{D}} = 0$, even for consistent datasets with unbounded $\Sigma_{\mathcal{D}}$. The statement of Lemma `lem:noisy_rad_lower(a)` itself remains true by a direct nullspace perturbation on `dataMatrix u x`.
- **Formal counterexample (`Errata.lean`)**:
  - `Papers.arxiv_2607_00844.erratum_noisy_rad_lower_qmi_empty`: for $n = m = 1, T = 2, \varepsilon = 1$, $u = [0, 0]$, $x = [1, 1, -1]$, $(0, 0) \in \Sigma_{\mathcal{D}}$ is consistent, `sigmaD u x = 0`, `consistentSystems 1 2 u x` is unbounded, yet `qmiSet (literalNIn 1 2 u x) = ∅`.
- **Repair (`QMITools.lean`)**: `consistentSystems_isBounded_iff_sigmaD_pos` proves the unboundedness direction directly via left-kernel perturbation of `dataMatrix u x` without invoking $\mathcal{Z}_{n+m}(N_{\text{in}})$.

### 4. Partitioned Noisy Open-Design Threshold (`ex:help`, `UED_noisy.tex:143`)

- **Source statement (`arXiv:2607.00844v1`, `UED_noisy.tex:143`)**: In Example `ex:help` ($\rho = 1$, $T = 3$, $u = [0, u_1, 0]$), it is claimed that $|u(1)| \ge 8.86\,\varepsilon$ guarantees the noisy open-design inequality (`eq:th:open_design_noisy_main`) for all $(A, B) \in \Sigma'_{\text{pk}} = \{(A, B) \mid 0 \le |A| \le |B| \le 1,\, \frac{\sqrt{2}}{2} \le |B|\}$.
- **Discrepancy**: At $(A, B) = (1, 1) \in \Sigma'_{\text{pk}}$, we have $\|d_A^{(1)}\|_1 = 2$ and $\|M_A^{(1)}\| = 1$, so the right-hand side of (`eq:th:open_design_noisy_main`) equals $2(\sqrt{6} + \sqrt{3})\varepsilon \approx 8.363\,\varepsilon > 6\,\varepsilon$, whereas $\sigma_2(M_{A,B}^{(1)} D_A^{(1)} \mathcal{H}_2(u)) = |u(1)|(\sqrt{5} - 1)/2$ is strictly smaller than $6\,\varepsilon$ at $|u(1)| = 8.86\,\varepsilon$ (matching the right-hand side at $(1, 1)$ only once $|u(1)| \ge (\sqrt{6} + \sqrt{3})(\sqrt{5} + 1)\varepsilon \approx 13.532\,\varepsilon$).
- **Formal counterexample (`Errata.lean`)**:
  - `Papers.arxiv_2607_00844.erratum_exHelp_threshold`: for every $\varepsilon > 0$, `u = [0, 8.86 ε, 0]` fails (`eq:th:open_design_noisy_main`) at `(1, 1) ∈ help0SigmaPkPrime 1`.
- **Repair (`NoisyUEDOpen.lean`)**: `exHelp_satisfies_openDesign` and `exHelp_isUniversalInput` verify sufficiency uniformly on $\Sigma'_{\text{pk}}$ for $|u_1| \ge 14\,\varepsilon$.

### 5. Exact Identification Impossibility Without Boundedness (`prop:impossible_noisy`, `UED_noisy.tex:191-194`)

- **Source statement (`arXiv:2607.00844v1`, `UED_noisy.tex:191-194`)**: Proposition `prop:impossible_noisy` states that if $\varepsilon > 0$ and $\Sigma_{\text{pk}}$ enables universal experiment design for exact identification, then $\Sigma_{\text{pk}}$ is uniformly discrete ($\delta_{\text{pk}} > 0$).
- **Discrepancy**: Without a boundedness assumption (or existence of a bounded subset with a non-isolated limit point), an unbounded prior knowledge set can enable exact identification in $T = 2$ steps via arbitrarily large input gains $B_k = 10^{k+1}$ while containing pairs $(1, 10^{k+1})$ and $(1 + \frac{1}{k+1}, 10^{k+1})$ at arbitrarily small separation ($\delta_{\text{pk}} = 0$).
- **Formal counterexample (`Errata.lean`)**:
  - `Papers.arxiv_2607_00844.erratum_propImpossibleNoisy_unbounded`: for $\Sigma_{\text{pk}} = \{(1, 10^{k+1}), (1 + \frac{1}{k+1}, 10^{k+1}) \mid k \in \mathbb{N}\}$ and $\varepsilon = 1$, $u = [1, 0]$ achieves exact identification (`EnablesUniversalDesign erratumProp7SigmaPk 1 0`) while `¬ IsUniformlyDiscrete erratumProp7SigmaPk`.
- **Repair (`NoisyUEDExact.lean`)**: `prop_impossible_noisy_of_bounded_pairs` (and `prop_impossible_noisy`) establishes the conclusion cleanly under the hypothesis that $\Sigma_{\text{pk}}$ admits a bounded subset containing distinct pairs within every positive distance (and in particular whenever $\Sigma_{\text{pk}}$ is bounded or non-isolated within bounded balls, matching the intended applications in `th:ctrl_nec_noisy_unique`).

### 6. Exact Noisy Identification Numerical Bounds (`ex:UED_noisy_unique`, `UED_noisy.tex:252, 285, 312`)

- **Source statements (`arXiv:2607.00844v1`, `UED_noisy.tex:252, 312`)**:
  1. At `UED_noisy.tex:252`, for $u_{[0,2]} = [44, 4, 0]$ and $x_{[0,3]}$ printed in `UED_noisy.tex:235-238`, the smallest singular value of the stacked data matrix is printed as $15.2387$.
  2. In the revisited example (`UED_noisy.tex:285, 312`), the right-hand side of the generalized noisy matrix condition (`eq:th:GM_noisy_generalized-1`) is bounded above by `< 3.1`, concluding that $u_{[0,2]} = [44, 4, 0]$ satisfies (`eq:th:GM_noisy_generalized-1`).
- **Discrepancy**:
  1. The smallest singular value $\sigma_3(H)$ of the stacked data matrix in `UED_noisy.tex:252` is strictly greater than $15.24$ ($\approx 15.242$, not $15.2387$). The example conclusion ($\mathcal{D}$ is $\Sigma_{\text{pk}}$-informative) still holds cleanly.
  2. In `UED_noisy.tex:312`, at $A = A(5, -5) \in \Sigma_{\text{pk}}$ and $(F, G) = (A(5, -5) - A(4, 5), 0)$ (`(f_1, f_2) = (1, -10)`), $\|d_A\|_1 = 11$, $\|M_A\| \ge 5$, $\|F\| \ge 10$, so the right-hand side of (`eq:th:GM_noisy_generalized-1`) strictly exceeds $15$ (falsifying both `< 3.1` and (`eq:th:GM_noisy_generalized-1`) for $u = [44, 4, 0]$, whose LHS equals $4$). Nevertheless, $u = [44, 4, 0]$ IS still $\Sigma_{\text{pk}}$-universal by direct application of Proposition `prop_data_best_noisy`, and scaling $u$ by $10$ (`10 • u`) satisfies (`eq:th:GM_noisy_generalized-1`) across all $(A,B) \in \Sigma_{\text{pk}}$ and nonzero $(F,G)$.
- **Formal counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2607_00844.erratum_exUEDNoisyUnique_sigma3`: proves `15.24 ≤ (dataMatrix ex5U ex5X).singularValue 2` (so `≠ 15.2387`).
  - `Papers.arxiv_2607_00844.erratum_exUEDNoisyUnique_revisited`: proves `3.1 < RHS` and `LHS = 4 < RHS` at `ex5A 5 (-5)` and `(f_1, f_2) = (1, -10)`.
- **Repair (`NoisyUEDExact.lean`)**: `exUnique_informative`, `exUnique_revisited_universal` (via Proposition `prop_data_best_noisy`), and `exUnique_revisited_scaled_satisfies_GM` / `exUnique_revisited_scaled_universal` (for $10 \cdot u$).

### 7. Orbital Example Matrix Product Entries (`eq:ex1_nonzero`, `examples.tex:110-111`)

- **Source statement (`arXiv:2607.00844v1`, `examples.tex:110-111`)**: Equation (`eq:ex1_nonzero`) prints column 1 of rows 3 and 4 of $[F \ G] M_{A,B} D_A \mathcal{H}_5(u_{[0,5]})$ as $-2\frac{\tau^3\theta}{m}f_2 + (\tau^2\theta^2 + 1)g$ (row 3) and $\frac{\tau^2}{m}f_1 - \frac{\tau^2}{m}f_2$ (row 4), which at $\tau = m = \theta = 1, f_1 = 1, f_2 = 0, g = 0$ would evaluate to $0$ and $1$.
- **Discrepancy**: Evaluating the matrix product for $\mathcal{A}(\theta), \mathcal{B}(m)$ and $u = [e_1, 0, 0, 0, 0, e_1]$ gives $\frac{\tau^2}{m}f_1 - 2\frac{\tau^3\theta}{m}f_2 + (\tau^2\theta^2 + 1)g$ in row 3, column 1 (the paper omitted $\frac{\tau^2}{m}f_1$) and $\frac{\tau^2}{m}f_2$ in row 4, column 1 (the paper printed $\frac{\tau^2}{m}f_1 - \frac{\tau^2}{m}f_2$) — so at $\tau = m = \theta = f_1 = 1, f_2 = g = 0$, the $(3,1)$ and $(4,1)$ entries are $1$ and $0$ (swapped relative to the paper text). Injectivity with respect to $(f_1, f_2, g)$ — and hence $\Sigma_{\text{pk}}$-universality of $u$ — still holds as claimed.
- **Formal counterexample (`Errata.lean`)**:
  - `Papers.arxiv_2607_00844.erratum_ex1_nonzero`: explicitly verifies `M 2 0 = 1`, `M 3 0 = 0`, `M 2 1 = 0`, `M 3 1 = 0` at $\tau = m = \theta = f_1 = 1, f_2 = g = 0$.
- **Repair (`ExamplesOrbital.lean`)**: `ex1_mul_MAB_DA_hankelH_eq` proves the exact general matrix formula for all $\tau, \theta \neq 0$ and $m, f_1, f_2, g \in \mathbb{R}$, and `ex1_isUniversalInput` establishes $\Sigma_{\text{pk}}$-universality for every $\tau > 0$.

### 8. Network Example True Parameter Membership (`examples.tex:245-252`)

- **Source statement (`arXiv:2607.00844v1`, `examples.tex:245-252`)**: Example 2 sets $\alpha_{\text{true}} = [0.01, -0.2, 0.04]$ and defines $\Sigma_{\text{pk}} = \{(I_N \otimes \mathcal{A}(\alpha), I_N \otimes \mathcal{B}(\beta)) \mid \|\alpha\|, \|\beta\| \le 0.1\}$.
- **Discrepancy**: $\|\alpha_{\text{true}}\|^2 = 0.01^2 + (-0.2)^2 + 0.04^2 = 0.0417 > 0.01 = 0.1^2$, so $(I_N \otimes \mathcal{A}(\alpha_{\text{true}}), I_N \otimes \mathcal{B}(\beta_{\text{true}})) \notin \Sigma_{\text{pk}}$.
- **Formal counterexample (`ErrataNetwork.lean`)**:
  - `Papers.arxiv_2607_00844.erratum_ex2_alpha_true_not_mem`: proves `euclidNorm ex2AlphaTrue ^ 2 = 417 / 10000`, `1 / 10 < euclidNorm ex2AlphaTrue`, and non-membership in both `ex2SingleSigmaPk` and `ex2NetworkSigmaPk N` for all `N > 0`.

### 9. Kronecker Singular-Value Indexing for $N \ge 2$ (`examples.tex:258`)

- **Source statement (`arXiv:2607.00844v1`, `examples.tex:258`)**: States that for all $i \in \mathbb{N}$, $\sigma_i(M_A^{(3)}) = \sigma_i(M_{\mathcal{A}(\alpha)}^{(3)})$ and $\sigma_i(M_{A,B}^{(3)}) = \sigma_i(M_{\mathcal{A}(\alpha), \mathcal{B}(\alpha)}^{(3)})$.
- **Discrepancy**: Because $I_N \otimes X$ repeats every singular value of $X$ with multiplicity $N$, sorting singular values in nonincreasing order gives $\sigma_i(I_N \otimes X) = \sigma_{\lfloor i/N \rfloor}(X)$ (0-indexed: `σ_0, ..., σ_{N-1}` all equal `σ_0(X)`), not $\sigma_i(X)$, whenever $N \ge 2$ (alongside the minor notation slip $\mathcal{B}(\alpha)$ for $\mathcal{B}(\beta)$).
- **Formal counterexample (`ErrataNetwork.lean`)**:
  - `Papers.arxiv_2607_00844.erratum_ex2_sigma_eq_false`: proves `(MA (ex2A 0) 3).singularValue 1 < (MA (ex2A 0) 3).singularValue 0`, so for all `N ≥ 2`, `(MA (ex2NetworkA N 0) 3).singularValue 1 = (MA (ex2A 0) 3).singularValue 0 ≠ (MA (ex2A 0) 3).singularValue 1` (and likewise for `MAB` at $N = 2$).
- **Repair (`NetworkKronecker.lean`)**: `singularValue_one_kronecker`, `singularValue_MA_ex2NetworkA`, `singularValue_MAB_ex2Network`, and `singularValue_DA_ex2NetworkA` prove the exact multiplicity-$N$ relation $\sigma_i(I_N \otimes X) = \sigma_{\lfloor i/N \rfloor}(X)$ for all $N > 0$.

### 10. Appendix Controllability Lower Bound When $k < n$ (`appendix.tex:563`, $N \ge 2$)

- **Source step (`arXiv:2607.00844v1`, `appendix.tex:563`)**: In the proof of Theorem `th:open_enabling_noisy(a)`, line `appendix.tex:563` writes $\sigma_{n+m}(M_{A,B}^{(k)}) \ge \gamma_{\text{pk}}$ even when $k < n$.
- **Discrepancy**: For $k < n$, $M_{A,B}^{(k)}$ is $(n + m) \times m(k + 1)$ and represents a truncated controllability matrix, whereas $\gamma_{\text{pk}}$ is defined via the full controllability matrix $[B \ AB \ \cdots \ A^{n-1}B]$ (`UED_noisy.tex:92`). Thus $\sigma_{n+m}(M_{A,B}^{(k)})$ can be strictly less than $\gamma_{\text{pk}}$ when $k < n$: for Example 2 at every $N \ge 2$ (including $N = 2$ and $N = 1000$, where $k = 3 < 3N = n$), $\sigma_{5N}(M_{A,B}^{(3)}) \le 0.015 < 1/53 \le \gamma_{\text{pk}}$. (Theorem `th:open_enabling_noisy(a)` itself remains valid for all $k \in [\deg(\mu_A), n]$ because by Cayley–Hamilton / minimal polynomial annihilation, every column $A^j B$ for $j \ge k$ lies in the linear span of $[B \ \cdots \ A^{k-1} B]$, giving $\sigma_n([B \ \cdots \ A^{n-1}B]) \le C(k, \|A\|)\,\sigma_{n+m}(M_{A,B}^{(k)})$.)
- **Formal counterexamples (`ErrataNetwork.lean`)**:
  - `Papers.arxiv_2607_00844.erratum_appendix_563_N2`: proves `(MAB (ex2NetworkA 2 0) (ex2NetworkB 2 0) 3).singularValue 9 ≤ 15 / 1000 < 1 / 53 ≤ gammaPk (ex2NetworkSigmaPk 2)`.
  - `Papers.arxiv_2607_00844.erratum_appendix_563_network`: proves for every `N ≥ 2` (in particular `N = 1000`) that `(MAB (ex2NetworkA N 0) (ex2NetworkB N 0) 3).singularValue (5 * N - 1) ≤ 15 / 1000 < 1 / 53 ≤ gammaPk (ex2NetworkSigmaPk N)`.
- **Repair (`NoisyUEDOpen.lean`, `ExamplesNetwork.lean`)**: `th_open_enabling_noisy_a` proves the general Cayley–Hamilton comparison between the truncated controllability matrix ($k \ge \deg(\mu_A)$) and the full $n$-step controllability matrix; `ExamplesNetwork.lean` proves `1 / 200 ≤ gammaPk (ex2NetworkSigmaPk N)` uniformly in $N > 0$ via the single-system controllability bound (`controllability_ex2Single_singularValue_ge`).

### 11. Network Example Dimensions, Subsystem $\gamma_{\text{pk}}$ Bound, and Horizon $T = 11$ Impossibility for $N \ge 2$ (`examples.tex:260-274`)

- **Source statements (`arXiv:2607.00844v1`, `examples.tex:260-274`)**: For the network of $N = 1000$ systems ($n = 3N = 3000$, $m = 2N = 2000$), `examples.tex:260-274` writes the network search inequality (`eq:ineq_random_search`) using $\sigma_8(\mathcal{H}_4(u_{[0,T-1]}))$, $d_{\text{pk}}^{(3)} = \sup_{(A,B)\in\Sigma_{\text{pk}}} \|d_A^{(3)}\|_1 / \sigma_8(D_A^{(k)})$, and $\gamma_{\text{pk}}$ from the controllability radius definition (`eq:gamma_def`), and chooses $T = 11$ against the numerical threshold (`eq:ineq_random_search-eval`) ($\sigma_8(\mathcal{H}_4(u_{[0,10]})) \ge 314.9665$).
- **Discrepancies**:
  1. **Horizon $T = 11$ impossibility for $N \ge 2$**: $\mathcal{H}_4(u_{[0,10]})$ has $4m = 8N$ rows and $T - 3 = 8$ columns; since $8 < 8N$ whenever $N \ge 2$, no input $u \in \mathbb{R}^{11 \times 2N}$ can be persistently exciting of order $4$, and `σ_{5N}(M_{A,B}^{(3)} D_A^{(3)} H_4(u)) = 0` for every length-11 input. The minimal order-4 PE horizon is $T = 8N + 3$ ($T = 8003$ for $N = 1000$).
  2. **Hankel and $D_A^{(3)}$ singular-value indices (`examples.tex:263, 265, 272`)**: For $m = 2N$, $m(k + 1) = 8N$, so (`eq:ineq_random_search`) and $d_{\text{pk}}^{(3)}$ require $\sigma_{8N}(\mathcal{H}_4(u))$ and $\sigma_{8N}(D_A^{(3)})$ rather than $\sigma_8(\mathcal{H}_4(u))$ and $\sigma_8(D_A^{(k)})$ (matching the $N = 1$ dimensions $m = 2$, $4m = 8$, $n + m = 5$).
  3. **Subsystem vs. network $\gamma_{\text{pk}}$ (`examples.tex:263, 267`, `appendix.tex:563`)**: Applying Grcar's product bound `σ_{5N}(M_{A,B}^{(3)} D_A^{(3)}) ≥ σ_{5N}(M_{A,B}^{(3)}) σ_{8N}(D_A^{(3)})` requires a lower bound on $\sigma_{5N}(M_{A,B}^{(3)}) = \sigma_5(M_{\mathcal{A}(\alpha),\mathcal{B}(\beta)}^{(3)})$ (`NetworkKronecker.lean`). By item 10, the network controllability constant $\gamma_{\text{pk}}(\Sigma_{\text{pk}}^N)$ satisfies $\gamma_{\text{pk}}(\Sigma_{\text{pk}}^N) \ge 1/53 > 15/1000 \ge \sigma_{5N}(M_{A,B}^{(3)})$ at $(0, 0)$ for all $N \ge 2$, so the `appendix.tex:563` substitution fails for the network `γ_pk`; the repaired Grcar lower bound uses the single-system controllability constant `gammaPk ex2SingleSigmaPk` (`= gammaPk (ex2NetworkSigmaPk 1)`, matching the `0.0141` quantity in `examples.tex:267`).
- **Formal counterexample (`ErrataNetwork.lean`)**:
  - `Papers.arxiv_2607_00844.erratum_ex2_network_T11_impossible`: proves for all `2 ≤ N` and all `u : Fin 11 → (Fin N × Fin 2) → ℝ` that `¬ IsPE u 4` and `(MAB (ex2NetworkA N 0) (ex2NetworkB N 0) 3 * DA (ex2NetworkA N 0) (Fin N × Fin 2) 3 * hankelH u 4).singularValue (5 * N - 1) = 0`.
- **Repair (`ExamplesNetwork.lean`)**: `ex2DPk N` uses `(DA p.1 (Fin N × Fin 2) 3).singularValue (8 * N - 1)` ($\sigma_{8N}(D_A^{(3)})$); `ex2Network_isUniversalInput_of_ineq` uses `σ_{8N}(\mathcal{H}_4(u))`, minimal PE-4 horizon $T \ge 8N + 3$, and the valid single-system floor `gammaPk ex2SingleSigmaPk`; and `ex2NetworkUniversalInput_isUniversal` / `ex2Network1000_universal_and_enables` explicitly construct a $\Sigma_{\text{pk}}$-universal input at $T = 8N + 3$ ($T = 8003$ for $N = 1000$).

### 12. Network Example Numerical Optimization Bounds (`examples.tex:267, 272`)

- **Source statement (`arXiv:2607.00844v1`, `examples.tex:267, 272`)**: Reports numerical estimates $d_{\text{pk}}^{(3)} = 128.8164$, $\mu_{\text{pk}}^{(3)} = 1.9178$, and $\gamma_{\text{pk}} = 0.0141$, giving the $T = 11$ bound $314.9665$ in (`eq:ineq_random_search-eval`).
- **Discrepancy**: Exact evaluation in $\Sigma_{\text{pk}}$ yields:
  - $d_{\text{pk}}^{(3)} > 128.8164$ (at $\alpha = [0, 0, 0.1]$) and $\mu_{\text{pk}}^{(3)} > 1.9177$ (at $\alpha = [0.0009, 0.0099, 0.0995]$) for all $N \ge 1$;
  - for $N = 1$ / single-system (`examples.tex:267`), $\gamma_{\text{pk}}(\Sigma_{\text{pk}}^1) = \gamma_{\text{pk}}(\Sigma_{\text{pk}}^{\text{single}}) \le 0.014084 < 0.0141$ (at $\alpha = [-0.0005, -0.0989, -0.0147], \beta = [0.0065, 0.0997]$), pushing the $N = 1, T = 11$ threshold strictly above $314.9665$;
  - for every network size $N \ge 2$ (and in particular the paper's $N = 1000$ in `examples.tex:229, 267`), the literal $\gamma_{\text{pk}}$ of (`eq:gamma_def`) satisfies $\gamma_{\text{pk}}(\Sigma_{\text{pk}}^N) \ge 1/53 > 0.0141$.
- **Formal counterexamples (`ErrataNetwork.lean`)**:
  - `Papers.arxiv_2607_00844.erratum_ex2_fmincon_bounds`: proves `128.8164 < ex2DPk N` (`N ≥ 1`), `gammaPk ex2SingleSigmaPk ≤ 0.014084 < 0.0141`, `gammaPk (ex2NetworkSigmaPk 1) ≤ 0.014084 < 0.0141`, `1.9177 < ex2MuPk N` (`N ≥ 1`), `314.9665 < ex2Eps * Real.sqrt 11 * (ex2DPk 1 / gammaPk (ex2NetworkSigmaPk 1)) * (ex2MuPk 1 * Real.sqrt 4 + 1 / ex2Rho)`, and for all `N ≥ 2` (in particular `N = 1000`) `1 / 53 ≤ gammaPk (ex2NetworkSigmaPk N)` and `0.0141 < gammaPk (ex2NetworkSigmaPk N)`.
- **Repair (`ExamplesNetwork.lean`)**: Proves rigorous certified analytical bounds `ex2DPk N ≤ 144`, `ex2MuPk N ≤ 3`, and `1 / 200 ≤ gammaPk ex2SingleSigmaPk ≤ gammaPk (ex2NetworkSigmaPk N)` for all $N > 0$, giving the valid certified sufficient inequality `ex2Network_isUniversalInput_of_ineq` and explicit universal input `ex2NetworkUniversalInput`.

---

### Minor Typographical Notes Handled Directly in Definitions

In addition to the 12 formally disproved items above, the following minor typographical slips in `arXiv:2607.00844v1` were normalized directly when writing the corresponding definitions:

- `appendix.tex:42`: prints $\eta_1, \ldots, \eta_n$ in the prose of Lemma `lem:contruction_m=1` immediately before $[\eta_0 \ \cdots \ \eta_n]\mathcal{H}_{n+1}(u) = 0$; formalized with full indexing $\eta_0, \ldots, \eta_n \in \mathbb{R}$.
- `UED_noisy.tex:224`: prints $a_{12}, a_{22} \in [-5, 5]$ for the matrix whose second row is $[a_{21} \ a_{22}]$; formalized with $a_{21}, a_{22} \in [-5, 5]$.
- `i-o.tex:20, 22, 53`: prints $Q \in \mathbb{R}^{m \times m(M+1)}$ and $\bar{Q} \in \mathbb{R}^{m \times mM}$; the ARX recursion `i-o.tex:9` and state-space matrix `i-o.tex:44` require row dimension $p$ ($Q \in \mathbb{R}^{p \times m(M+1)}$ and $\bar{Q} \in \mathbb{R}^{p \times mM}$), matching `InputOutput.lean`.
- `examples.tex:258`: prints $\mathcal{B}(\alpha)$ instead of $\mathcal{B}(\beta)$ in the Kronecker SVD equation.
