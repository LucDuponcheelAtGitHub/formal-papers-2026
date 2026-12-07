# Formalization of `arxiv-2603.05239`: Computing Scaled Relative Graphs of Discrete-time LTI Systems from Data

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Talitha Nauta and Richard Pates, *Computing Scaled Relative Graphs of
Discrete-time LTI Systems from Data* (`arXiv:2603.05239v2`, IEEE Control Systems Letters,
vol. 10, pp. 841–846, 2026).

All proved theorems and counterexamples hold under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry` and zero external axioms. One printed
conclusion in Theorem 3 (Part 4, when dropping $P \succeq 0$) has a minor discrepancy that is
disproved as written and proved in its repaired $\ell_2$-operator form, with all downstream results
formalized on the repaired bound (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Computing Scaled Relative Graphs of Discrete-time LTI Systems from Data*
- **Author(s)**: Talitha Nauta, Richard Pates
- **Copyright**: Copyright © 2026 Talitha Nauta, Richard Pates (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.05239 (`arXiv:2603.05239v2`); DOI: https://doi.org/10.1109/LCSYS.2026.3700680; IEEE Control Systems Letters, vol. 10, pp. 841-846, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Scope & Main Contents |
| :--- | :--- |
| `Preliminaries.lean` | Extended complex set limits (`setLimit`), sequence Hilbert spaces (`L2Seqℂ`, `TruncatedL2Seqℂ`), `maxGain`/`minGain`, `opAngle`, `linearSRG`, `srgAnnulus`, and the Circle Theorem (`closure_linearSRG_eq_iInter_annuli`, `setLimit_linearSRG_eq_iInter_annuli`). |
| `StorageKYP.lean` | `StateSpaceSystem`, `shiftOutput`, `invSystem`, `IsMinimal`, real/complex trajectories (`stateSeq`, `outputSeq`, `stateSeqℂ`, `outputSeqℂ`, reusing `Matrix.ltiOutput` via `outputSeq_eq_ltiOutput` / `outputSeqℂ_eq_ltiOutput`), decay `tendsto_stateSeqℂ_zero_of_l2`, gain LMIs (`maxGainLMI`, `minGainLMI`), and inverse-system LMI congruence. |
| `AvailableStorageKYP.lean` | Fréchet–von Neumann–Jordan quadratic-form representation (`exists_symmMatrix_eq_of_parallelogram`), complex storage `storageℂ`, finite-horizon Bounded Real Lemma (`exists_posSemidef_maxGainLMI_of_truncGain`), and infinite-horizon KYP lemmas (`exists_symm_maxGainLMI_of_l2Gain`, `exists_symm_minGainLMI_of_l2Gain`). |
| `BehavioralHankel.lean` | `blockHankelMat`, `IsPersistentlyExciting`, `observabilityBlockMat`, `IsLagUpperBound`, `systemLag` (reusing/bridging `Dynamics.hankelMatrixNat`, `Dynamics.IsPersistentlyExciting`, `Matrix.observabilityMatrixUpTo`, `Matrix.impulseToeplitz`, and `Matrix.systemLag`), extended state vectors (`extendedStateVec`, `dataXi`, `dataXiPlus`, `dataUXi`, `dataYXi`), ARX realizations (`ARXCoefficients`, `exists_arxCoefficients_of_isLagUpperBound`), and Willems' Fundamental Lemma (`rank_dataStateInput_eq`). |
| `StateSpaceOps.lean` | Bridge `linearSRG_eq_monotoneOperator_srg` to `MonotoneOperator.srg`, Definitions 1–2 (`truncL2Op`, `l2Op`), closedness, shift identities, Corollary 1 (`setLimit_linearSRG_truncL2Op`, `closure_linearSRG_l2Op`), and real–complex gain reductions. |
| `StateSpaceSRG.lean` | Theorem 1 (`iSup_maxGain_truncL2Op_eq`, `iInf_minGain_truncL2Op_eq`, `maxGain_l2Op_eq`, `minGain_l2Op_eq`, `setLimit_linearSRG_truncL2Op_eq_lmi`, `closure_linearSRG_l2Op_eq_lmi`) and `exists_stateSpaceSRG_fin_two_witness`. |
| `DataDrivenSRG.lean` | `dataMaxGainLMI`, `dataMinGainLMI`, state reconstruction, depth-`(l+1)` Willems' Fundamental Lemma, LMI equivalences, Theorem 2 (`iSup_maxGain_truncL2Op_eq_dataLMI`, `iInf_minGain_truncL2Op_eq_dataLMI`, `maxGain_l2Op_eq_dataLMI`, `minGain_l2Op_eq_dataLMI`), Section III Remarks 2–3 (`*_sub_eq_dataLMI`, `*_stateDim`), and `exists_dataDrivenSRG_witness`. |
| `Dualisation.lean` | Extended shift matrices (`extShiftA0`, `extShiftB0`, `extOutputInject`, `arxToCtilde`, `arxToDtilde`), `NoiseSet`, `ConsistentModelSet`, `primalNoiseBlock`, `dualNoiseBlock`, `PrimalQMISet`, `DualQMISet`, Scherer–Weiland block dualisation (`dualisation_posSemidef`), `consistentModelSet_subset_dualQMISet`, and `consistentModelSet_eq_dualQMISet`. |
| `RobustSRG.lean` | `robustGainLMI`, Theorem 3 (`robustMaxGain_truncL2Op_le`, `robustMinGain_truncL2Op_ge`, `robustMaxGain_l2Op_le`, repaired `robustMinGain_l2Op_ge`), Remark 2 SRG inclusions (`setLimit_linearSRG_truncL2Op_subset_robust`, `closure_linearSRG_l2Op_subset_robust`), Section V `noiseBall_mem_noiseSet`, and `counterexample_robustMinGain_trunc_indefinite`. |
| `Examples.lean` | Section V realizations (`unstableMIMOSystem`, `lowPassFilterSystem`, `highPassFilterSystem`), minimality, exact lag `2`, Schur stability (`exists_posDef_stein_*`), boundedness vs. unboundedness, and separation of `cl SRG(T)` from `lim SRG(T^τ)`. |

## Source-to-Lean Correspondence

| Paper Item | Lean Declaration(s) |
| :--- | :--- |
| Sec. I (`sections/preliminaries.tex:1-36`) | `setLimit`, `L2Seqℂ`, `TruncatedL2Seqℂ`, `maxGain`, `minGain`, `opAngle`, `linearSRG`, `srgAnnulus`, `closure_linearSRG_eq_iInter_annuli`, `setLimit_linearSRG_eq_iInter_annuli` |
| Def. 1 (`sections/results.tex:12-23`, truncated operator $\mathbf{T}^\tau$) | `truncL2Op`, `isClosed_truncL2Op` |
| Def. 2 (`sections/results.tex:25-36`, infinite-horizon operator $\mathbf{T}$) | `l2OpDomain`, `l2Op`, `isClosed_l2Op` |
| Cor. 1 (`sections/results.tex:39-49`, Circle Theorem) | `setLimit_linearSRG_truncL2Op`, `closure_linearSRG_l2Op` |
| Thm. 1 & Rem. 1 (`sections/results.tex:59-85`, state-space gain LMIs) | `iSup_maxGain_truncL2Op_eq`, `iInf_minGain_truncL2Op_eq`, `maxGain_l2Op_eq`, `minGain_l2Op_eq`, `setLimit_linearSRG_truncL2Op_eq_lmi`, `closure_linearSRG_l2Op_eq_lmi` |
| Def. 3 (`sections/results.tex:179-189`, Persistency of Excitation) | `blockHankelMat`, `IsPersistentlyExciting` |
| Def. 4 (`sections/results.tex:192-200`, System Lag) | `observabilityBlockMat`, `IsLagUpperBound`, `systemLag` |
| Sec. III, Eqs. (25)–(26) (`sections/results.tex:202-219`, $\xi_k$, $\Xi$, $\Xi_+$, $U_\Xi$, $Y_\Xi$) | `extendedStateVec`, `dataXi`, `dataXiPlus`, `dataUXi`, `dataYXi` |
| Thm. 2 (`sections/results.tex:221-238`, data-driven gain LMIs) | `iSup_maxGain_truncL2Op_eq_dataLMI`, `iInf_minGain_truncL2Op_eq_dataLMI`, `maxGain_l2Op_eq_dataLMI`, `minGain_l2Op_eq_dataLMI` |
| Rem. 2 (`sections/results.tex:245-247`, output shift $y_k - \alpha u_k$) | `setLimit_linearSRG_truncL2Op_eq_dataLMI`, `closure_linearSRG_l2Op_eq_dataLMI` |
| Rem. 3 (`sections/results.tex:249-252`, lag bound $l = n$) | `*_stateDim` |
| Sec. IV, Eqs. (33)–(36) (`sections/results.tex:259-306`, noisy ARX & extended state space) | `arxToCtilde`, `arxToDtilde`, `extShiftA0`, `extShiftB0`, `extOutputInject`, `extendedStateVec_succ_eq_extShift`, `extendedStateVec_succ_of_output_eq` |
| Sec. IV, Assumption 1 & QMI dualisation (`sections/results.tex:309-353, 397-419`) | `NoiseSet`, `ConsistentModelSet`, `primalNoiseBlock`, `dualNoiseBlock`, `PrimalQMISet`, `DualQMISet`, `dualisation_posSemidef`, `consistentModelSet_subset_dualQMISet`, `consistentModelSet_eq_dualQMISet` |
| Thm. 3 & Rem. 2 (`sections/results.tex:358-361, 245-247`, robust data-driven gain LMIs) | `robustMaxGain_truncL2Op_le`, `robustMinGain_truncL2Op_ge`, `robustMaxGain_l2Op_le`, `robustMinGain_l2Op_ge` (repaired), `counterexample_robustMinGain_trunc_indefinite` (counterexample to printed Part 4), `setLimit_linearSRG_truncL2Op_subset_robust`, `closure_linearSRG_l2Op_subset_robust` |
| Sec. V (`sections/examples.tex:9-69`, noise ball & benchmark examples) | `noiseBall_mem_noiseSet`, `unstableMIMOSystem`, `lowPassFilterSystem`, `highPassFilterSystem`, `infty_mem_setLimit_linearSRG_unstableMIMOSystem`, `infty_notMem_closure_linearSRG_l2Op_unstableMIMOSystem`, `exists_posDef_stein_*`, `maxGain_l2Op_*_lt_top` |

## Formalization Notes

- **Theorem 3, Part 4 ($\mathbf{T}^\tau$ vs. $\mathbf{T}$ when omitting $P \succeq 0$, `sections/results.tex:359`)**:
  In Theorem 3 of `arXiv:2603.05239v2` (`sections/results.tex:358-361`), after stating that
  feasibility of the robust data-driven LMI with $P = P^\top \succeq 0$ and $\tau \ge 0$ implies
  $\lim_{\tau \to \infty} \bar{\sigma}(\mathbf{T}^\tau) \le \gamma$ (for $\Lambda = -\gamma^2 I$,
  $\Psi = I$) and $\lim_{\tau \to \infty} \underline{\sigma}(\mathbf{T}^\tau) \ge \zeta$ (for
  $\Lambda = \zeta^2 I$, $\Psi = -I$), the final sentence (`sections/results.tex:359`) prints:
  > If we drop the requirement that $P \succeq 0$, we instead get that $\bar{\sigma}(\mathbf{T}) \le \gamma$
  > and $\underline{\sigma}(\mathbf{T}^\tau) \ge \zeta$.

  When the positive-semidefiniteness constraint $P \succeq 0$ is omitted (retaining $P = P^\top$),
  the quadratic storage function $V(\xi) = \xi^\top P \xi$ is no longer required to be non-negative,
  which characterizes the infinite-horizon $\ell_2$ operator $\mathbf{T}$ (`l2Op sys`) rather than
  the truncated finite-horizon operators $\mathbf{T}^\tau$ (`truncL2Op sys τ`), just as in
  Theorem 1, Theorem 2, and the proof of Theorem 3 itself. Thus the intended minimum-gain
  conclusion without $P \succeq 0$ is $\underline{\sigma}(\mathbf{T}) \ge \zeta$.
  - **Counterexample in Lean** (`Papers.arxiv_2603_05239.counterexample_robustMinGain_trunc_indefinite`
    in `Papers/arxiv_2603_05239/RobustSRG.lean`): Constructs the minimal 1-state, 1-input, 1-output
    unit-delay system `sys` given by $(A, B, C, D) = (0, 1, 1, 0)$ ($y_k = u_{k-1}$), lag bound
    $l = 1$, exact difference-operator realization `arx`, noise-free trajectory $u = (1, 0, 0, 1)$
    of length $N = 4$, symmetric noise parameters $Q = -I_3$, $S = 0$, $R = \frac{1}{32} I_1$
    ($-Q \succ 0$), $B_v = I_1$, invertible primal noise block `primalNoiseBlock u y B_v Q S R`,
    symmetric indefinite matrix $P = \mathrm{diag}(-1/2, 1/4)$, multiplier
    $\tau_{\mathrm{mult}} = 1/8 \ge 0$, and $\zeta = 1/2 > 0$. It proves that `-robustGainLMI` is
    positive semidefinite for $\Lambda = \zeta^2 I$, $\Psi = -I$, yet
    `minGain (truncL2Op sys (τ + 1)) = 0` for every $\tau \in \mathbb{N}$ (hence
    `⨅ τ, minGain (truncL2Op sys (τ + 1)) < ζ`), while `minGain (l2Op sys) = 1 ≥ ζ`.
  - **Repaired in Lean** (`Papers.arxiv_2603_05239.robustMinGain_l2Op_ge` in
    `Papers/arxiv_2603_05239/RobustSRG.lean`): Proves `(ζ : ℝ≥0∞) ≤ minGain (l2Op sys)` under the
    exact Assumption 1, invertibility, and symmetric-$P$ LMI hypotheses of Theorem 3, and
    propagates this bound to the $\ell_2$ SRG over-approximation
    `Papers.arxiv_2603_05239.closure_linearSRG_l2Op_subset_robust`.
- **Assumption 1 noise matrix dimension (`sections/results.tex:313`)**:
  Assumption 1 (`sections/results.tex:313`) writes $V \in \mathbb{R}^{m \times (N-l)}$ while
  specifying $S \in \mathbb{R}^{(N-l) \times m_v}$ and $R \in \mathbb{R}^{m_v \times m_v}$ for
  process noise $v_k \in \mathbb{R}^{m_v}$. In `Papers/arxiv_2603_05239/Dualisation.lean`,
  `NoiseSet` uses the noise dimension $m_v$ for $V \in \mathbb{R}^{m_v \times (N-l)}$ to match
  $S$, $R$, and the noisy difference-operator model in `sections/results.tex:267-274`.
- **Primal noise block symmetry in Section IV (`sections/results.tex:341`)**:
  In the definition of the primal noise block matrix preceding Theorem 3 (`sections/results.tex:341`),
  the `(2,1)` block of the symmetric inner noise matrix is printed as $S^\top B_v$ (dimensionally
  mismatched alongside the `(1,2)` block $S B_v^\top$). `Papers/arxiv_2603_05239/Dualisation.lean`
  (`primalNoiseBlock`) uses the dimensionally matching symmetric transpose
  $B_v S^\top = (S B_v^\top)^\top$.
- **Consistent model set equality vs. inclusion in Section IV (`sections/results.tex:397-419`)**:
  In the proof of Theorem 3 (`sections/results.tex:397-419`), the manuscript states the set
  equality $\Sigma = \text{DualQMISet}$ (Eq. (52) at `sections/results.tex:401-410`) without
  explicitly noting nonemptiness of $\Sigma$. In `Papers/arxiv_2603_05239/Dualisation.lean`:
  - `consistentModelSet_subset_dualQMISet` proves the forward inclusion $\Sigma \subseteq \text{DualQMISet}$
    for arbitrary rectangular $B_v \in \mathbb{R}^{m \times m_v}$ without nonemptiness;
    Theorem 3 (`RobustSRG.lean`) depends only on this inclusion.
  - `consistentModelSet_eq_dualQMISet` proves the full set equality $\Sigma = \text{DualQMISet}$
    for arbitrary rectangular $B_v \in \mathbb{R}^{m \times m_v}$ (without assuming $m_v = m$ or
    invertibility of $B_v$, via Douglas's lemma), requiring only
    `(ConsistentModelSet u y B_v Q S R).Nonempty` (guaranteed by Assumption 1 on the true
    trajectory, and mathematically required for the reverse inclusion
    $\text{DualQMISet} \subseteq \Sigma$ since otherwise `NoiseSet = ∅` with negative-definite
    invertible `primalNoiseBlock` yields $\Sigma = \emptyset \neq \text{Set.univ} = \text{DualQMISet}$).
- **State-dimension lag specialization $l = n$ (`sections/results.tex:193, 249-252`)**:
  In `Papers/arxiv_2603_05239/DataDrivenSRG.lean`, the Remark 3 specializations (`*_stateDim`,
  choosing $l = n$) include the explicit hypothesis `1 ≤ n` because Definition 4
  (`sections/results.tex:193`) defines the system lag $l$ over $\{1, 2, 3, \dots\}$ (`1 ≤ l`).
  All Corollary 1, Theorem 1, Theorem 2, Remark 2, and Theorem 3 gain/SRG results hold
  unconditionally for all `m : ℕ` without requiring `0 < m`.
- **Section V benchmark realizations (`sections/examples.tex:9-69`)**:
  In `Papers/arxiv_2603_05239/Examples.lean`, `lowPassFilterSystem` and `highPassFilterSystem` use
  the exact two-decimal rational state-space matrices displayed in Section V (`sections/examples.tex:39-67`).
  Uncompiled TikZ/PGF numerical plot trajectories in the manuscript figures are out of scope for
  algebraic proof; instead, `Examples.lean` proves exact minimality, system lag `2`, Schur
  stability via explicit discrete Lyapunov matrices, finite gain bounds (`< 100`), and
  `OnePoint.infty` membership/exclusion for all three systems.
