# Deep-Unfolded Wideband ISAC Beamforming for DMA Under Frequency-Selective Lorentzian Model (`arXiv:2607.03389v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical system model, closed-form gradient derivations,
projected gradient ascent (PGA) updates, deep-unfolded optimization architecture, and
computational complexity bounds from Gharagezlou et al. (`arXiv:2607.03389v1`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex`
(`arXiv:2607.03389v1`).

### 1. Kronecker-Factor Kernel in Radar SNR Reformulation and Lorentzian Gradients (Eqs. (33), (17), and (21))

- **Location**: `main.tex`, lines 687–690 (Appendix A, Eq. (33)), line 728 (Appendix A, radar SNR
  gradient derivation), line 311 (Section III-A, Theorem 1, Eq. (17)), and line 347 (Section III-A,
  Theorem 2, Eq. (21)).
- **Note**: Using the cyclic property of the trace on
  $\gamma_m^{\mathsf r} = \frac{1}{N \tilde{\sigma}_m^2}
  \mathrm{tr}(\mathbf{G}_m^{\mathsf r} \mathbf{H}_m \mathbf{Q}_m \mathbf{W}_m \mathbf{W}_m^H
  \mathbf{Q}_m^H \mathbf{H}_m^H (\mathbf{G}_m^{\mathsf r})^H)$, one obtains
  $$\mathrm{tr}(\mathbf{G}_m^{\mathsf r} \mathbf{R}_m (\mathbf{G}_m^{\mathsf r})^H)
    = \mathrm{tr}\!\left(\mathbf{B}_m \mathbf{Q}_m^H \mathbf{E}_m \mathbf{Q}_m\right)
    = \sum_{n_1, n_2 = 1}^{N^{\mathsf d}} (\mathbf{B}_m)_{n_1, n_2}
      \sum_{l_1, l_2 = 1}^{N^{\mathsf e}}
      \overline{\hat{q}_{m, n_2, l_1}}\, (\mathbf{E}_m)_{(n_2, l_1), (n_1, l_2)}\,
      \hat{q}_{m, n_1, l_2}
    = \hat{\mathbf{q}}_m^H
      \left[(\mathbf{B}_m^T \otimes \mathbf{J}_{N^{\mathsf e}}) \odot \mathbf{E}_m\right]
      \hat{\mathbf{q}}_m,$$
  where $\mathbf{B}_m = \mathbf{W}_m \mathbf{W}_m^H \in \mathbb{C}^{N^{\mathsf d} \times N^{\mathsf d}}$,
  $\mathbf{E}_m = \mathbf{H}_m^H (\mathbf{G}_m^{\mathsf r})^H \mathbf{G}_m^{\mathsf r} \mathbf{H}_m \in \mathbb{C}^{N \times N}$,
  and $\mathbf{J}_{N^{\mathsf e}}$ is the $N^{\mathsf e} \times N^{\mathsf e}$ all-ones matrix.
  The preprint writes $(\mathbf{B}_m \otimes \mathbf{I}_{N^{\mathsf e}}) \odot \mathbf{E}_m$
  instead of $(\mathbf{B}_m^T \otimes \mathbf{J}_{N^{\mathsf e}}) \odot \mathbf{E}_m$ (and
  similarly writes $\mathrm{tr}(\mathbf{Q}_m^H \mathbf{B}_m \mathbf{E}_m \mathbf{Q}_m)$ on line 687,
  which is not dimensionally conformable when $N^{\mathsf e} > 1$). Replacing
  $\mathbf{J}_{N^{\mathsf e}}$ by $\mathbf{I}_{N^{\mathsf e}}$ drops cross-element terms along
  each microstrip ($l_1 \neq l_2$), and replacing $\mathbf{B}_m^T$ by $\mathbf{B}_m$ conjugates
  off-diagonal microstrip couplings when $\mathbf{B}_m$ is complex Hermitian non-symmetric.
- **Formalized Counterexamples and Repairs**:
  - `Papers.arxiv_2607_03389.radarSNR_eq28_counterexample` (`Reformulations.lean`): exhibits a
    configuration with $N^{\mathsf d} = 1$, $N^{\mathsf e} = 2$ ($N = 2$), $\mathbf{H}_m = \mathbf{I}_2$,
    $\mathbf{W}_m = [1\ 0]$, $\mathbf{g}_m^{\mathsf r} = [1, 1]^T$, $\zeta_m^{\mathsf r} = 1$,
    $\tilde{\sigma}_m^2 = 1$, and $\hat{\mathbf{q}}_m = [1, 1]^T$ where the true radar SNR
    (Eq. (10)) equals $4$, whereas $(\mathbf{B}_m \otimes \mathbf{I}_2) \odot \mathbf{E}_m$
    yields $2 \neq 4$.
  - `Papers.arxiv_2607_03389.radarSNR_eq28_complex_counterexample` (`Reformulations.lean`): exhibits
    a complex Hermitian configuration with $N^{\mathsf d} = 2$, $N^{\mathsf e} = 1$ ($N = 2$) where
    the true radar SNR equals $4$, whereas $(\mathbf{B}_m \otimes \mathbf{I}_1) \odot \mathbf{E}_m$
    yields $0 \neq 4$.
  - `Papers.arxiv_2607_03389.radarSNR_eq28_lorentzian_counterexample` and
    `Papers.arxiv_2607_03389.radarSNR_eq28_complex_lorentzian_counterexample`
    (`Reformulations.lean`): Lorentzian-feasible refinements ($F_{i,l} = f_m = f_{i,l}^{\mathsf R}
    = \kappa_{i,l} = 1$, $\hat{q}_{m,i,l} = j \in \mathcal{Q}_{m,i,l}$) of both counterexamples
    satisfying Eq. (13c).
  - `Papers.arxiv_2607_03389.gradFR_radarSNRTot_eq30_counterexample` (`LorentzianGradients.lean`):
    shows that at $(N^{\mathsf d}, N^{\mathsf e}, K, M) = (1, 2, 1, 1)$, the true gradient entry
    $(\nabla_{\mathbf{f}^{\mathsf R}} \gamma^{\mathsf r,\mathsf{tot}})_{0,0}$ equals $8$, whereas
    using $(\mathbf{B}_0 \otimes \mathbf{I}_2) \odot \mathbf{E}_0$ yields $0 \neq 8$.
  - Adjusted formulations are proved in `trace_radarCov_eq_quad`, `radarSNR_eq_quad`,
    `gradFR_radarSNRTot_eq`, and `gradKappa_radarSNRTot_eq` using
    $(\mathbf{B}_m^T \otimes \mathbf{J}_{N^{\mathsf e}}) \odot \mathbf{E}_m$.

### 2. Per-Iteration Operation Count Sum vs. Reported `Overall` Row (Table I)

- **Location**: `main.tex`, lines 528–555 (Section III-C, Table I).
- **Note**: Summing the seven task expressions in rows 1–7 of Table I (Eqs. (16), (17), (20), (21),
  (25), (26), and (27)) and multiplying by the $M$ subcarriers yields
  $$M\Big(6K(N^{\mathsf d})^2 + 8N(N^{\mathsf d})^2 + 3KNN^{\mathsf d} + 7N^2 + KN^{\mathsf d}
    + 2(N^{\mathsf d})^3 + 3KN + 3K^2N^{\mathsf d} + 6KN^2 + 2K^2N + 2K^2NN^{\mathsf d} + N\Big),$$
  whereas the `Overall` row reported at lines 548–555 has coefficients $+K^2 + 2KN + 2K^2N^{\mathsf d}$
  in place of $+3KN + 3K^2N^{\mathsf d}$ (a difference of $M(KN + K^2 N^{\mathsf d} - K^2)$).
- **Formalized Witness and Reconciliation**:
  - `Papers.arxiv_2607_03389.tableISumOfTasks_eq_overall_add_diff` (`UnfoldedPGA.lean`) proves
    the exact polynomial identity relating the task sum and the reported `Overall` formula.
  - `Papers.arxiv_2607_03389.tableI_sum_vs_overall_witness` (`UnfoldedPGA.lean`) verifies at
    $(M, K, N^{\mathsf d}, N) = (1, 2, 1, 2)$ that the sum of the seven task rows equals $178$
    while the reported `Overall` formula evaluates to $174$.
  - `Papers.arxiv_2607_03389.unfoldedPGA_ops_le_const` (`UnfoldedPGA.lean`) confirms that the
    leading-order asymptotic complexity $\mathcal{O}\big(MI(K^2 N N^{\mathsf d} + K N^2)\big)$
    stated on line 559 holds in the regime $1 \le N^{\mathsf d} \le N$ and
    $(N^{\mathsf d})^2 \le K N$ (equivalently $N^{\mathsf d} \le K N^{\mathsf e}$ when
    $N = N^{\mathsf d} N^{\mathsf e}$, covering the Section IV simulation setting
    $N^{\mathsf d} = 5$, $N^{\mathsf e} = 10$, $N = 50$, $K = 3$).

## Source & Attribution

- **Title**: *Deep-Unfolded Wideband ISAC Beamforming for DMA Under Frequency-Selective Lorentzian Model*
- **Author(s)**: Abdolrasoul Sakhaei Gharagezlou, Pouya Mobaraki, Mehdi Monemi, Nhan T. Nguyen, Mehdi Rasti, Samad Ali, Matti Latva-aho
- **Copyright**: Copyright © 2026 Abdolrasoul Sakhaei Gharagezlou, Pouya Mobaraki, Mehdi Monemi, Nhan T. Nguyen, Mehdi Rasti, Samad Ali, Matti Latva-aho (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.03389 (`arXiv:2607.03389v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every definition, algebraic reformulation, Fréchet gradient theorem (`Theorems 1–3` and
  `Appendices A–C`), PGA update and power-projection lemma (`Section III-A`), $I$-layer
  deep-unfolded PGA architecture and training loss (`Section III-B`, `Algorithm 1`), and
  computational complexity bound (`Section III-C`, `Table I`) in `main.tex`
  (`arXiv:2607.03389v1`) is formalized and proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
- Numerical simulation figures (`Section IV`, `Figs. 4–10`) report Monte Carlo experiments over
  random near-field channel realizations rather than mathematical theorems and are outside the
  deductive theorem scope.
- Two minor formula discrepancies in `arXiv:2607.03389v1` (the Kronecker kernel in Eqs. (33),
  (17), and (21), and the Table I `Overall` row coefficients) are documented with concrete Lean
  counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2607_03389/`](Papers/arxiv_2607_03389/) — Formalized Lean 4 modules for
  `arXiv:2607.03389v1`:
- [`Defs.lean`](Papers/arxiv_2607_03389/Defs.lean) — OFDM subcarrier grid, microstrip propagation (Eq. (1)),
  frequency-selective Lorentzian element responses (Eqs. (2)–(3)), near-field channels
  (Eqs. (4)–(6)), user SINR (Eq. (12)), radar SNR (Eq. (10)), and beamforming problems
  (Problems (13)–(14)).
- [`Reformulations.lean`](Papers/arxiv_2607_03389/Reformulations.lean) — Vectorized and reduced-support user SINR
  identities (Appendix A), quadratic-form radar SNR identity (Eq. (33) adjusted formulation and
  counterexamples), Lorentzian partial derivatives (Appendices A–B), and Wirtinger calculus lemmas.
- [`LorentzianGradients.lean`](Papers/arxiv_2607_03389/LorentzianGradients.lean) — Closed-form Fréchet derivatives of
  aggregate user SINR, radar SNR, and the logarithmic QoS barrier with respect to resonance
  frequencies $\mathbf{f}^{\mathsf R}$ and damping factors $\boldsymbol{\kappa}$ (`Theorem 1`,
  `Theorem 2`, `Appendices A–B`).
- [`BeamformingGradients.lean`](Papers/arxiv_2607_03389/BeamformingGradients.lean) — Closed-form Fréchet derivatives of
  aggregate user SINR, radar SNR, and the logarithmic QoS barrier with respect to the digital
  precoding matrices $\mathbf{W}_m$ (`Theorem 3`, `Appendix C`).
- [`UnfoldedPGA.lean`](Papers/arxiv_2607_03389/UnfoldedPGA.lean) — PGA ascent updates and Frobenius power projection
  (Eqs. (15), (19), (23)–(24)), $I$-layer deep-unfolded PGA network (`Algorithm 1`), unsupervised
  training loss (Eq. (30)), `Table I` operation counts and asymptotic dominance bounds
  (`Section III-C`), and joint intended-domain non-vacuity (`joint_model_nonvacuous`).
- `## Formalization Notes` — Statement discrepancies, counterexamples, and adjusted formulations.
