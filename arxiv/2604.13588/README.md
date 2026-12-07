# On the Information Velocity over a Tandem of Erasure Channels

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kai-Chun Chen and I-Hsiang Wang, *On the Information Velocity over a
Tandem of Erasure Channels* (`arXiv:2604.13588v1`), proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies observed in the compiled source of Kai-Chun Chen and
I-Hsiang Wang, *On the Information Velocity over a Tandem of Erasure Channels*
(`arXiv:2604.13588v1`). All three occur in intermediate supporting equations; none affects the main
information velocity theorems in Section III (Theorem III.1, Theorem III.2, Theorem III.3), which
hold unconditionally as stated (with the standard convention `m ≥ 1`).

---

### 1. Non-collision time-index lower bound in Section IV-A (eq. (16))

- **Compiled location**: `arXiv:2604.13588v1`, Section IV-A (`arXiv_v1/sec_achievability.tex`,
  eq. (16), line 84), defining `\mcal{A}_j` used in Proposition IV.1 (line 107) and Appendix C
  Proposition C.1.
- **Printed statement**: The non-collision condition `I_{j+1, n} < I_{j, n}` is required for all
  `n` satisfying `j l_{\mathrm{sep}}^{(k)} < n < \tau_j`.
- **Note**: For `m ≥ 2` and `j = 0`, at `n = 1` (which satisfies `0 < 1 < \tau_0` for large
  `k`), bit `1` has not yet entered the network (`I_{1, 1} = 0`), while bit `0` remains at hop `0`
  whenever the first link erases at the first channel use (`\Pr\{I_{0, 1} = 0\} = \epsilon_0`).
  Hence `\Pr(\bigcap_{j=0}^{m-1} \mcal{A}_j) \le 1 - \epsilon_0` for every `k`, so the exponential
  lower bound `1 - 2 m \exp(-c' k^{2 \delta_{\mathrm{sep}}} / (1 + \tfrac{1}{2}(1-\epsilon) c
  k^{\delta_{\mathrm{sep}} - 1/2}))` in Proposition IV.1 fails for all sufficiently large `k`.
- **Formal counterexample**: `Papers.arxiv_2604_13588.literalEventA_iInter_prob_le_one_sub`,
  `Papers.arxiv_2604_13588.eventually_not_literal_prop_colli`, and
  `Papers.arxiv_2604_13588.not_literal_prop_colli` in `HomogeneousLocal.lean` (instantiated at
  `\epsilon = 1/2`, `m = 2`, `c = 1`, `\delta_{\mathrm{sep}} = 1/4`).
- **Formalization**: Restrict the non-collision range to `(j + 1) l_{\mathrm{sep}}^{(k)} < n < \tau_j`
  (starting once bit `j + 1` enters the network; `repairedEventA` in `BitSeparation.lean`). Under
  this repaired event, deterministic zero-error decoding still holds
  (`localErrorProb_bitSepPolicy_le_compl_repairedEventA`) and Proposition IV.1 holds as stated
  (`repaired_prop_colli`).

---

### 2. Missing variance factor on the leading denominator term in Appendix C (Proposition C.1)

- **Compiled location**: `arXiv:2604.13588v1`, Appendix C (`arXiv_v1/app_achieve_het_wo_GSI.tex`,
  Proposition C.1, line 38).
- **Printed statement**:
  ```
  Pr(⋂_{j=0}^{m-1} A_j) ≥ 1 - 2 m exp(-c'' k^{2 δ_sep} /
      (1 + (c / 4) v_min max(1 / v_min - 1, 1)^2 k^{δ_sep - 1/2})),
  ```
  where `c'' = (c^2 / 50) (v_min^3 / v_max^2)`.
- **Note**: In Lemma C.3 (line 103), the denominator of the
  Azuma–Hoeffding exponent is `2 (\tau_j - j l_{\mathrm{sep}}^{(k)}) \max(1/v_{\min} - 1, 1)^2`.
  When substituting `\tau_j - j l_{\mathrm{sep}}^{(k)} \le k / v_{\min} + \tfrac{1}{4}
  l_{\mathrm{sep}}^{(k)}` and factoring out `k / v_{\min}`, the factor `\max(1/v_{\min} - 1, 1)^2`
  multiplies the entire denominator rather than only the second term. When `v_{\min} < 1/2`,
  `\max(1/v_{\min} - 1, 1)^2 > 1` and omitting it from the leading term `1` makes the printed bound
  too strong asymptotically. Specifically, on the homogeneous instance `\epsilon_i = 9/10`
  (`v_{\min} = v_{\max} = 1/10`, `\zeta = 10`, `\max(1/v_{\min} - 1, 1)^2 = 81`) with `m = 1`,
  `c = 1`, `\delta_{\mathrm{sep}} = 1/4`, the true failure probability `\Pr(I_{0, \tau_0} < k)`
  decays no faster than `\tfrac{1}{2} \exp(-k^{1/2} / 1000)` whereas the literal RHS error term is
  at most `2 \exp(-3 k^{1/2} / 2000)`, giving a counterexample to Proposition C.1 for all
  sufficiently large `k`.
- **Formal counterexample**: `Papers.arxiv_2604_13588.eventually_not_literal_prop_colli_het` and
  `Papers.arxiv_2604_13588.not_literal_prop_colli_het` in `HeterogeneousLocal.lean`.
- **Formalization**: Retain `\max(1/v_{\min} - 1, 1)^2` multiplying the full denominator, yielding
  `1 - 2 m \exp(-c'' k^{2 \delta_{\mathrm{sep}}} / (\max(1/v_{\min} - 1, 1)^2 (1 + (c/4) v_{\min}
  k^{\delta_{\mathrm{sep}} - 1/2})))`, proved uniformly in `m` for sufficiently large `k` in
  `Papers.arxiv_2604_13588.repaired_prop_colli_het`. Since `\max(1/v_{\min} - 1, 1)^2` is a
  positive constant independent of `k`, the heterogeneous local achievability proof of Theorem III.1
  is unaffected (`le_infoVelocity_local_het_poly`, `le_infoVelocity_local_het_const`).

---

### 3. Typographical `+` for `,` in the FIFO departure recurrence in Appendix D

- **Compiled location**: `arXiv:2604.13588v1`, Appendix D (`arXiv_v1/app_achieve_w_GSI.tex`,
  line 19).
- **Printed statement**: `D_{j, i} = \max\{D_{j-1, i} + D_{j, i-1}\} + S(j, i)`.
- **Note**: The `+` inside `\max\{\cdot\}` is a typographical substitution for a comma `,`
  (as confirmed by the preceding sentence on line 13 and the resulting LPP identity on line 26).
  Taking the sum literally at `(j, i) = (1, 1)` (1-indexed `(2, 2)`) yields
  `D_{0, 1} + D_{1, 0} + S(1, 1) > \max(D_{0, 1}, D_{1, 0}) + S(1, 1) = T(2, 2)` whenever every
  service time satisfies `S(j, i) ≥ 1`.
- **Formal verification**: `Papers.arxiv_2604_13588.literal_eq19_sum_gt_lpp` in
  `AchievabilityGSI.lean`.
- **Formalization**: Use `D_{j, i} = \max(D_{j-1, i}, D_{j, i-1}) + S(j, i)` (`fifoDepartureTime`), which
  satisfies `D_{m-1, k-1} = T(m, k)` (`fifoDepartureTime_eq_directedLastPassageTime`).

## Source & Attribution

- **Title**: *On the Information Velocity over a Tandem of Erasure Channels*
- **Author(s)**: Kai-Chun Chen, I-Hsiang Wang
- **Copyright**: Copyright © 2026 Kai-Chun Chen, I-Hsiang Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.13588 (`arXiv:2604.13588v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formal mathematical definition, lemma, proposition, theorem, and proof in the compiled source
of `arXiv:2604.13588v1` (`IV_BEC_wo_GSI_arXiv.tex` and its active
`\input` sections up to `\end{document}`) is formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no extra axioms or unproven assumptions:

- **Problem formulation & scaling** (Section II): tandem of independent binary erasure channels,
  local and strictly causal global state information (GSI) relay policies, block decoding error
  probability, minimum delay, information velocity (Definition II.1), constant/polynomial/linear
  message-length scaling regimes, and the standing erasure-probability assumption
  (Assumption II.2).
- **Main theorems** (Section III):
  - **Theorem III.1**: exact local-information velocity `v_m = v_{\poly{ρ}} =
    1 / ζ` over heterogeneous BEC tandems for constant (`1 ≤ m`) and sub-square-root polynomial
    (`0 < ρ < 1 / 2`) message scaling (`main_local_iv_const`, `main_local_iv_poly`,
    `main_local_iv`).
  - **Theorem III.2**: exact GSI information velocity `v^{\gsi}_m =
    v^{\gsi}_{\poly{ρ}} = 1 - ε` across constant (`1 ≤ m`) and sub-linear polynomial
    (`0 < ρ < 1`) regimes, plus the LPP lower bound `(1 - ε) / (1 + 2 √(α ε) + α)` for linear
    scaling (`α > 0`) over homogeneous BEC tandems (`gsi_iv_const_and_poly`, `gsi_iv_linear`,
    `gsi_iv`).
  - **Theorem III.3**: complete converse inequality chain across
    local and GSI policies and all message-length scaling regimes (`converse_hetero_gsi`).
  - **Sub-square-root GSI comparison**: equality of optimal local and GSI information velocities
    for constant and `0 < ρ < 1 / 2` scaling over homogeneous BEC tandems (`gsi_no_gain_sub_sqrt`).
- **Achievability proofs** (Section IV, Appendices A, C, and D): single-bit
  forward-the-last-received scheme, pipelined bit-separation local scheme, coupled wave-front
  martingale concentration via maximal Azuma–Hoeffding, homogeneous and heterogeneous non-collision
  bounds (Lemma A.1, Proposition IV.1, Lemma C.2, Lemma C.3, Proposition C.1), strictly causal FIFO
  queue relay policy with GSI, exact i.i.d. shifted-geometric service-time coupling to directed
  last-passage percolation, and the full upper-tail large-deviation theorem for shifted-geometric
  LPP (Proposition D.1) proved from first principles in
  `PaperLib.Probability.SpinGlassConformalKPZ.{GeometricBurke,GeometricLPP}`.
- **Converse proofs** (Appendix B): one-hop one-time-step mutual-information contraction
  (Lemma B.1), recursive upper bound `g(i, n)` and geometric-sum CDF
  identity (Lemma B.2), Fano binary-entropy bound, and error-probability
  convergence `P_e → 1 / 2`.
- **Non-theorem content not formalized**: Section V (`sec_numerical.tex`) contains numerical
  comparison plots (Figure 2, `Sec2_figure.pdf`) comparing the analytical curves of prior schemes
  against the converse bound and contains no theorems or proofs.

Three minor statement discrepancies in the supporting sections of `arXiv:2604.13588v1` were
identified during formalization; each is documented with a compiling counterexample and sharp
repair in `## Formalization Notes`. None affects the main theorems in Section III.

## Module Map

All paper declarations live inside `namespace Papers.arxiv_2604_13588` and are re-exported by
[`Papers/arxiv-2604.13588.lean`](Papers/arxiv_2604_13588/):

| Module | Contents | Source correspondence |
|:--- |:--- |:--- |
| `Formulation.lean` | BEC alphabet, tandem product measure, bit representation, local and GSI relay policies, block error probability, `minDelay` monotonicity | Section II (`sec_formulation.tex`) |
| `Scaling.lean` | Block-repetition feasibility, `k ≤ minDelay`, `infoVelocity`, constant/polynomial/linear regimes, `AssumptionErasureProb` | Section II (`sec_formulation.tex`, Definition II.1, Assumption II.2) |
| `ConverseStep.lean` | Base-2 Shannon/conditional entropy and mutual information, one-hop one-time-step contraction | Appendix B (`sec_converse.tex`, Lemma B.1) |
| `Converse.lean` | Recursive upper bound `g(i, n)`, geometric-sum CDF identity, Fano lower bound, `P_e → 1 / 2`, converse chain | Appendix B (`sec_converse.tex`, Lemma B.2), Section III (Theorem III.3) |
| `BitSeparation.lean` | `lastSomeFin`, `bitSepPolicy`, physical and coupled wave-front processes, `repairedEventA`/`literalEventA`, wave-front martingale & maximal Azuma–Hoeffding | Section IV-A (`sec_achievability.tex`), Appendices A & C |
| `HomogeneousLocal.lean` | `singleBitForwardPolicy`, `sepLen`, `homTau`, `homKappa`, `homEscapeEvent_prob_le`, `repaired_prop_colli`, homogeneous local achievability, `not_literal_prop_colli` | Section IV-A (Proposition IV.1), Appendix A (Lemma A.1) |
| `HeterogeneousLocal.lean` | `hetVMax`/`hetVMin`, `hetMeanTime`, `hetTau`, `hetKappa_sep_gt`, `hetEscapeEvent_prob_le`, `repaired_prop_colli_het`, heterogeneous local achievability, `not_literal_prop_colli_het` | Appendix C (Proposition C.1, Lemma C.2, Lemma C.3) |
| `AchievabilityGSI.lean` | `gsiControlPolicy`, deterministic FIFO queue simulation, `splitFirstTrue` measure-preserving i.i.d. geometric coupling to directed LPP, GSI achievability bounds, `literal_eq19_sum_gt_lpp` | Section IV-B, Appendix D |
| `MainResults.lean` | `main_local_iv`, `gsi_iv`, `gsi_no_gain_sub_sqrt`, `converse_hetero_gsi`, and intended-domain joint non-vacuity witnesses | Section III (`sec_results.tex`, Theorem III.1, Theorem III.2, Theorem III.3) |

Reusable shifted-geometric directed last-passage percolation theory (Burke's involution, Cramér
upper-tail exponential bound, and Fekete subadditive upper-tail large-deviation rate existence and
positivity for Proposition D.1) is proved under standard Lean axioms in
`PaperLib.Probability.SpinGlassConformalKPZ.GeometricBurke` and
`PaperLib.Probability.SpinGlassConformalKPZ.GeometricLPP`.

## Verification

Built and checked against Lean `v4.36.0` with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2604_13588'
```
