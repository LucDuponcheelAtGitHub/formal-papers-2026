# Sporadic Gradient Tracking over Directed Graphs (`arXiv:2602.00791v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical convergence theory of **Sporadic Gradient Tracking (`Spod-GT`)** for decentralized non-convex stochastic optimization over strongly connected directed graphs.

## Formalization Notes

The notes below record mathematical discrepancies encountered while formalizing the compiled TeX source of *Sporadic Gradient Tracking over Directed Graphs: A Theoretical Perspective on Decentralized Federated Learning* (`arXiv:2602.00791v1`, `{example_paper.tex,appendix.tex}`). Each numbered item below cites the exact compiled location in `arXiv:2602.00791v1`, explains the mathematical discrepancy, points to a compiling Lean 4 counterexample instantiated on genuine `DecentralizedLoss`, `GradDiversity`, `MixingGraph`, and `SpodGTProcess` objects satisfying all standing assumptions (`Assumptions 4.1–4.5`), and identifies the amended Lean theorem.

---

### 1. Remark after `Lemma B.3` (`appendix.tex`, line 282): contraction rate formula on a uniform complete graph

- **Source location (`arXiv:2602.00791v1`)**: `appendix.tex`, line 282 (prose remark immediately following `Lemma B.3`).
- **Note**: For a fully connected graph (`D(𝒢) = K(𝒢) = 1`) with uniform weights `a_{ij} = b_{ij} = 1 / m` and stationary vectors `φ̂ = π̂ = (1 / m) 1`, the remark states that the contraction constants of `Lemma B.3` simplify to `ρ̂_A = ρ̂_B = 1 - min(p̂_{ij})^2`, and hence `ρ̂_A = ρ̂_B = 0` when `p̂_{ij} = 1`. Substituting `min(φ̂_i) = max(φ̂_i) = min(π̂_i) = max(π̂_i) = 1 / m` and `min(a_{ij}^+ p̂_{ij}) = (1 / m) min(p̂_{ij})` into the `Lemma B.3` definitions
  $$\hat{\rho}_A = 1 - \frac{\min(\hat{\phi}_i) \min(a_{ij}^+ \hat{p}_{ij})^2}{\max(\hat{\phi}_i)^2 D(\mathcal{G}) K(\mathcal{G})}, \qquad \hat{\rho}_B = 1 - \frac{\min(\hat{\pi}_i)^2 \min(b_{ij}^+ \hat{p}_{ij})^2}{\max(\hat{\pi}_i)^3 D(\mathcal{G}) K(\mathcal{G})}$$
  retains a factor of `1 / m`, giving `ρ̂_A = ρ̂_B = 1 - min(p̂_{ij})^2 / m` (equal to `1 - 1 / m > 0` for `m ≥ 2` when `p̂_{ij} = 1`).
- **Lean counterexample**: `Papers.arxiv_2602_00791.expectedContraction_uniform_zero_counterexample` (`ErrataCounterexamples.lean`) on `m = 2` (`finTwoSymmMixingGraph`, `a_{ij} = b_{ij} = 1 / 2`, `p̂_{ij} = 1`, `D = K = 1`), showing `ρ̂_A = ρ̂_B = 1 / 2 ≠ 0`.
- **Formalized statement**: `Lemma B.3` itself holds without modification as `expectedRow_contraction` (`RowContraction.lean`) and `expectedCol_contraction` (`ColContraction.lean`).

---

### 2. `Lemma B.5(iii)` (`appendix.tex`, `Eq. (32)`, lines 358–368 & proof lines 875–968): correlated noise cross-term across the 6-way gradient difference

- **Source location (`arXiv:2602.00791v1`)**: `appendix.tex`, lines 358–368 (`Lemma B.5(iii)`, `Eq. (32)`) and proof lines 875–968.
- **Note**: In `appendix.tex` lines 881–915, `‖v_i^{(k+1)} g_i^{(k+1)} - v_i^{(k)} g_i^{(k)}‖^2` is split into six differences: two stochastic-gradient noise terms `e_{k+1} = v_i^{(k+1)}(g_i^{(k+1)} - ∇F_i(x_i^{(k+1)}))` and `-e_k = -v_i^{(k)}(g_i^{(k)} - ∇F_i(x_i^{(k)}))`, plus four deterministic/sporadic terms. While `E[⟨e_{k+1}, d⟩] = 0` for `𝒢V_{k+1}`-measurable terms, the round-`k` noise `e_k` is `ℋ_k`-measurable and correlates with the subsequent iterate `x_i^{(k+1)}` (which depends on `Y^{(k)}` and thus `g^{(k)}`), so `E[⟨-e_k, v_i^{(k+1)} ∇F_i(x_i^{(k+1)})⟩]` need not vanish when `η^{(k)} > 0`; in addition, `v_i^2 = v_i` gives linear rather than quadratic `p_i` factors in the round-`(k + 1)` gradient-difference variance terms.
- **Lean counterexample**: `Papers.arxiv_2602_00791.lemmaB5_iii_verbatim_counterexample` (`ErrataCounterexamples.lean`), instantiated on `finTwoSymmMixingGraph`, `homQuadLoss`, and `homQuadDiv` (`D_i = 4`, `B_i = 2`, `σ_0 = σ_1 = 2`, `p_i = p̂_{ij} = 1`) with `η_i^{(0)} = 1 / 1000 < lrBoundVerbatim`, where the exact LHS equals `4 + 2002 / 10^6` while the verbatim RHS equals `4 + 9 / 10^6`.
- **Formalized statement**: `Papers.arxiv_2602_00791.trackingEffect_sporadicSgdDivSharp` (`TrackingBounds.lean`), using `kappa4Sharp` and `kappa5Sharp` (`Constants.lean`).

---

### 3. `Lemma B.6` (`appendix.tex`, `Eq. (33)`, lines 377–386): missing factor `m` on `1 ∇F(x̄^{(k)})` in the statement LHS

- **Source location (`arXiv:2602.00791v1`)**: `appendix.tex`, lines 377–386 (`Lemma B.6` statement, `Eq. (33)`; compare proof lines 985–1016, `Eq. (68)` at line 989, and downstream invocation at lines 1142–1145).
- **Note**: The proof of `Lemma B.6` (`appendix.tex`, lines 985–1016, `Eq. (68)`) and its invocation in `Lemma C.3` (`appendix.tex`, lines 1142–1145) bound `E[‖Λ_{π̂}^{-1} B̂^{(k)} Y^{(k)} - m 1 ∇F(x̄_{φ̂}^{(k)})‖_{π̂}^2]`, because each scaled tracker `(1 / π̂_i) y_i^{(k)}` estimates `m ȳ^{(k)} ≈ m ∇F(x̄_{φ̂}^{(k)})`. In the displayed statement `Eq. (33)` at line 381, the factor `m` before `1 ∇F(x̄_{φ̂}^{(k)})` is omitted.
- **Lean counterexample**: `Papers.arxiv_2602_00791.lemmaB6_verbatim_counterexample` (`ErrataCounterexamples.lean`), on `m = 2`, `n = 1`, `finTwoSymmMixingGraph`, `quadPairLoss`, `quadPairDiv`, `p = B = D = 1`, `p̂ = 1`, and `x₀ = fun _ ↦ (10 : ℝ) • e0Vec`, where `E[‖Λ_{π̂}^{-1} B̂^{(0)} Y^{(0)} - 1 ∇F(x̄^{(0)})‖_{π̂}^2] = 100 > 6` (verbatim RHS).
- **Formalized statement**: `Papers.arxiv_2602_00791.gradConsensus_le` (`GradConsensusBounds.lean`), restoring the factor `(m : ℝ) • globalGrad P (xBar S k ω)`.

---

### 4. `Lemma C.2` (`appendix.tex`, `Eq. (35)`, lines 423–434 & proof lines 1075–1099): omitted `m^2 ρ̂_{0,B} E[‖ȳ^{(k)}‖^2]` term and `min(π̂_i)^{-1}` scaling

- **Source location (`arXiv:2602.00791v1`)**: `appendix.tex`, lines 423–434 (`Lemma C.2` statement, `Eq. (35)`) and proof lines 1075–1099.
- **Note**: Two terms are dropped in the proof of `Lemma C.2`:
  1. Applying `Lemma B.4(ii)` (`appendix.tex`, `Eq. (29)`, line 317) to `((1 + ρ̃_B)/(2 ρ̃_B)) E[‖Λ_{π̂}^{-1} B̂^{(k)} Y^{(k)} - m 1 ȳ^{(k)}‖_{π̂}^2]` produces both `((1 + ρ̃_B)/2) E[‖Λ_{π̂}^{-1} Y^{(k)} - m 1 ȳ^{(k)}‖_{π̂}^2]` and an additional term `c_{B0} m^2 E[‖ȳ^{(k)}‖^2]` with `c_{B0} = ((1 + ρ̃_B)/(2 ρ̃_B)) ρ̂_{0,B}` whenever communication is sporadic (`0 < p̂_{ij} < 1`, so `ρ̂_{0,B} > 0`). Line 1090 omits this `m^2 E[‖ȳ^{(k)}‖^2]` term (which expands via `Lemma B.2(i)` `Eq. (25)` into `X`-consensus, global-gradient, and noise contributions).
  2. Between lines 1075 and 1083, `‖Λ_{π̂}^{-1}(Λ_v^{(k+1)} G^{(k+1)} - Λ_v^{(k)} G^{(k)})‖_{π̂}^2 = ∑_i π̂_i^{-1} ‖...‖^2` is bounded by `‖Λ_v^{(k+1)} G^{(k+1)} - Λ_v^{(k)} G^{(k)}‖^2` without the factor `1 / min_i(π̂_i) > 1` (yielding `κ_7' = 2(min(π̂_i)^{-1} + m)(1 + ρ̃_B)/(1 - ρ̃_B)` in `kappa7Sharp` rather than `κ_7 = 2(m + 1)(1 + ρ̃_B)/(1 - ρ̃_B)`), together with the repaired `Lemma B.5(iii)` constants.
- **Lean counterexample**: `Papers.arxiv_2602_00791.lemmaC2_verbatim_counterexample` (`ErrataCounterexamples.lean`), on `finTwoSymmMixingGraph`, `homQuadLoss`, and `homQuadDiv` with `p = B = D = 1`, `p̂ = 3999 / 4000 ≥ max(r̂_A, r̂_B)`, `x₀ = fun _ ↦ e0Vec`, and `η = 0` at `k = 0`, where the verbatim RHS is identically `0` while the LHS is strictly positive.
- **Formalized statement**: `Papers.arxiv_2602_00791.trackingConsensus_step` (`MainLemmas.lean`), using `psi21Sharp`, `psi22Sharp`, `gamma2Sharp`, and `omega2Sharp` (`GainScalars.lean`).

---

### 5. `Lemma C.3` (`appendix.tex`, `Eq. (37)`, lines 448–458 & proof lines 1119–1145) and downstream `Corollary 4.11` (`example_paper.tex`, `Eq. (19)`, lines 595–601): client-wise `φ̂_i η_i^{(k)}` averaging and dropped `(L̄ / 2) E[‖x̄^{(k+1)} - x̄^{(k)}‖^2]` smoothness term

- **Source location (`arXiv:2602.00791v1`)**: `appendix.tex`, lines 448–458 (`Lemma C.3` statement, `Eq. (37)`), proof lines 1119–1145 (`Eq. (75)` at line 1119), and `example_paper.tex`, lines 595–601 (`Corollary 4.11`, `Eq. (19)`).
- **Note**:
  1. Line 1142 factors `max_i(φ̂_i η_i^{(k)}) / (2 m)` in front of `E[‖Λ_{π̂}^{-1} B̂^{(k)} Y^{(k)} - m 1 ∇F(x̄^{(k)})‖_{π̂}^2]`, which multiplies the aggregated network-wide sums in `Lemma B.6`. Replacing `max_i(φ̂_i η_i^{(k)})` by client-wise products `φ̂_i η_i^{(k)}` inside the averages defining `γ_0^{(k)}` and `ω_0^{(k)}` omits client `j`'s gradient-diversity / noise error whenever `η_j^{(k)} = 0` even though client `i` (`η_i^{(k)} > 0`) receives client `j`'s tracker over the network.
  2. Line 1125 notes that `(L̄ / 2) E[‖x̄^{(k+1)} - x̄^{(k)}‖^2]` in `Eq. (75)` is bounded by `Lemma B.5(ii)` (`(L̄ / 2)(ρ̂_{0,A} E[‖X - 1 x̄‖_{φ̂}^2] + κ_3 max(η_i^{(k)})^2 E[‖Y^{(k)}‖_{π̂^{-1}}^2])`), which via `Lemma B.2(ii)` and `Lemma B.2(i)` contributes `(L̄ / 2) ρ̂_{0,A}` plus quadratic-in-`max(η)` terms to `ψ_{01}^{(k)}`, `ψ_{02}^{(k)}`, `γ_0^{(k)}`, and `ω_0^{(k)}` that are omitted in `Eq. (37)` and `Table 3`.
  3. Downstream in `Corollary 4.11` (`Eq. (19)`), because repaired `ψ'_{01}` contains the `η`-independent sporadic model-mixing term `(L̄ / 2) ρ̂_{0,A}`, dividing `(ψ'_0^T (I - Ψ')^{-1})_0 ς_0^{(0)}` by `q max(η^{(0)}) (K + 1) = Θ(√(K + 1))` under `η_i^{(0)} = Θ(1 / √(K + 1))` yields `O(ρ̂_{0,A} ς_0^{(0)} / √(K + 1)) + O(ς_0^{(0)} / (K + 1))` (preserving the `O(1 / √(K + 1))` convergence rate and zero limit, and reducing to `O(ς_0^{(0)} / (K + 1))` when `ρ̂_{0,A} = 0`). Indeed, under sporadic communication (`ρ̂_{0,A} > 0`) and heterogeneous zero-average initialization (`x̄_{φ̂}^{(0)} = x^*`, `ς_0^{(0)} > 0`), the exact `Spod-GT` trajectory exhibits an `Ω(ρ̂_{0,A} ς_0^{(0)} / √(K + 1))` Cesàro gradient norm, so no initialization-independent constants can satisfy `Eq. (19)` with only an `O(ς_0^{(0)} / (K + 1))` model-consensus denominator.
- **Lean counterexamples**:
  - `Papers.arxiv_2602_00791.lemmaC3_verbatim_counterexample` (`Prop411Counterexample.lean`), on `finTwoSymmMixingGraph`, `quadPairLoss`, `quadPairDiv`, `p = ![1, 1/10]`, `B = D = 1`, `p̂ = 1`, `x₀ = fun _ ↦ e0Vec`, and `η^{(0)} = ![1/1000, 0] < lrBoundVerbatim`, where `E[F(x̄^{(1)})] = 1 - 1/20000 + 1/80000000 > 1 - 7/40000` (verbatim RHS).
  - `Papers.arxiv_2602_00791.corollary411_modelConsensus_rate_counterexample` (`Cor411Counterexample.lean`), on `finTwoSymmMixingGraph`, `homQuadLoss`, `homQuadDiv`, `p = B = D = 1`, `p̂ = 1 - 10^{-8}` (`ρ̂_{0,A} > 0`), `η_K = c_0 / √(K + 1)`, and `x₀(R) = ![R • e0Vec, -(R • e0Vec)]`, proving `(ρ̂_{0,A} / 32) ς_0^{(0)} / √(K + 1) ≤ (1 / (K + 1)) ∑_{r=0}^K E[‖∇F(x̄^{(r)})‖^2]` for all `K ≥ 63` and giving a counterexample to initialization-independent `O(ς_0^{(0)} / (K + 1))` constants.
- **Amended statements**: `Papers.arxiv_2602_00791.lossDescent_step` (`LossDescentStep.lean`, using `gamma0Sharp`, `psi01Sharp`, `psi02Sharp`, `omega0Sharp`) and `Papers.arxiv_2602_00791.corollary_vanishing_schedule` (`VanishingSchedule.lean`).

---

### 6. `Proposition 4.9` & `Theorem 4.10` (`example_paper.tex`, lines 532–588; `appendix.tex`, `Table 2`, lines 1230–1241 & 1287–1294): entrywise `(I - Ψ)^{-1} ≤ (1 - ρ_Ψ)^{-1}` bound on a `2 × 2` matrix

- **Source location (`arXiv:2602.00791v1`)**: `example_paper.tex`, lines 532–552 (`Proposition 4.9`, `Eqs. (15)–(16)`) and lines 559–588 (`Theorem 4.10`, `Eqs. (17)–(18)`); `appendix.tex`, `Table 2` (`κ_9`), lines 1230–1241 (`Appendix G.2`), and lines 1287–1294 (`Appendix H`).
- **Note**: In `Appendix G.2` (lines 1230–1239) and `Appendix H` (line 1287), the matrix Neumann partial sums `∑_{t=0}^{N-1} Ψ^t` of the nonnegative `2 × 2` consensus gain matrix `Ψ` (`ρ_Ψ = ρ(Ψ) < 1`) are bounded entrywise by the scalar `(1 - ρ_Ψ)^{-1}`. For a `2 × 2` matrix `Ψ` with `ψ_{11}, ψ_{22} < 1` and `det(I - Ψ) = (1 - ψ_{11})(1 - ψ_{22}) - ψ_{12} ψ_{21} > 0`, the `(2, 1)` entry of `(I - Ψ)^{-1} = ∑_{t=0}^∞ Ψ^t` is `ψ_{21} / det(I - Ψ)`, which scales as `ψ_{21} / ((1 - ψ_{11})(1 - ψ_{22}))` — a product of two small spectral gaps in the denominator — whereas `(1 - ρ_Ψ)^{-1}` has only a single gap `1 - max(ψ_{11}, ψ_{22})` when `η → 0`, and `((I - Ψ)^{-1})_{2,2} = (1 - ψ_{11}) / det(I - Ψ) ≥ (1 - ψ_{22})^{-1}` can also exceed `(1 - ρ_Ψ)^{-1}` when `ψ_{11} > ψ_{22}` or when `ψ_{21} > 1 - ψ_{11}`. Consequently, under all verbatim hypotheses of `Proposition 4.8` and `Proposition 4.9`, both `(1 - ρ_Ψ)^{-1} < ((I - Ψ)^{-1})_{2,1}` and `γ_0^{(0)} - (ψ_0^{(0)})^T (I - Ψ)^{-1} γ^{(0)} < 0` can occur (making the `Eq. (40)` gradient-norm coefficient strictly negative rather than `≥ q max(η^{(0)}) > 0`). In addition, replacing `γ_0` by `γ_0'` (Item #5) propagates `min_j(φ̂_j π̂_j) / (Γ_3 max_j(φ̂_j))` in place of `π̂_i` in the `p_i`, `B_i`, and `τ̂'_B` (`rHatSharpB`) thresholds.
- **Lean counterexample**: `Papers.arxiv_2602_00791.prop49_verbatim_counterexample` (`Prop411Counterexample.lean`), on `skewAsymmMixingGraph` (`φ̂ = ![1/5, 4/5]`, `π̂ = ![4/5, 1/5]`), `quadPairLoss`, and `quadPairDiv`, verifying every verbatim hypothesis of `Proposition 4.8` and `Proposition 4.9` while proving `(1 - ρ_Ψ)^{-1} < ((I - Ψ)^{-1})_{1,0}`, `γ_0^{(0)} - (ψ_0^{(0)})^T (I - Ψ)^{-1} γ^{(0)} < 0`, and negativity of the finite-horizon `Eq. (40)` coefficient at `r = 0` for all sufficiently large horizons `k ≥ k_0`.
- **Amended statements**:
  - Exact entrywise `2 × 2` resolvent bounds: `Papers.arxiv_2602_00791.finTwo_resolvent_bounds` (`ResolventBounds.lean`), bounding `((I - Ψ')^{-1})_{0,0} ≤ 8 / (1 - ρ̃_A)`, `((I - Ψ')^{-1})_{1,1} ≤ 16 / (1 - ρ̃_B)`, `((I - Ψ')^{-1})_{1,0} ≤ 64 d_{21} / ((1 - ρ̃_A)(1 - ρ̃_B))`, and `((I - Ψ')^{-1})_{0,1} ≤ 64 κ_6 κ_3 η_{max}^2 / ((1 - ρ̃_A)(1 - ρ̃_B))` under `det(I - Ψ') ≥ (1 - ψ'_{11})(1 - ψ'_{22}) / 2`.
  - Repaired `Proposition 4.9`, `Theorem 4.10`, and `Corollary 4.11`: `lossDescent_constraints_sharp` (`LossDescentConstraints.lean`, with `lossGamma1`, `tauHatSharpB`, `rHatSharpB`, `lrBoundLossSharp`), `convergence_constantLR`, `convergence_asymptotic_limsup_constantLR`, `convergence_asymptotic_tendsto_constantLR`, `convergence_fullParticipation_constantLR` (`Convergence.lean`), and `corollary_vanishing_schedule` (`VanishingSchedule.lean`), jointly inhabited on non-degenerate asymmetric directed-graph processes (`φ̂ ≠ π̂`, heterogeneous `x₀`, non-zero SGD noise) by `asymm_prop49_and_thm410_witness` and `asymm_corollary_vanishing_witness` (`Witness.lean`).

---

### 7. Transition-matrix upper index in unfolded recursions (`appendix.tex`, `Eq. (36)` at line 439 & `Eq. (40)` at line 475)

- **Source location (`arXiv:2602.00791v1`)**: `appendix.tex`, lines 439–441 (`Eq. (36)`) and line 475 (`Eq. (40)`).
- **Note**: Line 441 defines `Ψ^{(k:k)} = Ψ^{(k)}` (1 factor) and `Ψ^{(k:r)} = I` for `k < r` (0 factors), so unrolling `ς^{(k+1)} ≤ Ψ^{(k)} ς^{(k)} + b^{(k)}` yields coefficient `I` at `r = k`, `Ψ^{(k)}` at `r = k - 1`, and `Ψ^{(k:r+1)}` (`k - r` factors `Ψ^{(k)} ⋯ Ψ^{(r+1)}`) in general — as used later in `Appendix G.2` line 1232 (`s - 1 - r` factors) and `Appendix H` line 1282 (`∑_{s=r+1}^k Ψ^{s-1-r}`). Writing `Ψ^{(k-1:r)}` in `Eq. (36)` and `Ψ^{(s-2:r)}` in `Eq. (40)` shifts the upper index by `1` (`Ψ^{(k-1:k-1)} = Ψ^{(k-1)}` instead of `Ψ^{(k)}` at `r = k - 1`), which fails when step sizes vary across rounds (`η^{(k)} ≠ η^{(k-1)}`).
- **Lean counterexample**: `Papers.arxiv_2602_00791.eq36_transition_index_counterexample` (`ErrataCounterexamples.lean`), on `lazySymmMixingGraph`, `homQuadLoss`, and `homQuadDiv` (`p = B = D = p̂ = 1`, `x₀ = fun _ ↦ e0Vec`) at `k = 1` (`ς^{(2)}`) under time-varying step sizes `η^{(0)} = ![2, 0]` and `η^{(1)} = ![M_1, 0]`, showing `ς_0^{(2)} > (Ψ^{(0:0)} ς^{(0)} + ∑_{r=0}^1 Ψ^{(0:r)} (E[‖∇F(x̄^{(r)})‖^2] γ^{(r)} + ω^{(r)}))_0` simultaneously for both verbatim `(psiMat, gammaVec, omegaVec)` and repaired `(psiMatSharp, gammaVecSharp, omegaVecSharp)`.
- **Formalized statement**: `matProdLeft Ψ (r + 1) (k + 1)` (`SystemRecursions.lean`: `consensusErrVec_explicit` and `globalF_expanded`), giving `I` at `r = k` and `Ψ^{(k)} ⋯ Ψ^{(r+1)}` for `r < k`, matching lines 1232 and 1282.

## Source & Attribution

- **Title**: *Sporadic Gradient Tracking over Directed Graphs: A Theoretical Perspective on Decentralized Federated Learning*
- **Author(s)**: Shahryar Zehtabi, Dong-Jun Han, Seyyedali Hosseinalipour, Christopher Brinton
- **Copyright**: Copyright © 2026 Shahryar Zehtabi, Dong-Jun Han, Seyyedali Hosseinalipour, Christopher Brinton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.00791 (`arXiv:2602.00791v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2602.00791v1` (`{example_paper.tex,appendix.tex}`).
- **Coverage**: All mathematical definitions, assumptions, scalar tables, intermediary lemmas, main lemmas, propositions, corollaries, and convergence theorems across Sections 3–4 and Appendices A–H are formalized inside `namespace Papers.arxiv_2602_00791`. Empirical neural-network benchmark sections (`Section 5` and `Appendix I`) contain no mathematical theorems and are outside formalization scope.
- **Statement discrepancies & repairs**: Where literal formulas in `arXiv:2602.00791v1` omit cross-terms or smoothness terms, shift unrolled transition-matrix indices, or apply a scalar spectral-radius inverse bound entrywise to a non-normal `2 × 2` gain matrix (`Lemmas B.5(iii), B.6, C.2, C.3`, `Eq. (36)`, `Proposition 4.9`, and downstream constants/rates in `Theorem 4.10` / `Corollary 4.11`), the formalization preserves the verbatim scalar definitions (`Constants.lean`, `GainScalars.lean`), supplies compiling Lean counterexamples on genuine `SpodGTProcess` instances (`ErrataCounterexamples.lean`, `Prop411Counterexample.lean`, `Cor411Counterexample.lean`), and proves the sharp amended theorems (`TrackingBounds.lean`, `GradConsensusBounds.lean`, `MainLemmas.lean`, `LossDescentStep.lean`, `SystemRecursions.lean`, `ResolventBounds.lean`, `LossDescentConstraints.lean`, `Convergence.lean`, `VanishingSchedule.lean`). See `## Formalization Notes` for details.

## Shared Mathematical Foundations

The formalization states problem structures and proofs directly on upstream `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Smooth non-convex optimization**: `EuclideanSpace ℝ (Fin n)` and `TauCeti.HasLipschitzGrad` (`PaperLib.Optimization.FirstOrder.Smoothness`), including the descent lemma for `L`-smooth objectives.
- **Directed graph mixing & Perron–Frobenius theory**: `Matrix.rowStochastic`, `Matrix.colStochastic`, `Matrix.DirectedRouting`, `Matrix.leastPosEntry`, `Matrix.minVecEntry`, `Matrix.maxVecEntry`, unique positive stationary vectors (`Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic`, `Matrix.existsUnique_rightStationaryVec_of_isIrreducible_colStochastic`), and weighted quadratic consensus contractions (`PaperLib.LinearAlgebra.Matrix.DirectedRouting`, `PaperLib.LinearAlgebra.Matrix.DirectedContraction`).
- **Nonnegative `2 × 2` small-gain & resolvent analysis**: `Matrix.perronRoot`, `Matrix.isNonsingularMMatrix_finTwo_tfae`, `Matrix.tfae_perronRoot_lt`, `Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one`, and `Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one` (`PaperLib.LinearAlgebra.Matrix.SmallGain`).
- **Filtered stochastic processes & product probability spaces**: `MeasureTheory.Measure`, conditional expectations `μ[f | m]`, `ProbabilityTheory.bernoulliMeasure`, `Measure.infinitePi`, and block σ-algebra independence (`TauCeti.Probability.Independence.{DisjointBlocks,InfinitePi}`).

## Section-to-Module Mapping

| Paper section / item (`arXiv:2602.00791v1`) | Lean 4 module | Key declarations |
|:--- |:--- |:--- |
| Sec. 3 (`Eqs. (1)–(6)`, `Alg. 1`), Sec. 4.1 (`Assumptions 4.1–4.5`), Sec. 4.2 (`Defs. 4.6–4.7`, `Eqs. (7)–(12)`) | `Defs.lean`, `ProcessProps.lean` | `DecentralizedLoss`, `GradDiversity`, `MixingGraph`, `SpodGTProcess`, `global_smooth`, `xBar`, `yBar`, `gBarV`, `consensusErrVec`, `yBar_eq_gBarV` |
| App. A.2 (`Tables 2–3`), `Lemma B.4` threshold polynomials | `Constants.lean`, `GainScalars.lean` | `rhoHatA`, `rhoHatB`, `rho0A`, `rho0B`, `rhoTildeA`, `rhoTildeB`, `kappa1`–`kappa10`, `rHatA`, `rHatB`, `rHatPrimeB`, `psiMat`, `psiMatSharp`, `gamma0`, `gamma0Sharp` |
| App. B: sporadic conditional-expectation & variance identities | `SporadicIdentities.lean` | `integral_vHat_mul_of_meas`, `integral_vHat_sub_mul_vHat_sub`, `integral_sporadicColEntry_mul`, `integral_sporadicCol_mul_norm_sq`, `integral_sporadicRow_sub_expected_norm_sq`, `integral_sporadicRow_mul_norm_sq` |
| App. B (`Lemma B.1(i)–(iii)`, `Lemma B.2(i)–(iii)`): gradient-error & descent-step bounds | `GradErrorBounds.lean`, `DescentStepBounds.lean` | `gradError_sgd`, `gradError_lipschitz`, `gradError_bernoulli`, `descentEffect_yBar`, `descentEffect_yPiInv`, `descentEffect_yConsPhi` |
| App. B (`Lemma B.3(i)–(ii)`, `Lemma B.4(i)–(ii)`): expected & sporadic matrix contraction | `RowContraction.lean`, `ColContraction.lean` | `expectedRow_contraction`, `expectedCol_contraction`, `integral_sporadicRow_sub_expected_norm_sq_le`, `sporadicRow_contraction`, `sporadicCol_contraction` |
| App. B (`Lemma B.5(i)–(iii)`): update effect on gradient tracking | `ModelStepDecomp.lean`, `ModelStepBounds.lean`, `TrackingBounds.lean` | `trackingEffect_sporadicModelDiv`, `trackingEffect_modelOneStep`, `trackingEffect_sporadicSgdDivSharp` |
| App. B (`Lemma B.6`): consensus effect on loss descent | `GradConsensusBounds.lean` | `gradConsensus_le` |
| App. C (`Lemma C.1`, `Lemma C.2`): model & GT consensus steps | `MainLemmas.lean` | `modelConsensus_step`, `trackingConsensus_step` |
| App. C (`Lemma C.3`): per-round expected loss descent | `LossDescentStep.lean` | `lossDescent_step` |
| Sec. 4.2 (`Eq. (13)`), App. C (`Eqs. (36), (38)–(40)`) | `SystemRecursions.lean` | `consensusErrVec_step`, `consensusErrVec_explicit`, `globalF_step_le`, `globalF_explicit`, `globalF_expanded` |
| Sec. 4.3 (`Prop. 4.8`), App. D (`Corollaries D.1, D.2`) | `SpectralBounds.lean` | `spectralRadius_psiMat_lt_one`, `spectralRadius_psiMatSharp_lt_one`, `nonincreasingLR_spectralRadius_lt_one`, `constantLR_constScalars` |
| App. G.2 & App. H: `2 × 2` Neumann resolvent bounds for `(I - Ψ)⁻¹` | `ResolventBounds.lean` | `sum_pow_le_inv_one_sub`, `finTwo_resolvent_bounds` |
| Sec. 4.3 (`Prop. 4.9`), App. G.2 | `LossDescentConstraints.lean` | `lossDescent_constraints_sharp` |
| Sec. 4.4 (`Theorem 4.10`), App. H | `ConvergenceCoeffs.lean`, `Convergence.lean` | `convergence_constantLR`, `convergence_asymptotic_limsup_constantLR`, `convergence_asymptotic_tendsto_constantLR`, `convergence_fullParticipation_constantLR` |
| Sec. 4.4 (`Corollary 4.11`) | `ScheduleCaps.lean`, `VanishingSchedule.lean` | `schedLrBoundSharpMin`, `schedQuadMax`, `sched_lrBound_pos_and_le`, `sched_coeffs_pos_and_le`, `corollary_vanishing_schedule` |
| Intended-domain witnesses (`Assumptions 4.1–4.5`, `φ̂ ≠ π̂`, heterogeneous `x₀`, non-zero SGD noise) | `ProductSpace.lean`, `ProcessBuilder.lean`, `ConcreteModels.lean`, `Witness.lean` | `mkInfinitePiSpodGTProcess`, `finTwoAsymmMixingGraph`, `asymm_prop49_and_thm410_witness`, `asymm_corollary_vanishing_witness` |
| Discrepancy counterexamples (see `## Formalization Notes`) | `ErrataCounterexamples.lean`, `Prop411Counterexample.lean`, `Cor411Counterexample.lean` | `expectedContraction_uniform_zero_counterexample`, `lemmaB6_verbatim_counterexample`, `lemmaB5_iii_verbatim_counterexample`, `lemmaC2_verbatim_counterexample`, `eq36_transition_index_counterexample`, `lemmaC3_verbatim_counterexample`, `prop49_verbatim_counterexample`, `corollary411_modelConsensus_rate_counterexample` |
