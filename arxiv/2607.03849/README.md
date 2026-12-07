# Stability of input-output maps and their minimal realizations in state-linear, state-affine, LPV, and linear switched systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of:

- **Paper**: *Stability of input-output maps and their minimal realizations in state-linear,
  state-affine, LPV, and linear switched systems* (`arXiv:2607.03849v1`)
- **Compiled source**: `paper_arxive.tex` (2066 lines)

## Formalization Notes

Compiled source: `paper_arxive.tex` (`arXiv:2607.03849v1`, submitted 2026-07-04, updated
2026-07-07).

1. **Missing readout offset `d` (and reversed matrix word order) in Remark 4.3 (`paper_arxive.tex:1471`)**
   - **Compiled claim**: Under the standing SAS model (`paper_arxive.tex:391-401`, where
     `y(t) = Cx(t) + d` includes an explicit constant offset `d ∈ ℝ^{n_y}`), Remark 4.3 states that
     the induced infinite-sequence map satisfies
     `H_ext(u) = Cb_{u[0]} + ∑_{k=-1}^{-∞} C A_{u[0]⋯u[-k+1]} b_{u[-k]} = lim_{t→-∞} H(u[-t]⋯u[0])`,
     omitting `+ d` and writing the product subscripts in reversed order relative to `A_w = A_{w[|w|]}⋯A_{w[1]}` (`paper_arxive.tex:330`).
   - **Counterexample**: `Papers.arxiv_2607_03849.echo_fading_d_counterexample`
     (`Papers/arxiv_2607_03849/SASStability.lean`) constructs a genuine 1D minimal GUES SAS
     (`U = Unit`, `n = 1`, `ny = 1`, `A = 0`, `b = 0`, `x₀ = 1`, `C = 1`, `d = 1`) realizing `H`
     with `IsUF H`, whose finite-horizon outputs converge to `1 ≠ 0 = ∑' k, S.C *ᵥ (wordProd S.A (pastWord u_seq k) *ᵥ S.b (u_seq k))`.
   - **Formalization**: `Papers.arxiv_2607_03849.echo_limit_b_of_isGUESWith`
     (`Papers/arxiv_2607_03849/SASStability.lean`) proves exponential decay, summability, and
     convergence of `H (pastWord u_seq (t + 1))` to
     `S.d + ∑' k, S.C *ᵥ (wordProd S.A (pastWord u_seq k) *ᵥ S.b (u_seq k))` (and
     `Papers.arxiv_2607_03849.echo_limit_of_isGUESWith` proves the shifted `H [] + ...` limit
     in terms of `S.assocSLS.B`).

2. **Nonzero initial state `x₀` in Corollary 4.4 / $\psi$-bounded SAS realizability (`paper_arxive.tex:1481, 1502-1504`)**
   - **Compiled claim**: The prose (`paper_arxive.tex:1481`) and Corollary 4.4 (`paper_arxive.tex:1502-1504`)
     state that `$H$ can be realized by a $\psi$-bounded SAS if and only if $H$ is bounded of type $\{\psi_q\}_{q=0}^{n_p}$` (Sontag, Definition 1.15), and that Corollary 4.2 remains valid when SAS is replaced by $\psi$-bounded SAS and the Hankel rank of $\Psi_H$ is replaced by the finite Hankel matrix rank from Sontag, Definition 2.7. Under the paper's standing SAS definition (`paper_arxive.tex:395-401`, which permits arbitrary `x₀ ∈ ℝⁿ`) and $\psi$-bounded definition (`paper_arxive.tex:410-422`, which does not assume `1 ∈ Span{ψ_q}`), the forward implication ("realizable by a GUES $\psi$-bounded SAS $\implies$ bounded of type $\psi$ / finite Hankel matrix rank") fails when `x₀ ≠ 0` and `1 ∉ Span{ψ_q}`.
   - **Counterexample**: `Papers.arxiv_2607_03849.psiBounded_nonzero_x0_not_boundedOfType_counterexample`
     (`Papers/arxiv_2607_03849/BoundedSAS.lean`) exhibits `U = ℝ`, `ψ = ![id, fun u ↦ u ^ 2]`, and
     a genuine minimal GUES 1D $\psi$-bounded SAS (`A = 0`, `b = 0`, `x₀ = 1`, `C = 1`, `d = 0`)
     realizing `H` (`H [] = 1`, `H (u :: w) = 0`), where `H` is UEF/UF yet
     `¬ IsBoundedOfType ψ H` and `¬ FiniteHankelMatrixRank ψ H`. (Additionally,
     `Papers.arxiv_2607_03849.minimal_bilinear_nonzero_x0_not_gues_counterexample` shows that under
     the paper's bilinear constraints `b₀ = 0, d = 0` at `paper_arxive.tex:423-424` when arbitrary
     `x₀ ≠ 0` is allowed, `H [] = 0 ∧ ∀ w, H (0 :: w) = H w`—corresponding to `x₀ = 0`—cannot be
     dropped for minimal bilinear realizations to be GUES.)
   - **Adjusted formulations**:
     - `Papers.arxiv_2607_03849.exists_gues_psiBounded_zero_x0_iff` restricts to `S.x₀ = 0`
       (matching Sontag);
     - `Papers.arxiv_2607_03849.exists_gues_psiBounded_iff` adds `(fun _ ↦ 1) ∈ Submodule.span ℝ (Set.range ψ)`;
     - `Papers.arxiv_2607_03849.minimal_psiBounded_isGUESWith` proves the second statement of
       Corollary 4.4 (every minimal $\psi$-bounded SAS realization of a UEF map `H` is GUES with the
       same rate) unconditionally, without requiring `x₀ = 0` or `1 ∈ span ψ`.

3. **Omitted finite Hankel-rank hypothesis in the converse of Corollary 4.6(C) (`paper_arxive.tex:1850-1853`)**
   - **Compiled claim**: Under the standing assumption that `H` admits an IRR (`paper_arxive.tex:1836`),
     Corollary 4.6(C) states "`$H$ is IRR-UED with the rate $\beta$ if and only if all minimal
     LPV-SSA/LSS realizations of $H$ are GUES with the rate $\beta$`". Unlike parts (A) and (B),
     part (C) omits the assumption that `Ψ_H` (`lpvAssocΨ S_sub`) has finite Hankel rank (or that
     a finite-dimensional LPV-SSA realization of `H` exists). Without finite Hankel rank, no
     LPV-SSA realization exists, so the universal quantification over minimal realizations holds
     vacuously even when `H` is not IRR-UED (in fact, not even IRR-UD).
   - **Counterexample**: `Papers.arxiv_2607_03849.irr_infinite_hankel_not_ued_counterexample`
     (`Papers/arxiv_2607_03849/LPVStability.lean`) constructs a response map `H` over
     `P = stdSimplexSet 1` with `IsIRRWith P H S_sub` where `S_sub` takes value `1` on words of
     power-of-two length and `0` otherwise, proves `¬ Module.Finite ℝ (hankelSpace (lpvAssocΨ S_sub))`,
     proves that every `S.IsMinimal P H → S.IsGUESWith P β` holds vacuously for every `β : ℝ`, and
     proves `¬ IsIRR_UED P S_sub`.
   - **Formalization**: `Papers.arxiv_2607_03849.isIRR_UEDWith_iff_minimal_isGUESWith`
     (`Papers/arxiv_2607_03849/LPVStability.lean`) establishes the full biconditional under
     `Module.Finite ℝ (hankelSpace (lpvAssocΨ S_sub))` (while
     `Papers.arxiv_2607_03849.minimal_lpv_isGUESWith_of_isIRR_UEDWith` proves the forward
     direction unconditionally without finite Hankel rank).

## Source & Attribution

- **Title**: *Stability of input-output maps and their minimal realizations in state-linear,
  state-affine, LPV, and linear switched systems*
- **Author(s)**: Mihály Petreczky, Juan-Pablo Ortega, Florian Rossmannek, Bálint Daróczy
- **Copyright**: Copyright © 2026 Mihály Petreczky, Juan-Pablo Ortega, Florian Rossmannek,
  Bálint Daróczy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.03849 (`arXiv:2607.03849v1`), arXiv math.OC (submitted
  2026-07-04, updated 2026-07-07)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  `README.md` files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Formalized Scope

All declarations live in `namespace Papers.arxiv_2607_03849` and are verified with zero `sorry`
and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Preliminaries, General SSRs, and SLS Realization Theory)**: matrix $\ell^2$ operator
  norms, reversed-order matrix word products, rank-based invertibility/left-inverse extraction,
  general state-space representations (`SSR`), state-linear systems (`SLS`), Hankel space and rank,
  Sontag-style SLS realization equivalence, minimality (`IsSpanReachable ∧ IsObservable`), unique
  isomorphism of minimal realizations, and reachability/observability matrix rank extraction
  (Theorem 2.1, Lemma 2.2).
- **Section 3 (Main Stability Theorem for SLSs)**: equivalence between GUES realizability and
  uniform decay plus finite Hankel rank (Theorem 3.1(A)), rate-preserving
  GUES of minimal SLS realizations under UED (Theorem 3.1(B)), and equivalence of UD and UED under
  finite Hankel rank (Theorem 3.1(C)).
- **Section 4.1 (State-Affine, $\psi$-Bounded, and Bilinear Systems)**: SAS-to-SLS reduction,
  UD/UED vs. UF/UEF equivalences (Lemma 4.1), GUES realizability and rate
  preservation (Corollary 4.2), infinite-horizon echo-state / fading-memory
  convergence (Remark 4.3, repaired with readout offset `S.d` and a
  compiling counterexample), generating series and finite Hankel matrix rank characterization, and
  unconditional GUES inheritance for minimal $\psi$-bounded SAS realizations (without assuming
  `1 ∈ span ψ`), together with sharp `x₀ ≠ 0` counterexamples and bilinear specializations
  (Corollary 4.4).
- **Section 4.2 (LPV-SSA and LSS Systems)**: simplex and LSS admissible scheduling sets, impulse
  response representations (`IsIRRWith`), LPV-to-SLS correspondence preserving realization, span
  reachability, observability, minimality, isomorphism, and GUES, equivalence of IRR-UD/IRR-UED
  with $\Psi_H$ UD/UED (Lemma 4.5 and Corollary 4.6),
  and the four-way equivalence (`List.TFAE`) between $\ell_\infty$-forgetting, exponential
  $\ell_\infty$-forgetting, IRR-UED, and GUES realizability, including rate preservation (Theorem 4.7).
- **Non-vacuity Witnesses**: joint 2-state non-commuting matrix witnesses exercising SLS, SAS,
  $\psi$-bounded SAS, LPV-SSA, and LSS hypotheses in `Papers/arxiv_2607_03849/Examples.lean`.

The informal open conjecture raised at the end of Remark 4.3 (`paper_arxive.tex:1474`, asking whether
all fading-memory maps on infinite sequences arise from GUES SASs) is an unproved open question
and is left outside the formal theorem inventory.

Three compiled mathematical discrepancies in `paper_arxive.tex`—the
omitted readout offset `S.d` in Remark 4.3 (`L1471`), `x₀ ≠ 0` in Corollary 4.4 ($\psi$-bounded /
bilinear SAS realizability, `L1481`, `L1502-1504`), and the omitted finite Hankel-rank hypothesis in
the converse of Corollary 4.6(C) (`L1850-1853`)—are documented with compiling genuine-carrier
counterexamples and proven adjusted formulations in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2607_03849.lean`: Root barrel re-exporting all submodules under
  `Papers.arxiv_2607_03849`.
- `Papers/arxiv_2607_03849/Preliminaries.lean`: Vector $\ell^2$ norms, matrix $\ell^2$ operator
  norm inequalities, reversed matrix word products, and rank left-inverse/basis lemmas.
- `Papers/arxiv_2607_03849/StateSpace.lean`: General SSRs, SLSs, Hankel space/rank, realization,
  minimality, isomorphism, and reachability/observability matrix extraction.
- `Papers/arxiv_2607_03849/SLSStability.lean`: `SLS.IsGUESWith`, `IsUD`, `IsUEDWith`, block
  contraction to exponential decay, and Theorem 3.1.
- `Papers/arxiv_2607_03849/StateAffine.lean`: SAS structures, shifted response family `assocΨ`,
  `sasOfSLS`, and realization/minimality/isomorphism preservation.
- `Papers/arxiv_2607_03849/SASStability.lean`: `SAS.IsGUESWith`, `IsUF`, `IsUEFWith`,
  Lemma 4.1, Corollary 4.2, infinite-horizon echo-state limit (`echo_limit_of_isGUESWith`,
  `echo_limit_b_of_isGUESWith`), and `echo_fading_d_counterexample`.
- `Papers/arxiv_2607_03849/GeneratingSeries.lean`: `SAS.IsPsiBounded`, `bilinearBasis`,
  `SAS.IsBilinear`, `evalGenSeries`, `IsBoundedOfType`, `genSeries`, `hankelSubmatrix`, and
  `FiniteHankelMatrixRank` characterization.
- `Papers/arxiv_2607_03849/BoundedSAS.lean`: Unconditional minimality and GUES preservation for
  $\psi$-bounded SASs (`SAS.IsMinimalPsiBounded.isMinimal`, `minimal_psiBounded_isGUESWith`),
  zero-`x₀` / `1 ∈ span ψ` characterizations, bilinear specializations, and `x₀ ≠ 0`
  counterexamples.
- `Papers/arxiv_2607_03849/LPVSystem.lean`: Admissible scheduling sets, `LPVSSA`, impulse
  windows, `IsIRRWith`, `lpvAssocΨ`, `lpvAssocSLS`, and `lpvOfSLS`.
- `Papers/arxiv_2607_03849/LPVRealization.lean`: LPV-to-SLS correspondence for realization,
  span-reachability, observability, minimality, isomorphism, and Hankel-rank characterization.
- `Papers/arxiv_2607_03849/LPVStability.lean`: `LPVSSA.IsGUESWith`, `IsIRR_UD`, `IsIRR_UEDWith`,
  Lemma 4.5, Corollary 4.6, and infinite-Hankel counterexample.
- `Papers/arxiv_2607_03849/LPVForgetting.lean`: Faithful `IsLInfForgetting` and
  `IsExpLInfForgettingWith`, bidirectional IRR bridges, four-way `List.TFAE`
  (`lpv_forgetting_tfae`), and rate preservation (`lpv_forgetting_rate_of_isLInfForgetting`).
- `Papers/arxiv_2607_03849/Examples.lean`: Joint non-commuting 2-state witnesses for SLS, SAS,
  $\psi$-bounded SAS, LPV-SSA, and LSS.
- `## Formalization Notes`: Source discrepancies, counterexamples, and proven repairs.
