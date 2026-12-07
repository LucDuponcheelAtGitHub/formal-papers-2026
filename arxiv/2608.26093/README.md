# Agentic Autoresearch for Cell-Edge Power Control: Radically Redefining the Researcher's Role (`arXiv:2608.26093v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, fixed-point SINR balancing theory, and minimum-percentile cut-clamp exactness guarantee from Ahmad Khan, Akram Bin Sediq, Sara Azadegi Naeini, and Raviraj S. Adve, *Agentic Autoresearch for Cell-Edge Power Control: Radically Redefining the Researcher's Role* (`arXiv:2608.26093v1`). All declarations and proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Agentic Autoresearch for Cell-Edge Power Control: Radically Redefining the Researcher's Role*
- **Author(s)**: Ahmad Khan, Akram Bin Sediq, Sara Azadegi Naeini, Raviraj S. Adve
- **Copyright**: Copyright © 2026 Ahmad Khan, Akram Bin Sediq, Sara Azadegi Naeini, Raviraj S. Adve (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.26093 (`arXiv:2608.26093v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every analytical definition, proposition, and corollary in `arXiv:2608.26093v1` (Sections II and IV):

1. **Multi-cell downlink interference model & SLqP utility (`Section II`)**:
   - Downlink interference network with $B$ cells, $K$ users per cell, direct channel gains $|h_{k,b,b}|^2 > 0$, cross-cell gains $|h_{k,b,b'}|^2 \ge 0$, thermal noise $\sigma^2 > 0$, and per-user power cap $P_{\max} > 0$.
   - Total cell transmit power $P_{b'}(\mathbf{p}) = \sum_k p_{k,b'}$, interference-plus-noise power $\mathcal{B}_{k,b}(\mathbf{p})$, SINR $\gamma_{k,b}(\mathbf{p})$, spectral efficiency rate $r_{k,b}(\mathbf{p}) = \log_2(1 + \gamma_{k,b}(\mathbf{p}))$, percentile count $K_q = \lceil q K B \rceil$, and Sum-Least-$q$th-Percentile (SLqP) utility $f_{K_q}(\mathbf{r}(\mathbf{p})) = \sum_{i=1}^{K_q} r_i^{\uparrow}(\mathbf{p})$.
2. **Renormalized SINR balancing recursion (`Section IV`, `Proposition 1`)**:
   - Fixed-point characterization: $\mathbf{p}$ is a fixed point of $\mathbf{p} \mapsto P_{\max} \frac{\mathbf{w} \odot \mathbf{F}(\mathbf{p})}{\max(\mathbf{w} \odot \mathbf{F}(\mathbf{p}))}$ if and only if $\boldsymbol{\gamma}(\mathbf{p}) = c\,\mathbf{w}$ for some $c > 0$ with $\max_{k,b} p_{k,b} = P_{\max}$.
   - Max-min-rate optimality: for uniform target profile $\mathbf{w} \equiv \mathbf{1}$, the unique fixed point $\mathbf{p}^*(\mathbf{H})$ maximizes $\min_{k,b} \gamma_{k,b}(\mathbf{p})$, $\min_{k,b} r_{k,b}(\mathbf{p})$, and the $K_q = 1$ SLqP rate across all feasible allocations $0 \le p_{k,b} \le P_{\max}$.
   - Existence, uniqueness, and global convergence: proved unconditionally from any positive initialization $\mathbf{p}_0 > 0$ via geometric contraction of the multiplicative Hilbert projective oscillation ratio, alongside losslessness of the SINR-profile reparameterization.
3. **$K_q$-clipped anchor, cut clamp & minimum-percentile exactness (`Section IV`, `Proposition 2`)**:
   - Full-power SINR probe $\boldsymbol{\gamma}_{\mathrm{fp}} = \boldsymbol{\gamma}(P_{\max}\mathbf{1})$, $K_q$-clipped anchor profile $w_{\mathrm{clip}}[k,b] = \min(\gamma_{\mathrm{fp}}[k,b] / \mathrm{thr}_{\mathrm{fp}}, 1)$, and its reduction to $\mathbf{p}^*(\mathbf{H})$ at $K_q = 1$.
   - Cut-clamp operator $\mathbf{w} = \min(\mathbf{f}, f^{\uparrow}_{K_q})$ and proof that for $K_q = 1$, the amortized policy satisfies $\mathbf{p}_\theta(\mathbf{H}, 1) = \mathbf{p}^*(\mathbf{H})$ for every parameter value $\theta$ (with parameter-independent finite-pass iterates).

Empirical training runs, Adam optimization benchmarks, and held-out simulator timings in Sections III and V are experimental evaluations rather than mathematical theorems and are outside the scope of formalization.

## Module Structure

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II (, Eqs. `(1)`–`(2)`) | `Papers/arxiv_2608_26093/Model.lean` | `DownlinkNetwork`, `cellPower`, `interferencePlusNoise`, `sinr`, `userRate`, `percentileCount`, `slqpUtility`, `slqpUtility_one_eq_min`, `slqpUtility_mono` |
| Section IV (, Eq. `(3)`, `Proposition 1`) | `Papers/arxiv_2608_26093/Balancing.lean` | `normInterference`, `weightedInterference`, `balancingStep`, `isStandardInterference_weightedInterference`, `balancingStep_fixedPoint_iff`, `tendsto_balancingStep_iterate`, `maxMinOptimalPower`, `maxMinOptimalPower_optimal`, `lossless_sinr_reparameterization` |
| Section IV (, Eq. `(4)`, `Proposition 2`) | `Papers/arxiv_2608_26093/ClampExactness.lean` | `fullPowerSinr`, `clippedAnchorWeight`, `clippedAnchorPower`, `clippedAnchorPower_one_eq_maxMinOptimalPower`, `cutClamp`, `amortizedPowerControl`, `amortizedPowerControl_one_eq_maxMinOptimalPower`, `amortizedPowerControlSteps_one_eq`, `sampleNetworkFin2_nondegenerate_witness` |
| Root export | `Papers/arxiv_2608_26093.lean` | Re-exports `Model`, `Balancing`, and `ClampExactness` |
