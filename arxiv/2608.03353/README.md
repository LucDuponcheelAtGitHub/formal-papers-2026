# A Direct Route to Markov Chain Convergence via Asymptotic Equivalence with the Target

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Patrick Forré's paper *A Direct Route to Markov Chain Convergence via Asymptotic Equivalence with the Target* (`arXiv:2608.03353v2`).

## Formalization Notes

- **Title**: *A Direct Route to Markov Chain Convergence via Asymptotic Equivalence with the Target*
- **Author**: Patrick Forré
- **Source**: https://arxiv.org/abs/2608.03353 (`arXiv:2608.03353v2`, compiled file `mcc-arxiv-v2.tex`)

All numbered definitions, lemmas, propositions, theorems, and corollaries in `arXiv:2608.03353v2` hold as stated under the paper's standing assumptions and are formalized under standard Lean axioms. One parenthetical observation in an explanatory remark requires a minor qualification:

### 1. Remark 103 (`\label{rem:temperingsingularscope}`, `mcc-arxiv-v2.tex`, lines 5135–5146)

- **Source passage**: In Subsection 7.2 (*Parallel tempering*), Remark 103 (`\label{rem:temperingsingularscope}`, *Where $\omega > 0$ is used*) notes that Lemma 100 requires $\omega > 0$, adding parenthetically: *"with $\omega = 0$ the kernel is the product $R$ of $K$ kernels of the shape `(M)`, which is itself of the shape `(M)` with an atom at the starting point, and Theorem `\ref{thm:mh}` then applies directly."*
- **Qualification**: When $K \ge 2$, the single-replica reference measure $\lambda_0$ is singleton-free, and at least one within-chain kernel $R_k(\,\cdot \mid y) = \kappa_k(\,\cdot \mid y)\,\pi_k + (1 - \theta_k(y))\,\delta_y$ has moving probability $0 < \theta_k(y) < 1$, expanding the $K$-fold product
  \[
    R_x = \bigotimes_{k=1}^{K} \bigl(\kappa_k(\,\cdot \mid x_k)\,\pi_k + (1 - \theta_k(x_k))\,\delta_{x_k}\bigr)
  \]
  produces mixed lower-dimensional coordinate-slice terms (such as $\kappa_1(\,\cdot \mid x_1)\,\pi_1 \otimes (1 - \theta_2(x_2))\,\delta_{x_2}$ when $K = 2$). Such cross terms assign positive probability to $\pi$-null measurable sets that do not contain the starting configuration $x$, so $R$ does not have the pure density-plus-single-atom form `(M)` (`HasAtomPlusDensity`).
- **Counterexample in Lean**: `Papers.arxiv_2608_03353.not_hasAtomPlusDensity_parallelUpdateKernel_unitInterval` (`Papers/arxiv_2608_03353/ParallelTempering.lean`) constructs the two-replica chain on $([0, 1]^2, \lambda_0^{\otimes 2})$ with uniform Lebesgue reference measure $\lambda_0$ on $[0, 1]$, unit densities $p_1 = p_2 \equiv 1$, swap set $\mathcal{S} = \{\{0, 1\}\}$, and identical within-chain kernels $R_k(\,\cdot \mid y) = \tfrac{1}{2}\lambda_0 + \tfrac{1}{2}\delta_y$ (`halfResetKernel`). Every standing assumption of Subsection 7.2 holds ($\lambda_0$ is $\sigma$-finite and singleton-free, each $R_k$ is a $\pi_k$-invariant Markov kernel satisfying `(M)` with $\theta^- = \tfrac{1}{2} > 0$), yet at $\omega = 0$ the product kernel $T = R = R_0 \otimes R_1$ assigns mass $\tfrac{1}{4}$ from $x_0 = (0, 0)$ to the $\pi$-null slice $([0, 1] \setminus \{0\}) \times \{0\} \not\ni x_0$, giving a counterexample to `HasAtomPlusDensity`.
- **Resolution in Lean**:
  1. The main mathematical point of Remark 103 — that $\omega > 0$ is genuinely needed in Lemma 100 — holds whenever the within-chain kernels have strictly positive densities ($\theta_k \equiv 1$, i.e., shape `(D)`), formalized in `Papers.arxiv_2608_03353.parallelTempering_zero_weight_hasPositiveDensity` (`Papers/arxiv_2608_03353/ParallelTempering.lean`).
  2. For general within-chain kernels of shape `(M)` with $\theta^- > 0$, total-variation convergence and uniqueness at $\omega = 0$ require no appeal to Theorem 75: Corollary 101 already allows $\omega \in [0, 1)$, formalized in `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_parallelTempering_of_atomPlusDensity` (`Papers/arxiv_2608_03353/ParallelTempering.lean`).

## Source & Attribution

- **Title**: *A Direct Route to Markov Chain Convergence via Asymptotic Equivalence with the Target*
- **Author(s)**: Patrick Forré
- **Copyright**: Copyright © 2026 Patrick Forré (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.03353 (`arXiv:2608.03353v2`, compiled file `mcc-arxiv-v2.tex`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, assumptions, properties, lemmas, propositions, theorems, corollaries, examples, and mathematical remarks in `arXiv:2608.03353v2` (`mcc-arxiv-v2.tex`, Sections 1–9) are formalized inside `namespace Papers.arxiv_2608_03353` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). No external megatheorems and no unproved conjecture hypotheses are used. Subsections 9.2–9.3 (*Two directions not pursued* and *What is lost relative to the general theory*) are purely expository discussions of related literature and state no mathematical claims.

All numbered theorems, propositions, lemmas, and corollaries hold as stated in `arXiv:2608.03353v2`. One parenthetical sentence in Remark 103 concerning the `ω = 0` product of atom-plus-density kernels is qualified with a concrete `[0, 1]^2` counterexample and resolution in `## Formalization Notes`.

## Main Results Dictionary

| Source item (`mcc-arxiv-v2.tex`) | Mathematical statement | Primary Lean declaration(s) |
|:--- |:--- |:--- |
| **Theorem A** & **Theorem 58** | Under `(A)` and `(J)` (automatic when `𝓑_𝓧` is countably generated, Proposition 55), total-variation convergence `(T^n ∘ μ) → π` for all `μ` and uniqueness of `π` hold iff `sing(T^n_x \| π) → 0` for all `x` and `sing(π \| T^n_x) → 0` for `π`-a.e. `x` | `tendsto_supTVDist_and_unique_iff_asymptotic_equivalence`, `tendsto_supTVDist_and_unique_iff_asymptotic_equivalence_of_countablyGenerated`, `tfae_asymptotic_equivalence` |
| **Theorem 18** | Density-free convergence and uniqueness under uniform overlap `(U)` and regularisation `(R)` on an arbitrary measurable space | `tendsto_supTVDist_and_unique_of_UR` |
| **Proposition 26** & **Corollary 28** | Six equivalent descriptions of `sing(α \| β)`, exact total-variation splitting, and necessity of vanishing of both singular masses | `singularMass_eq_singPart_real_univ`, `singularMass_eq_sSup_null`, `singularMass_eq_sInf_supTVDist_prob`, `supTVDist_eq_singularMass_add_posPart`, `tendsto_singularMass_of_tendsto_supTVDist` |
| **Theorem 41** | Total-variation convergence and uniqueness under eventual minorant transition density `(P)` and asymptotic absolute continuity `(S)` | `tendsto_supTVDist_and_unique_of_PS` |
| **Proposition 55** & **Proposition 57** | Countable generation `(C)` implies `(J)` via Andersen–Jessen partition martingales; under `(J)`, `(L)` is equivalent to `(P)` | `hasJointLebesgueDensity_of_countablyGenerated`, `hasAsymptoticDomination_iff_hasMinorantDensity_of_hasJointLebesgueDensity` |
| **Theorem B**, **Theorem 68**, & **Corollary 69** | Convergence and uniqueness under a strictly positive (or `π`-a.e. positive) transition density `(D)`, directly and with respect to a `σ`-finite reference measure `λ` | `tendsto_supTVDist_and_unique_of_hasPositiveDensity`, `tendsto_supTVDist_and_unique_of_hasAEPositiveDensity`, `tendsto_supTVDist_and_unique_of_pos_refDensity`, `tendsto_supTVDist_and_unique_of_refDensity_on_support` |
| **Theorem 75** & **Corollary 76** | Convergence and uniqueness under a positive transition density plus a starting-point atom `(M)` | `tendsto_supTVDist_and_unique_of_hasAtomPlusDensity`, `tendsto_supTVDist_and_unique_of_atomRefDensity` |
| **Theorem C** & **Corollary 78** | Reversibility, uniqueness, and total-variation convergence of the Metropolis–Hastings algorithm (`ProbabilityTheory.mhKernel`) | `tendsto_supTVDist_and_unique_mhKernel`, `tendsto_supTVDist_and_unique_mhKernel_of_forall_pos`, `tendsto_supTVDist_and_unique_mhKernel_of_symm` |
| **Theorem D**, **Theorem 85**, & **Corollary 89** | Convergence and uniqueness under an eventually positive transition density after `n(x)` steps `(E)` | `tendsto_supTVDist_and_unique_of_hasEventualPositiveDensity`, `tendsto_supTVDist_and_unique_of_eventual_refDensity`, `tendsto_supTVDist_and_unique_of_eventual_pos_refDensity` |
| **Theorem E**, **Lemma 94**, & **Corollary 96** | Persistent singularity (`¬(D)`, `¬(M)`, `¬(E)`) on atomless products (`d ≥ 2`), coupon-collector singular-mass decay, uniqueness, and convergence of random-scan Gibbs | `not_hasEventualPositiveDensity_gibbsRandScanKernel`, `singularMass_gibbsRandScanKernel_pow_comp_le`, `tendsto_supTVDist_and_unique_gibbsRandScanKernel`, `tendsto_supTVDist_and_unique_gibbsWeightedKernel` |
| **Lemmas 99–100** & **Corollary 101** | Reversibility of replica swaps, persistent singularity for `ω ∈ (0, 1)`, and convergence of parallel tempering and convex perturbations of parallel updates | `parallelTemperingKernel_invariant`, `parallelTempering_singular`, `tendsto_supTVDist_and_unique_parallelTempering_of_atomPlusDensity`, `tendsto_supTVDist_and_unique_familyPerturbedProductKernel` |
| **Corollary F**, **Proposition 110**, **Corollary 113**, & **Proposition 115** | Ergodicity of the stationary canonical Markov chain, almost-sure and `L^r` strong laws of large numbers, and direct `L²`/in-probability weak laws across `(P) + (S)`, `(J) + (L) + (S)`, and all five applied regimes | `ergodic_shift_markovChainLaw_of_PS`, `ae_tendsto_cesaro_markovChainLaw_of_PS`, `tendsto_sq_integral_cesaro_markovChainLaw_of_PS`, `ae_tendsto_cesaro_mhKernel`, `ae_tendsto_cesaro_gibbsRandScanKernel`, `ae_tendsto_cesaro_parallelTempering_of_atomPlusDensity` |
| **Remark 118** & **Remark 87** | Full implication hierarchy among `(D)`, `(M)`, `(E)`, `(P)`, `(S)`, `(L)` with strict continuous/discrete separations `(M) ⇏ (E)` and `(E) ⇏ (M)`, and finite-state equivalence `(E) ↔ IsIrreducible ∧ IsAperiodic` | `hypothesis_hierarchy_summary`, `gaussRWMHKernel_separation`, `derangementFin3Kernel_separation`, `hasEventualPositiveDensity_iff_isIrreducible_and_isAperiodic_of_finite` |

## Module Structure

All declarations live under `Papers/arxiv_2608_03353/` and are re-exported by `Papers/arxiv_2608_03353.lean`:

- **`SettingAndOverlap.lean`** (Sections 2 & 3.1–3.5): Markov kernel action on signed measures (`kernelSignedAction`), eventwise supremum total variation (`supTVDist`), uniform overlap `(U)` and regularisation `(R)`, density-free convergence (`tendsto_supTVDist_and_unique_of_UR`), quantitative positivity, uniform overlap from minorants, and the no-rate chain (`noRateKernel`) on `ℕ+`.
- **`LebesgueSingMass.lean`** (Section 3.6, Lemma 37, & Corollary 82): Lebesgue decomposition (`acPart`, `singPart`), variational singular mass (`singularMass`) and its six characterizations, exact total-variation splitting, monotonicity under Markov composition, self-improvement of `MeasureTheory.MutuallyAbsolutelyContinuous`, `acDensity`, and density truncation.
- **`ConvergenceCriterion.lean`** (Sections 3.7–3.9): eventual minorant transition density `(P)`, asymptotic absolute continuity `(S)`, equivalence `(S) ↔ (R)` and Le Cam contiguity (`MeasureTheory.IsContiguous`), convergence under `(P) + (S)`, geometric decay from a uniform minorant, and the two separation examples (`uniformFin2` and `escapeNullKernel`).
- **`AsymptoticEquivalence.lean`** (Sections 3.10–3.11 & Theorem A): joint Lebesgue density `(J)`, countable generation `(C) ⇒ (J)` via the Andersen–Jessen partition martingale, equivalence `(L) ↔ (P)` under `(J)`, and the necessary-and-sufficient asymptotic equivalence theorem (`tfae_asymptotic_equivalence`).
- **`PositiveDensity.lean`** (Section 4 & Theorem B): assumption `(D)` (`HasPositiveDensity`) and its `π`-a.e. variant (`HasAEPositiveDensity`), reference-measure convergence (`ProbabilityTheory.proposalDensityKernel`), Doeblin geometric rate, and convergence of `noRateKernel`.
- **`AtomDensityMH.lean`** (Sections 5.1–5.3): assumption `(M)` (`HasAtomPlusDensity`), symmetry-to-reversibility without presupposing invariance, holding-probability singular-mass bound, and reference-measure / detailed-balance formulations (`atomRefKernel`).
- **`MetropolisHastings.lean`** (Section 5.4 & Theorem C): `ProbabilityTheory.mhKernel` and `ProbabilityTheory.mhAcceptProb`, reversibility, total-variation convergence under general, everywhere-positive, and symmetric proposals, the punctured-Gaussian sharpness counterexample on `ℝ` (`puncturedProposal_sharpness`), and the jump chain (`jumpKernel`).
- **`EventualDensity.lean`** (Section 6 & Theorem D): assumption `(E)` (`HasEventualPositiveDensity`), equivalence with `∀ x, ∃ n ≥ 1, (T ^ n) x ~ π` under `(J)`, Chapman–Kolmogorov density recursion (`ckDensity`, `ckRefDensity`), reference-measure convergence, and non-full-support / two-step examples.
- **`GibbsKernels.lean`** (Section 7.1): finite product space `∀ i : Fin d, 𝓨 i`, `HasFullConditionals`, coordinate kernels (`gibbsCoordKernel`), systematic scan (`gibbsSysScanKernel`), weighted and uniform random scans (`gibbsWeightedKernel`, `gibbsRandScanKernel`), reversibility, positive density of the systematic scan, and full-refresh absolute continuity.
- **`GibbsSharpness.lean`** (Section 7.1, Remark 98): planar Lebesgue counterexample (`gibbsSharpDensity`) where full conditionals exist almost everywhere yet `![3, 0]` is an absorbing second invariant state.
- **`GibbsRandomScan.lean`** (Section 7.1 & Theorem E): persistent singularity of random-scan Gibbs (`¬(D)`, `¬(M)`, `¬(E)`), sweep minorant (`gibbsMinorant`), coupon-collector bound `d (1 - 1/d)^n`, convergence of uniform and weighted random scans, and zero-weight counterexample on `Fin 2 → Bool`.
- **`ParallelTemperingKernels.lean`** (Section 7.2): telescoping product-measure monotonicity (`measure_pi_mono`), replica targets, parallel update kernel (`parallelUpdateKernel`), Metropolis coordinate-exchange kernels (`replicaSwapKernel`, `symSwapKernel`), and invariance of `parallelTemperingKernel`.
- **`ParallelTempering.lean`** (Section 7.2): persistent singularity for `ω ∈ (0, 1)`, convergence for parallel tempering and indexed-family perturbations (`familyPerturbedProductKernel`), and the `ω = 0` scope analysis (`not_hasAtomPlusDensity_parallelUpdateKernel_unitInterval`).
- **`ErgodicCore.lean`** (Sections 8.1–8.2 & 8.5): canonical Markov chain on `ℕ → 𝓧` (`markovChainLaw`), Birkhoff's pointwise and `L^r` ergodic theorems, shift invariance of Cesàro convergence sets, ergodicity, strong law, and direct `L²` weak law.
- **`ErgodicCriteria.lean`** (Sections 8.3–8.5): ergodicity and strong/weak laws under `(P) + (S)` and `(J) + (L) + (S)`, `[0, 1]` counterexamples (`zeroSpikeObs_lprestriction_family`, `dyadicSpikeObs_single_counterexample`) showing `μ ≤ M • π` is needed in `L^r`, measurability of `x ↦ supTVDist ((T ^ m) x) π`, and `withDensity` SLLN transfer theorems.
- **`ApplicationsSynthesis.lean`** (Corollary F & continuous witnesses): applied almost-sure and `L^r` strong laws across all five reference-measure settings, plus concrete continuous non-vacuity and strict-separation witnesses on `ℝ²` (`bivariateGaussianMixture_gibbsRandScan_nonvacuity` and `twoReplicaGaussian_parallelTempering_nonvacuity`).
- **`HypothesisHierarchy.lean`** (Sections 4, 6, 7.3, & 9.1): one-step joint density under `(C)`, finite-state equivalence `(E) ↔ IsIrreducible ∧ IsAperiodic`, singular-iterate (pCN-type) boundary regime, finite-time target domination across all five settings, and strict separations (`gaussRWMHKernel_separation` on `ℝ` and `derangementFin3Kernel_separation` on `Fin 3`).
