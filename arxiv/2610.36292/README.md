# Complete Expanding Interval Maps are Mixing (`arXiv:2610.36292v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of E. L. O'Neil, F. M. Tangerman, and J. J. P. Veerman, *"Complete Expanding Interval Maps are Mixing"* (`arXiv:2610.36292v1`), verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below document all substantive formalization choices and minor statement discrepancies relative to E. L. O'Neil, F. M. Tangerman, and J. J. P. Veerman, *"Complete Expanding Interval Maps are Mixing"*, `arXiv:2610.36292v1` (`Mixing.tex`).

---

### 1. Omitted Uniform Boundedness Hypothesis in Proposition 2.1 (`thm:mix-arzela`)

- **Source location**: `arXiv:2610.36292v1`, `Mixing.tex`, Definition 1.3 (`def:mix-densityclass`, lines 123–132) and Proposition 2.1 (`thm:mix-arzela`, lines 156–189).
- **Source statement**:
  - Definition 1.3 defines $\{f_n\}_{n=0}^\infty = \{j_n + h_n\}_{n=0}^\infty$ on $[0, 1]$ to be *piecewise equicontinuous* if (i) each $j_n$ is constant except for jump discontinuities and has bounded variation $J_n$ with $\lim_{n \to \infty} J_n = 0$, and (ii) $\{h_n\}_{n=0}^\infty$ is uniformly equicontinuous: for every $\epsilon > 0$ there exists $\delta > 0$ such that $|y - x| < \delta \implies |h_n(y) - h_n(x)| < \epsilon$ for all $n$.
  - Proposition 2.1 states: *"Let $\{f_n\}_{n=0}^\infty = \{j_n + h_n\}_{n=0}^\infty$ [be] a piecewise equicontinuous family. Then the sequence $\{f_n\}$ has a subsequence that converges uniformly to a continuous function $g$."*
- **Note**: Neither Definition 1.3 nor the statement of Proposition 2.1 assumes pointwise or uniform boundedness of $\{f_n\}_{n=0}^\infty$. Uniform equicontinuity of $\{h_n\}$ controls $|h_n(y) - h_n(x)|$ across $x, y \in [0, 1]$, which bounds oscillations within each $h_n$ once $[0, 1]$ is covered by finitely many $\delta$-balls, but leaves additive constants $h_n(0)$ unconstrained across $n$. In the paper's proof of Proposition 2.1 (`Mixing.tex`, line 167), uniform boundedness is explicitly invoked as an unstated standing property:
  > *"Since the $f_n$ are uniformly bounded, there is a subsequence $f_{1,n}$ of $f_n$ such that $f_{1,n}(x_1)$ converges to $y_1$."*
- **Lean counterexample**: [`Papers.arxiv_2610_36292.arzela_unbounded_counterexample`](Papers/arxiv_2610_36292/PiecewiseEquicontinuous.lean) constructs
  $$j_n(x) = \frac{1}{n + 1}\,\mathbf{1}_{[1/2, 1]}(x), \qquad h_n(x) = n, \qquad f_n(x) = j_n(x) + h_n(x)$$
  on `unitInterval` (`unboundedJumpSeq`, `unboundedContSeq`, `unboundedPiecewiseSeq`) and proves under standard Lean axioms that:
  1. `IsPiecewiseEquicontinuous unboundedPiecewiseSeq unboundedJumpSeq unboundedContSeq` holds (each $j_n$ is a pure jump function with total variation $(n + 1)^{-1} \to 0$, and each $h_n$ is constant so $\{h_n\}$ is uniformly equicontinuous with any $\delta > 0$);
  2. for every $n \in \mathbb{N}$, $j_n$ has a genuine jump discontinuity at $1/2 \in (0, 1)$, with left limit $0$ and right limit $(n + 1)^{-1} \neq 0$;
  3. for every strictly increasing subsequence $\varphi : \mathbb{N} \to \mathbb{N}$, $f_{\varphi(k)}(0) = \varphi(k) \to +\infty$, so $\{f_n\}$ has no subsequence converging pointwise at $0$ and hence no uniformly convergent subsequence on $[0, 1]$.
- **Amended statement and downstream impact**: [`Papers.arxiv_2610_36292.exists_subseq_tendstoUniformly_of_isPiecewiseEquicontinuous`](Papers/arxiv_2610_36292/PiecewiseEquicontinuous.lean) adds the explicit uniform boundedness hypothesis `(hbdd : ∃ B : ℝ, ∀ (n : ℕ) (x : unitInterval), |f n x| ≤ B)` (equivalently pointwise boundedness at a single point in $[0, 1]$, given uniform equicontinuity of $\{h_n\}$ and vanishing variation of $\{j_n\}$). In Proposition 2.4 (`prop:mix-decay`, `Mixing.tex`, lines 299–330), Proposition 2.1 is applied to the weighted transfer iterates $f_n = \widetilde{T}_*^n f_0$, which are convex combinations along inverse branches and therefore satisfy $\|f_n\|_\infty \le \|f_0\|_\infty$ for all $n \in \mathbb{N}$. Consequently, uniform boundedness holds automatically where Proposition 2.1 is used, and Proposition 2.4 (`tendsto_supNorm_iterate_transferOp_zero`) and Theorem 2.5 (`isIntervalMixing_of_isCEIM`, `isStronglyMixing_of_isCEIM`) hold without any extra boundedness hypothesis.

### 2. Probability Normalization in Definition 1.4 (`defn:mix-mixing`) and Theorem 2.5 (`thm:mix-mixing`)

- **Source location**: `arXiv:2610.36292v1`, `Mixing.tex`, Theorem 1.2 (`thm:mix-ergodic`, lines 112–118), Definition 1.4 (`defn:mix-mixing`, lines 138–144), and Theorem 2.5 (`thm:mix-mixing`, lines 333–355).
- **Note**: Intervals in $[0, 1]$ are modeled canonically as order-connected subsets `A.OrdConnected` of `unitInterval` (covering all closed, open, half-open, singleton, and empty intervals). Definition 1.4 defines mixing via the unnormalized limit $|m(T^{-n}(A) \cap B) - m(A)\,m(B)| \to 0$, and Theorem 2.5 writes *"Let $T$ be a CEIM with invariant measure $m$, absolutely continuous with respect to Lebesgue"* before immediately invoking Theorem 1.2 (`Mixing.tex`, line 340), which establishes a unique invariant **probability** measure $m$. Taking $A = B = [0, 1]$ in Definition 1.4 requires $m([0, 1]) = m([0, 1])^2$, so `isIntervalMixing_of_isCEIM` and `isStronglyMixing_of_isCEIM` include `[MeasureTheory.IsProbabilityMeasure m]` (while `IsCEIM.isIntervalMixing_invariantMeasure` and `IsCEIM.isStronglyMixing_invariantMeasure` specialize directly to the canonical invariant probability measure `hT.invariantMeasure`). [`Papers.arxiv_2610_36292.not_isIntervalMixing_two_smul_invariantMeasure`](Papers/arxiv_2610_36292/Examples.lean) confirms that `2 • hT.invariantMeasure` is finite, `T`-invariant, and absolutely continuous with respect to Lebesgue measure yet fails `IsIntervalMixing`.

### 3. Piecewise $C^2$ Branch Regularity in Definition 1.1 (`def:mix-CEIM`)

- **Source location**: `arXiv:2610.36292v1`, `Mixing.tex`, Definition 1.1 (`def:mix-CEIM`, lines 55–71) and concrete examples (lines 100–105).
- **Note**: Definition 1.1 opens with *"Let $T : [0, 1] \to [0, 1]$ be $C^2$"* before immediately requiring $[0, 1]$ to be partitioned into at least two (and at most countably many) positive-length fundamental intervals $I_i$ on each of which $T|_{I_i}$ is onto $[0, 1]$, with concrete examples $x \mapsto n x \bmod 1$, $x \mapsto x^{-d} \bmod 1$, and $x \mapsto 1/x - \lfloor 1/x \rfloor$ (`Mixing.tex`, lines 100–105). Because no globally $C^1$ (let alone $C^2$) map on $[0, 1]$ can satisfy $|\partial T| \ge C\Delta > 0$ while mapping at least two disjoint subintervals onto $[0, 1]$ without jump discontinuities at partition endpoints, `FundamentalPartition` models the standard piecewise-$C^2$ full-branch meaning intended by the paper: $T$ agrees on each open fundamental interval $(a_i, b_i)$ with a $C^2$ branch extension on $[a_i, b_i]$ mapping $[a_i, b_i]$ onto $[0, 1]$, with `[0, 1] \ ⋃_i (a_i, b_i)` countable (hence Lebesgue null), exponential derivative growth $|\partial T^n(x)| \ge C \Delta^n$ on $n$-th level open fundamental intervals, and bounded nonlinearity across branches. All three benchmark families satisfy `IsCEIM` without modification.

## Source & Attribution

- **Title**: *Complete Expanding Interval Maps are Mixing*
- **Author(s)**: E. L. O'Neil, F. M. Tangerman, J. J. P. Veerman
- **Copyright**: Copyright © 2026 E. L. O'Neil, F. M. Tangerman, J. J. P. Veerman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.36292v1 (`arXiv:2610.36292v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Verification Summary

Every definition, equation, lemma, proposition, theorem, and concrete benchmark example in `arXiv:2610.36292v1` (`Mixing.tex`) is formalized in `namespace Papers.arxiv_2610_36292` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiom assumptions:

- **Section 1 (Introduction & Background)**:
  - Complete expanding interval maps (`FundamentalPartition`, `IsCEIM`) on `unitInterval` ($[0, 1]$), including $n$-th level fundamental intervals, inverse branches, full-measure partition identities, and uniform Rényi–Adler nonlinearity and length-times-derivative distortion bounds across all levels `n`.
  - Complete proof from first principles of the cited background theorem (`thm:mix-ergodic`, lifted in the paper from Veerman's *Numbers from all Angles*, Appendix E): existence of a strictly positive Lipschitz-continuous fixed density of the Ruelle–Perron–Frobenius operator via Cesàro averages, ergodicity via the 1D Lebesgue density theorem and uniform distortion, and Radon–Nikodym uniqueness of the absolutely continuous invariant probability measure (`existsUnique_invariant_measure`, `IsCEIM.invariantMeasure`, `IsCEIM.invariantDensity`, `IsCEIM.ergodic_invariantMeasure`).
  - Concrete instantiations on all three benchmark families in Section 1: the linear expanding maps $x \mapsto k x \bmod 1$ for integers $k \ge 2$ (`mulModOneMap`, with invariant density $1$ and Lebesgue `volume`), the power-reciprocal maps $x \mapsto x^{-d} \bmod 1$ for all real $d \ge 1$ (`invRpowModOneMap`, `invRpowModOnePartition`, `isCEIM_invRpowModOneMap`), and the countably-infinite-branch Gauss continued-fraction map $x \mapsto 1/x - \lfloor 1/x \rfloor$ (`gaussMap`, coinciding with $d = 1$ via `invRpowModOneMap_one`, with invariant density $(\log 2 \cdot (1 + x))^{-1}$ and `gaussMeasure`).
- **Section 2 (Elementary Mixing Proof)**:
  - Piecewise constant finite-jump functions (`IsPiecewiseConstant`), pure jump functions (`IsPureJump`), piecewise equicontinuous families (`IsPiecewiseEquicontinuous`), and the Arzelà–Ascoli subsequence compactness theorem (`exists_subseq_tendstoUniformly_of_isPiecewiseEquicontinuous`, with explicit uniform boundedness; see `## Formalization Notes`).
  - Normalized branch weights $w_n$ and weighted transfer operators $\widetilde{T}_*^n$ (`branchWeight`, `weightedTransferOp`), their uniform $\ell^1$ modulus of continuity (`exists_modulus_branchWeight`), the jump-plus-continuous bookkeeping identity and uniform equicontinuity of the continuous part (`weightedJumpPart`, `weightedContPart`, `exists_modulus_weightedContPart`, `isPiecewiseEquicontinuous_weightedTransferOp`), and uniform supremum-norm decay $\|T_*^n \phi\|_\infty \to 0$ on zero-integral continuous-plus-jump functions (`tendsto_supNorm_iterate_transferOp_zero`).
  - Interval mixing (`IsIntervalMixing`), equivalence with Mathlib/standard strong mixing (`isIntervalMixing_iff_isStronglyMixing`) on Borel probability spaces over $[0, 1]$ via `MeasurableSpace.generateFrom` on the semiring of order-connected intervals, and the main theorem that every CEIM is both interval-mixing and strongly mixing with respect to any absolutely continuous invariant probability measure (`isIntervalMixing_of_isCEIM`, `isStronglyMixing_of_isCEIM`, instantiated on `mulModOneMap`, `invRpowModOneMap`, and `gaussMap`).

---

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`PiecewiseEquicontinuous.lean`](Papers/arxiv_2610_36292/PiecewiseEquicontinuous.lean) | Bounded functions & `supNorm`, `IsPiecewiseConstant`, `IsPureJump`, `IsUniformlyEquicontinuous`, `IsPiecewiseEquicontinuous`, Arzelà–Ascoli compactness (`thm:mix-arzela`), and unbounded counterexample |
| [`CEIM.lean`](Papers/arxiv_2610_36292/CEIM.lean) | Ambient extension `extendIcc`, `FundamentalPartition`, `IsCEIM` (`def:mix-CEIM`, `eq:mix-expanding`), $n$-th level inverse branches and fundamental intervals, Borel measurability |
| [`Distortion.lean`](Papers/arxiv_2610_36292/Distortion.lean) | Uniform Rényi–Adler distortion (`distortionConst`, `eq:distortion1`, `eq:distortion2`), Ruelle–Perron–Frobenius operators (`nthTransferOp`, `transferOp`), and 1D Jacobian duality (`setIntegral_iterate_transferOp`) |
| [`InvariantMeasure.lean`](Papers/arxiv_2610_36292/InvariantMeasure.lean) | Existence, positivity bounds, ergodicity, and uniqueness of the absolutely continuous invariant probability measure (`thm:mix-ergodic`) |
| [`Mixing.lean`](Papers/arxiv_2610_36292/Mixing.lean) | Normalized branch weights (`eq:weighted`), uniform $\ell^1$ weight modulus (`lem:weights-ratio`), uniform modulus of continuous parts (`prop:mix-modulus`), uniform `supNorm` decay (`prop:mix-decay`), `IsIntervalMixing` (`defn:mix-mixing`), equivalence with `MeasureTheory.IsStronglyMixing`, and mixing of CEIMs (`thm:mix-mixing`) |
| [`Examples.lean`](Papers/arxiv_2610_36292/Examples.lean) | Concrete CEIMs, ergodicity, and interval/strong mixing for $x \mapsto k x \bmod 1$ ($k \ge 2$), $x \mapsto x^{-d} \bmod 1$ ($d \ge 1$), and the Gauss map $x \mapsto 1/x - \lfloor 1/x \rfloor$ (with closed-form invariant densities/measures for `mulModOneMap` and `gaussMap`), plus non-CEIM / non-mixing sharpness witnesses |

---

## Source-to-Lean Correspondence

| Source item (`Mixing.tex`) | Lean declaration(s) (`namespace Papers.arxiv_2610_36292`) | Module |
|:--- |:--- |:--- |
| Definition 1.1 (`def:mix-CEIM`, `eq:mix-expanding`) | `FundamentalPartition`, `IsCEIM` | `CEIM.lean` |
| Equations (1.2)–(1.3) (`eq:distortion1`, `eq:distortion2`) | `FundamentalPartition.distortionConst`, `abs_deriv_deriv_div_le`, `inv_distortionConst_le_abs_deriv_mul_length`, `abs_deriv_mul_length_le_distortionConst` | `Distortion.lean` |
| Linear mod-one maps ($n > 1$, lines 100–101) | `mulModOneMap`, `mulModOnePartition`, `isCEIM_mulModOneMap`, `invariantMeasure_mulModOneMap`, `invariantDensity_mulModOneMap`, `ergodic_mulModOneMap`, `isIntervalMixing_mulModOneMap`, `isStronglyMixing_mulModOneMap` | `Examples.lean` |
| Power-reciprocal maps ($x \mapsto x^{-d} \bmod 1$, $d \ge 1$, lines 101–102) | `invRpowModOneMap`, `invRpowModOneMap_one`, `invRpowModOnePartition`, `isCEIM_invRpowModOneMap`, `ergodic_invRpowModOneMap`, `isIntervalMixing_invRpowModOneMap`, `isStronglyMixing_invRpowModOneMap` | `Examples.lean` |
| Gauss map ($1/x - \lfloor 1/x \rfloor$, lines 45–46, 102–105, `fig:mix-Gauss`) | `gaussMap`, `gaussPartition`, `isCEIM_gaussMap`, `gaussDensity`, `gaussMeasure`, `invariantMeasure_gaussMap`, `invariantDensity_gaussMap`, `ergodic_gaussMap`, `isIntervalMixing_gaussMap`, `isStronglyMixing_gaussMap` | `Examples.lean` |
| Theorem 1.2 (`thm:mix-ergodic`) | `existsUnique_invariant_measure`, `IsCEIM.invariantMeasure`, `IsCEIM.invariantDensity`, `IsCEIM.ergodic_invariantMeasure`, `IsCEIM.eq_invariantMeasure_of_absolutelyContinuous` | `InvariantMeasure.lean` |
| Definition 1.3 (`def:mix-densityclass`) | `IsPureJump`, `IsUniformlyEquicontinuous`, `IsPiecewiseEquicontinuous` | `PiecewiseEquicontinuous.lean` |
| Definition 1.4 (`defn:mix-mixing`) | `IsIntervalMixing`, `isIntervalMixing_iff_isStronglyMixing` | `Mixing.lean` |
| Proposition 2.1 (`thm:mix-arzela`) | `exists_subseq_tendstoUniformly_of_isPiecewiseEquicontinuous` (with explicit uniform boundedness; counterexample `arzela_unbounded_counterexample`) | `PiecewiseEquicontinuous.lean` |
| Equation (2.1) (`eq:weighted`) & RPF operator | `FundamentalPartition.transferOp`, `nthTransferOp`, `branchWeight`, `tsum_branchWeight`, `weightedTransferOp`, `supNorm_weightedTransferOp_le`, `weightedTransferOp_comp` | `Distortion.lean`, `Mixing.lean` |
| Lemma 2.2 (`lem:weights-ratio`) | `FundamentalPartition.weightModulus`, `tsum_abs_branchWeight_sub_le`, `exists_modulus_branchWeight` | `Mixing.lean` |
| Proposition 2.3 (`prop:mix-modulus`, `fig:mix-disconts`) | `FundamentalPartition.weightedJumpPart`, `weightedContPart`, `weightedTransferOp_eq_jump_add_cont`, `exists_modulus_weightedContPart`, `isPiecewiseEquicontinuous_weightedTransferOp` | `Mixing.lean` |
| Proposition 2.4 (`prop:mix-decay`) | `FundamentalPartition.tendsto_supNorm_iterate_transferOp_zero`, `tendstoUniformly_iterate_transferOp_zero` | `Mixing.lean` |
| Theorem 2.5 (`thm:mix-mixing`) | `isIntervalMixing_of_isCEIM`, `isStronglyMixing_of_isCEIM`, `IsCEIM.isIntervalMixing_invariantMeasure`, `IsCEIM.isStronglyMixing_invariantMeasure` (sharpness witness `not_isIntervalMixing_two_smul_invariantMeasure`) | `Mixing.lean`, `Examples.lean` |
