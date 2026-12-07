# Broximal Alignment for Global Non-Convex Optimization (`arXiv:2604.13483`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kaja Gruntkowska, Hanmin Li, Xun Qian, and Peter Richtárik,
*"Broximal Alignment for Global Non-Convex Optimization"* (`arXiv:2604.13483`, math.OC).

This formalization verifies all sound definitions, examples, transformations, function-class
inclusions, and convergence theorems of `arXiv:2604.13483` (`example_paper.tex`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with a formal
disproof of Proposition 1 (`\label{prop:aiming_connected}` and the `Aiming` / Disconnected $\mathcal{X}_f$
entry of Table 1; no downstream theorems depend on it) and formal
counterexamples and sharp repairs for two additional statement discrepancies, all logged under
`## Formalization Notes` below.

## Source & Attribution

- **Title**: *Broximal Alignment for Global Non-Convex Optimization*
- **Author(s)**: Kaja Gruntkowska, Hanmin Li, Xun Qian, Peter Richtárik
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2604.13483 (`arXiv:2604.13483v1`); arXiv math.OC
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Every statement discrepancy and repair below is formally verified in Lean 4 under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 4.1 part (ii) (`\label{thm:nc_bpm}`, `example_paper.tex:260`, `arXiv:2604.13483`)

- **Statement in source**: For $f \in \mathcal{F}_{\mathbf{X}}^{\mathrm{BA}}(t)$ and Ball Proximal Point Method (BPM) iterates $\{x_k\}_{k \ge 0}$ with $x_0 \in \mathrm{dom}(f)$ and $t > 0$, part (ii) asserts unconditionally that *"The distances $\{\|x_k - x_\star\|_{\mathbf{X}}\}_{k \ge 0}$ are non-increasing,"* followed by $\|x_{k+1} - x_\star\|_{\mathbf{X}}^2 \le \|x_{k-2} - x_\star\|_{\mathbf{X}}^2 - t^2/3$ whenever $\mathcal{X}_f \cap \mathcal{B}_{\mathbf{X}}(x_k, t) = \emptyset$.
- **Statement discrepancy**: Once $x_k$ enters $\mathcal{X}_f + \mathcal{B}_{\mathbf{X}}(0, t)$, the ball $\mathcal{B}_{\mathbf{X}}(x_k, t)$ may contain a global minimizer different from the alignment witness $x_\star$ when $|\mathcal{X}_f| > 1$, so $\|x_{k+1} - x_\star\|_{\mathbf{X}}$ can strictly exceed $\|x_k - x_\star\|_{\mathbf{X}}$. Moreover, the three-step inequality involving $x_{k-2}$ tacitly assumes $k \ge 2$ (`example_paper.tex:756`).
- **Counterexample (`Papers.arxiv_2604_13483.bpm_dist_not_antitone_counterexample` in `Convergence.lean`)**: On $\mathbb{R}^1$ with $\mathbf{X} = 1$ and $t = 1/2$, define $f(z) = 0$ for $z = 2$ and $f(z) = z^2$ for $z \neq 2$. Then $f \in \mathcal{F}_1^{\mathrm{BA}}(1/2)$ with unique alignment witness $x_\star = 0$ and global minimizer set $\{0, 2\}$. From $x_0 = 8/5 \in \mathrm{dom}(f)$, any BPM iterate sequence deterministically takes $x_1 = 2$, giving $\|x_0 - 0\| = 8/5 < 2 = \|x_1 - 0\|$.
- **Formalized repairs**:
  - Pre-optimal strict monotonicity: `Papers.arxiv_2604_13483.bpm_dist_strict_decrease`, `Papers.arxiv_2604_13483.bpm_dist_sq_step_le`, `Papers.arxiv_2604_13483.bpm_dist_sq_three_step_lt`, and `Papers.arxiv_2604_13483.bpm_dist_sq_three_step_le` (with $2 \le k$) whenever $\mathcal{X}_f \cap \mathcal{B}_{\mathbf{X}}(x_k, t) = \emptyset$.
  - Global distance monotonicity under a unique global minimizer ($\mathcal{X}_f = \{x_\star\}$): `Papers.arxiv_2604_13483.bpm_dist_antitone_of_unique_minimizer`.
  - Part (iii) (`Papers.arxiv_2604_13483.bpm_finite_convergence`) holds independently as stated.

### 2. Proposition 1 (`\label{prop:aiming_connected}`, `example_paper.tex:1189`) and Table 1 (`\label{tab:summary}`, `example_paper.tex:348`, `arXiv:2604.13483`)

- **Statement in source**: Proposition 1 states that if $f : \mathbb{R}^d \to \mathbb{R}$ is differentiable and satisfies the aiming condition, then its global minimizer set $\mathcal{X}_f$ is connected (and Table 1 marks the `Aiming` / Disconnected $\mathcal{X}_f$ cell accordingly).
- **Statement discrepancy**: In dimension $d \ge 2$, the proof in `example_paper.tex:1194` selects two disjoint closed components $C_1, C_2 \subseteq \mathcal{X}_f$ and assumes the infimum $\inf_{x \in C_1,\, y \in C_2} \|x - y\|$ is attained. That fails when $\mathcal{X}_f$ is unbounded, and two unbounded closed components at asymptotic distance $0$ can still satisfy the aiming condition.
- **Disproof and non-vacuity (`AimingCounterexample.lean`, `Aiming.lean`)**:
  - `Papers.arxiv_2604_13483.prop_aiming_connected_false` and `Papers.arxiv_2604_13483.aiming_not_isConnected_counterexample` negate Proposition 1 in dimension $d = 2$ (unbounded $\mathcal{X}_f$) under all standing and local hypotheses (`IsProperPotential`, `LowerSemicontinuous`, nonempty global minimizers, `Differentiable ℝ f`, `IsAiming f`), witnessed on $\mathbb{R}^2$ by `Papers.arxiv_2604_13483.aimingCounterexampleFun`:
    $$f(x, y) = \begin{cases} \exp\!\bigl(-1000 e^{2x} + 1000 e^{2e^{-x}}\bigr)\, y^6 (e^{-x} - y)^2 & 0 < y < e^{-x}, \\ 0 & \text{otherwise}, \end{cases}$$
    which is everywhere differentiable, satisfies `IsAimingWith 1 f`, and has disconnected global minimizer set $\mathcal{X}_f = \{(x, y) : y \le 0 \text{ or } y \ge e^{-x}\}$.
  - `Papers.arxiv_2604_13483.aiming_standing_nonvacuous` exhibits $x \mapsto \|x\|^2$ as a joint witness to all standing and local hypotheses together with a connected minimizer set.
- **Downstream impact and repairs**: No downstream theorem in the paper depends on `\label{prop:aiming_connected}` (Theorem 5.4, `\label{thm:aiming}`, `example_paper.tex:514`, formalized as `Papers.arxiv_2604_13483.inBroximalAligned_of_isAiming_unique`, independently assumes a unique global minimizer, and all remaining results in the paper are formalized in full). Connectedness holds under boundedness/compactness of $\mathcal{X}_f$ in any dimension (`Papers.arxiv_2604_13483.isConnected_globalMinimizers_of_isAiming_of_isBounded`, `Papers.arxiv_2604_13483.isConnected_globalMinimizers_of_isAiming_of_isCompact`) and unconditionally in dimension $d = 1$ (`Papers.arxiv_2604_13483.isConnected_globalMinimizers_of_isAiming_fin1`).

### 3. Lemma 5.1 (`\label{lemma:transformation-11}` / `MONOTRANS`, `example_paper.tex:527`, `878`, `arXiv:2604.13483`)

- **Statement in source**: Given a proper closed function $h : \mathbb{R}^d \to \mathbb{R} \cup \{+\infty\}$ with nonempty $\mathcal{X}_h$ satisfying Assumptions 3.1 and 3.2 at $t > 0$ and a strictly increasing function $g : \mathbb{R} \to \mathbb{R}$, the extended-real post-composition $f = g \circ h$ (mapping $+\infty$ to $+\infty$) satisfies Assumptions 3.1 and 3.2 at $t$, and the surrounding section groups this lemma as preserving $\mathcal{F}_{\mathbf{X}}^{\mathrm{BA}}(t)$.
- **Statement discrepancy**: While properness, $\mathrm{dom}(f) = \mathrm{dom}(h)$, $\mathcal{X}_f = \mathcal{X}_h$, $\mathrm{brox}^t_f$, and Assumptions 3.1 and 3.2 (`SatisfiesAs1`, `SatisfiesAs2`) are unconditionally preserved (`Papers.arxiv_2604_13483.compStrictMono_preserves_as1_as2`), $f$ need not remain closed (`LowerSemicontinuous`), which Definition 3.1 requires for membership in $\mathcal{F}_{\mathbf{X}}^{\mathrm{BA}}(t)$.
- **Counterexamples (`Transformations.lean`)**:
  - `Papers.arxiv_2604_13483.compStrictMono_not_lowerSemicontinuous_counterexample`: on $\mathbb{R}^1$ with $h(x) = x^2$ and $g(y) = y$ ($y < 1$), $g(y) = y + 1$ ($y \ge 1$), $g$ is strictly increasing and $h \in \mathcal{F}_1^{\mathrm{BA}}(1)$, yet `compStrictMono g h` fails to be lower semicontinuous and fails `InBroximalAligned 1 1`.
  - `Papers.arxiv_2604_13483.compStrictMono_bounded_not_lsc_counterexample`: even with $g = \arctan$ (continuous and strictly increasing), a proper closed $h \in \mathcal{F}_1^{\mathrm{BA}}(1)$ whose effective domain $(0, \infty)$ is not closed yields a non-closed composition `compStrictMono arctan h` because $g$ is bounded above.
- **Formalized repairs**:
  - `Papers.arxiv_2604_13483.compStrictMono_preserves_as1_as2` establishes the literal source claim (properness, nonempty minimizers, and Assumptions 3.1 & 3.2) without extra hypotheses on $g$.
  - `Papers.arxiv_2604_13483.lowerSemicontinuous_compStrictMono` and `Papers.arxiv_2604_13483.compStrictMono_inBroximalAligned` establish closedness and full membership in $\mathcal{F}_{\mathbf{X}}^{\mathrm{BA}}(t)$ under the clarified hypotheses `LowerSemicontinuous g` and `Tendsto g atTop atTop`, while `Papers.arxiv_2604_13483.lowerSemicontinuous_compStrictMono_of_isClosed_effDom` and `Papers.arxiv_2604_13483.compStrictMono_inBroximalAligned_of_isClosed_effDom` drop `Tendsto g atTop atTop` when `IsClosed (effDom h)`.

## Module Map

- `Papers/arxiv_2604_13483.lean`: top-level umbrella importing all paper modules.
- `Papers/arxiv_2604_13483/Defs.lean`: $\mathbf{X}$-weighted inner product, norm, and ball
  (`xInner`, `xNorm`, `xBall`), effective domain (`effDom`), global minimizers
  (`globalMinimizers`), broximal operator (`brox`), Assumptions 1–2 (`SatisfiesAs1`,
  `SatisfiesAs2`), Broximal Alignment (`InBroximalAligned`), BPM iterates
  (`IsBPMIterates`), and component/uniform classes (`InF1`, `InF2`,
  `InUniformBroximalAligned`).
- `Papers/arxiv_2604_13483/Basic.lean`: indicator subdifferential and weighted-ball normal cone, normal-cone optimality,
  and the non-convex First Brox Theorem.
- `Papers/arxiv_2604_13483/Convergence.lean`: iterate separation lemmas (`\label{lemma:2ptdecr}`, Remark on constant consecutive values),
  Theorem `\label{thm:nc_bpm}` parts (i)–(iii) (`bpm_next_mem_globalMinimizers_iff`,
  `bpm_dist_strict_decrease`, `bpm_dist_sq_three_step_le`, `bpm_dist_antitone_of_unique_minimizer`,
  `bpm_finite_convergence`), and the multi-minimizer distance-increase counterexample
  (`bpm_dist_not_antitone_counterexample`).
- `Papers/arxiv_2604_13483/Examples.lean`: midpoint-ball equivalence
  (`xInner_le_zero_iff_mem_midpoint_xBall`),
  $f(x) = |x| + 10\sin(x)$ (`sinAbsFun`, with illustrative BPM plot
  `\label{fig:nonconv}`), punctured squared norm (`puncturedNormSq`), and
  closed-set lowering (`lowerOnClosed`).
- `Papers/arxiv_2604_13483/Transformations.lean`: strictly monotone post-composition
  (`compStrictMono`, `\label{lemma:transformation-11}`/`MONOTRANS` + counterexamples and
  lower-semicontinuity repairs), $\mathbf{X}$-orthogonal affine coordinate changes (`EUCISO`),
  and positive affine output rescaling (`AFFFUNC`).
- `Papers/arxiv_2604_13483/Monotonicity.lean`: monotonicity of $\mathcal{F}_2(t)$, non-monotonicity of $\mathcal{F}_1(t)$
  (`\label{prop:nonmonotone}`, both concrete counterexamples and every $0 < t_1 < t_2$), and
  Uniform Broximal Alignment monotonicity and inclusion.
- `Papers/arxiv_2604_13483/FunctionClasses.lean`: sublevel characterizations and inclusions in
  $\mathcal{F}_{\mathbf{I}}^{\mathrm{BA}}(t)$ for strictly quasiconvex, pseudoconvex, generalized pseudoconvex (`\label{as:gen-pseu-convx}` +
  Appendix C.4.1 Lemma), and $\zeta$-quasar convex functions (`\label{eq:quasar_equiv}` proved
  from scratch).
- `Papers/arxiv_2604_13483/Aiming.lean`: aiming condition,
  `aiming_standing_nonvacuous`, `aiming_part`,
  `inBroximalAligned_of_isAiming_unique`, and repaired connectedness
  theorems (`isConnected_globalMinimizers_of_isAiming_of_isBounded`,
  `isConnected_globalMinimizers_of_isAiming_of_isCompact`,
  `isConnected_globalMinimizers_of_isAiming_fin1`).
- `Papers/arxiv_2604_13483/AimingCounterexample.lean`: explicit everywhere differentiable
  counterexample on $\mathbb{R}^2$ (`aimingCounterexampleFun`,
  `aiming_not_isConnected_counterexample`, `prop_aiming_connected_false`) refuting
  `\label{prop:aiming_connected}` and the `Aiming` / `Disconnected X_f` cell of
  `\label{tab:summary}`.

## Canonical Carriers & Verification

- Every `.lean` module compiles cleanly with zero `sorry`s under standard Lean axioms, with zero
  custom axioms, zero external megatheorems, and zero conjecture axioms.
- Canonical carriers reused from `Mathlib` and `PaperLib`: `EuclideanSpace ℝ (Fin d)`,
  `Matrix.PosDef`, `VariationalAnalysis.IsProperPotential`, `LowerSemicontinuous`, `IsMinOn`,
  `gradient`, `Optimization.erealIndicator`, `Optimization.erealSubdifferential`,
  `Optimization.normalCone`, `QuasiconvexOn`, `StrictQuasiconvexOn`,
  `Optimization.IsPseudoConvex`, and `VariationalAnalysis.nearestPts`.
