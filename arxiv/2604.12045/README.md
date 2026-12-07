# On the Connectedness of Sublevel Sets in Invex Optimization (`arXiv:2604.12045v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of **On the Connectedness of Sublevel Sets in Invex Optimization** by Vinzenz Thoma, Zebang Shen, and Niao He (`arXiv:2604.12045v1`, submitted 2026-04-13, updated 2026-04-15). Every definition, assumption, lemma, proposition, theorem, figure witness, and worked example in the compiled preprint is formalized inside `namespace Papers.arxiv_2604_12045` on canonical `Mathlib` and `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`, `UpperHemicontinuous`, `LowerHemicontinuousAt`, `VariationalAnalysis`, `Optimization`, `GameTheory`, `SetValued`, and `TopologicalSpace.IsContinuum`) and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or megatheorems.

## Formalization Notes

The notes below record statement discrepancies, omitted regularity hypotheses, and intermediate display typos encountered while formalizing *On the Connectedness of Sublevel Sets in Invex Optimization* by Vinzenz Thoma, Zebang Shen, and Niao He (`arXiv:2604.12045v1`, submitted 2026-04-13, updated 2026-04-15). For each item affecting a mathematical statement, the Lean formalization in `namespace Papers.arxiv_2604_12045` establishes both a concrete counterexample to the literal statement on canonical Euclidean carriers and the amended theorem matching the paper's proof. Note also that in Definition 3.2 (local inner Lipschitz continuity) and the local inner Hölder continuity definition in Appendix B, nonemptiness of nearby values `(S x).Nonempty` is required explicitly alongside the distance bound `Metric.infDist yBar (S x) ≤ ...` because `Metric.infDist yBar ∅ = 0` by Mathlib convention.

---

### 1. Coordinate-Slice vs. Joint Local Error Bound (Definition A.1 and Lemma 3, `chapters/appendix.tex:324-349`)

- **Source (`arXiv:2604.12045v1`)**: Definition A.1 (`Local Error Bound`, `chapters/appendix.tex:324-330`) defines the local EB property at $(\overline{x}, \overline{y})$ via neighborhoods $N_{\overline{x}}$ and $N_{\overline{y}}$ such that for all $x \in N_{\overline{x}}$ and $y \in N_{\overline{y}}$,
  $$\nu_{\overline{x}} \|\nabla_x f(x, \overline{y})\| \ge d(x, \mathrm{BR}_x(\overline{y})), \qquad \nu_{\overline{y}} \|\nabla_y f(\overline{x}, y)\| \ge d(y, \mathrm{BR}_y(\overline{x})).$$
  Lemma 3 (`chapters/appendix.tex:333-336`) then claims that if $f$ satisfies this property on $\underline{M} \cup \overline{M}$ and has locally Lipschitz partial gradients $\nabla_y f(\cdot, \overline{y})$ on $\underline{M}$ and $\nabla_x f(\overline{x}, \cdot)$ on $\overline{M}$, then $E = \underline{M} = \overline{M}$. However, line 342 of the proof applies the bound in the cross-variable form $d(\overline{y}, \mathrm{BR}_y(x)) \le \nu_{\overline{y}} \|\nabla_y f(x, \overline{y})\|$ as $x$ varies near $\overline{x}$.
- **Counterexample & Repair in Lean (`MinimaxGames.lean`, `BestResponse.lean`)**:
  - Literal definition: `Papers.arxiv_2604_12045.HasSliceLocalErrorBound`.
  - Counterexample: `Papers.arxiv_2604_12045.ebSliceCounterexample`, defined on $\mathbb{R} \times \mathbb{R}$ (`EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)`) by
    $$f(x, y) = 2x^2 + xy - \bigl(\max(y - 1, 0)^2 + \max(-y - 1, 0)^2\bigr).$$
    Theorem `Papers.arxiv_2604_12045.ebSliceCounterexample_disproves_slice_EB` proves that $f$ satisfies Assumption 1 (`InvexIncaveMinimax`), has globally $1$-Lipschitz cross-variable partial gradients, and satisfies `HasSliceLocalErrorBound` at every point of $\underline{M} \cup \overline{M} = \{0\} \times [-1, 1]$, yet $(0, 1) \in \underline{M} \setminus E$ because $E = \{(0, 0)\} \ne \underline{M}$.
  - Amended definition & theorem: `Papers.arxiv_2604_12045.HasJointLocalErrorBound` (built on `Papers.arxiv_2604_12045.HasLocalErrorBoundOn`) and `Papers.arxiv_2604_12045.eq_and_isConnected_of_hasJointLocalErrorBound`, which is satisfied globally under the two-sided PL condition (`SatisfiesTwoSidedPL.hasJointLocalErrorBound`).

---

### 2. Seed Connectedness and Nonemptiness in Strategic Compactness (Definition 3.7 and Proposition 6, `chapters/games.tex:240-248`, `chapters/appendix.tex:90-96`)

- **Source (`arXiv:2604.12045v1`)**: Definition 3.7 (`chapters/games.tex:240-243`) requires only that $K \subset \mathcal{A}$ is compact with $\lambda(K) \subseteq K$, and Proposition 6 (`chapters/games.tex:245-248`) asserts that $R(K) = \bigcap_{k=1}^\infty \lambda^k(K)$ is nonempty, compact, and connected. The proof (`chapters/appendix.tex:94`) invokes Proposition 5 to claim $\lambda^k(K)$ is connected, which requires $K$ itself to be connected (and nonempty).
- **Counterexamples & Repair in Lean (`MultiplayerGames.lean`)**:
  - Literal definition: `Papers.arxiv_2604_12045.IsStrategicallyCompactFor`.
  - On the two-player concave coordination game $u_1(a_1, a_2) = -(a_1 - a_2)^2$, $u_2(a_1, a_2) = -(a_2 - a_1)^2$ (`quadCoordU`, proved incave in `isIncaveGame_quadCoordU`):
    1. `Papers.arxiv_2604_12045.empty_isStrategicallyCompactFor_quadCoordU` shows $K = \emptyset$ satisfies `IsStrategicallyCompactFor quadCoordU ∅`, while $R(\emptyset) = \emptyset$.
    2. `Papers.arxiv_2604_12045.fourPoint_isStrategicallyCompactFor_quadCoordU` shows $K = \{-1, 1\} \times \{-1, 1\}$ is nonempty and satisfies `IsStrategicallyCompactFor quadCoordU K`, while $R(K) = K$ has four isolated points and is disconnected.
  - Amended theorem: `Papers.arxiv_2604_12045.isContinuum_rationalizableSet_of_isConnected` proves that when $K$ is compact and connected (`IsConnected K`, hence nonempty) with $\lambda(K) \subseteq K$, $R(K)$ is nonempty, compact, and connected (`TopologicalSpace.IsContinuum`), instantiated on both `quadCoordU` (`unitSquare_isContinuum_rationalizableSet_quadCoordU`) and the three-equilibrium cubic-linear game (`figNashFixedU_nonvacuity_rationalizable`).

---

### 3. Asymptotic Decrease of the Potential in Shared-Reward Economic Games (Example 1, `chapters/games.tex:174-185`)

- **Source (`arXiv:2604.12045v1`)**: Example 1 (`chapters/games.tex:174-185`) considers utilities $u_i(a) = b(a) - c_i(a_i)$ with exact potential $P(a) = b(a) - \sum_{i=1}^n c_i(a_i)$, assuming $b$ is incave with respect to $\eta$ and decreasing at infinity on $\mathcal{A}$ and each $c_i$ is invex with respect to the same $\eta$ and increasing at infinity on $A_i$. Line 184 states that $P$ is therefore incave and decreasing at infinity. Because `IncreasingAtInfinity` allows bounded horizontal asymptotes, bounded costs $c_i$ can prevent $P$ from being decreasing at infinity along coordinate axes.
- **Counterexample & Repairs in Lean (`PotentialGames.lean`)**:
  - Counterexample: `Papers.arxiv_2604_12045.econIncaveCounterexample` constructs $b(a_1, a_2) = \exp(-(a_1^2 + a_2^2))$ and $c_i(a_i) = 1 - \exp(-a_i^2)$ on $\mathbb{R} \times \mathbb{R}$ with an explicit shared kernel `econIncaveKernel`, proving $b$ is $C^1$, incave with respect to $\eta$, and decreasing at infinity, and each $c_i$ is $C^1$, invex with respect to $\eta$, and increasing at infinity on $\mathbb{R}$, while $P(a_1, a_2) = \exp(-(a_1^2 + a_2^2)) + \exp(-a_1^2) + \exp(-a_2^2) - 2$ fails `DecreasingAtInfinity` (approaching $-1 > P(2, 2)$ along $(0, R)$ as $R \to \infty$).
  - Amended theorems: `Papers.arxiv_2604_12045.isConnected_nashSet_econ_of_decreasingAtInfinity` (assuming `DecreasingAtInfinity P` directly) and `Papers.arxiv_2604_12045.isConnected_nashSet_econ_of_coercive` (showing coercive individual costs $c_i(a_i) \to +\infty$ imply `DecreasingAtInfinity P` and hence a nonempty connected Nash equilibrium set).

---

### 4. Omitted Factor $a_2$ in the Disconnected-Nash Figure Caption (Figure 4, `chapters/games.tex:209-215`)

- **Source (`arXiv:2604.12045v1`)**: The caption of Figure 4 (`chapters/games.tex:212`) writes
  $$u_1(a_1, a_2) = -\tfrac{1}{2} a_1^2 + a_1 a_2, \qquad u_2(a_1, a_2) = -\tfrac{1}{2} a_2^2 + (a_1^3 - 2a_1),$$
  and states that the game has three disconnected Nash equilibria $(0, 0)$, $(-\sqrt{3}, -\sqrt{3})$, and $(\sqrt{3}, \sqrt{3})$. Without multiplying $(a_1^3 - 2a_1)$ by $a_2$, $\partial u_2 / \partial a_2 = -a_2$, so $\mathrm{BR}_2(a_1) = \{0\}$ for all $a_1$.
- **Disproof & Restored Witness in Lean (`MultiplayerGames.lean`)**:
  - `Papers.arxiv_2604_12045.nashSet_figNashLiteralU_eq_singleton` proves the literal caption game `figNashLiteralU` has unique Nash equilibrium $(0, 0)$ (which is connected).
  - `Papers.arxiv_2604_12045.figNashFixedU` restores $u_2(a_1, a_2) = -\tfrac{1}{2} a_2^2 + (a_1^3 - 2a_1) a_2$; `isIncaveGame_figNashFixedU`, `nashSet_figNashFixedU_eq`, and `not_isConnected_nashSet_figNashFixedU` prove it is an incave (concave) game whose Nash equilibrium set is $\{(0, 0), (-\sqrt{3}, -\sqrt{3}), (\sqrt{3}, \sqrt{3})\}$ and is disconnected.

---

### 5. Omitted Joint Continuity and Slice $C^1$ Regularity in Incave Games (Definition 3.6, `chapters/games.tex:203-206`)

- **Source (`arXiv:2604.12045v1`)**: Unlike Definition 3.5 (`Incave Potential Game`, `chapters/games.tex:160`, which explicitly assumes $u_i \in C^1$), Definition 3.6 (`chapters/games.tex:203-206`) states only that for each player $i \in N$, $u_i(a_i, a_{-i})$ is incave in $a_i$ and decreasing at infinity with respect to $a_i$. However, the proofs of Lemma 5 (`chapters/appendix.tex:401, 410, 414`) and Lemma 7 (`chapters/appendix.tex:465-501`) explicitly invoke joint continuity of $u_i$ on $\mathcal{A}$ (via Lemma 4) and $C^1$ smoothness of each unilateral slice $a_i \mapsto u_i(a_i, a_{-i})$ (via Theorem 2).
- **Counterexample & Regularity Specification in Lean (`MultiplayerGames.lean`)**:
  - Counterexample: `Papers.arxiv_2604_12045.discontinuousIncaveSliceU` defines on $\mathbb{R} \times \mathbb{R}$
    $$u_0(a_0, a_1) = -(a_0 - \mathbf{1}_{a_1 > 0})^2, \qquad u_1(a_0, a_1) = -\bigl(a_1 - (a_0 - \tfrac{1}{2})\bigr)^2.$$
    Theorem `Papers.arxiv_2604_12045.discontinuousIncaveSlice_counterexample` proves that every unilateral slice $a_i \mapsto u_i(a_i, a_{-i})$ is $C^1$ (`ContDiff ℝ 1`), incave (`IsIncaveEucl` / `VariationalAnalysis.IsDiffIncave`), and decreasing at infinity (`VariationalAnalysis.DecreasingAtInfinity`), yet $\mathrm{BR}_0$ fails `UpperHemicontinuous` (Lemma 5), and on the nonempty compact connected strategically compact box $K = [0, 1] \times [-\tfrac{1}{2}, \tfrac{1}{2}]$, the best-response graph (Lemma 7), $\lambda(K)$ (Proposition 5), and $R(K)$ (Proposition 6) are all disconnected.
  - Amended definition: `Papers.arxiv_2604_12045.IsIncaveGame` includes `(∀ i, Continuous (u i))` and `(∀ i aMinus, ContDiff ℝ 1 (fun x ↦ u i (insertAction i x aMinus)))` matching the regularity used throughout `chapters/appendix.tex:387-501`.

---

### 6. Monotone Concave Scalar Composition Remark (Section 2, `chapters/sublevel.tex:11-12`)

- **Source (`arXiv:2604.12045v1`)**: Lines 11–12 of `chapters/sublevel.tex` note in passing that invex (resp. incave) functions sharing the same $\eta$ are closed under composition with monotone increasing convex (resp. monotone decreasing concave) functions. Composing an incave function $f$ with a monotone *decreasing* concave $\varphi$ reverses the inequality direction.
- **Counterexample & Valid Composition Laws in Lean (`Sublevel.lean`)**:
  - `Papers.arxiv_2604_12045.not_isIncaveEucl_comp_antitone_concaveOn_counterexample` shows $f(x) = -x^2$ is incave and $\varphi(t) = -t$ is differentiable, monotone decreasing, and concave, whereas $(\varphi \circ f)(x) = x^2$ is not incave.
  - Both valid composition laws are proved in `IsIncaveEucl.comp_monotone_concaveOn` (incave composed with monotone *increasing* concave is incave) and `IsInvexEucl.comp_antitone_concaveOn` (invex composed with monotone *decreasing* concave is incave).

---

### 7. Intermediate Display Typos in Appendix Proof Calculations (`chapters/appendix.tex:116, 120, 162, 164, 166, 207, 223, 414, 435-438`)

None of the following proof-level display typos alter the truth of the corresponding proposition or example statements in `arXiv:2604.12045v1`, which hold verbatim and are proved in full:

1. **Verification of Figure 3 (Appendix A.7, `chapters/appendix.tex:116, 120, 162, 164, 166`)**:
   - Line 116 writes $3\sin^2(a)\cos(2b)$ instead of $3\sin^2(a)\sin(2b)$ in $\nabla_y f(x, y)$, line 120 writes $\sin(2a)$ instead of $\cos(2a)$ in $|\nabla_{xx} f(x, y)|$, line 162 writes $+10\sin(2b)$ (with $\cos(2b)$) instead of $-10\sin(2b)$ (with $\sin(2b)$), and lines 164–166 write $\mu_1$ and $\max_x$ for $\mu_2$ and $\max_y$.
   - In `NonconvexMinimax.lean`, `sineTwoSidedPLFn_gradY_formula_discrepancy` and `sineTwoSidedPLFn_hessianXX_formula_discrepancy` witness the formula differences, while `satisfiesTwoSidedPL_sineTwoSidedPLFn` and `saddleSet_eq_minimaxSet_eq_maximinSet_sineTwoSidedPLFn` verify the exact claims of Figure 3 using the true derivatives.
2. **Verification of Example 2 (Appendix A.8, `chapters/appendix.tex:195, 207, 223`)**:
   - Lines 207 and 223 insert a factor of $2$ ($2\mu_y$ and $2\mu_x$, carried over from Definition 3.3) when checking the local PL and growth assumption in Appendix B, which has no factor of $2$ (`appendix.tex:696, 700`). With the Appendix B assumption as stated, the paper's constants $\mu_y = 4/e$ and $\mu_x = 1$ hold directly (`localPLAndGrowthMinimax_expLocalPLFn`), whereas $2\mu_y = 8/e$ fails at $(2, 2)$ (`expLocalPLFn_proof_factor_two_discrepancy` in `MinimaxHolder.lean`).
3. **Proofs of Lemma 5 (`chapters/appendix.tex:414`) and Lemma 6 (`chapters/appendix.tex:435-438`)**:
   - Line 414 cites superlevel connectedness of $u_i(\cdot, \bar{a}_{-i})$ where the perturbed slice $u_i(\cdot, a_{-i})$ is needed (`upperHemicontinuous_brOp` in `MultiplayerGames.lean`).
   - Lines 435–438 apply local growth from the local PL and growth assumption in Appendix B at $\overline{y}$ even when $d(\overline{y}, \mathrm{BR}_y(x_\delta)) \ge \delta_{\overline{x}}^{(y)}$; preconnectedness of $\{y \mid f(x_\delta, y) \ge f(x_\delta, \overline{y})\}$ furnishes an intermediate point inside $\mathbb{B}_{\delta_{\overline{x}}^{(y)}}(\mathrm{BR}_y(x_\delta))$, establishing Lemma 6 with zero extra hypotheses (`lowerHemicontinuousAt_bestResponseY_of_localPL` in `MinimaxHolder.lean`).

## Source & Attribution

- **Title**: *On the Connectedness of Sublevel Sets in Invex Optimization*
- **Author(s)**: Vinzenz Thoma, Zebang Shen, Niao He
- **Copyright**: Copyright © 2026 Vinzenz Thoma, Zebang Shen, Niao He (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.12045 (`arXiv:2604.12045v1`, submitted 2026-04-13, updated 2026-04-15); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Structure

All results are exported through `Papers/arxiv_2604_12045.lean` (`Papers.arxiv_2604_12045`) and organized into seven modules:

1. **`Papers/arxiv_2604_12045/Sublevel.lean`** — *Section 2 & $\alpha$-PL Growth (`chapters/sublevel.tex`, `chapters/appendix.tex:526-596`)*:
   - Differentiable invex and incave functions on `EuclideanSpace ℝ (Fin n)` (`IsInvexEucl`, `IsIncaveEucl`), equivalence with every stationary point being a global extremum (`isInvexEucl_iff_forall_gradient_eq_zero_isMinOn`, `isIncaveEucl_iff_forall_gradient_eq_zero_isMaxOn`), shared-kernel cone closure, and monotone convex/concave scalar composition.
   - Planar witness $f(x, y) = \frac{1}{1 + e^{-x}}(y^2 - 1)^2$ (`figInvexCounterexample`, Figure 1) with disconnected global minimizer set $\mathbb{R} \times \{-1, 1\}$.
   - Katriel's topological mountain pass theorem (`katriel_mountain_pass_eucl`, Theorem 1), separating-barrier construction (`exists_separator_of_not_isPreconnected_sublevel`, Figure 2), connectedness of sublevel sets and global minima of $C^1$ invex functions increasing at infinity (`isPreconnected_sublevel_invex`, `isConnected_sublevel_invex`, `isConnected_globalMinima_invex`, Theorem 2), dual superlevel/maxima corollaries, and open-domain sublevel connectedness (`isConnected_sublevelOn_invex`).
   - Differentiable local and global $\frac{\alpha}{\alpha - 1}$-growth from $\alpha$-PL (`hasLocalAlphaGrowth_of_hasLocalAlphaPLEucl`, `hasAlphaGrowth_of_hasAlphaPLEucl`, Lemma 9) and connectedness under $\alpha$-PL ($\alpha > 1$) with bounded global minimizers (`isPreconnected_sublevel_alphaPL`, `isConnected_sublevel_alphaPL`, `isConnected_globalMinima_alphaPL`, Proposition 1).

2. **`Papers/arxiv_2604_12045/BestResponse.lean`** — *Set-Valued Best-Response Regularity & Topological Lemmas (`chapters/games.tex:81-87`, `chapters/appendix.tex:324-385, 417-431, 503-530, 605-612`)*:
   - Metric $\varepsilon$-thickening, open-set, ball, and infimum-distance characterizations of Mathlib's `UpperHemicontinuous` / `UpperHemicontinuousAt` (`upperHemicontinuousAt_iff_thickening`, Definition A.2) and `LowerHemicontinuousAt` (`lowerHemicontinuousAt_iff_ball`, `lowerHemicontinuousAt_iff_infDist`, Definition A.3), plus connected images under upper hemicontinuous compact-connected correspondences (`isConnected_imageOn_of_upperHemicontinuous`).
   - Local inner Hölder and Lipschitz continuity (`IsLocallyInnerHolderAt`, `IsLocallyInnerLipschitzAt`, Definition 3.2 and Appendix B), residual-based local error bounds (`HasLocalErrorBoundOn`, `isLocallyInnerLipschitzAt_of_hasLocalErrorBoundOn`), parametric uniform continuity on compact slices (`uniformCont_compact_slice`, Lemma 4), and antitone continuum intersections (`isContinuum_iInter_antitone`, Lemma 8).

3. **`Papers/arxiv_2604_12045/MinimaxGames.lean`** — *Section 3.1 & Minimax Auxiliary Results (`chapters/games.tex:16-145`, `chapters/appendix.tex:11-75, 262-350`)*:
   - Standing invex-incave minimax structure (`InvexIncaveMinimax`, Assumption 1), primal/dual objectives (`primalObj`, `dualObj`), optimal sets (`primalOptSet`, `dualOptSet`), best-response correspondences (`bestResponseX`, `bestResponseY`), minimax/maximin/saddle sets (`minimaxSet`, `maximinSet`, `saddleSet`, Definition 3.1), and zero-sum Nash equilibrium equivalence (`mem_saddleSet_iff_isNashEquilibrium`).
   - Saddle-point interchangeability (`saddleSet_interchangeability`, Lemma 1), product structure $E = X \times Y$ (`saddleSet_eq_prod`, Lemma 2), and connectedness of $\underline{M} \cup \overline{M}$ (`isConnected_minimaxSet_union_maximinSet`, Proposition 2).
   - Connectedness and coincidence $E = \underline{M} = \overline{M}$ under local inner Lipschitz continuity (`eq_and_isConnected_of_isLocallyInnerLipschitzAt`, Definition 3.2, Theorem 3), local error bounds (`HasSliceLocalErrorBound`, `HasJointLocalErrorBound`, `eq_and_isConnected_of_hasJointLocalErrorBound`, Lemma 3), and the two-sided PL condition (`SatisfiesTwoSidedPL`, `eq_and_isConnected_of_satisfiesTwoSidedPL`, Definition 3.3, Proposition 3).

4. **`Papers/arxiv_2604_12045/NonconvexMinimax.lean`** — *Nonconvex-Nonconcave Two-Sided PL Example (`chapters/games.tex:134-141`, `chapters/appendix.tex:102-168`)*:
   - Full analytic verification of $f(x, y) = a^2 + 3 \sin^2(b)\sin^2(a) - 4b^2 - 10\sin^2(b)$ (`sineTwoSidedPLFn`, Figure 3, Appendix A.7): $C^1$ smoothness, global $28$-Lipschitz partial gradients, trigonometric bounds $\sin t \ge -t/4$ ($t \ge 0$) and $3u + c\sin u \ge 0$ ($u \ge 0$, $0 \le c \le 10$), two-sided PL with $(\mu_1, \mu_2) = (1/32, 1/7)$, slicewise nonconvexity/nonconcavity, and $E = \underline{M} = \overline{M} = [-1, 1] \times [-1, 1]$.

5. **`Papers/arxiv_2604_12045/MinimaxHolder.lean`** — *Appendix B & Local-PL Example (`chapters/appendix.tex:170-246, 417-462, 600-750`)*:
   - Envelope differentiability $\nabla F(\bar{x}) = \nabla_x f(\bar{x}, \bar{y})$ and connectedness $E = \underline{M} = \overline{M}$ under local inner $\alpha$-Hölder continuity with $\alpha_x, \alpha_y > 1/2$ and locally Lipschitz $\nabla f$ (`hasFDerivAt_primalObj_of_isLocallyInnerHolderAt`, `eq_and_isConnected_of_isLocallyInnerHolderAt`, Appendix B, Theorem 4).
   - Upper and lower hemicontinuity of $\mathrm{BR}_y$ on $X$ and $\mathrm{BR}_x$ on $Y$ (`InvexIncaveMinimax.upperHemicontinuous_bestResponseY`, `lowerHemicontinuousAt_bestResponseY_of_localPL`, `lowerHemicontinuousAt_bestResponseX_of_localPL`, Definition A.2, Definition A.3, Lemma 6) and $(\alpha - 1)$-Hölder continuity plus connectedness under local $\alpha$-PL and $\frac{\alpha}{\alpha - 1}$-growth for $\alpha_x, \alpha_y > 3/2$ (`LocalPLAndGrowthMinimax`, `eq_and_isConnected_of_localPLAndGrowthMinimax`, Appendix B, Proposition 7).
   - Full verification of $f(x, y) = a^2 \exp(-b^2) - b^2$ (`expLocalPLFn`, Example 2, Appendix A.8), including failure of global two-sided PL (`not_exists_satisfiesTwoSidedPL_expLocalPLFn`) and $E = \underline{M} = \overline{M} = [-1, 1] \times [-1, 1]$.

6. **`Papers/arxiv_2604_12045/PotentialGames.lean`** — *Section 3.2 Game Carriers, Incave Potential Games & Economic Games (`chapters/games.tex:148-186, 222-238`, `chapters/appendix.tex:79-83`)*:
   - $n$-player Euclidean game carriers (`JointAction`, `OpponentProfile`, `piMinus`, `insertAction`), best-response correspondences (`brAt`, `brOp`), Nash equilibrium sets (`nashSet`), and iterative rationalizability operators (`jointBestResponseMap`, `ratK`, `rationalizableSet`).
   - Incave potential games (`IsIncavePotentialGame`), exact-potential integration along unilateral segments (`isExactPotential_of_isIncavePotentialGame`), nonemptiness and connectedness of Nash equilibria (`isConnected_nashSet_of_isIncavePotentialGame`, Proposition 4), and shared-reward economic games (`econUtility`, `econPotential`, `econIncaveCounterexample`, `isConnected_nashSet_econ_of_decreasingAtInfinity`, `isConnected_nashSet_econ_of_coercive`, Example 1).

7. **`Papers/arxiv_2604_12045/MultiplayerGames.lean`** — *Section 3.3 Incave Games & Rationalizability (`chapters/games.tex:190-250`, `chapters/appendix.tex:84-96, 387-415, 465-501`)*:
   - $n$-player incave games (`IsIncaveGame`, Definition 3.6, explicitly recording joint continuity and slice $C^1$ regularity alongside `discontinuousIncaveSlice_counterexample`) and disconnected Nash equilibria in two-player concave games (`figNashLiteralU`, `figNashFixedU`, Figure 4).
   - Upper hemicontinuity of best-response maps (`upperHemicontinuous_brOp`, Lemma 5), connectedness of best-response graphs (`isConnected_graphOn_brOp`, Lemma 7), connectedness of $(S, k)$-rationalizable sets (`isConnected_ratK`, Proposition 5), and continuum $K$-rationalizable sets (`isContinuum_rationalizableSet_of_isConnected`, Definition 3.7, Proposition 6).
