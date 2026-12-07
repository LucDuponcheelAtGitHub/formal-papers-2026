# Local-Minima-Preserving Continuous Relaxation of Ising Problems (`arXiv:2606.30333v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, combinatorial reductions, continuous relaxation
landscape equivalence, attractor characterizations, physics bridges, and projected-Adam solver
guarantees of `arXiv:2606.30333v1`.

## Formalization Notes

The notes below record six minor statement discrepancies encountered while formalizing
`arXiv:2606.30333v1` (*Local-Minima-Preserving Continuous Relaxation of Ising Problems* by Debraj
Banerjee, Santanu Mahapatra, and Kunal N. Chaudhury). All six items concern minor sign, boundary,
or constant slips in remarks, algorithm pseudocode, or prose restatements; the main Landscape
Equivalence Theorem (Theorem 3.13) and its supporting lemmas (Lemma B.3, Lemma 3.7, Lemma 3.9,
Lemma 3.11) hold as stated. Each item below cites the exact location in `arXiv:2606.30333v1`
(`arxiv_paper.tex`), provides a compiling Lean counterexample on a genuine nonzero Ising coupling
matrix satisfying the paper's standing assumptions, and points to the sharp amended theorem.

---

### 1. Algorithm 1 Step 12 — Inequality Direction in Corner Acceptance

- **Compiled source location (`arXiv:2606.30333v1`)**: `arxiv_paper.tex`, Section 3.4, Algorithm 1,
  Step 12 (line 570) and accompanying text (line 582).
- **Source statement**: After rounding $\mathbf{s}^{(T)} = \mathrm{sign}(\mathbf{x}^{(T)})$, setting
  $\mathbf{y}^{(T)} = \lambda \mathbf{s}^{(T)} \in \lambda \mathbb{H}_n$, and evaluating
  $\mathbf{g}(\mathbf{y}^{(T)}) = \nabla \mathcal{H}(\mathbf{y}^{(T)})$, Step 12 tests
  $$\mathbf{y}^{(T)} \odot \mathbf{g}(\mathbf{y}^{(T)}) \ge \mathbf{0}$$
  to certify that $\mathbf{y}^{(T)}$ is a continuous local minimum of $\mathcal{H}$ on
  $\lambda \mathbb{Q}_n$ and hence $\mathbf{s}^{(T)} \in \mathrm{loc}_{\mathbb{H}_n}(\mathcal{E})$.
- **Note**: Because $\nabla \mathcal{H}(\mathbf{y}) = -\mathbf{J}\mathbf{y} + f_\theta'(\mathbf{y})$,
  we have $y_i g_i(\mathbf{y}) = -y_i (\mathbf{J}\mathbf{y})_i + \lambda f_\theta'(\lambda)$, which flips
  the sign of the discrete stationarity term $s_i (\mathbf{J}\mathbf{s})_i \ge 0$. By Lemma B.3,
  local minimality at a hypercube vertex requires $y_i \partial_i \mathcal{H}(\mathbf{y}) \le 0$
  rather than $\ge 0$. On the two-spin ferromagnet
  $\mathbf{J} = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$ ($\gamma(\mathbf{J}) = 1$)
  with $\lambda = 1$ and admissible quartic attractor $\alpha = 1, \beta = 1/4$, the ground state
  $\mathbf{y}_{\min} = (1, 1)$ gives $y_i g_i(\mathbf{y}_{\min}) = -7/4 < 0$ (rejected by $\ge 0$),
  whereas the global maximum $\mathbf{y}_{\max} = (1, -1)$ gives
  $y_i g_i(\mathbf{y}_{\max}) = +1/4 > 0$ (accepted by $\ge 0$).
- **Compiling counterexample**: `Papers.arxiv_2606_30333.erratum_step12_sign_witness` in
  `Papers/arxiv_2606_30333/MiPCRIM.lean`.
- **Formalized statement**: `Papers.arxiv_2606_30333.IsAcceptedCorner` ($\mathbf{y} \odot \mathbf{g}(\mathbf{y}) \le \mathbf{0}$),
  proved equivalent to continuous and one-flip local optimality in
  `Papers.arxiv_2606_30333.isAcceptedCorner_iff_mem_contLocalMinSet` and
  `Papers.arxiv_2606_30333.isAcceptedCorner_toLp_smul_iff_isOneFlipLocalMin`
  (`Papers/arxiv_2606_30333/MiPCRIM.lean`).

---

### 2. Remark 3.8 — Boundary Equality $\alpha = 3 \beta \lambda^2$ for Open-Interval Concavity

- **Compiled source location (`arXiv:2606.30333v1`)**: `arxiv_paper.tex`, Section 3.3, Remark 3.8
  (lines 471–472).
- **Source statement**: For the quartic attractor $f_{\theta_2}(x) = \frac{\beta}{4} x^4 - \frac{\alpha}{2} x^2$
  ($k = 1$, $\beta > 0$, $\lambda > 0$), the open-interval concavity condition
  $f_\theta''(x) < 0$ for all $|x| < \lambda$ (Eq. (21)) is stated to hold
  *"if and only if $\alpha > 3 \beta \lambda^2$"*.
- **Note**: Since $f_{\theta_2}''(x) = 3 \beta x^2 - \alpha$ and $x^2 < \lambda^2$ strictly on
  the open interval $|x| < \lambda$, at the boundary value $\alpha = 3 \beta \lambda^2$ one still has
  $3 \beta x^2 - 3 \beta \lambda^2 = 3 \beta (x^2 - \lambda^2) < 0$ for every $|x| < \lambda$. For
  instance, on $3 \mathbf{J}_{\mathrm{ferro}}$ ($\gamma = 3$) with $\lambda = 1, \beta = 1, \alpha = 3$,
  $f_{\theta_2}$ satisfies all four admissibility conditions (Eqs. (20)–(23))
  even though $\alpha > 3 \beta \lambda^2$ does not hold.
- **Compiling counterexample**: `Papers.arxiv_2606_30333.erratum_quartic_concavity_boundary_witness` in
  `Papers/arxiv_2606_30333/MiPCRIM.lean`.
- **Formalized statement**: `Papers.arxiv_2606_30333.quarticAttractor_concavity_iff` ($3 \beta r^2 \le \alpha$)
  and `Papers.arxiv_2606_30333.isAdmissibleAttractor_quarticAttractor_iff`
  ($3 \beta r^2 \le \alpha < \beta r^2 + \gamma$) in `Papers/arxiv_2606_30333/Attractors.lean`,
  alongside the sufficient strict-inequality corollary
  `Papers.arxiv_2606_30333.isAdmissibleAttractor_quarticAttractor_of_strict`.

---

### 3. Remark 3.10 — Boundary Derivative of the Mean-Field Attractor $f_{\theta_3}$

- **Compiled source location (`arXiv:2606.30333v1`)**: `arxiv_paper.tex`, Section 3.3, Remark 3.10
  (lines 487–489).
- **Source statement**: For the mean-field annealing attractor
  $f_{\theta_3}(x) = \frac{1}{\beta} \int_0^x \tanh^{-1}(t / \lambda)\,dt - \frac{\alpha}{2} x^2$,
  boundary attraction $f_{\theta_3}'(\lambda) < 0$ (Eq. (22)) is stated
  to hold *"when $\alpha \beta \lambda > \tanh^{-1}(1)$"*.
- **Note**: On $\mathbb{R}$, $\tanh y < 1$ for every $y \in \mathbb{R}$, so $1$ is outside the
  real domain $(-1, 1)$ of $\tanh^{-1}$; moreover, as $x \to \lambda^-$,
  $f_{\theta_3}'(x) = \frac{1}{\beta} \tanh^{-1}(x / \lambda) - \alpha x \to +\infty$ for every
  $\alpha \in \mathbb{R}$ and $\beta, \lambda > 0$, and $f_{\theta_3}$ admits no finite derivative at
  $x = \lambda$.
- **Compiling counterexample**: `Papers.arxiv_2606_30333.not_hasDerivAt_mfaAttractor_radius`,
  `Papers.arxiv_2606_30333.tendsto_deriv_mfaAttractor_nhdsLT` (`Papers/arxiv_2606_30333/Attractors.lean`),
  and `Papers.arxiv_2606_30333.erratum_mfa_boundary_witness` (`Papers/arxiv_2606_30333/MiPCRIM.lean`).
- **Formalized statement**: `Papers.arxiv_2606_30333.hasDerivAt_mfaAttractor` and
  `Papers.arxiv_2606_30333.deriv_mfaAttractor` characterize $f_{\theta_3}'$ on the open interval
  $|x| < \lambda$, while `Papers.arxiv_2606_30333.tendsto_deriv_mfaAttractor_nhdsLT` and
  `Papers.arxiv_2606_30333.not_hasDerivAt_mfaAttractor_radius` establish $+\infty$ divergence and
  non-differentiability at $x = \lambda$.

---

### 4. Remark 3.14 — Factor of $1/2$ in Admissibility of the Quadratic Attractor $f_{\theta_1}$

- **Compiled source location (`arXiv:2606.30333v1`)**: `arxiv_paper.tex`, Section 3.3, Remark 3.14
  (line 519).
- **Source statement**: *"The quadratic attractor $f_{\theta_1}$ is admissible iff $0 < \alpha < \gamma$."*
- **Note**: Eq. (12) defines $f_{\theta_1}(x) = -\theta x^2$, so
  $f_{\theta_1}'(\lambda) = -2 \theta \lambda$. As noted earlier in Remark 3.12 (line 504),
  the robustness condition $f_{\theta_1}'(\lambda) + \lambda \gamma > 0$ is $\theta < \gamma / 2$
  (corresponding to $0 < \alpha < \gamma$ only under the alternative $\frac{\alpha}{2} x^2$
  normalization of $f_{\theta_2}$). Taking $\theta = 3/4 \in (0, \gamma)$ on the two-spin ferromagnet
  ($\gamma = 1$, $\lambda = 1$) violates admissibility and creates a spurious continuous local minimum
  at $(1, -1)$ whose sign vector is not a discrete one-flip local minimum.
- **Compiling counterexample**: `Papers.arxiv_2606_30333.erratum_quad_param_witness` in
  `Papers/arxiv_2606_30333/MiPCRIM.lean`.
- **Formalized statement**: `Papers.arxiv_2606_30333.isAdmissibleAttractor_quadAttractor_iff`
  ($0 < \theta \land \theta < \gamma / 2$) in `Papers/arxiv_2606_30333/Attractors.lean`.

---

### 5. Appendix B.5 (Theorem 3.13 Re-statement) — Implicit Corner Condition in Prose Sign Equivalence

- **Compiled source location (`arXiv:2606.30333v1`)**: `arxiv_paper.tex`, Appendix B.5, lines 1197
  and 1215.
- **Source statement**: After stating the displayed set equality
  $\mathrm{loc}_{\lambda \mathbb{Q}_n}(\mathcal{H}) = \lambda \mathrm{loc}_{\mathbb{H}_n}(\mathcal{E})$,
  the prose paraphrase writes:
  $$\mathbf{x}^* \in \mathrm{loc}_{\lambda \mathbb{Q}_n}(\mathcal{H}) \iff \mathrm{sign}(\mathbf{x}^*) \in \mathrm{loc}_{\mathbb{H}_n}(\mathcal{E}).$$
- **Note**: Section 2 (line 250) defines $\mathrm{sign}(\cdot)$ on $\mathbb{R}^n$ to map all
  nonnegative entries to $+1$ (so $\mathrm{sign}(\mathbf{0}) = \mathbf{1}$). For an interior point
  such as $\mathbf{x}^* = \mathbf{0} \in \lambda \mathbb{Q}_n$ on the two-spin ferromagnet,
  $\mathrm{sign}(\mathbf{0}) = (1, 1) \in \mathrm{loc}_{\mathbb{H}_2}(\mathcal{E})$, whereas
  $\mathbf{0} \notin \mathrm{loc}_{\lambda \mathbb{Q}_2}(\mathcal{H})$ by Lemma 3.7. The reverse
  implication requires restricting $\mathbf{x}^*$ to the corner set $\lambda \mathbb{H}_n$.
- **Compiling counterexample**: `Papers.arxiv_2606_30333.erratum_prose_signVec_origin_witness` in
  `Papers/arxiv_2606_30333/MiPCRIM.lean`.
- **Amended statements**: `Papers.arxiv_2606_30333.contLocalMinSet_eq_smul_isingLocalMinSet` (the exact
  displayed set equality), `Papers.arxiv_2606_30333.mem_contLocalMinSet_iff_mem_scaledSpinCube_and_signVec`
  (adding $\mathbf{x}^* \in \lambda \mathbb{H}_n$), and
  `Papers.arxiv_2606_30333.mem_contLocalMinSet_iff_signVec_of_mem_scaledSpinCube` (for
  $\mathbf{x}^* \in \lambda \mathbb{H}_n$) in `Papers/arxiv_2606_30333/LandscapeEquivalence.lean`.

---

### 6. Appendix E — Strict Radius Bound Needed for Nonempty $\alpha$-Interval

- **Compiled source location (`arXiv:2606.30333v1`)**: `arxiv_paper.tex`, Appendix E, displayed
  equation at line 1341.
- **Source statement**: To sample parameters satisfying $3 \beta \lambda^2 < \alpha < \beta \lambda^2 + \gamma$,
  Appendix E sets
  $$\lambda = \sqrt{\frac{\gamma}{2\beta}}, \qquad \alpha \in (3 \beta \lambda^2, \beta \lambda^2 + \gamma).$$
- **Note**: At $\lambda = \sqrt{\gamma / (2 \beta)}$, both endpoints equal $\frac{3}{2} \gamma$:
  $3 \beta \lambda^2 = \frac{3}{2} \gamma = \beta \lambda^2 + \gamma$, so the open interval
  $(3 \beta \lambda^2, \beta \lambda^2 + \gamma)$ is empty (consistent with Table 3 in Appendix F.1,
  where e.g. G4 uses $\gamma = 0.2, \beta = 5, \lambda \approx 0.0707 < \sqrt{0.2 / 10} \approx 0.1414$).
  Strict inequality $0 < \lambda < \sqrt{\gamma / (2 \beta)}$ (or $\gamma_0 < \gamma$ when setting
  $\lambda = \sqrt{\gamma_0 / (2 \beta)}$) is required for the open interval to be nonempty.
- **Compiling counterexample**: `Papers.arxiv_2606_30333.adaptiveInterval_eq_empty_at_sqrt`
  (`Papers/arxiv_2606_30333/Attractors.lean`) and
  `Papers.arxiv_2606_30333.erratum_adaptive_sqrt_empty_witness` (`Papers/arxiv_2606_30333/MiPCRIM.lean`).
- **Amended statements**: `Papers.arxiv_2606_30333.adaptiveInterval_nonempty_of_lt_sqrt`
  (`Papers/arxiv_2606_30333/Attractors.lean`),
  `Papers.arxiv_2606_30333.isAdmissibleAttractor_quartic_of_adaptive`, and
  `Papers.arxiv_2606_30333.contLocalMinSet_quartic_of_adaptive` (`Papers/arxiv_2606_30333/MiPCRIM.lean`).

## Source & Attribution

- **Title**: *Local-Minima-Preserving Continuous Relaxation of Ising Problems*
- **Authors**: Debraj Banerjee, Santanu Mahapatra, Kunal N. Chaudhury
- **Copyright**: `Copyright 2026 by the author(s).` (retained from the ICML 2026 publication style
  of the preprint under the Creative Commons license below)
- **Source**: <https://arxiv.org/abs/2606.30333> (`arXiv:2606.30333v1`, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical summary <https://creativecommons.org/licenses/by/4.0/> and full legal code
  <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Disclaimer of Warranties**: Pursuant to Section 5 of `CC BY 4.0`, the original work is provided
  "as-is" and "as-available" without representations or warranties of any kind (see
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: All Lean 4 modules under `Papers/arxiv_2606_30333/`,
  `Papers/arxiv_2606_30333.lean`, and `README.md` (including `## Formalization Notes`) constitute
  an AI-generated formalization adapted from the source preprint `arXiv:2606.30333v1`: mathematical
  definitions, lemmas, propositions, theorems, remarks, and algorithmic optimality steps were
  translated into machine-checked Lean 4 statements and proofs, with six minor statement
  discrepancies documented and repaired in `## Formalization Notes`. No endorsement by, or
  affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable mathematical definition, remark, lemma, proposition, theorem, reduction, physics
connection, and algorithmic optimality guarantee in `arXiv:2606.30333v1` is formalized inside
`namespace Papers.arxiv_2606_30333` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) — no external axiom extensions or unproven conjectures are
assumed:

- **Discrete Ising models, Hamming neighborhood, rigidity, and margin** (`Section 2`,
  `Section 3.3`, `Appendix B`): homogeneous and external-field Ising energies, radius-`1` Hamming
  balls, one-flip local minima, coordinate stationarity `s ⊙ (J s) ≥ 0`, synchronization score
  `sync(s)`, the rigidity lemma (`s ⊙ (J s) ≥ 0` on all spins implies `J = 0`), positivity and
  scalar homogeneity of the violation margin `γ(J)`, and finite-precision (`10^{-b}`), integer, and
  half-integer margin lower bounds.
- **Combinatorial reductions and semidefinite bounds** (`Section 2`, `Section 3.3`, `Appendix A`,
  `Appendix C`): `(n + 1)`-spin homogeneous reduction of external-field Ising models preserving
  ground states in both directions; weighted graph MAX-CUT spin bijection, exact cut-to-Ising
  energy identity, one-vertex cut exchange optimality, and Goemans–Williamson SDP relaxation bounds;
  Number Partitioning Problem (NPP) discriminant, squared-discriminant Ising equivalence, and
  one-element exchange optimality.
- **Continuous hypercube optimality and Landscape Equivalence Theorem** (`Section 3.1–3.3`,
  `Appendix B`): scaled hypercubes `[-λ, λ]^n`, corner sets `{-λ, λ}^n`, coordinatewise `sign`
  projection, first-order necessary and strict sufficient vertex optimality conditions, admissible
  twice-differentiable attractors, strict interior concavity corner localization, discrete-to-continuous
  inclusion, continuous-to-discrete recovery, and the Landscape Equivalence Theorem
  `loc_{λ Q_n}(H) = λ loc_{H_n}(E)`.
- **Physics-inspired attractor families and bridges** (`Section 3.2–3.3`, `Appendix D`,
  `Appendix E`): exact admissibility characterizations for the quadratic attractor `f_{θ₁}` and
  quartic polynomial attractor `f_{θ₂}`, failure of interior concavity and boundary
  differentiability at `λ` for the mean-field annealing attractor `f_{θ₃}`, static uniform-detuning
  Kerr-nonlinear parametric oscillator (KPO) Hamiltonian reduction to `f_{θ₂}`, equivalence between
  interior stationary points of `H` under `f_{θ₃}` and fixed points of the mean-field annealing
  self-consistency equation, and adaptive parameter-interval admissibility.
- **MiP-CRIM projected-Adam solver** (`Section 3.4`, `Algorithm 1`): deterministic inner-epoch
  rollouts combining Kingma–Ba Adam updates (`Optimization.adamStep`) with Euclidean box projection
  onto `[-λ, λ]^n` (`Set.projIcc`), repaired Step 12 corner acceptance certifying one-flip local
  optimality and `sync(s) = 1`, argmin selection over accepted candidates, and a non-vacuous
  frustrated `3`-vertex weighted MAX-CUT witness.

**Scope boundaries**:
- Empirical numerical benchmark tables and runtime scaling plots (`Section 4`, `Appendix F`) report
  floating-point GPU experiments on random/G-set instances and are outside formal theorem scope.
- In `Algorithm 1` (Step 15), the inter-epoch Gaussian basin-hopping perturbation
  `x^{in} ~ N(y^{(T)}, σ I)` is an exploration heuristic; each epoch's rollout
  `mipCrimAdamRollout` and corner-acceptance certification `isAcceptedCorner_toLp_smul_iff_isOneFlipLocalMin`
  are formalized parametrically for arbitrary epoch initializations `xIn : EuclideanSpace ℝ (Fin n)`.

## Module Mapping

| Source section / appendix | Lean module | Principal declarations |
|:--- |:--- |:--- |
| Section 2, Section 3.3, Appendix B (Eqs. (1)–(2), Definition 3.1, Lemma 3.3, Eq. (29), Eq. (19), Proposition 3.4, Remark 3.5, Lemma B.1) | `Papers/arxiv_2606_30333/IsingModel.lean` | `IsCouplingMatrix`, `isingEnergy`, `isingExtEnergy`, `hammingBallOne`, `IsOneFlipLocalMin`, `isOneFlipLocalMin_iff_coord_nonneg`, `syncScore_eq_one_iff`, `coupling_eq_zero_of_forall_isIsingSpinVec_nonneg`, `isingMargin_pos`, `lsb_le_isingMargin` |
| Section 2, Section 3.3, Appendix B (Definition 3.6, Lemma B.3) | `Papers/arxiv_2606_30333/HypercubeOpt.lean` | `scaledCube`, `scaledSpinCube`, `signVec`, `mul_fderiv_single_nonpos_of_isLocalMinOn`, `isStrictLocalMinOn_of_mul_fderiv_single_neg`, `IsAdmissibleAttractor` |
| Section 2, Section 3.3, Appendix A, Appendix C (Remark 2.1, Proposition A.1, Eq. (3), Remark 3.2, GW-SDP relaxation, Eqs. (4)–(6)) | `Papers/arxiv_2606_30333/Reductions.lean` | `homCouplingMatrix`, `isingExtEnergy_min_of_homCouplingMatrix_min`, `cutValue_eq_sub_isingEnergy`, `isOneFlipLocalMin_maxCut_iff`, `IsGWSdpFeasible`, `cutValue_le_gwSdp_bound`, `nppDiscriminant_sq_eq`, `isOneFlipLocalMin_npp_iff` |
| Section 3.1–3.3, Appendix B (Eqs. (9)–(10), Lemma 3.7, Lemma 3.9, Lemma 3.11, Theorem 3.13) | `Papers/arxiv_2606_30333/LandscapeEquivalence.lean` | `relaxedHamiltonian`, `contLocalMinSet`, `fderiv_relaxedHamiltonian_single`, `contLocalMinSet_subset_scaledSpinCube`, `smul_isingLocalMinSet_subset_contLocalMinSet`, `contLocalMinSet_subset_smul_isingLocalMinSet`, `contLocalMinSet_eq_smul_isingLocalMinSet` |
| Section 3.2–3.3, Appendix E (Eqs. (12)–(14), Remarks 3.8, 3.10, 3.12, 3.14, Eq. (28)) | `Papers/arxiv_2606_30333/Attractors.lean` | `quadAttractor`, `isAdmissibleAttractor_quadAttractor_iff`, `polyAttractor`, `quarticAttractor`, `quarticAttractor_concavity_iff`, `isAdmissibleAttractor_quarticAttractor_iff`, `mfaAttractor`, `exists_secondDeriv_pos_mfaAttractor`, `not_hasDerivAt_mfaAttractor_radius`, `adaptiveInterval_nonempty_of_lt_sqrt` |
| Section 3.4, Appendix D, Appendix E (Algorithm 1, KPO Hamiltonian reduction, mean-field fixed-point equation, adaptive hyperparameter tuning) | `Papers/arxiv_2606_30333/MiPCRIM.lean` | `kpoHamiltonian_zero_quadrature_eq`, `fderiv_relaxedHamiltonian_mfaAttractor_eq_zero_iff`, `contLocalMinSet_quartic_of_adaptive`, `projScaledCube`, `mipCrimAdamRollout`, `IsAcceptedCorner`, `isAcceptedCorner_toLp_smul_iff_isOneFlipLocalMin`, `exists_min_isingEnergy`, `frustratedTriangle_mipCrim_witness` |
| Top-level re-export | `Papers/arxiv_2606_30333.lean` | Public umbrella exporting all six modules |
