# Quantitative Stability of the Betke-Henk-Wills Conjecture (`arXiv:2603.00007v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Local Stability and Quantitative Bounds for the Betke-Henk-Wills Conjecture* (TeX title: *Quantitative Stability of the Betke-Henk-Wills Conjecture*)
- **Author(s)**: Chao Wang
- **Copyright**: Copyright © 2026 Chao Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.00007 (`arXiv:2603.00007v2`); arXiv math.MG (2026-03-05)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, intermediate lemmas, propositions, theorems, and remarks in Sections 1–6 of `arXiv:2603.00007v2` inside `namespace Papers.arxiv_2603_00007`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or `sorry`s.

- **Canonical carriers**: `EuclideanSpace ℝ (Fin d)` for $\mathbb{R}^d$, `stdLattice d : Submodule ℤ (EuclideanSpace ℝ (Fin d))` for $\mathbb{Z}^d$, `ConvexBody` with Minkowski `gauge`, `ZLattice.successiveMin` for Minkowski's successive minima $\lambda_i(K, \Lambda)$, and `TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d))` for $SO(d)$.
- **Open conjecture**: The Betke–Henk–Wills conjecture itself (Conjecture 1) is defined as an explicit `Prop` predicate `Papers.arxiv_2603_00007.BetkeHenkWillsConjecture` rather than assumed globally.
- **Statement and proof discrepancies**: Three discrepancies in `arXiv:2603.00007v2`—two localized statement/index errors (Lemma 2 and Theorem 7) and the breakdown of Theorem 5 Step 2 in the mixed-axis regime $\alpha_d < 1 \le \alpha_1$ (which leaves the general-dimension mixed-axis case of Theorem 5 unproved unconditionally without resolving the open Betke–Henk–Wills Conjecture for $m \ge 5$)—are documented below under `## Formalization Notes`, together with compiling Lean counterexamples and repaired/conditional theorems.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2603_00007.BetkeHenkWillsConjecture` (Conjecture 1, `main.tex:88-93` of `arXiv:2603.00007v2`, originally due to Betke–Henk–Wills 1993) is defined as an explicit `Prop` predicate rather than assumed as an axiom. The following exported declarations take `BetkeHenkWillsConjecture` as a conditional hypothesis:
  - `Papers.arxiv_2603_00007.betkeHenkWills_rotatedBox_of_lt_radius_of_bhwConj` (`QuantitativeRadiusAndLp.lean`): proves `BetkeHenkWillsHolds (stdLattice d) (rotatedBox α hα R)` under $\|R - I\|_{\mathrm{op}} < \Delta / R_{\mathrm{diag}}$ conditionally on `BetkeHenkWillsConjecture m`, where `m = Fintype.card {i : Fin d // 1 ≤ α i}` is the active lattice-axis dimension (note that `m = d` is already proved unconditionally by `betkeHenkWills_rotatedBox_of_lt_radius`).
  - `Papers.arxiv_2603_00007.betkeHenkWillsConjecture_mono` (`QuantitativeRadiusAndLp.lean`): proves `BetkeHenkWillsConjecture m` conditionally on `BetkeHenkWillsConjecture d` whenever `m ≤ d`.

## Module & Theorem Map

| Source Item (`main.tex`) | Lean Module | Primary Declarations (`Papers.arxiv_2603_00007.*`) |
| :--- | :--- | :--- |
| Section 1, Conjecture 1 | `Defs.lean` | `latticePointCount`, `bhwProduct`, `BetkeHenkWillsHolds`, `BetkeHenkWillsConjecture` |
| Section 2, Lemma 2 | `Defs.lean`, `SuccessiveMinimaPerturbation.lean` | `bodyOpNorm`, `one_div_one_add_mul_successiveMin_le_map`, `successiveMin_map_le_one_add_mul`, `successiveMin_stdLattice_map_bounds`, `lemma2_transposed_counterexample`, `lemma2_transposed_upper_counterexample` |
| Section 3, Theorem 3 | `Defs.lean`, `BoxAndRotationStability.lean` | `axisBox`, `latticePointCount_axisBox`, `successiveMin_axisBox`, `bhwProduct_axisBox`, `betkeHenkWills_axisBox` |
| Section 4, Theorem 4 | `BoxAndRotationStability.lean` | `rotatedBox`, `successiveMin_rotatedBox_le_of_le_ratio`, `latticePointCount_rotated_intBox_lt`, `strict_betkeHenkWills_rotated_intBox` |
| Section 5, Theorem 5 | `QuantitativeRadiusAndLp.lean`, `Step2Counterexample.lean` | `boxCircumradius`, `boxIsolationDist`, `latticePointCount_rotatedBox_le_of_lt_radius`, `betkeHenkWills_rotatedBox_of_lt_radius`, `betkeHenkWills_rotatedBox_of_lt_radius_two`, `betkeHenkWills_rotatedBox_of_lt_radius_and_ratio`, `betkeHenkWillsConjecture_mono`, `betkeHenkWills_rotatedBox_of_lt_radius_of_bhwConj`, `step2_bhwProduct_counterexample`, `step2_successiveMin_and_bhwProduct_counterexample`, `betkeHenkWills_rotatedBox_mixed_three_witness` |
| Section 5, Remark 6 | `QuantitativeRadiusAndLp.lean` | `unitCube_stability_radius` |
| Section 6, Theorem 7 (Integer Hull Threshold) | `LpDeformationStability.lean` | `lpWeightedBall`, `integerHullThreshold`, `integerHullThreshold_eq_of_one_le`, `latticePointCount_lpWeightedBall_eq`, `latticePointCount_lpWeightedBall_eq_of_ge_threshold`, `latticePointCount_lpWeightedBall_lt_of_int_axis`, `integerHullThreshold_edge_counterexample` |

## Formalization Notes

All citations below refer to the compiled LaTeX source `main.tex` of `arXiv:2603.00007v2`.

### 1. Transposed Perturbation Parameters in Lemma 2 (Eq. (2), `main.tex:101-116`, `arXiv:2603.00007v2`)

- **Source statement**: For an $o$-symmetric convex body $K \subset \mathbb{R}^d$ and $T \in GL(d, \mathbb{R})$ with $\epsilon = \|T - I\|_{\mathrm{op}_K}$ and $\epsilon' = \|T^{-1} - I\|_{\mathrm{op}_K}$, Eq. (2) states
  $$\frac{1}{1 + \epsilon'} \lambda_i(K, \mathbb{Z}^d) \le \lambda_i(TK, \mathbb{Z}^d) \le (1 + \epsilon) \lambda_i(K, \mathbb{Z}^d).$$
- **Mathematical note**: The parameters $\epsilon$ and $\epsilon'$ are transposed between the lower and upper bounds. As derived in the paper's own proof (`main.tex:111-115`), $TK \subseteq (1 + \epsilon)K$ yields $\lambda_i(TK) \ge (1 + \epsilon)^{-1} \lambda_i(K)$, while $T^{-1}K \subseteq (1 + \epsilon')K$ yields $\lambda_i(TK) \le (1 + \epsilon') \lambda_i(K)$.
- **Formalized counterexamples**: `Papers.arxiv_2603_00007.lemma2_transposed_counterexample` ($d = 1$, $K = [-1, 1]$, $T = 2I$, where $(1 + \epsilon')^{-1}\lambda_1(K, \mathbb{Z}) = \frac{2}{3} > \frac{1}{2} = \lambda_1(TK, \mathbb{Z})$) and `Papers.arxiv_2603_00007.lemma2_transposed_upper_counterexample` ($d = 1$, $K = [-1, 1]$, $T = \frac{1}{2}I$, where $\lambda_1(TK, \mathbb{Z}) = 2 > \frac{3}{2} = (1 + \epsilon)\lambda_1(K, \mathbb{Z})$), both verified under all standing hypotheses ($0 \in \operatorname{int}(K)$ and central symmetry) under standard Lean axioms.
- **Repaired formalization**: `Papers.arxiv_2603_00007.successiveMin_stdLattice_map_bounds` (together with the general-lattice bounds `Papers.arxiv_2603_00007.one_div_one_add_mul_successiveMin_le_map` and `Papers.arxiv_2603_00007.successiveMin_map_le_one_add_mul`) establishes
  $$\frac{1}{1 + \epsilon} \lambda_i(K, \mathbb{Z}^d) \le \lambda_i(TK, \mathbb{Z}^d) \le (1 + \epsilon') \lambda_i(K, \mathbb{Z}^d).$$

### 2. Step 2 Functional Monotonicity in Theorem 5 (`main.tex:153-178`, `arXiv:2603.00007v2`)

- **Source statement**: For an axis-aligned box $K_0 = \prod_{i=1}^d [-\alpha_i, \alpha_i]$ with $\alpha_1 \ge \dots \ge \alpha_d > 0$ and $\Delta = \operatorname{dist}(\partial K_0, \mathbb{Z}^d \setminus K_0)$, Theorem 5 assumes $\|R - I\|_{\mathrm{op}} < \Delta / \sqrt{\sum_{i=1}^d \alpha_i^2}$ for $R \in SO(d)$ and states that the Betke–Henk–Wills inequality is maintained (`main.tex:154` writes "strictly maintained", whereas `main.tex:163` proves the non-strict inequality `BetkeHenkWillsHolds`, as equality holds at $R = I$ for integer boxes). Step 2 of the proof (`main.tex:177`) invokes the local estimate from Theorem 4 to deduce $\lambda_i(K_R) \le \lambda_i(K_0)$ and hence $\mathcal{R}(K_R) \ge \mathcal{R}(K_0)$.
- **Mathematical note**: Step 1 (`K_R ∩ ℤ^d ⊆ K_0 ∩ ℤ^d` and $G(K_R, \mathbb{Z}^d) \le G(K_0, \mathbb{Z}^d)$) holds unconditionally (`Papers.arxiv_2603_00007.inter_rotatedBox_stdLattice_subset`, `Papers.arxiv_2603_00007.latticePointCount_rotatedBox_le_of_lt_radius`). In Step 2, however, the local estimate from Theorem 4 (`main.tex:143`) requires $|(R^{-1}e_i)_j| / \alpha_j \le 1 / \alpha_i$, i.e., $\|R - I\|_{\mathrm{op}} \le \alpha_d / \alpha_1$. When $\alpha_d < 1 \le \alpha_1$, the hypothesis $\|R - I\|_{\mathrm{op}} < \Delta / R_{\mathrm{diag}}$ can be much weaker than $\alpha_d / \alpha_1$, allowing the rotated box to tilt off $e_1$ and strictly increase $\lambda_1(K_R)$ while decreasing $\mathcal{R}(K_R)$ below $\mathcal{R}(K_0)$. Moreover, when $m = |\{i : 1 \le \alpha_i\}| \ge 5$ and $\alpha_d \ll 1$, arbitrary $m$-dimensional centrally symmetric convex polytopes arise as $K_R \cap \operatorname{span}\{e_i : 1 \le \alpha_i\}$, linking the unrestricted mixed-axis case directly to the open Betke–Henk–Wills conjecture in dimension $m$.
- **Formalized counterexamples**: `Papers.arxiv_2603_00007.step2_bhwProduct_counterexample` and `Papers.arxiv_2603_00007.step2_successiveMin_and_bhwProduct_counterexample` take $d = 2$, $\alpha = (100, 1/100)$, and $R \in SO(2)$ with $\sin\theta = 1/400$. All standing hypotheses of Theorem 5 hold ($\alpha_0 \ge \alpha_1 > 0$, $0 < \|R - I\|_{\mathrm{op}} \le 1/150 < 99 / (100 \cdot 101) < \Delta / R_{\mathrm{diag}}$), yet $\lambda_1(K_0, \mathbb{Z}^2) \le 1/100 < 1/4 \le \lambda_1(K_R, \mathbb{Z}^2)$ and $\mathcal{R}(K_R) \le 81 < 201 = \mathcal{R}(K_0)$ (while `BetkeHenkWillsHolds (stdLattice 2) K_R` itself still holds).
- **Repaired formalization**:
  - `Papers.arxiv_2603_00007.betkeHenkWills_rotatedBox_of_lt_radius` proves Theorem 5 directly under $\|R - I\|_{\mathrm{op}} < \Delta / R_{\mathrm{diag}}$ in both regimes `(∀ i, 1 ≤ α i)` (where $\Delta / R_{\mathrm{diag}} \le 1 / \alpha_1 \le \alpha_d / \alpha_1$, so Step 2 holds automatically) and `(∀ i : Fin d, 0 < i.1 → α i < 1)` (at most one semi-axis $\ge 1$, including sub-unit boxes and Remark 6's unit cube, proved via direct 1-dimensional lattice-slice comparison).
  - `Papers.arxiv_2603_00007.betkeHenkWills_rotatedBox_of_lt_radius_two` proves Theorem 5 unconditionally for every $d = 2$ rectangle ($\alpha_0 \ge \alpha_1 > 0$).
  - `Papers.arxiv_2603_00007.betkeHenkWills_rotatedBox_of_lt_radius_and_ratio` proves Theorem 5 for arbitrary dimension $d$ and arbitrary positive semi-axes $\alpha_1 \ge \dots \ge \alpha_d > 0$ under the combined bound $\|R - I\|_{\mathrm{op}} < \Delta / R_{\mathrm{diag}}$ and $\|R - I\|_{\mathrm{op}} \le \alpha_d / \alpha_1$.
  - `Papers.arxiv_2603_00007.betkeHenkWills_rotatedBox_of_lt_radius_of_bhwConj` reduces Theorem 5 for arbitrary dimension $d$ and arbitrary positive semi-axes $\alpha$ under $\|R - I\|_{\mathrm{op}} < \Delta / R_{\mathrm{diag}}$ to `BetkeHenkWillsConjecture m` in the active lattice-axis subspace ($m = |\{i : 1 \le \alpha_i\}|$; note that `m = d` is already proved unconditionally by `Papers.arxiv_2603_00007.betkeHenkWills_rotatedBox_of_lt_radius`), and `Papers.arxiv_2603_00007.betkeHenkWillsConjecture_mono` proves monotonicity `BetkeHenkWillsConjecture d → BetkeHenkWillsConjecture m` for `m ≤ d`, complemented by the explicit $d = 3$ mixed-axis witness `Papers.arxiv_2603_00007.betkeHenkWills_rotatedBox_mixed_three_witness` outside both `hregime` and `hratio`.

### 3. Small-Semi-Axis Edge Cases in Section 6 (Theorem 7, `main.tex:191-204`, `arXiv:2603.00007v2`)

- **Source statement**: For $K_p(\alpha) = \{ x \in \mathbb{R}^d : \sum_{i=1}^d |x_i / \alpha_i|^p \le 1 \}$ ($p \ge 1$) and $K_\infty = \prod_{i=1}^d [-\alpha_i, \alpha_i]$ with $\alpha_i \notin \mathbb{Z}$, Eq. (4) defines
  $$p_0 = \frac{\ln d}{\min_i \ln(\alpha_i / \lfloor \alpha_i \rfloor)},$$
  and the proof (`main.tex:199`) remarks that if any $\alpha_k \in \mathbb{Z}$, then $G(K_p, \mathbb{Z}^d) < G(K_\infty, \mathbb{Z}^d)$ for all $p < \infty$.
- **Mathematical note**:
  1. When $0 < \alpha_i < 1$, $\lfloor \alpha_i \rfloor = 0$, so $\alpha_i / \lfloor \alpha_i \rfloor$ is undefined; coordinates with $\alpha_i < 1$ only permit $z_i = 0$ in $K_\infty \cap \mathbb{Z}^d$ and are excluded from the denominator minimum.
  2. When $\alpha_k \in \mathbb{Z}$ but $d = 1$ or every other semi-axis satisfies $\alpha_j < 1$ ($j \ne k$), the integer hull of $K_\infty$ is the segment $[-\alpha_k, \alpha_k] e_k$, whose endpoints $\pm \alpha_k e_k$ lie on the boundary of $K_p(\alpha)$ for every $p \ge 1$, giving $G(K_p, \mathbb{Z}^d) = G(K_\infty, \mathbb{Z}^d)$.
  3. Because $K_p(\alpha)$ is convex only for $p \ge 1$, `Papers.arxiv_2603_00007.lpWeightedBall` is formalized as a `ConvexBody` for $p \ge 1$ (and for $d \ge 2$ with some $\lfloor \alpha_i \rfloor \ge 1$, `one_lt_integerHullThreshold` shows $p_0 > 1$ automatically).
- **Formalized counterexample**: `Papers.arxiv_2603_00007.integerHullThreshold_edge_counterexample` takes $d = 2$ and $\alpha = (1, 1/2)$ ($\alpha_0 = 1 \in \mathbb{Z}$, $\alpha_1 = 1/2 \notin \mathbb{Z}$) and proves $G(K_p, \mathbb{Z}^2) = G(K_\infty, \mathbb{Z}^2)$ for every $p \ge 1$.
- **Repaired formalization**:
  - `Papers.arxiv_2603_00007.integerHullThreshold` restricts the denominator minimum to $\{i : \lfloor \alpha_i \rfloor \ge 1\}$ (defaulting to $0$ when all $\alpha_i < 1$, and coinciding literally with Eq. (4) whenever $\alpha_i \ge 1$ for all $i$ by `Papers.arxiv_2603_00007.integerHullThreshold_eq_of_one_le`); `Papers.arxiv_2603_00007.latticePointCount_lpWeightedBall_eq` proves $G(K_p, \mathbb{Z}^d) = G(K_\infty, \mathbb{Z}^d)$ for all $p \ge \max(1, p_0)$ whenever $\alpha_i > 0$ and $\alpha_i \notin \mathbb{Z}$, and `Papers.arxiv_2603_00007.latticePointCount_lpWeightedBall_eq_of_ge_threshold` proves that for $d \ge 2$ and some $\lfloor \alpha_i \rfloor \ge 1$, $p \ge p_0$ automatically implies $p > 1$ (`Papers.arxiv_2603_00007.one_lt_integerHullThreshold`).
  - `Papers.arxiv_2603_00007.latticePointCount_lpWeightedBall_lt_of_int_axis` proves the strict inequality $G(K_p, \mathbb{Z}^d) < G(K_\infty, \mathbb{Z}^d)$ for all $p \ge 1$ whenever $\alpha_k \in \mathbb{Z}$ and there exists $j \ne k$ with $\alpha_j \ge 1$.
