# Bertrand Legendre Curves in the Unit Tangent Bundle over Euclidean Plane

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Nozomi Nakatsuyama and Masatomo Takahashi**, *"Bertrand Legendre curves in the unit tangent bundle over Euclidean plane"*, `arXiv:2604.07905v1`.

## Formalization Notes

The notes below record mathematical statement discrepancies encountered while formalizing **Nozomi Nakatsuyama and Masatomo Takahashi**, *"Bertrand Legendre curves in the unit tangent bundle over Euclidean plane"*, `arXiv:2604.07905v1` (`Nakatsuyama-Takahashi-arXiv.tex`). Each item cites its exact compiled location in `arXiv:2604.07905v1`, explains the discrepancy under the paper's standing assumptions, and points to a compiling counterexample and the corresponding amended Lean theorem(s) in `namespace Papers.arxiv_2604_07905`.

---

### 1. Missing Binding of Existentially Quantified Angle Lifts $\theta, \tau$ to $\mathbf{v}, \overline{\mathbf{w}}$ in Theorems 3.2 and 4.2

- **Source location**: Section 3, Theorem 3.2 (Eqs. (1)–(2)) and Section 4, Theorem 4.2 (Eq. (3)) of `arXiv:2604.07905v1`.
- **Note**: In both theorems, the smooth unit vector fields $\mathbf{v}, \overline{\mathbf{w}} : I \to S^1$ are fixed inputs to the $(\mathbf{v}, \overline{\mathbf{w}})$-Bertrand predicate, whereas the right-hand sides quantify existentially over smooth functions $\lambda, \theta, \tau : I \to \mathbb{R}$ satisfying the scalar differential condition(s) without requiring $\mathbf{v} = \overline{\mathbf{w}}$ on $I$ or binding $\theta$ to lift $\mathbf{v}$ along the base frame ($\mathbf{v} = \cos\theta\,\mathbf{t} + \sin\theta\,\mathbf{n}$ in Theorem 3.2; $\mathbf{v} = \cos\theta\,\nu + \sin\theta\,\mu$ in Theorem 4.2). Because the scalar equations do not mention $\mathbf{v}$ or $\overline{\mathbf{w}}$, choosing $\overline{\mathbf{w}} = -\mathbf{v}$ leaves the right-hand side satisfied while violating the mate condition $\mathbf{v}(t) = \overline{\mathbf{w}}(t)$ of Definitions 3.1 and 4.1.
- **Counterexamples**:
  - `Papers.arxiv_2604_07905.bertrandRegular_direction_mismatch_counterexample` (`BertrandRegular.lean`): on $I = \mathbb{R}$, $\gamma = \mathrm{unitCircle}$, $\mathbf{v} = \mathbf{n}$, $\overline{\mathbf{w}} = -\mathbf{n}$, $\lambda = -2$, $\theta = \pi/2$, and $\tau = \pi/2$ satisfy Eq. (1) ($0 = 0$) and Eq. (2) ($3 \neq 0$) everywhere, yet $\gamma$ is not a $(\mathbf{n}, -\mathbf{n})$-Bertrand regular curve.
  - `Papers.arxiv_2604_07905.bertrandLegendre_direction_mismatch_counterexample` (`BertrandLegendre.lean`): on $I = \mathbb{R}$, $(\gamma, \nu) = (\mathrm{unitCircle}, \mathrm{unitCircle})$, $\mathbf{v} = \nu$, $\overline{\mathbf{w}} = -\nu$, $\lambda = -1$, $\theta = 0$, and $\tau = \pi/2$ satisfy Eq. (3) everywhere, yet $(\gamma, \nu)$ is not a $(\nu, -\nu)$-Bertrand Legendre curve.
- **Amended statements**: `Papers.arxiv_2604_07905.isBertrandRegularCurveOn_iff_exists_angles` (and `exists_isBertrandRegularCurveOn_iff_exists_angles` when quantifying over $\overline{\mathbf{w}}$) in `BertrandRegular.lean`, and `Papers.arxiv_2604_07905.isBertrandLegendreCurveOn_iff_exists_angles` (and `exists_isBertrandLegendreCurveOn_iff_exists_angles`) in `BertrandLegendre.lean`.

---

### 2. Fixed-Angle Speed Orientation Sign ($A(s) > 0$ vs. $A(s) \neq 0$) in Theorem 3.2 and Corollary 3.4

- **Source location**: Section 3, Theorem 3.2 (Eq. (2) and its proof) and Corollary 3.4 (cases `(1)`–`(6)`) of `arXiv:2604.07905v1`.
- **Note**: Along $\overline{\gamma}(s) = \gamma(s) + \lambda(s)\mathbf{v}(s)$ with Eq. (1) satisfied, differentiating gives $\dot{\overline{\gamma}}(s) = A(s)(\cos(\theta(s)-\tau(s))\,\mathbf{t}(s) + \sin(\theta(s)-\tau(s))\,\mathbf{n}(s))$, where $A(s)$ is the left-hand side of Eq. (2). Because $|\dot{\overline{\gamma}}(s)| = |A(s)|$, the unit tangent of $\overline{\gamma}$ carries $\mathrm{sign}(A(s))$, so $\overline{\mathbf{w}}(s) = \cos\tau(s)\,\overline{\mathbf{t}}(s) + \sin\tau(s)\,\overline{\mathbf{n}}(s) = \mathrm{sign}(A(s))\,\mathbf{v}(s)$ (`isRegularPlaneCurveOn_and_planarRot_of_regularMateSpeedExpr_ne_zero`). When $(\theta, \tau)$ are existentially quantified (Theorem 3.2), shifting $\tau \mapsto \tau + \pi$ flips the sign of $A(s)$, so $A(s) \neq 0$ suffices. However, when $(\theta, \tau)$ are fixed in advance — as in Corollary 3.4 `(1)`–`(6)` — alignment $\overline{\mathbf{w}}(s) = \mathbf{v}(s)$ requires strict positivity $A(s) > 0$. In particular, in Corollary 3.4`(3)` ($\theta = \pi/2$, $\tau = 0$, $\lambda = 1/\kappa$), $A(s) = \lambda'(s) = -\kappa'(s)/\kappa(s)^2 > 0$ requires $\kappa'(s) < 0$ rather than $\kappa'(s) \neq 0$: when $\kappa'(s) > 0$, the evolute's unit tangent is $-\mathbf{n}(s)$ rather than $\mathbf{n}(s)$.
- **Counterexamples**:
  - `Papers.arxiv_2604_07905.zero_zero_neg_speed_counterexample` (`BertrandRegular.lean`, Corollary 3.4`(1)`): on $I = \mathbb{R}$, the unit-speed line $\gamma(s) = (s, 0)$ with $\theta = 0$, $\tau = 0$, and $\lambda(s) = -2s$ satisfies $\kappa(s) = 0$ and $1 + \lambda'(s) = -1 \neq 0$ everywhere, yet $\overline{\gamma}(s) = (-s, 0)$ has $\overline{\mathbf{t}}(s) = -\mathbf{t}(s)$, giving a counterexample to `IsAngleBertrandRegularWithOn univ γ 0 0 (fun s ↦ -2 * s)`.
  - `Papers.arxiv_2604_07905.logSpiralCounterexample` (`BertrandRegular.lean`, Corollary 3.4`(3)` & `(5)`): on $I = (1, 2)$, the unit-speed negatively oriented logarithmic spiral `logSpiral` has $\kappa(s) = -1/s \neq 0$ and $\kappa'(s) = 1/s^2 > 0$ everywhere on $(1, 2)$, yet `logSpiral` is not an $(\mathbf{n}, \overline{\mathbf{t}})$-Bertrand regular curve on $(1, 2)$. (By contrast, `posLogSpiral` has $\kappa(s) = 1/s$ and $\kappa'(s) = -1/s^2 < 0$, satisfying the amended condition in `isAngleBertrandRegularCurveOn_posLogSpiral`.)
  - `Papers.arxiv_2604_07905.pi_div_two_pi_div_two_neg_speed_counterexample` (`BertrandRegular.lean`, Corollary 3.4`(4)`): on $I = \mathbb{R}$, `unitCircle` with $\theta = \pi/2$, $\tau = \pi/2$, and constant $\lambda(s) = 2 \neq 0$ satisfies $\kappa(s) = 1$ and $1 - 2\kappa(s) = -1 \neq 0$ everywhere, yet $\overline{\gamma}(s) = (-\cos s, -\sin s)$ has $\overline{\mathbf{n}}(s) = -\mathbf{n}(s)$, giving a counterexample to `IsAngleBertrandRegularWithOn univ unitCircle (fun _ ↦ π / 2) (fun _ ↦ π / 2) (fun _ ↦ 2)`.
- **Amended statements**: `Papers.arxiv_2604_07905.isAngleBertrandRegularWithOn_iff`, `isAngleBertrandRegularCurveOn_iff`, and the six fixed-angle characterizations `isAngleBertrandRegularWithOn_zero_zero_iff`, `isAngleBertrandRegularWithOn_zero_pi_div_two_iff`, `isAngleBertrandRegularWithOn_pi_div_two_zero_iff`, `isAngleBertrandRegularWithOn_pi_div_two_pi_div_two_iff`, `isAngleBertrandRegularWithOn_const_zero_iff`, and `isAngleBertrandRegularWithOn_zero_const_iff` in `BertrandRegular.lean`.

---

### 3. Vanishing of the Involute Distance $\lambda(s) = -s + c$ at $s = c \in I$ in Corollary 3.4(2)

- **Source location**: Section 3, Corollary 3.4`(2)` of `arXiv:2604.07905v1`.
- **Note**: Corollary 3.4`(2)` states that for $\theta = 0$ and $\tau = \pi/2$, $\gamma$ is a $(\mathbf{t}, \overline{\mathbf{n}})$-Bertrand regular curve on $I$ if and only if $\lambda(s) = -s + c$ and $\kappa(s) \neq 0$ for all $s \in I$. Here the speed expression is $A(s) = -\lambda(s)\kappa(s) = (s - c)\kappa(s)$. Even when $\kappa(s) \neq 0$ everywhere on $I$, any choice of constant $c \in I$ gives $\lambda(c) = 0$ and $\dot{\overline{\gamma}}(c) = 0$, so the involute $\overline{\gamma}$ has a cusp singularity at $s = c$ and fails to be a regular plane curve on $I$. On $I = \mathbb{R}$, every constant $c \in \mathbb{R}$ lies in $I$, so no regular $(\mathbf{t}, \overline{\mathbf{n}})$-mate exists globally even when $\kappa \equiv 1$.
- **Counterexample**: `Papers.arxiv_2604_07905.unitCircle_not_involute_bertrand_on_univ` (`BertrandRegular.lean`): `unitCircle` is unit-speed regular on $\mathbb{R}$ with $\kappa(s) = 1 \neq 0$ for all $s \in \mathbb{R}$, yet `¬ IsAngleBertrandRegularCurveOn univ unitCircle 0 (fun _ ↦ π / 2)`.
- **Amended statements**: `Papers.arxiv_2604_07905.isAngleBertrandRegularWithOn_zero_pi_div_two_iff` and `isAngleBertrandRegularCurveOn_zero_pi_div_two_iff` in `BertrandRegular.lean` (requiring $-\lambda(s)\kappa(s) > 0$ on $I$, witnessed on $I = (0, 1)$ by `isAngleBertrandRegularCurveOn_unitCircle_Ioo`; the global cusp-frontal lift to Legendre curves on $\mathbb{R}$ is established in `areAngleLegendreMatesWithOn_unitCircle_circleInvolute` in `BertrandLegendre.lean`).

---

### 4. Sign in the Regular-to-Legendre Normal Coframe Formula in Proposition 4.5(2)

- **Source location**: Section 4, Proposition 4.5`(2)` (and its proof) of `arXiv:2604.07905v1`.
- **Note**: For a regular plane curve $\gamma$ with unit tangent $\mathbf{t}$ and leftward unit normal $\mathbf{n} = J(\mathbf{t})$, Proposition 4.5`(2)` rewrites $\mathbf{v} = \cos\theta\,\mathbf{t} + \sin\theta\,\mathbf{n}$ as $\cos(\theta - \pi/2)\,\mathbf{n} - \sin(\theta - \pi/2)\,J(\mathbf{n})$ (and analogously for $\overline{\mathbf{w}}$). Because $J(\mathbf{n}) = J^2(\mathbf{t}) = -\mathbf{t}$ and $\sin(\theta - \pi/2) = -\cos\theta$, the two minus signs cancel to yield a `+` sign:
  $$\cos(\theta - \pi/2)\,\mathbf{n} + \sin(\theta - \pi/2)\,J(\mathbf{n}) = \sin\theta\,\mathbf{n} + (-\cos\theta)(-\mathbf{t}) = \cos\theta\,\mathbf{t} + \sin\theta\,\mathbf{n} = \mathbf{v},$$
  matching $\mu = J(\nu) = J(\mathbf{n}) = -\mathbf{t}$ (so $-\mu = -J(\mathbf{n}) = \mathbf{t}$) in the Legendre coframe of $(\gamma, \mathbf{n})$. With the printed `-` sign, evaluating at $\theta = 0$ gives $-\mathbf{t}$ instead of $\mathbf{t}$.
- **Counterexample**: `Papers.arxiv_2604_07905.relations_bl_br_two_sign_counterexample` (`BertrandLegendre.lean`): on $I = \mathbb{R}$, the parallel horizontal lines $\gamma(t) = (t, 0)$ and $\overline{\gamma}(t) = (t + 1, 0)$ are $(\mathbf{t}, \overline{\mathbf{t}})$-Bertrand regular mates with $\theta = \tau = 0$ and $\lambda = 1$, where $\mathbf{v}(t) = (1, 0)$ while $\cos(-\pi/2)\,\mathbf{n}(t) - \sin(-\pi/2)\,J(\mathbf{n}(t)) = (-1, 0) \neq \mathbf{v}(t)$.
- **Formalized statement**: `Papers.arxiv_2604_07905.areLegendreMatesWithOn_regularNormal_of_areBertrandRegularMatesWithOn` (`BertrandLegendre.lean`).

---

### 5. Reused Target Curve $(\gamma, \nu)$ in Theorem 4.13(2) and Corollary 4.14(1)(ii)–(4)(ii)

- **Source location**: Section 4, Theorem 4.13`(2)` and Corollary 4.14`(1)(ii)`, `(2)(ii)`, `(3)(ii)`, `(4)(ii)` of `arXiv:2604.07905v1`.
- **Note**: Theorem 4.13 fixes $(\gamma, \nu)$ and $(\overline{\gamma}, \overline{\nu})$ as $(\mathbf{v}, \overline{\mathbf{w}})$-mates with $\lambda$, and part `(2)` states: *"Suppose that $(\overline{\gamma}, \overline{\nu})$ and $(\gamma, \nu)$ are $(\overline{\mathbf{w}}, \mathbf{v})$-mates with $\overline{\lambda}$. If $\lambda + \overline{\lambda} \not\equiv 0$, then $(\gamma, \nu)$ and $L[\tau, \theta] \circ L[\theta, \tau](\gamma, \nu)$ are $(\mathbf{v}, \overline{\mathbf{v}})$-mates."* If the second mate relation literally has the same initial curve $(\gamma, \nu)$ as its target, then $\overline{\gamma} = \gamma + \lambda\mathbf{v}$, $\mathbf{v} = \overline{\mathbf{w}}$, and $\gamma = \overline{\gamma} + \overline{\lambda}\overline{\mathbf{w}} = \gamma + (\lambda + \overline{\lambda})\mathbf{v}$ with $\|\mathbf{v}(t)\| = 1$ force $\lambda(t) + \overline{\lambda}(t) = 0$ for every $t \in I$, making the hypothesis $\lambda + \overline{\lambda} \not\equiv 0$ vacuous on every nonempty interval (and forcing $L[\tau, \theta]_{\overline{\lambda}}(\overline{\gamma}, \overline{\nu}) = (\gamma, \nu)$, which cannot be a mate of itself). As the one-line proof of Theorem 4.13`(2)` (citing Lemma 4.12`(2)`) indicates, $L[\tau, \theta]$ is applied with a parameter $\overline{\lambda}$ satisfying the $(\tau, \theta)$-mate differential equation on $(\overline{\gamma}, \overline{\nu})$ to produce a *third* Legendre curve $(\widetilde{\gamma}, \widetilde{\nu}) = L[\tau, \theta]_{\overline{\lambda}}(\overline{\gamma}, \overline{\nu})$ with $\lambda + \overline{\lambda} \not\equiv 0$.
- **Counterexamples**: `Papers.arxiv_2604_07905.add_eq_zero_of_mutual_mates`, `not_isNotIdenticallyZeroOn_add_of_mutual_mates`, and the concrete `unitCircle` disproof `inverse_relation_literal_vacuity_counterexample` (`QuotientBijection.lean`).
- **Amended statements**: `Papers.arxiv_2604_07905.areAngleLegendreMatesWithOn_bertrandLegendreOp_comp`, `areLegendreMatesWithOn_bertrandLegendreOp_comp`, `areAngleLegendreMatesWithOn_comp_of_mates`, and the four Corollary 4.14`(ii)` theorems `evolutoid_involutoid_mates_comp`, `involutoid_evolutoid_mates_comp`, `nCurve_tCurve_mates_comp`, and `tCurve_nCurve_mates_comp` (with joint non-vacuity verified on `unitCircle` in `areAngleLegendreMatesWithOn_unitCircle_comp_witness`) in `QuotientBijection.lean`.

---

### 6. Omitted Factor $t$ in the Exponential Term of $T[\tau](\gamma, \nu)(t)$ in Example 4.17

- **Source location**: Section 4, Example 4.17 of `arXiv:2604.07905v1`.
- **Note**: For the astroid $\gamma(t) = (\cos^3 t, \sin^3 t)$, $\nu(t) = (\sin t, \cos t)$ on $[0, 2\pi)$ and a constant angle $\tau$ with $\cos\tau \neq 0$, the derivation solves the $T[\tau]$ differential equation $3\cos t\sin t + \dot{\lambda}(t)\cos\tau + \lambda(t)\sin\tau = 0$ as
  $$\lambda(t) = -\frac{3(\sin 2t\sin\tau - 2\cos 2t\cos\tau)}{2(\sin^2\tau + 4\cos^2\tau)} + c e^{-(\tan\tau) t}.$$
  When substituting $\lambda(t)$ into $T[\tau](\gamma, \nu)(t) = (\cos^3 t - \lambda(t)\cos(t - \tau),\; \sin^3 t + \lambda(t)\sin(t - \tau))$ in the displayed formula for $T[\tau](\gamma, \nu)(t)$, the factor $t$ in the exponent was omitted in both coordinates, printing $c e^{-\tan\tau}$ in place of $c e^{-(\tan\tau) t}$.
- **Counterexample**: `Papers.arxiv_2604_07905.astroid_tCurve_printed_exponent_counterexample` (`Examples.lean`): at $\tau = \pi/4$ ($\cos(\pi/4) \neq 0$), $c = 1$, and $t = 0 \in [0, 2\pi)$, the true curve $T[\pi/4](\gamma, \nu)(0)$ evaluates the homogeneous factor to $e^0 = 1$, whereas the printed formula evaluates to $e^{-1} \neq 1$.
- **Formalized statement**: `Papers.arxiv_2604_07905.astroid_tCurve_of_cos_ne_zero` (`Examples.lean`).

## Source & Attribution

- **Title**: *Bertrand Legendre curves in the unit tangent bundle over Euclidean plane*
- **Author(s)**: Nozomi Nakatsuyama and Masatomo Takahashi
- **Copyright**: Copyright © 2026 Nozomi Nakatsuyama and Masatomo Takahashi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.07905 (`arXiv:2604.07905v1`, `Nakatsuyama-Takahashi-arXiv.tex`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2604.07905v1`, including formal statement repairs and counterexamples documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, proposition, lemma, theorem, corollary, remark, and worked example in Sections 2–4 of `arXiv:2604.07905v1` is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or unproved conjecture hypotheses. Six minor statement discrepancies in `arXiv:2604.07905v1` (such as fixed-angle speed orientation signs, direction-field bindings under existential angle quantification, a normal-coframe sign in Proposition 4.5(2), target-curve reuse in Theorem 4.13(2) / Corollary 4.14, and an omitted factor of $t$ in Example 4.17) are documented alongside compiling counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Overview

### Shared Geometry & Singularity Prerequisites (`PaperLib`)

- `PaperLib/Analysis/Calculus/SmoothRoot.lean`: smooth Hadamard division, smooth parity decomposition on symmetric intervals, local $C^\infty$ square and cube root diffeomorphism factorizations (`exists_localDiffeo_sq_factor`, `exists_localDiffeo_cube_factor`), and flat cubic-semigroup remainder factorization (`exists_cubic_semigroup_flat_remainder`).
- `PaperLib/Geometry/WaveFront/LegendreCurve.lean`: within-set moving-frame extensions on `EuclideanGeometry.rot90`, `EuclideanGeometry.planarCross`, and `EuclideanGeometry.planarRot`, smooth angle lifting on convex intervals, unit-speed and general regular plane curves (`IsRegularPlaneCurveOn`, `planarSignedCurvatureOn`), smooth Legendre curves and frontals (`IsLegendreCurveOn`, `IsPlanarFrontalOn`), Legendre curvature `(legendreL, legendreBeta)`, inflection points (`IsLegendreInflectionAt`), and Section 2's Definition 2.1 and Proposition 2.2 (`IsRegularPlaneCurveOn.isLegendreCurveOn_regularNormal`, `IsLegendreCurveOn.legendreL_eq_planarSignedCurvatureOn_mul_abs_beta`).
- `PaperLib/Geometry/WaveFront/LegendreCuspCriteria.lean`: local smooth $\mathcal{A}$-equivalence of planar curve germs (`IsCurveAEquivAt`), standard $(p, q)$-cusp models (`cuspModel`, `IsCuspTypeAt`), pairwise $\mathcal{A}$-inequivalence among $(2, 3)$-, $(2, 5)$-, $(3, 4)$-, and $(3, 5)$-cusps, and Section 2's Proposition 2.3 (`isThreeTwoCusp_iff`, `isFiveTwoCusp_iff`, `isFourThreeCusp_iff`, `isFiveThreeCusp_iff`).

### Paper Formalization (`Papers/arxiv_2604_07905/`, `namespace Papers.arxiv_2604_07905`)

- `Papers/arxiv_2604_07905/BertrandRegular.lean` (**Section 3: Definition 3.1, Theorem 3.2, Remark 3.3, Corollary 3.4**):
  - Topological dense-support predicate `IsNotIdenticallyZeroOn` ($\lambda \not\equiv 0$) and non-vanishing on nontrivial subintervals.
  - $(\mathbf{v}, \overline{\mathbf{w}})$-Bertrand regular mates and curves (`AreBertrandRegularMatesWithOn`, `IsBertrandRegularCurveOn`, `IsAngleBertrandRegularCurveOn`), fixed-angle characterization (`isAngleBertrandRegularCurveOn_iff`), existential-angle characterization (`isBertrandRegularCurveOn_iff_exists_angles`), mate signed curvature (`planarCurvature_bertrandRegularMate`), and singular-point criterion (`derivWithin_bertrandRegularMate_eq_zero_iff`).
  - All six special cases of Corollary 3.4 (straight lines, involutes, evolutes, parallel curves, evolutoids, involutoids), together with logarithmic-spiral, line, and unit-circle sharpness witnesses (`zero_zero_neg_speed_counterexample`, `unitCircle_not_involute_bertrand_on_univ`, `logSpiralCounterexample`, `posLogSpiral`, `pi_div_two_pi_div_two_neg_speed_counterexample`, `bertrandRegular_direction_mismatch_counterexample`).
- `Papers/arxiv_2604_07905/AssociatedCurves.lean` (**Section 4: Definitions 4.7 & 4.10, Corollaries 4.8 & 4.11, Remark 4.9**):
  - Candidate Bertrand–Legendre mate `(bertrandMateCurve, bertrandMateNormal)` and differential expression `bertrandLegendreExpr`.
  - $\theta$-evolutoids (`evolutoidCurve`, `evolutoidNormal`, `IsLegendreEvolutoidOn`) and $\tau$-involutoids (`involutoidCurve`, `involutoidNormal`, `IsLegendreInvolutoidOn`), their Legendre curvature formulas (`curvature_evolutoid`, `curvature_involutoid`), inflection-point preservation (`isLegendreInflectionAt_evolutoidNormal_iff`, `isLegendreInflectionAt_involutoidNormal_iff`), and endpoint specializations.
  - $N[\theta]$ and $T[\tau]$ curves (`nCurve`, `tCurve`) interpolating between evolutes and involutes and their Legendre curvature formulas (`curvature_nCurve`, `curvature_tCurve`).
- `Papers/arxiv_2604_07905/BertrandLegendre.lean` (**Section 4: Definition 4.1, Theorem 4.2, Proposition 4.3, Remark 4.4, Proposition 4.5, Corollary 4.6**):
  - $(\mathbf{v}, \overline{\mathbf{w}})$-Bertrand Legendre mates and curves (`AreLegendreMatesWithOn`, `IsBertrandLegendreCurveOn`, `AreAngleLegendreMatesWithOn`).
  - Uniqueness of the mate normal across singular points (`normal_eq_bertrandMateNormal_of_planarRot_eq`), fixed-angle and existential-angle characterizations (`isAngleBertrandLegendreCurveOn_iff`, `isBertrandLegendreCurveOn_iff_exists_angles`), mate curvature (`curvature_of_areLegendreMatesWithOn`), and $3/2$-, $5/2$-, $4/3$-, and $5/3$-cusp criteria for Bertrand Legendre mates (`isThreeTwoCusp_of_areAngleLegendreMatesWithOn_iff`, `isFiveTwoCusp_of_areAngleLegendreMatesWithOn_iff`, `isFourThreeCusp_of_areAngleLegendreMatesWithOn_iff`, `isFiveThreeCusp_of_areAngleLegendreMatesWithOn_iff`).
  - Regular–Legendre duality (`areBertrandRegularMatesWithOn_of_areLegendreMatesWithOn`, `areLegendreMatesWithOn_regularNormal_of_areBertrandRegularMatesWithOn`), all six special cases of Corollary 4.6, and global singular-mate witnesses on `(unitCircle, unitCircle)` and `circleInvolute`.
- `Papers/arxiv_2604_07905/QuotientBijection.lean` (**Section 4: Lemma 4.12, Theorem 4.13, Corollary 4.14, Theorem 4.15**):
  - Space of Legendre curves `legendreCurveSet I` and operator `bertrandLegendreOp θ τ lam`, mate transitivity (`areLegendreMatesWithOn_trans`), involutive inversion (`bertrandLegendreOp_inv`), repaired non-zero-sum mate composition (`areAngleLegendreMatesWithOn_bertrandLegendreOp_comp`), and all four constant-angle dualities of Corollary 4.14.
  - Domain subset `bertrandDomainSet I θ τ` ($L_S[\theta, \tau]$), relaxed mate equivalence (`legendreCurveSetoid`, `bertrandDomainSetoid`), unique quotient-image existence (`existsUnique_bertrandQuotient_image`), and the quotient bijection (`bijective_bertrandQuotientMap`, `bertrandQuotientEquiv`).
- `Papers/arxiv_2604_07905/Examples.lean` (**Section 4: Examples 4.16 & 4.17**):
  - Complete closed-form derivations of evolutes, involutes, $\theta$-evolutoids, $\tau$-involutoids, $N[\theta]$ curves, and $T[\tau]$ curves on $[0, 2\pi)$ for the circle of radius $r > 0$ (`circleCurve r`) and the astroid (`astroidCurve`, including $(2, 3)$-cusps at every vertex $k\pi/2$ in `isThreeTwoCusp_astroidCurve`).
- `Papers/arxiv_2604_07905.lean`: top-level umbrella re-exporting all modules above.
