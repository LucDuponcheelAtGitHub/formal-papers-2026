# Search and Rescue on the Plane (`arXiv:2608.12039`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Search and Rescue on the Plane* by Jared Coleman, Evangelos
Kranakis, Danny Krizanc, and Oscar Morales-Ponce (`arXiv:2608.12039`). All compiled definitions,
algorithms, lemmas, and theorems in `main.tex` are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Search and Rescue on the Plane*
- **Author(s)**: Jared Coleman, Evangelos Kranakis, Danny Krizanc, Oscar Morales-Ponce
- **Copyright**: Copyright © 2026 Jared Coleman, Evangelos Kranakis, Danny Krizanc, Oscar Morales-Ponce (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.12039 (`arXiv:2608.12039v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Model & Overview

An agent starts at position $P_{\theta,r} = (r \cos\theta, r \sin\theta)$ in the Euclidean plane
$\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`), moves at maximum unit speed (`LipschitzOnWith 1` on
$[0, \infty)$), and must locate an object at an unknown location $D = (d, 0)$ ($d > 0$) on the
positive $x$-axis and deliver it to the origin $O = (0, 0)$.

An online algorithm (`OnlineAlgorithm θ r`) is modeled in full generality as a causal
(non-anticipative) family of unit-speed planar trajectories indexed by $d > 0$. Delivery times and
competitive ratios are valued in $\mathbb{R}_{\ge 0}^\infty$ (`ENNReal`) so that algorithms failing
to deliver or having unbounded competitive ratio receive value $\top$ rather than a totalized real
default.

The formalization establishes that:

1. Rescaling space and time by $r > 0$ preserves the competitive ratio (reducing to the unit circle
   $r = 1$), and reflection across the $x$-axis preserves the competitive ratio (reducing to
   $\theta \in [0, \pi]$).
2. Every online algorithm is dominated by a member of the one-parameter canonical family $A_s$
   ($s \ge 0$): move directly from $P_\theta$ to the checkpoint $(s, 0)$, return to $O$, and search
   outward along the positive $x$-axis.
3. The competitive ratio $\mathrm{CR}(A_s, \theta)$ is minimized over $s \ge 0$ at either $s = 0$
   or the closed-form checkpoint $s = k_\theta$.
4. The critical angle $\theta^* = \arccos \gamma^* \approx 0.2716\text{ rad} \approx 15.6^\circ$,
   where $\gamma^*$ is the unique real root of $4\gamma^3 + 8\gamma^2 - 11 = 0$, sharply separates
   the two regimes: Algorithm 1 (`algOptimal`) moves to $(r \cdot k_{|\theta|}, 0)$ first when
   $|\theta| \le \theta^*$ and moves directly to the origin when $|\theta| > \theta^*$, and achieves
   the optimal competitive ratio for all $\theta \in [-\pi, \pi]$ and $r > 0$.

Concrete non-vacuity witnesses (`witness_forward_cone` at $\theta = \pi/12 < \theta^*$, $r = 2$,
and `witness_outside_cone` at $\theta = \pi/3 > \theta^*$, $r = 3$) confirm that both regimes of
`algOptimal_isOptimal` are jointly inhabited on concrete non-degenerate planar instances. On
$\theta \in (0, \pi)$, Lemmas `lem:key_ineq` and `lem:cr_dminus_increasing` are stated on the
natural domain where $d_-(s, \theta)$ is real and nonnegative ($1 + \alpha\cos\theta \ge 0$ and
$d_-(s, \theta) \ge 0$), and Theorem `thm:optimal_s` covers all $\theta \in (0, \pi)$ by pairing
the three-regime analysis on $(0, \pi/2)$ with the monotonicity of $s \mapsto \mathrm{CR}(s, s, \theta)$
on $[\pi/2, \pi)$ (`crAs_zero_le_of_ge_pi_div_two`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2608_12039.lean` | Thin umbrella importing all five modules |
| `Papers/arxiv_2608_12039/Model.lean` | Euclidean plane, `rho`, `offlineTime`, `OnlineAlgorithm`, `deliveryTime`, `competitiveRatio`, `IsOptimal`, rescaling (`lem:reduction`), reflection, `algAs` (`alg:as`) |
| `Papers/arxiv_2608_12039/Structure.lean` | Blind search extraction, exact delivery times of `A_s`, and universal domination by `A_s` |
| `Papers/arxiv_2608_12039/Analysis.lean` | `crLeq`, `crRatio`, `crGt`, `dMinusRaw`, `dMinus`, Lemmas `lem:case_d_leq_s`, `lem:case_d_gt_s`, `lem:d_minus_decreasing`, Theorem `thm:as_competitive_ratio` |
| `Papers/arxiv_2608_12039/OptimalCheckpoint.lean` | `kTheta`, `crKClosed`, Lemmas `lem:key_ineq`, `lem:cr_dminus_increasing`, `lem:crossing`, Theorem `thm:optimal_s`, Theorem `thm:algorithm_form` on $(0, \pi)$ |
| `Papers/arxiv_2608_12039/CriticalAngle.lean` | `crA0Closed`, `gammaStar`, `thetaStar`, Theorem `thm:critical_angle`, boundary cases ($\theta = 0, \pi/2, \pi$), Algorithm `alg:optimal_general`, Theorem `thm:main_general`, and concrete witnesses |

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2608_12039`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Algorithm 1 (`alg:optimal_general`, L119–133) | `algOptimal` |
| Theorem 1.1 (`thm:main_general`, L135–137) | `algOptimal_isOptimal` |
| Lemma 2.1 (`lem:reduction`, L157–159) | `OnlineAlgorithm.rescale`, `competitiveRatio_rescale`, `isOptimal_rescale_iff` |
| Equation `eq:rho_def` (L168) | `rho`, `dist_startPoint_one_xPoint` |
| Algorithm 2 (`alg:as`, L179–188) | `gammaAs`, `algAs`, `algAsScaled` |
| Theorem 2.2 (`thm:algorithm_form`, L190–192) | `exists_algAs_le_competitiveRatio`, `exists_algAs_isOptimal_Ioo`, `exists_algAs_isOptimal` |
| Lemma 3.1 (`lem:case_d_leq_s`, L242–244) | `crLeq`, `crLeq_eq_alpha` |
| Lemma 3.2 (`lem:case_d_gt_s`, L261–270) | `dMinusRaw`, `dMinus`, `dMinus_eq_dMinusRaw`, `crGt_eq`, `crGt_eq_dMinusRaw` |
| Lemma 3.3 (`lem:d_minus_decreasing`, L318–320) | `dMinus_strictAntiOn`, `dMinus_strictAntiOn_pos` |
| Theorem 3.4 (`thm:as_competitive_ratio`, L340–345) | `crAs`, `crAs_eq_max`, `competitiveRatio_algAs_eq` |
| Lemma 3.5 (`lem:key_ineq`, L363–365) | `crRatio_dMinus_ge_alpha`, `crRatio_dMinus_ge_crLeq` |
| Lemma 3.6 (`lem:cr_dminus_increasing`, L372–374) | `crRatio_dMinus_strictMonoOn` |
| Lemma 3.7 (`lem:crossing`, L381–391) | `kTheta`, `crossing_eq_iff`, `alpha_lt_crRatio_self_of_lt_kTheta`, `crRatio_self_lt_alpha_of_gt_kTheta` |
| Theorem 3.8 (`thm:optimal_s`, L440–444) | `crAs_ge_min`, `isLeast_crAs_image`, `crAs_zero_le_of_ge_pi_div_two` |
| Theorem 3.9 (`thm:critical_angle`, L465–472) | `gammaStar`, `thetaStar`, `gammaStar_cubic`, `gammaStar_bounds`, `crAs_zero_eq`, `crAs_kTheta_eq`, `thetaStar_unique`, `algAs_kTheta_isOptimal_of_le_thetaStar`, `algAs_zero_isOptimal_of_ge_thetaStar` |
| Boundary cases ($\theta = 0, \pi/2, \pi$, L488, L508) | `kTheta_zero`, `kTheta_pi_div_two`, `crAs_zero_pi_div_two`, `crAs_kTheta_pi_div_two`, `competitiveRatio_algAs_zero_angle_zero`, `competitiveRatio_algAs_kTheta_zero`, `competitiveRatio_algAs_zero_pi`, `algAs_kTheta_isOptimal_zero`, `algAs_zero_isOptimal_pi` |

## Formalization Notes

- **Removable singularity at $\theta = \pi/2$ in Lemma `lem:case_d_gt_s` (`main.tex:264`, `arXiv:2608.12039`)**:
  Under the standing assumption $\theta \in (0, \pi)$ of Section 3 (`main.tex:234`), the literal
  formula
  $$d_- = \frac{\alpha(1+\gamma^2) + 2\gamma - \alpha\sqrt{(1-\gamma^2)(1+\alpha\gamma)}}{2\gamma(\alpha+\gamma)}$$
  has a $0/0$ removable singularity at $\theta = \pi/2$ ($\gamma = \cos\theta = 0$), and the proof
  at `main.tex:305–311` treats only $\gamma > 0$ and $\gamma < 0$ (likewise the intermediate
  constant display at `main.tex:293` omits $+4\alpha\gamma$ in $C$, though the subsequent
  discriminant and root formula use the exact value). Rationalizing the numerator yields the
  singularity-free continuous extension `Papers.arxiv_2608_12039.dMinus`,
  $$d_-(s, \theta) = \frac{4 + 4\alpha\gamma - \alpha^2(1-\gamma^2)}{2\bigl(\alpha(1+\gamma^2) + 2\gamma + \alpha\sqrt{(1-\gamma^2)(1+\alpha\gamma)}\bigr)},$$
  which agrees identically with the literal formula `dMinusRaw` for all
  $\theta \in (0, \pi) \setminus \{\pi/2\}$ (`dMinus_eq_dMinusRaw`) and evaluates continuously at
  $\theta = \pi/2$ to $(4 - \alpha^2)/(4\alpha)$ (`dMinus_pi_div_two`). Both the
  continuous-extension statement (`crGt_eq`, for all $\theta \in (0, \pi)$) and the
  literal-formula statement (`crGt_eq_dMinusRaw`, for $\theta \in (0, \pi)$ with $\cos\theta \neq 0$)
  are proved, together with the concrete witness
  `Papers.arxiv_2608_12039.dMinusRaw_singularity_pi_div_two` showing that at
  $(\theta, s) = (\pi/2, 0)$ the literal fraction divides by $0$ (evaluating to $0$, with
  $\mathrm{CR}(0, 0, \pi/2) = 1 \neq 5/4$), whereas `dMinus 0 (π / 2) = 3 / 4` yields the true
  supremum $\mathrm{CR}_{d > 0}(0, \pi/2) = 5/4$.
