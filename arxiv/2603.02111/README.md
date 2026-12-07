# Horizontal Kakeya Maximal Operators in Finite Heisenberg Groups (`arXiv:2603.02111v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Thang Pham, Andrea Pinamonti, Dung The Tran, and Boqing Xue, *Horizontal Kakeya maximal operators in finite Heisenberg groups: Exact exponents and applications* (`arXiv:2603.02111v2`, source `Submitted_version.tex`).

## Formalization Notes

The notes below record four generalizations and boundary-condition clarifications between the finite-field formalization in Lean 4 and `Submitted_version.tex` (`arXiv:2603.02111v2`), together with illustrative boundary examples in [Counterexamples.lean](Papers/arxiv_2603_02111/Counterexamples.lean) and the formalized theorems in [PlanarReduction.lean](Papers/arxiv_2603_02111/PlanarReduction.lean) and [ApplicationsAndExamples.lean](Papers/arxiv_2603_02111/ApplicationsAndExamples.lean).

---

### 1. Non-Reversibility Paraboloid with $+ \eta y^2$ vs. $- \eta y^2$ (Remark 2.4)

- **Source location**: `Submitted_version.tex`, Remark 2.4 (Section 2.3).
- **Source statement**: For an odd prime power $q$ and a nonsquare $\eta \in \mathbb{F}_q^*$, defining $\phi(x, y) := x^2 - \eta y^2$ and $E_\phi := \{(x, y, t) \in \mathbb{H}_1(\mathbb{F}_q) : t = \phi(x, y)\}$ gives $\mathcal{M}_{\mathbb{H}_1} \mathbf{1}_{E_\phi}([\mathbf{v}]) \le 2$ for every projective direction $[\mathbf{v}] \in \mathbb{P}^1(\mathbb{F}_q)$.
- **Note**: In `Submitted_version.tex` (v2), $\phi(x, y) := x^2 - \eta y^2$ with $\eta$ nonsquare ensures $x^2 - \eta y^2 \neq 0$ for $(x, y) \neq (0, 0)$. The Lean formalization defines `quadSurface η` via $t = x^2 + \eta y^2$; for this sign convention, the condition $a^2 + \eta b^2 \neq 0$ for $(a, b) \neq (0, 0)$ is equivalent to `¬ IsSquare (-η)` (which differs from `¬ IsSquare η` when $q \equiv 3 \pmod 4$, where $-1$ is a nonsquare).
- **Boundary example**: [`erratum_goodremark_counterexample`](Papers/arxiv_2603_02111/Counterexamples.lean) verifies over `ZMod 3` with $\eta = 2$ that $2 \neq 0$ and $\neg \mathrm{IsSquare}(2)$, yet the horizontal line through $1$ in direction $[(1, 1)]$ lies in `quadSurface 2` and witnesses $2 < \mathcal{M}_{\mathbb{H}_1} \mathbf{1}_{E_\phi}([(1, 1)])$.
- **Formalization**: [`goodremark_horiz_maximal`](Papers/arxiv_2603_02111/PlanarReduction.lean) proves the upper bound $\le 2$ for `quadSurface η` under the sharp hypothesis `¬ IsSquare (-η)` (over every finite field, including characteristic $2$).

---

### 2. Constant $\sqrt{2}$ in Planar and Diagonal $\ell^u \to \ell^u$ Bounds at $q = 2$, $u < 2$ (Theorems 3.2 and 3.3)

- **Source location**: `Submitted_version.tex`, Theorem 3.2 and Theorem 3.3 (Section 3).
- **Source statement**: Under the standing assumption that $q$ is an odd prime power ($q \ge 3$), for every $1 \le u \le \infty$,
  $$\|\mathcal{M}_2 G\|_{\ell^u(\mathbb{P}^1(\mathbb{F}_q))} \le \sqrt{2}\, q^{\tau(u)} \|G\|_{\ell^u(\mathbb{F}_q^2)} \quad (G \ge 0), \qquad \|\mathcal{M}_{\mathbb{H}_1} F\|_{\ell^u(\mathbb{P}^1(\mathbb{F}_q))} \le \sqrt{2}\, q^{\tau(u)} \|F\|_{\ell^u(\mathbb{H}_1(\mathbb{F}_q))}.$$
- **Note**: `Submitted_version.tex` (v2) invokes $q \ge 3$ in Case 1 ($1 \le u \le 2$) of Theorem 3.2. When the Lean formalization generalizes `F` to arbitrary finite fields ($q \ge 2$), the $\sqrt{2}$ constant fails at $q = 2$, $u = 1$: taking $G = \delta_0$ on $\mathbb{F}_2^2$ and $F = \delta_1$ on $\mathbb{H}_1(\mathbb{F}_2)$ gives $\|\mathcal{M}_2 G\|_{\ell^1(\mathbb{P}^1(\mathbb{F}_2))} = \|\mathcal{M}_{\mathbb{H}_1} F\|_{\ell^1(\mathbb{P}^1(\mathbb{F}_2))} = 3$ and $\|G\|_{\ell^1} = \|F\|_{\ell^1} = 1$, whereas $\sqrt{2} \cdot 2^{\tau(1)} = 2\sqrt{2} < 3$.
- **Boundary example**: [`erratum_planar_sqrt2_counterexample`](Papers/arxiv_2603_02111/Counterexamples.lean) verifies on `ZMod 2` at $u = 1$ that $2\sqrt{2} < 3$ for both `FiniteFieldIncidence.kakeyaMaximal` on `δ₀` and `horizKakeyaMaximal` on `δ₁`.
- **Formalization**: [`thm_planar_all_u`](Papers/arxiv_2603_02111/PlanarReduction.lean) and [`thm_diag`](Papers/arxiv_2603_02111/PlanarReduction.lean) prove the universal inequality for all finite fields ($q \ge 2$) and all $1 \le u \le \infty$ with the sharp constant $2^{(u^{-1}).\mathrm{toReal}}$. [`thm_planar_all_u_sqrt2`](Papers/arxiv_2603_02111/PlanarReduction.lean) and [`thm_diag_sqrt2`](Papers/arxiv_2603_02111/PlanarReduction.lean) prove the $\sqrt{2}$ bound under the exact condition `3 ≤ Fintype.card F ∨ 2 ≤ u` (which holds for all odd prime powers $q \ge 3$).

---

### 3. Finiteness of $u$ in the Exponentiated Incidence Inequality (Theorem 1.8)

- **Source location**: `Submitted_version.tex`, Theorem 1.8 (Section 1 and Section 10).
- **Source statement**: For $\varnothing \neq \Omega \subset \mathcal{D}_1$, $E \subset \mathbb{H}_1(\mathbb{F}_q)$, $1 \le m \le q$ with every $\omega \in \Omega$ realized by a horizontal line $L$ meeting $E$ in at least $m$ points, and $1 \le u < \infty$, $1 \le v \le \infty$,
  $$|E| \gtrsim_{u, v} m^u |\Omega|^{u/v} q^{-u A_1^{\mathrm{rd}}(u, v)}.$$
- **Note**: `Submitted_version.tex` (v2) explicitly restricts $1 \le u < \infty$ in Theorem 1.8 because raising the unexponentiated maximal inequality $m |\Omega|^{1/v} \lesssim_{u, v} q^{A_1^{\mathrm{rd}}(u, v)} |E|^{1/u}$ to the power $u$ requires $u < \infty$. At $u = \infty, v = 1$, Theorem 1.7 yields $A_1^{\mathrm{rd}}(\infty, 1) = 3$, and choosing $\Omega = \mathcal{D}_1$, $E = \mathbb{H}_1(\mathbb{F}_q)$, $m = q$ gives $m |\Omega| q^{-A_1^{\mathrm{rd}}(\infty, 1)} = 1 + q^{-1} > 1$, so $(m |\Omega| q^{-A_1^{\mathrm{rd}}(u, 1)})^u \to \infty$ as $u \to \infty$ while $|E| = q^3$ stays bounded.
- **Boundary example**: [`erratum_Nm_refined_u_top_counterexample`](Papers/arxiv_2603_02111/Counterexamples.lean) records this divergence at $u = \infty$ for every finite field $F$.
- **Formalization**: [`thm_Nm_refined_unexponentiated`](Papers/arxiv_2603_02111/ApplicationsAndExamples.lean) proves the unexponentiated inequality $m |\Omega|^{1/v} \le C_{u, v} q^{A_1^{\mathrm{rd}}(u, v)} |E|^{1/u}$ for all $1 \le u, v \le \infty$ (with `Ω.Nonempty ∨ v ≠ ∞`), and [`thm_Nm_refined`](Papers/arxiv_2603_02111/ApplicationsAndExamples.lean) proves the exponentiated inequality for all $1 \le u < \infty$ and $1 \le v \le \infty$.

---

### 4. Nonemptiness Guard when $v = \infty$ in Theorem 1.8

- **Source location**: `Submitted_version.tex`, Theorem 1.8 (Section 1 and Section 10).
- **Source statement**: Theorem 1.8 assumes $\varnothing \neq \Omega \subset \mathcal{D}_1$.
- **Note**: When $\Omega = \varnothing$, $E = \varnothing$, $m = 1$, and $v = \infty$, $\|\mathbf{1}_\varnothing\|_{\ell^\infty(\varnothing)} = 0 \neq 1$, whereas the convention $|\varnothing|^{1/\infty} = 1$ would make the right-hand side positive while $|E| = 0$.
- **Boundary example**: [`erratum_Nm_refined_empty_v_top_counterexample`](Papers/arxiv_2603_02111/Counterexamples.lean) records the failure at $\Omega = \varnothing, v = \infty$ over every finite field $F$ and every $1 \le u < \infty$.
- **Formalization**: Both [`thm_Nm_refined_unexponentiated`](Papers/arxiv_2603_02111/ApplicationsAndExamples.lean) and [`thm_Nm_refined`](Papers/arxiv_2603_02111/ApplicationsAndExamples.lean) weaken $\varnothing \neq \Omega$ to the sharp guard `Ω.Nonempty ∨ v ≠ ∞`, ensuring $\|\mathbf{1}_\Omega\|_{\ell^v(\Omega)} = |\Omega|^{(v^{-1}).\mathrm{toReal}}$.

## Source & Attribution

- **Title**: *Horizontal Kakeya maximal operators in finite Heisenberg groups: Exact exponents and applications*
- **Author(s)**: Thang Pham, Andrea Pinamonti, Dung The Tran, Boqing Xue
- **Copyright**: Copyright © 2026 Thang Pham, Andrea Pinamonti, Dung The Tran, Boqing Xue (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.02111 (`arXiv:2603.02111v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Rank-1 and refined-direction results (standard Lean axioms)**: `Defs.lean`, `PlanarReduction.lean`, `RankOneExponent.lean`, `RefinedL2Bound.lean`, `RefinedExponent.lean`, `ApplicationsAndExamples.lean`, and `Counterexamples.lean` depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In particular, `thm_exact_A`, `thm_sr_l2_bound`, `thm_sr_l2_sharp`, `thm_exact_rd`, `thm_Nm_refined`, `thm_Nm_22`, `fullRefinedHeisenbergKakeya_card_ge`, `thm_co_1mar`, all separating examples, and the Section 11.2 straightening bounds are proved unconditionally under standard Lean axioms.
- **Higher-rank exponents (Ellenberg–Oberlin–Tao external theorem)**: In `HigherRankExponent.lean`, the projective cardinality bounds, higher-rank planar domination (`lem_Hn_domination`), and all three lower bounds (`lem_Hn_lower_1`–`lem_Hn_lower_3`) are proved under standard Lean axioms, whereas `thm_EOT_lines`, `lem_Hn_diagonal`, `horizLineOpN_l2n_bound`, `lem_Hn_upper_1`–`lem_Hn_upper_5`, and `thm_exact_Hn` invoke the published external theorem `FiniteFieldIncidence.ellenberg_oberlin_tao_kakeya_maximal` (J. S. Ellenberg, R. Oberlin, and T. Tao, *The Kakeya set and maximal conjectures for algebraic varieties over finite fields*, *Mathematika* 56(1), 2010, pp. 1–25, Theorem 1.3), declared in `PaperLib.Combinatorics.FiniteFieldIncidence.KakeyaMaximal`.
- **Formalization notes**: Generalizations to arbitrary finite fields ($q \ge 2$) and sharp boundary conditions are documented in `## Formalization Notes`, with illustrative boundary examples in `Counterexamples.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv-2603.02111.lean](Papers/arxiv_2603_02111/) | Umbrella module re-exporting all formalization leaves |
| [Defs.lean](Papers/arxiv_2603_02111/Defs.lean) | `HorizDir`, `HorizLine`, `tSlope`, `RefinedDirection` ($\mathcal{D}_n$), normal forms (`refinedDirOneEquiv`), line-family cardinalities, `IsFullRefinedHeisenbergKakeya`, `IsAffineKakeya`, `horizKakeyaMaximal`, `refinedHorizKakeyaMaximal`, `horizKakeyaExp` ($A_n(u,v)$), `refinedKakeyaExp` ($A_1^{\mathrm{rd}}(u,v)$) |
| [PlanarReduction.lean](Papers/arxiv_2603_02111/PlanarReduction.lean) | Discrete $\ell^p$ embeddings, Riesz–Thorin interpolation, `fiberAggNorm`, `lem_planar_domination`, `quadSurface` non-reversibility (`goodremark_horiz_maximal`), $TT^*$ planar $\ell^2$ bound (`lem_planar_l2`), `lem_planar_endpoints`, `thm_planar_all_u`, `thm_diag`, and `horizLineOp` |
| [RankOneExponent.lean](Papers/arxiv_2603_02111/RankOneExponent.lean) | Regionwise mixed-norm bounds (`thm_upper_left`, `thm_blue`, `thm_lower_right_1`, `thm_green`, `thm_lower_right_2`), test-function lower bounds (`lem_lb_fan`, `lem_lb_line`, `lem_lb_point`), and `thm_exact_A` |
| [HigherRankExponent.lean](Papers/arxiv_2603_02111/HigherRankExponent.lean) | `card_horizDir_eq_div`, `card_horizDir_bounds`, `lem_Hn_domination`, `thm_EOT_lines`, `lem_Hn_diagonal`, `lem_Hn_upper_1`–`5`, `lem_Hn_lower_1`–`3`, and `thm_exact_Hn` |
| [RefinedL2Bound.lean](Papers/arxiv_2603_02111/RefinedL2Bound.lean) | Line parametrizations, `projLineOfRefinedDir_injective`, `refinedLineOp`, central Fourier decomposition and Plancherel identity, zero- and nonzero-frequency $\ell^2$ bounds, `thm_sr_l2_bound` ($C = 5$), and `thm_sr_l2_sharp` |
| [RefinedExponent.lean](Papers/arxiv_2603_02111/RefinedExponent.lean) | `lem_rd_endpoints`, `lem_rd_diagonal`, `lem_rd_upper_u_le_2_{a,b,c}`, `lem_rd_upper_u_ge_2_{a,b}`, `lem_rd_lb_{pointmass,single_line,blocking,constant}`, `cor_rd_universal_lower`, and `thm_exact_rd` |
| [ApplicationsAndExamples.lean](Papers/arxiv_2603_02111/ApplicationsAndExamples.lean) | `thm_Nm_refined_unexponentiated`, `thm_Nm_refined`, `thm_Nm_22`, `fullRefinedHeisenbergKakeya_card_ge`, `thm_co_1mar`, `ex_affine_not_refined`, `ex_refined_not_affine`, `ex_rd_l3_sharp`, and Section 11.2 (`omega1Set`, `omega2Set`, `nonHorizParam`, `straightenMap`, `muSlice`) |
| [Counterexamples.lean](Papers/arxiv_2603_02111/Counterexamples.lean) | Boundary examples `erratum_goodremark_counterexample`, `erratum_planar_sqrt2_counterexample`, `erratum_Nm_refined_u_top_counterexample`, and `erratum_Nm_refined_empty_v_top_counterexample` |

Supporting reusable library modules used by this formalization:
- `PaperLib.GroupTheory.SpecificGroups.SymplecticHeisenberg` (`SymplecticHeisenberg R n`, balanced symplectic multiplication, center/commutator/nilpotency API, cardinality $|R|^{2n+1}$)
- `PaperLib.Analysis.Interpolation.FiniteLp` (`MeasureTheory.finiteLpNorm`, discrete $\ell^p$ embeddings, finite-set Riesz–Thorin interpolation)
- `PaperLib.Combinatorics.FiniteFieldIncidence.KakeyaMaximal` (`FiniteFieldIncidence.vecAffineLineOfDir`, `kakeyaMaximal`, unconditional $d = 1$ and $d = 2$ bounds, exponent-sharpness counterexample, and `ellenberg_oberlin_tao_kakeya_maximal`)

## Source-to-Lean Correspondence

| Compiled TeX Reference (`Submitted_version.tex`, v2) | Lean Declaration(s) (`Papers.arxiv_2603_02111`) |
|:--- |:--- |
| Section 1, Eq. (3) (line parametrization) & $\mathcal{M}_{\mathbb{H}_n}$ | `mem_horizLine_param_iff`, `horizKakeyaMaximal`, `tSlope` (`Defs.lean`) |
| Definitions 1.1–1.3 & Eq. (4) ($\mathcal{D}_n$, $\mathrm{Dir}(L)$, $\mathcal{M}^{\mathrm{rd}}_{\mathbb{H}_n}$) | `RefinedDirection`, `refinedDir`, `refinedDirOneEquiv`, `IsFullRefinedHeisenbergKakeya`, `refinedHorizKakeyaMaximal` (`Defs.lean`) |
| Eqs. (5), (8), Section 2.1 ($A_n(u,v)$, $A_1^{\mathrm{rd}}(u,v)$, cardinalities) | `horizKakeyaExp`, `refinedKakeyaExp`, `card_horizDir_*`, `card_allHorizLines_one` (`Defs.lean`) |
| Lemmas 2.1 & 2.2 ($\ell^p$ embeddings & interpolation) | `lem_embed_mono`, `lem_embed_card`, `interpolation_inequality` (`PlanarReduction.lean`) |
| Lemma 2.3 & Eqs. (13)–(14) (planar domination) | `fiberAggNorm`, `finiteLpNorm_fiberAggNorm`, `lem_planar_domination` (`PlanarReduction.lean`) |
| Remark 2.4 (non-reversibility paraboloid) | `quadSurface`, `goodremark_planar_maximal`, `goodremark_horiz_maximal` (`PlanarReduction.lean`), `erratum_goodremark_counterexample` (`Counterexamples.lean`) |
| Lemma 2.5 & Eq. (17) ($TT^*$ planar $\ell^2$ bound) | `planarLineOp_mul_adjoint`, `planarLineOp_l2_bound`, `lem_planar_l2` (`PlanarReduction.lean`) |
| Lemma 3.1, Theorem 3.2, Theorem 3.3 (planar endpoints & diagonal) | `lem_planar_endpoints`, `thm_planar_all_u`, `thm_planar_all_u_sqrt2`, `thm_diag`, `thm_diag_sqrt2` (`PlanarReduction.lean`), `erratum_planar_sqrt2_counterexample` (`Counterexamples.lean`) |
| Section 4 (Lemmas 4.1–4.5: regionwise upper bounds) | `thm_upper_left`, `thm_blue`, `thm_lower_right_1`, `thm_green`, `thm_lower_right_2` (`RankOneExponent.lean`) |
| Section 5 (Lemmas 5.1–5.3) & Theorem 1.4 ($A_1(u,v)$) | `lem_lb_fan`, `lem_lb_line`, `lem_lb_point`, `thm_exact_A` (`RankOneExponent.lean`) |
| Section 7 (Lemmas 7.1, 7.3–7.11, Theorem 7.2) & Theorem 1.5 ($A_n(u,v)$) | `card_horizDir_bounds`, `lem_Hn_domination`, `thm_EOT_lines`, `lem_Hn_diagonal`, `lem_Hn_upper_1`–`5`, `lem_Hn_lower_1`–`3`, `thm_exact_Hn` (`HigherRankExponent.lean`) |
| Section 8 & Theorem 1.6 (sharp $\ell^2$ bound) | `projLineOfRefinedDir_injective`, `refinedLineOp_l2_bound`, `thm_sr_l2_bound`, `thm_sr_l2_sharp_witness`, `thm_sr_l2_sharp` (`RefinedL2Bound.lean`) |
| Section 9 (Lemmas 9.1–9.8, universal lower bound) & Theorem 1.7 ($A_1^{\mathrm{rd}}(u,v)$) | `lem_rd_endpoints`, `lem_rd_diagonal`, `lem_rd_upper_u_le_2_{a,b,c}`, `lem_rd_upper_u_ge_2_{a,b}`, `lem_rd_lb_{pointmass,single_line,blocking,constant}`, `cor_rd_universal_lower`, `thm_exact_rd` (`RefinedExponent.lean`) |
| Theorem 1.8, Eqs. (10)–(11), Theorem 1.9 (Section 10) | `thm_Nm_refined_unexponentiated`, `thm_Nm_refined`, `thm_Nm_22`, `fullRefinedHeisenbergKakeya_card_ge`, `thm_co_1mar` (`ApplicationsAndExamples.lean`), `erratum_Nm_refined_u_top_counterexample`, `erratum_Nm_refined_empty_v_top_counterexample` (`Counterexamples.lean`) |
| Section 11.1 (separating examples & $\ell^3$ sharpness) | `ex_affine_not_refined`, `ex_refined_not_affine`, `ex_rd_l3_sharp_witness`, `ex_rd_l3_sharp` (`ApplicationsAndExamples.lean`) |
| Section 11.2 (affine Kakeya outlook & chart straightening) | `omega1Set`, `omega2Set`, `omega1Set_card_le`, `nonHorizParam`, `basepoint_avoidance_of_mem_omega2Set`, `straightenMap_line_isHorizLine`, `muSlice`, `omega2Set_eq_biUnion_muSlice`, `muSlice_card_le` (`ApplicationsAndExamples.lean`) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2603_02111'
```
