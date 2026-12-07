# Revisiting the Constant-Rank Constraint Qualification for Second-Order Cone Programs (`arXiv:2604.00365v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nguyen Huy Chieu, Nguyen Thi Quynh Trang, and Nguyen Thi Hai Yen,
*"Revisiting the Constant-Rank Constraint Qualification for Second-Order Cone Programs"*
(`arXiv:2604.00365v1`).

All mathematical definitions, theorems, propositions, corollaries, examples, and counterexamples
across Sections 2–5 of `arXiv:2604.00365v1` are proved unconditionally in Lean 4 with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`); no external megatheorems or open-conjecture
hypotheses are used. Section 1 (Introduction) and Section 6 (Concluding Remarks) consist solely of
narrative discussion.

## Formalization Notes

Source: Nguyen Huy Chieu, Nguyen Thi Quynh Trang, and Nguyen Thi Hai Yen, *"Revisiting the
Constant-Rank Constraint Qualification for Second-Order Cone Programs"*, `arXiv:2604.00365v1`
(`2CTY_2026Mar29_Submision.tex`).

---

### 1. Omitted Vertex Condition $g(\bar{x}) = 0$ in Corollary 4.2

- **Source location**: `2CTY_2026Mar29_Submision.tex`,
  Section 4, Corollary 4.2 (Eq. (4.8), lines 497–506) in
  `arXiv:2604.00365v1`.
- **Printed statement**: Let $\bar{x}$ be a feasible point of the affine second-order cone
  constraint $g(x) := A x + b \in \mathcal{Q}_m$ (Eq. (3.1)), and let
  $H(\bar{x}) := \nabla g(\bar{x})^*[N_{\mathcal{Q}_m}(g(\bar{x}))]$. Corollary 4.2 states that
  $H(\bar{x})$ is not closed if and only if there exists $v \in \mathrm{bd}^+(\mathcal{Q}_m)$ such
  that $\mathrm{Im}(A) \cap \mathcal{Q}_m = \mathbb{R}_+ v$ and $\mathrm{Im}(A) \neq \mathbb{R} v$
  (Eq. (4.8)).
- **Note**: Corollary 4.2 is presented as a direct consequence of Theorem 4.1. In Theorem 4.1,
  branch `(i)` establishes that $H(\bar{x})$ is closed whenever
  $g(\bar{x}) \in \mathcal{Q}_m \setminus \{0\}$, while branches `(ii)`–`(iv)` characterize
  closedness at the vertex $g(\bar{x}) = 0$. When negating the disjunction `(i)`–`(iv)` for a
  feasible point $\bar{x}$ ($g(\bar{x}) \in \mathcal{Q}_m$), the negation of `(i)` requires
  $g(\bar{x}) = 0$ in addition to Eq. (4.8). Because Eq. (4.8) depends only on
  the linear operator $A$ and not on $g(\bar{x})$, any affine constraint $g(x) = A x + b$ whose
  linear part $A$ satisfies Eq. (4.8) and whose feasible point $\bar{x}$ satisfies
  $g(\bar{x}) \neq 0$ (for example $g(\bar{x}) \in \mathrm{int}(\mathcal{Q}_m)$) satisfies Eq.
  (4.8) while having a closed normal-cone image $H(\bar{x})$. Note that the subsequent
  Example 4.3 in Section 4 (lines 508–515, citing Andreani et al., *Math. Program.* 202 (2023),
  Example 1) has $b = 0$ and $\bar{x} = (0, 0)$, so $g(\bar{x}) = 0$ holds there and its
  conclusion is unaffected.
- **Lean counterexample**: `Papers.arxiv_2604_00365.corollary_cy1610_printed_counterexample` in
  `Papers/arxiv-2604.00365/CRCQ.lean` instantiates $n = 2$, $m = 3$, $A(x_1, x_2) = (x_1, (x_1, x_2))$
  (`Papers.arxiv_2604_00365.ex1Map`), $b = (1, (0, 0))$, and $\bar{x} = (0, 0) \in \mathbb{R}^2$. Here
  $\bar{x}$ is feasible ($g(\bar{x}) = (1, (0, 0)) \in \mathrm{int}(\mathcal{Q}_3)$) and Eq.
  (4.8) holds with $v = (1, (1, 0)) \in \mathrm{bd}^+(\mathcal{Q}_3)$, whereas
  $H(\bar{x}) = \{0\}$ is closed.
- **Formalized statement**: `Papers.arxiv_2604_00365.not_isClosed_socNormalConeImage_affine_iff` in
  `Papers/arxiv-2604.00365/CRCQ.lean` proves that for any feasible point $\bar{x}$ of
  $g(x) = A x + b \in \mathcal{Q}(E)$, the set $H(\bar{x})$ fails to be closed if and only if
  $A \bar{x} + b = 0$ and there exists $v \in \mathrm{bd}^+(\mathcal{Q}(E))$ such that
  $\mathrm{Im}(A) \cap \mathcal{Q}(E) = \mathbb{R}_+ v$ and $\mathrm{Im}(A) \neq \mathbb{R} v$.

## Source & Attribution

- **Title**: *Revisiting the Constant-Rank Constraint Qualification for Second-Order Cone Programs*
- **Authors**: Nguyen Huy Chieu, Nguyen Thi Quynh Trang, and Nguyen Thi Hai Yen
- **Copyright**: Copyright © 2026 Nguyen Huy Chieu, Nguyen Thi Quynh Trang, and Nguyen Thi Hai Yen
  (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2604.00365 (`arXiv:2604.00365v1`, `math.OC`, 2026-04-01)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind,
  as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0
  legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2604.00365/` (exported
  via `Papers/arxiv-2604.00365.lean`), together with `README.md`, constitute an
  AI-generated formalization adapted from `arXiv:2604.00365v1`, translating and generalizing the
  mathematical statements, examples, and proofs into machine-checked Lean 4 over arbitrary
  finite-dimensional real inner product spaces. No endorsement by, or affiliation with, the original
  authors or copyright holders is implied.

## Mathematical Scope & Carrier Generalization

In `arXiv:2604.00365v1`, affine second-order cone constraints take the form
$g(x) := A x + b \in \mathcal{Q}_m$ (Eq. (3.1)), where $x \in \mathbb{R}^n$,
$A \in \mathbb{R}^{m \times n}$, $b \in \mathbb{R}^m$, and
$\mathcal{Q}_m := \{(v_0, v_r) \in \mathbb{R} \times \mathbb{R}^{m-1} \mid v_0 \ge \lVert v_r \rVert\}$
for $m \ge 1$. In this formalization:

- Ambient domain and cross-section spaces are arbitrary finite-dimensional real inner product spaces
  `X` and `E` (`[NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]`,
  `[NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]`), with the Lorentz cone
  modeled by `ProperCone.secondOrderCone E` inside the Euclidean product `WithLp 2 (ℝ × E)` (which
  includes the degenerate $m = 1$ ray case when `Subsingleton E` and all $m \ge 2$ cases).
- Coordinate-level Euclidean space `EuclideanSpace ℝ (Fin (d + 1))` is linked isometrically to
  `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))` via `Papers.arxiv_2604_00365.socCoordEquivFin`.
- Affine constraints are represented by `(fun x ↦ A x + b)` for continuous linear maps
  `A : X →L[ℝ] WithLp 2 (ℝ × E)` and shifts `b : WithLp 2 (ℝ × E)`, while general nonlinear
  preliminaries in Section 2 are stated for arbitrary maps `g : X → WithLp 2 (ℝ × E)` with standard
  differentiability hypotheses where chain-rule identities apply.

## Section-to-Module Mapping

| Compiled `.tex` section & item (`2CTY_2026Mar29_Submision.tex`) | Mathematical content | Lean module & main declaration(s) |
|:--- |:--- |:--- |
| §2 Preliminaries (L179–L194) | Lorentz cone coordinate bridge, nonzero boundary $\mathrm{bd}^+(\mathcal{Q}_m)$, reflected vector $\tilde{x}$, cone trichotomy, faces of $\mathbb{R}_+$ | `ConeGeometry.lean`: `Papers.arxiv_2604_00365.socCoordEquivFin`, `Papers.arxiv_2604_00365.socNonzeroBoundary`, `Papers.arxiv_2604_00365.socReflected`, `Papers.arxiv_2604_00365.mem_secondOrderCone_trichotomy`, `Papers.arxiv_2604_00365.isFaceOf_positive_real_iff`, `Papers.arxiv_2604_00365.isFaceOf_iff_nonempty_convex_isExtreme` |
| §2 Preliminaries, Eqs. (2.1) & (2.2) (L215–L230) | Piecewise Bouligand tangent cone $T_{\mathcal{Q}_m}(x)$ and Mordukhovich limiting normal cone $N_{\mathcal{Q}_m}(x)$ | `ConeGeometry.lean`: `Papers.arxiv_2604_00365.posTangentConeAt_secondOrderCone_{interior,zero,boundary}`, `Papers.arxiv_2604_00365.innerLimitingNormalCone_secondOrderCone_{interior,zero,boundary}` |
| §2 Preliminaries (L233–L242) | Natural $C^2$-reduction triples $(\mathcal{N}, \Xi, \mathcal{C})$ for $\mathcal{Q}_m$ | `ConeGeometry.lean`: `Papers.arxiv_2604_00365.contDiffOn_socEigenMin`, `Papers.arxiv_2604_00365.hasStrictFDerivAt_socEigenMin`, `Papers.arxiv_2604_00365.fderiv_socEigenMin_adjoint_one_of_mem_socNonzeroBoundary`, `Papers.arxiv_2604_00365.socNaturalReduction_isC2` |
| §2 Preliminaries, Eq. (2.5) (L271–L275) | Three-branch Euclidean distance formula $\mathrm{dist}(y, \mathcal{Q}_m)$ | `ConeGeometry.lean`: `Papers.arxiv_2604_00365.infDist_secondOrderCone_eq_norm_sub_proj`, `Papers.arxiv_2604_00365.infDist_secondOrderCone_{of_mem,of_neg_mem,of_notMem}` |
| §2 Preliminaries, Eq. (2.6) (L258–L312) | Feasible set $\Omega$, nondegeneracy, RCQ, MSCQ, $L_\Omega(\bar{x})$, $H(\bar{x})$, FCR, and CRCQ | `Preliminaries.lean`: `Papers.arxiv_2604_00365.socFeasibleSet`, `Papers.arxiv_2604_00365.socNonDegenerate`, `Papers.arxiv_2604_00365.socNonDegenerate_boundary_iff`, `Papers.arxiv_2604_00365.socRCQ`, `Papers.arxiv_2604_00365.socMSCQ`, `Papers.arxiv_2604_00365.socLinearizedCone`, `Papers.arxiv_2604_00365.socNormalConeImage`, `Papers.arxiv_2604_00365.socHasFCR`, `Papers.arxiv_2604_00365.socHasCRCQ` |
| §2 Preliminaries (L210, L280–L314) | Variational bridges ($\mathrm{RCQ} \iff \mathrm{Im}(\nabla g) - T_{\mathcal{Q}_m} = \mathbb{R}^m$, $\mathrm{Nondegen} \Rightarrow \mathrm{RCQ} \Rightarrow \mathrm{MSCQ}$, $T_\Omega = L_\Omega$ under MSCQ and FCR, $N_\Omega = H$ under MSCQ, $N_\Omega(\bar{x}) = \{0\} \Rightarrow \bar{x} \in \mathrm{int}(\Omega)$) | `VariationalBridges.lean` & `Equivalence.lean`: `Papers.arxiv_2604_00365.socRCQ_iff_range_sub_posTangentConeAt_eq_univ`, `Papers.arxiv_2604_00365.socNonDegenerate.socRCQ`, `Papers.arxiv_2604_00365.socRCQ_affine_imp_socMSCQ`, `Papers.arxiv_2604_00365.innerLimitingNormalCone_socFeasibleSet_eq_of_socMSCQ`, `Papers.arxiv_2604_00365.posTangentConeAt_socFeasibleSet_eq_of_socMSCQ`, `Papers.arxiv_2604_00365.mem_interior_of_innerLimitingNormalCone_eq_singleton_zero`, `Papers.arxiv_2604_00365.posTangentConeAt_socFeasibleSet_eq_of_socHasFCR_affine` |
| §3 Counterexample 3.1 (L328–L356) | Affine constraint $g(x) = (x_1, x_1, x_3) \in \mathcal{Q}_3$ failing FCR at $\bar{x} = (1, 0, 0)$ | `FCR.lean`: `Papers.arxiv_2604_00365.ce1Map`, `Papers.arxiv_2604_00365.counterexample_ce1` |
| §3 Theorem 3.2 (L359–L389) | Four-branch necessary and sufficient condition for FCR of affine SOCP constraints | `FCR.lean`: `Papers.arxiv_2604_00365.socHasFCR_affine_iff` |
| §3 Proposition 3.3 (L393–L413) | Failure of local preservation of the FCR property along feasible sequences | `FCR.lean`: `Papers.arxiv_2604_00365.fcr_not_locally_preserved_witness`, `Papers.arxiv_2604_00365.fcr_not_locally_preserved` |
| §4 Theorem 4.1 & Eq. (4.4) (L416–L494) | Necessary and sufficient condition for closedness of $H(\bar{x})$ and boundary ray intersection $\mathcal{Q}_m \cap v^\perp$ | `CRCQ.lean`: `Papers.arxiv_2604_00365.secondOrderCone_inter_orth_eq_of_mem_socNonzeroBoundary`, `Papers.arxiv_2604_00365.affine_range_inter_secondOrderCone_trichotomy`, `Papers.arxiv_2604_00365.isClosed_socNormalConeImage_affine_iff` |
| §4 Corollary 4.2 (Eq. (4.8), L497–L506) | Characterization of non-closedness of $H(\bar{x})$ (counterexample to printed omission of $g(\bar{x}) = 0$ and sharp repaired iff) | `CRCQ.lean`: `Papers.arxiv_2604_00365.corollary_cy1610_printed_counterexample`, `Papers.arxiv_2604_00365.not_isClosed_socNormalConeImage_affine_iff` |
| §4 Example 4.3 (L508–L515) | Non-closedness of $H(0)$ for $g(x_1, x_2) = (x_1, x_1, x_2) \in \mathcal{Q}_3$ | `CRCQ.lean`: `Papers.arxiv_2604_00365.ex1Map`, `Papers.arxiv_2604_00365.example_after_cy1610` |
| §4 Theorem 4.4 (L518–L536) | Six-branch necessary and sufficient characterization of CRCQ for affine SOCP constraints | `CRCQ.lean`: `Papers.arxiv_2604_00365.socHasCRCQ_affine_iff` |
| §4 Example 4.5 (L539–L545) | Validity of CRCQ at $\bar{x} = 0$ for $g(x) = (x, -x, 0) \in \mathcal{Q}_3$ | `CRCQ.lean`: `Papers.arxiv_2604_00365.ex4Map`, `Papers.arxiv_2604_00365.example_after_cy2010` |
| §5 Theorem 5.1 (L550–L657) | Equivalence of CRCQ and MSCQ for affine second-order cone constraints, variational corollaries, and benchmarks | `Equivalence.lean`: `Papers.arxiv_2604_00365.socHasCRCQ.socMSCQ_affine`, `Papers.arxiv_2604_00365.socMSCQ.socHasCRCQ_affine`, `Papers.arxiv_2604_00365.socHasCRCQ_affine_iff_socMSCQ`, `Papers.arxiv_2604_00365.socHasCRCQ_affine_iff_socMSCQ_unconditional`, `Papers.arxiv_2604_00365.posTangentConeAt_socFeasibleSet_eq_of_socHasCRCQ_affine`, `Papers.arxiv_2604_00365.innerLimitingNormalCone_socFeasibleSet_eq_of_socHasCRCQ_affine`, `Papers.arxiv_2604_00365.degBoundaryMap_benchmark`, `Papers.arxiv_2604_00365.ce1Map_not_socMSCQ`, `Papers.arxiv_2604_00365.ex1Map_fcr_not_socMSCQ`, `Papers.arxiv_2604_00365.ex4Map_socMSCQ_not_socRCQ` |
