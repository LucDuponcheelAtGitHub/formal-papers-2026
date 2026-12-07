# On the Plasticity of the Unit Spheres of $\ell_1$, $\ell_{\infty}$, $c$, and Hilbert Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor notation and proof-boundary discrepancies encountered while formalizing Section 4 of Maksym Levchenko and Olesia Zavarzina, *On the plasticity of the unit spheres of $\ell_1$, $\ell_{\infty}$, $c$, and Hilbert spaces* (`arXiv:2605.06622`, `SpheresPlasticity.tex`), together with the adjustments used in the formalization and the corresponding counterexamples verified in `Papers/arxiv_2605_06622/Errata.lean` under standard Lean axioms. None of these items affect the validity of the paper's main theorems (Theorem 4.1 on the plasticity of $S_{\ell_\infty}$ and $S_c$, Theorem 3.1 on $S_{\ell_1}$, and Section 2 on Hilbert spheres), all of which hold as stated.

---

### 1. Composition Order in the Normalized Map $F_1$ (`SpheresPlasticity.tex`, Section 4, line 294)

- **Source text (`arXiv:2605.06622`, line 294)**:
  For a non-expansive bijection $F : S_X \to S_X$ and $e = (1, 1, 1, \dots)$, the paper writes
  $F_1 = T_{F^{-1}(e)} F$ and states that $F_1(e) = e$ and $F_1(-e) = -e$.
- **Observation**:
  Because $T_a$ acts by pointwise multiplication by $a = F^{-1}(e) \in \mathrm{ext}(B_X)$, pre-composing with $T_{F^{-1}(e)}$ satisfies
  $$(F \circ T_{F^{-1}(e)})(e) = F(F^{-1}(e) \cdot e) = F(F^{-1}(e)) = e,$$
  whereas post-composing gives $(T_{F^{-1}(e)} \circ F)(e) = F^{-1}(e) \cdot F(e)$, which need not equal $e$ when $F$ permutes coordinates in addition to flipping signs. For instance, the bijective linear isometry $F(x^0, x^1, x^2, \dots) = (-x^1, x^0, x^2, \dots)$ on $S_{\ell_\infty}$ or $S_c$ satisfies $F(e) = (-1, 1, 1, \dots)$ and $F^{-1}(e) = (1, -1, 1, \dots)$, so $(T_{F^{-1}(e)} \circ F)(e) = (-1, -1, 1, \dots) \ne e$.
- **Formalization & Counterexample**:
  `LInftyAndCNormalization.lean` defines `subNormalizedMap` using $F_1 = F \circ T_{F^{-1}(e)}$, for which `subNormalizedMap_constOne` and `subNormalizedMap_neg_constOne` hold unconditionally. The counterexamples to $T_{F^{-1}(e)} \circ F$ on $S_{\ell_\infty}$ and $S_c$ are proved in `erratum_F1_paper_order_lInfty` and `erratum_F1_paper_order_convergentSeq` (`Errata.lean`).

---

### 2. Coordinate Permutation Direction in $P_F$ (`SpheresPlasticity.tex`, Section 4, lines 320–322)

- **Source text (`arXiv:2605.06622`, lines 320–322)**:
  Given the bijection $\sigma_F : \mathbb{N} \to \mathbb{N}$ characterized by $F_1(e_k) = e_{\sigma_F(k)}$, the paper defines $P_F : S_X \to S_X$ by $P_F(x^k) = (x^{\sigma_F^{-1}(k)})$ and sets $I_F = P_F F_1$, asserting that $I_F(x) = x$ for every $x \in E = \{\pm e_k\}_{k \in \mathbb{N}}$.
- **Observation**:
  For $x = e_{\sigma_F(j)}$, the $k$-th coordinate is $\delta_{k, \sigma_F(j)}$. Under $(P_F^{\mathrm{paper}}(x))^k = x^{\sigma_F^{-1}(k)}$, the $k$-th coordinate of $P_F^{\mathrm{paper}}(F_1(e_j)) = P_F^{\mathrm{paper}}(e_{\sigma_F(j)})$ equals $1$ when $\sigma_F^{-1}(k) = \sigma_F(j)$, i.e., $k = \sigma_F^2(j)$, giving $P_F^{\mathrm{paper}}(F_1(e_j)) = e_{\sigma_F^2(j)}$ rather than $e_j$ whenever $\sigma_F$ has order $> 2$. Concretely, for the 3-cycle coordinate isometry $F(x^0, x^1, x^2, x^3, \dots) = (x^2, x^0, x^1, x^3, \dots)$, we have $F(e) = e$, $F_1 = F$, $F_1(e_0) = e_1$, $F_1(e_1) = e_2$, and $P_F^{\mathrm{paper}}(F_1(e_0)) = e_2 \ne e_0$. Defining $(P_F(x))^k = x^{\sigma_F(k)}$ instead gives $(P_F(e_{\sigma_F(j)}))^k = (e_{\sigma_F(j)})^{\sigma_F(k)} = \delta_{k, j}$, so $(P_F \circ F_1)(e_j) = e_j$.
- **Formalization & Counterexample**:
  `LInftyAndCNormalization.lean` defines $I_F = P_F \circ F_1$ (`subNormalizedConjMap`) using `(P_F x) k = x (σ_F k)` (`subPermuteSphereIsometry hX σ_F.symm`), which fixes every element of $E$ (`subNormalizedConjMap_basis`, `subNormalizedConjMap_neg_basis`). The 3-cycle counterexamples on $S_{\ell_\infty}$ and $S_c$ are proved in `erratum_PF_paper_direction_lInfty` and `erratum_PF_paper_direction_convergentSeq` (`Errata.lean`).

---

### 3. Auxiliary Sign Vector in the Proof of Lemma 4.7 for $X = c$ (`SpheresPlasticity.tex`, Section 4, line 346)

- **Source text (`arXiv:2605.06622`, line 346)**:
  To prove $\mathrm{sgn}(x^k)\,\mathrm{sgn}(y^k) \ge 0$ in Lemma 4.7 simultaneously for $X = \ell_\infty$ and $X = c$, line 346 chooses $p \in \mathrm{ext}(B_X)$ such that $p^j = \mathrm{sgn}(x^j)$ for all $j \in \mathrm{supp}(x)$.
- **Observation**:
  In $X = c$, every extreme point $p \in \mathrm{ext}(B_c)$ has coordinates in $\{-1, 1\}$ and converges, hence is eventually constant (`extremePoints_closedBall_convergentSeq_iff_eventually_const`). For $x = (1, -1/2, 1/3, -1/4, \dots) \in S_c$, every coordinate is nonzero and alternates in sign, so no convergent sequence $p \in c$ (and thus no $p \in \mathrm{ext}(B_c)$) can satisfy $p^j = \mathrm{sgn}(x^j)$ on $\mathrm{supp}(x)$. The inequality $\mathrm{sgn}(x^k)\,\mathrm{sgn}(y^k) \ge 0$ of Lemma 4.7 nevertheless holds for both $\ell_\infty$ and $c$: testing non-expansiveness directly against the single signed coordinate vector $\mathrm{sgn}(x^k) e_k \in E \subseteq S_X$ (already fixed by $I_F$) gives $\|y - \mathrm{sgn}(x^k) e_k\| \le \|x - \mathrm{sgn}(x^k) e_k\| \le 1$, which forces $\mathrm{sgn}(x^k) y^k \ge 0$.
- **Formalization & Counterexample**:
  `sign_mul_subNormalizedConjMap_nonneg` (`LInftyAndCNormalization.lean`) proves Lemma 4.7(2) as stated using $\pm e_k \in E$. The non-existence of a sign-matching $p \in \mathrm{ext}(B_c)$ for $x^j = (-1)^j / (j + 1)$ is proved in `erratum_linf7_no_extremePoint_matching_signs_in_c` (`Errata.lean`).

---

### 4. Absolute Values on $M_1$ and $r_n = 0$ Boundary Steps in the Proof of Lemma 4.8 (`SpheresPlasticity.tex`, Section 4, lines 371–396)

- **Source text (`arXiv:2605.06622`, lines 349–396)**:
  Lines 349–361 define $M_n \subseteq S_X$ using nonnegative scalars $1 > r_1 > \dots > r_n \ge 0$ with $|x^i| = r_k$ on $A_k$. In the proof of Lemma 4.8:
  1. Line 371 writes that for $x \in M_1$, there is an $r \in (-1, 1)$ such that $x^k = r$ for every $k \in \mathbb{N} \setminus \{N\}$.
  2. Lines 373–376 merge $A_{k-1} \sqcup A_k$ by setting $\tilde{x}^i = \mathrm{sgn}(x^i)\,\frac{1}{2}(r_{k-1} + r_k)$ on $A_{k-1} \sqcup A_k$ and claim $\tilde{x} \in M_{n-1}$.
  3. Lines 393–396 define $\tilde{p}$ for $j \in A_k$ ($2 \le k \le n$) and $\varepsilon \in (0, 1 - \lambda)$ by setting $\tilde{p}^j = \mathrm{sgn}(p^j)$, $\tilde{p}^l = (\lambda + \varepsilon)\,\mathrm{sgn}(x^l)$ on $A_0 \sqcup A_1 \sqcup (A_2 \setminus \{j\})$, and $\tilde{p}^l = p^l + \varepsilon\,\mathrm{sgn}(p^l)$ on $A_m \setminus \{j\}$ ($m \ge 3$), claiming $\tilde{p} \in M_{n-1} \subseteq S_X$.
- **Observation**:
  1. Elements of $M_1$ satisfy $|x^k| = r_1$ rather than $x^k = r$ for $k \ne N$ (for example, $x = (1, -1/2, 1/2, 1/2, \dots) \in M_1 \cap S_c$; moreover, if $r_1 > 0$ in $X = c$, convergence ensures $\mathrm{sgn}(x^k)$ is eventually constant so $p^k = \mathrm{sgn}(x^k)$ lies in $\mathrm{ext}(B_c)$).
  2. Under the standard convention $\mathrm{sgn}(0) = 0$, when $r_n = 0$ (e.g., $x = (1, 1/2, 0, 0, \dots) \in M_2 \cap S_c$), the merged vector $\tilde{x}$ at lines 373–376 has $\tilde{x}^1 = 1/4$ and $\tilde{x}^i = 0$ for $i \ge 2$, leaving two distinct levels $\{1/4, 0\}$ outside $A_0$ so $\tilde{x} \notin M_1$.
  3. Similarly, when $r_n = 0$ and $j \in A_n$ (e.g., $p = (1, 3/4, 0, 0, \dots) \in M_2 \cap S_c$ with $j = 2$ and $\varepsilon = 1/8$), $p^l = 0$ on $A_2 = \{l \ge 2\}$ gives $\tilde{p} = (7/8, 7/8, 0, 0, \dots)$ with $\|\tilde{p}\|_\infty = 7/8 < 1$, so $\tilde{p} \notin S_c$.
- **Formalization & Counterexamples**:
  In `LInftyAndCDensity.lean` and `LInftyAndCSphere.lean`, we define both the paper's full level classes $M_n, M$ (`subLevelSet`, `subM`) and the strictly positive subclasses $M_n^+, M^+$ (`subPosLevelSet`, `subMPos`, requiring $r_k > 0$). On $M_n^+$, every coordinate is nonzero so $\tilde{x}, \tilde{p} \in M_{n-1}^+ \subseteq S_X$ and the paper's inductive argument goes through verbatim (`subNormalizedConjMap_eq_self_of_mem_subPosLevelSet`). Since $M^+$ is already dense in both $S_{\ell_\infty}$ (`dense_lInftyMPos`) and $S_c$ (`dense_convergentSeqMPos`), non-expansiveness of $I_F$ implies $I_F = \mathrm{id}$ on all of $S_{\ell_\infty}$ and $S_c$ (`lInftyNormalizedConjMap_eq_self`, `convergentSeqNormalizedConjMap_eq_self`), and in particular Lemma 4.8 holds without modification on the full union $M$ including $r_n = 0$ (`lInftyNormalizedConjMap_eqOn_lInftyM`, `convergentSeqNormalizedConjMap_eqOn_convergentSeqM`). The three step-level counterexamples on $S_c$ are proved in `erratum_lem_main_M1_not_constant_without_abs`, `erratum_lem_main_xtilde_not_in_M1_when_r2_zero`, and `erratum_lem_main_ptilde_not_on_sphere_when_rn_zero` (`Errata.lean`).

## Source & Attribution

- **Title**: *On the plasticity of the unit spheres of $\ell_1$, $\ell_{\infty}$, $c$, and Hilbert spaces*
- **Author(s)**: Maksym Levchenko, Olesia Zavarzina
- **Copyright**: Copyright © 2026 Maksym Levchenko, Olesia Zavarzina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.06622 (`arXiv:2605.06622v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of every definition, lemma, theorem, and corollary in Maksym Levchenko and Olesia Zavarzina, *On the plasticity of the unit spheres of $\ell_1$, $\ell_{\infty}$, $c$, and Hilbert spaces* (`arXiv:2605.06622`, `SpheresPlasticity.tex`). All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero conditional conjecture hypotheses.

Every theorem is stated on shared canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Plasticity and strong plasticity**: `Metric.IsPlastic` (`PaperLib.Topology.QuasiMetric.Plasticity`) and `Metric.IsStronglyPlastic` (`PaperLib.Topology.QuasiMetric.StrongPlasticity`), including the strong plasticity of totally bounded metric spaces (`Metric.IsStronglyPlastic.of_totallyBounded`).
- **Normed, strictly convex, and Hilbert spaces**: `NormedAddCommGroup`, `NormedSpace ℝ X`, `StrictConvexSpace ℝ X`, `InnerProductSpace ℝ H`, `Metric.sphere (0 : X) 1`, `Metric.closedBall (0 : X) 1`, and `Set.extremePoints ℝ`.
- **Sequence spaces**: `lp (fun _ : ℕ ↦ ℝ) 1` for $\ell_1$, `lp (fun _ : ℕ ↦ ℝ) 2` for $\ell_2$, `lp (fun _ : ℕ ↦ ℝ) ∞` for $\ell_\infty$, `SequenceSpace.ConvergentSeq ℝ` for the space $c$ of convergent real sequences (`PaperLib.Analysis.SequenceSpace.Basic`), and `SchauderBasis` (`TauCeti.Analysis.Normed.Module.Bases.Map`).

## Module Organization & Main Results

All paper-specific declarations live inside `namespace Papers.arxiv_2605_06622` and are exported via `Papers/arxiv_2605_06622.lean`:

- **`HilbertSphere.lean` (Section 2 — Hilbert spaces)**:
  - Unit-sphere characterizations of strict convexity on real normed spaces (`strictConvexSpace_iff_extremePoints_closedBall_eq_sphere`, `eq_neg_of_norm_sub_eq_two_sphere`, `strictConvexSpace_iff_sphere_norm_sub_eq_two`).
  - Antipodal equivariance $F(-x) = -F(x)$ for non-contractive maps (`map_neg_of_noncontractive_sphere`) and non-expansive bijections (`map_neg_of_bijective_nonexpansive_sphere`) on the unit sphere of a strictly convex real normed space.
  - Parallelogram-law proof that every non-contractive self-map (`isometry_of_noncontractive_hilbertSphere`) and every non-expansive bijection (`isometry_of_bijective_nonexpansive_hilbertSphere`) of the unit sphere of a real inner product space is an isometry, establishing strong plasticity (`isStronglyPlastic_hilbertSphere`) and plasticity (`isPlastic_hilbertSphere`), instantiated on $S_{\ell_2}$ (`isStronglyPlastic_l2Sphere`) alongside a proof that $S_{\ell_2}$ is not totally bounded (`not_totallyBounded_l2Sphere`).
- **`L1ExtremePoints.lean`, `L1FiniteComb.lean`, `L1Sphere.lean` (Section 3 — The space $\ell_1$)**:
  - Extreme points $\mathrm{ext}(B_{\ell_1}) = \{\pm e_k\}_{k \in \mathbb{N}}$ (`extremePoints_closedBall_l1`), Lemma 3.1 (`eq_pm_single_and_neg_of_forall_norm_sub_eq_two_l1`), and Lemma 3.2 (`symm_mem_extremePoints_and_neg_of_bijective_nonexpansive_l1Sphere`).
  - Norm identity and inductive preservation of normalized non-negative and signed finite linear combinations of $\{F^{-1}(e_k)\}$ under $F$: Lemma 3.3 (`map_sum_range_smul_symm_l1BasisSphere_of_nonneg`) and Lemma 3.4 (`map_sum_range_smul_symm_l1BasisSphere`).
  - Corollary 3.1 showing $\{F^{-1}(e_k)\}_{k \in \mathbb{N}}$ is a Schauder basis of $\ell_1$ (`symmL1BasisSchauderBasis`), construction of the linear isometric equivalence $T_F$ (`l1BasisLinearIsometryEquiv`) and conjugate sphere map $I_F = F \circ \tilde{T}_F$ (`l1SphereConjMap`), Lemma 3.5 proving $I_F = \mathrm{id}$ (`l1SphereConjMap_eq_self`), Theorem 3.1 establishing expand-contract plasticity of $S_{\ell_1}$ (`isometry_of_bijective_nonexpansive_l1Sphere`, `isPlastic_l1Sphere`), and non-total-boundedness of $S_{\ell_1}$ (`not_totallyBounded_l1Sphere`).
- **`LInftyAndCPrimitives.lean`, `LInftyAndCOperators.lean`, `LInftyAndCNormalization.lean`, `LInftyAndCDensity.lean`, `LInftyAndCSphere.lean` (Section 4 — The spaces $\ell_\infty$ and $c$)**:
  - Unified piecewise sequence subspace framework (`IsPiecewiseSeqSubspace`) instantiated on both $\ell_\infty$ (`isPiecewiseSeqSubspace_top`) and $c$ (`isPiecewiseSeqSubspace_convergentSeq`), together with explicit characterizations of $\mathrm{ext}(B_{\ell_\infty})$ (`extremePoints_closedBall_lInfty`) and $\mathrm{ext}(B_c)$ (`extremePoints_closedBall_convergentSeq_iff_eventually_const`).
  - Lemmas 4.1–4.3 and Corollary 4.1 characterizing $E = \{\pm e_k\}$ via distance $\le 1$ and $\mathrm{ext}(B_X)$ via distance $2$, and proving their invariance under $F$ and $F^{-1}$.
  - Pointwise sign-reflection isometries $T_a$, normalized bijection $F_1 = F \circ T_{F^{-1}(e)}$, Lemma 4.4 (`sub_symm_normalizedMap_flipOne_mem`), Lemma 4.5 (`subBasisPerm`), Corollary 4.2 (`sub_bijOn_pm_single`), coordinate permutation isometry $P_F$, conjugate map $I_F = P_F \circ F_1$, Lemma 4.6 (`subNormalizedConjMap_eq_self_of_mem_extremePoints`), and Lemma 4.7 (`abs_apply_subNormalizedConjMap_le`, `sign_mul_subNormalizedConjMap_nonneg`).
  - Finite-level partition classes $M_n$, $M_n^+$, $M$, and $M^+$, cofinite-block structure on $c$ (`exists_compl_finite_of_mem_convergentSeqLevelSet`), density of $M^+$ and $M$ in $S_{\ell_\infty}$ and $S_c$ (`dense_lInftyMPos`, `dense_lInftyM`, `dense_convergentSeqMPos`, `dense_convergentSeqM`), Lemma 4.8 on $M^+$ (`subNormalizedConjMap_eq_self_of_mem_subPosLevelSet`) and on all of $M$ (`lInftyNormalizedConjMap_eqOn_lInftyM`, `convergentSeqNormalizedConjMap_eqOn_convergentSeqM`), Theorem 4.1 establishing expand-contract plasticity of $S_{\ell_\infty}$ (`isometry_of_bijective_nonexpansive_lInftySphere`, `isPlastic_lInftySphere`) and $S_c$ (`isometry_of_bijective_nonexpansive_convergentSeqSphere`, `isPlastic_convergentSeqSphere`), and non-total-boundedness of both spheres (`not_totallyBounded_lInftySphere`, `not_totallyBounded_convergentSeqSphere`).
- **`Errata.lean` & `## Formalization Notes`**:
  - Minor operator-order, permutation-direction, and proof boundary adjustments needed in Section 4, documented with self-contained counterexamples on $S_{\ell_\infty}$ and $S_c$ in `## Formalization Notes` and `Errata.lean`.
