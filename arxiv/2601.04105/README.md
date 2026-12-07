# Time Reparametrization and Chaotic Dynamics in Conformable $C_0$-Semigroups (`arXiv:2601.04105`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Time Reparametrization and Chaotic Dynamics in Conformable $C_0$-Semigroups*
- **Author(s)**: Mohamed Khoulane, Aziz El Ghazouani, M'hamed El Omari
- **Copyright**: Copyright © 2026 Mohamed Khoulane, Aziz El Ghazouani, M'hamed El Omari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.04105 (`arXiv:2601.04105`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This formalization covers all compiled mathematical definitions, propositions, lemmas, theorems,
examples, and remarks from
`Confshyon.tex`
(`arXiv:2601.04105v1`, 2026-01-07, Sections 2–6), verified in Lean 4 strictly **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero external
megatheorems.

All declarations live in `namespace Papers.arxiv_2601_04105` on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers:
- Conformable derivatives: `PaperLib.Analysis.FractionalCalculus.Conformable`
- Classical strongly continuous semigroups, complex generators, orbit derivatives, and similarity:
  `TauCeti.Analysis.Semigroups.{Basic,Similarity,Generator,BoundedGenerator}`
- Classical linear hypercyclicity, Devaney chaos, Godefroy–Shapiro criterion, and backward shift
  on $\ell^1(\mathbb{N}, \mathbb{C})$: `PaperLib.Dynamics.LinearDynamics.Chaos.*`
- Weak derivatives on open intervals and $L^p$ translations:
  `TauCeti.Analysis.Sobolev.WeakDeriv.*`, `TauCeti.MeasureTheory.Function.Lp.Translation`
- Exponential solutions to Cauchy's functional equation:
  `PaperLib.Analysis.Real.CauchyFunctional`

Four repairable statement discrepancies identified in `Confshyon.tex` (Proposition 2,
Theorem 9, Proposition 10, and Proposition 11) are corrected in
the corresponding Lean theorems and witnessed by explicit standard-Lean-axioms counterexample
theorems in `ErrataCounterexamples.lean`; see [Formalization Notes](#formalization-notes) below.

---

## Formalization Notes

Every item below is a repairable local statement discrepancy in `arXiv:2601.04105v1`
(`Confshyon.tex`): all sound definitions, sharp repairs, and
downstream theorems are formalized in full under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), and each discrepancy is accompanied by a verified counterexample theorem in
`Papers.arxiv_2601_04105`.

### 1. Normalization Factor in the Finite-Interval $L^{p,\alpha}$ Pullback (Proposition 2)

- **Location**: `Confshyon.tex:442-469` (Proposition 2, `arXiv:2601.04105v1`).
- **Source statement**: Proposition 2 states that for $I = (0, T)$
  ($0 < T \le \infty$) and $\alpha \in (0, 1)$, the unscaled pullback
  $(Uf)(s) = f(s^{1/\alpha})$ is an isometric isomorphism
  $L^{p,\alpha}(0, T) \to L^p(0, T^\alpha)$. In the proof (`Confshyon.tex:466-467`), the authors
  note that equality holds up to the normalization factor $\alpha^{-1}$ absorbed into the norm.
- **Discrepancy**: With the standard norms defined in Section 3 (`Confshyon.tex:419-424`),
  $$\|Uf\|_{L^p(0, T^\alpha)} = \alpha^{1/p}\,\|f\|_{p,\alpha},$$
  so $U$ is not a strict isometry whenever $\alpha \in (0, 1)$, $1 \le p < \infty$, and $f \ne 0$.
- **Counterexamples**:
  - `Papers.arxiv_2601_04105.erratum1_prop_isometry_counterexample`
    (`ErrataCounterexamples.lean`): for $T = 1$, $\alpha = 1/2$, $p = 1$, and $f \equiv 1$ in
    $L^{1,1/2}(0, 1)$, $\|Uf\|_{L^1(0,1)} = 1$ whereas $\|f\|_{1,1/2} = 2$.
  - `Papers.arxiv_2601_04105.erratum1_no_unscaled_isometry_of_lt_one`
    (`ErrataCounterexamples.lean`): for all $T > 0$, $\alpha \in (0, 1)$, $1 \le p < \infty$, and
    nonzero $f \in L^{p,\alpha}(0, T)$, $\|Uf\|_{L^p(0,T^\alpha)} \ne \|f\|_{p,\alpha}$.
  - `Papers.arxiv_2601_04105.prop_isometry_unscaled_counterexample`
    (`ConformableLebesgue.lean`): explicit integral computation $\int_0^1 |1|\,ds = 1 \ne 2 =
    \int_0^1 |1|\,t^{-1/2}\,dt$.
- **Repair formalized**: As in Section 4.3 (`Confshyon.tex:666`), normalizing by $\alpha^{-1/p}$
  via $(U_p f)(s) = \alpha^{-1/p} f(s^{1/\alpha})$ yields an exact linear isometric isomorphism
  `Papers.arxiv_2601_04105.conformableLpIntervalIsometry` (`ConformableLebesgue.lean`), while
  the unscaled continuous linear isomorphism `Papers.arxiv_2601_04105.conformableLpIntervalUnscaled`
  satisfies the exact scaling identity `norm_conformableLpIntervalUnscaled`.

### 2. Connectedness Hypothesis in the Conformable Desch–Schappacher–Webb Criterion (Theorem 9)

- **Location**: `Confshyon.tex:963-977` (Theorem 9, `arXiv:2601.04105v1`).
- **Source statement**: Theorem 9 states that if $X$ is separable, $S$ is a
  $C_0$-$\alpha$-semigroup with $\alpha$-generator $A$, $V \subseteq \sigma_p(A)$ is an open set
  with $V \cap i\mathbb{R} \ne \emptyset$, and $x_\lambda \in D(A) \setminus \{0\}$ ($\lambda \in
  V$) is a family of eigenvectors such that $\lambda \mapsto \langle \phi, x_\lambda \rangle$ is
  analytic on $V$ for all $\phi \in X^*$ and vanishes on all of $V$ only when $\phi = 0$, then
  $S$ is $\alpha$-chaotic (and $\alpha$-hypercyclic).
- **Discrepancy**: The statement omits connectedness of $V$ (or totality on a single connected
  component of $V$ intersecting $i\mathbb{R}$). On a disconnected open set $V = V_1 \cup V_2$ with
  only $V_2$ meeting $i\mathbb{R}$, the identity theorem for analytic functions cannot transfer
  vanishing on $V_2$ across to $V_1$, so $\mathrm{span}\{x_\lambda : \lambda \in V_2\}$ can fail
  to be dense in $X$ while $\mathrm{span}\{x_\lambda : \lambda \in V\}$ is total.
- **Counterexample**:
  - `Papers.arxiv_2601_04105.erratum2_dsw_alpha_disconnected_counterexample`
    (`ErrataCounterexamples.lean`): on the separable complex Banach space
    $X = \ell^1(\mathbb{N}, \mathbb{C}) \times \ell^1(\mathbb{N}, \mathbb{C})$ with bounded
    operator $A = (B - 2 I) \oplus B$ (where $B$ is the backward shift on $\ell^1$), the family
    $S(t) = \exp((t^\alpha / \alpha) A)$ is a complex-linear $C_0$-$\alpha$-semigroup for every
    $\alpha > 0$. Setting $V = B(-2, 1/2) \cup B(0, 1/2)$ (which meets $i\mathbb{R}$ at $0$) and
    $x_\lambda = ((\lambda + 2)^n)_{n \ge 0} \oplus 0$ on $B(-2, 1/2)$,
    $x_\lambda = 0 \oplus (\lambda^n)_{n \ge 0}$ on $B(0, 1/2)$ satisfies all listed hypotheses
    of Theorem 9 except connectedness of $V$. However, $\|(S(t)y)_1\| \le
    e^{-t^\alpha/\alpha}\|y_1\| \le \|y_1\|$ for all $t \ge 0$, so $S$ is neither
    $\alpha$-hypercyclic nor $\alpha$-chaotic.
- **Repair formalized**: Adding `IsPreconnected V` (connectedness of $V$, as in the classical
  Desch–Schappacher–Webb theorem) makes both `Papers.arxiv_2601_04105.desch_schappacher_webb_classical`
  and `Papers.arxiv_2601_04105.desch_schappacher_webb_alpha` (together with
  `desch_schappacher_webb_alpha_isAlphaHypercyclic` and
  `desch_schappacher_webb_alpha_isAlphaTopologicallyTransitive`) unconditionally true
  (`ConformableChaos.lean`), with joint-hypothesis non-vacuity witnessed on
  $\ell^1(\mathbb{N}, \mathbb{C})$ by `desch_schappacher_webb_alpha_nonvacuity`
  (`ErrataCounterexamples.lean`).

### 3. Contraction Estimate and Classical Semigroup Law for $\mathcal{T}_\alpha(t)$ (Proposition 10)

- **Location**: `Confshyon.tex:1057-1108` (Proposition 10, `arXiv:2601.04105v1`).
- **Source statement**: Proposition 10 states that for $1 \le p <
  \infty$, the conformable translation family $(\mathcal{T}_\alpha(t) f)(x) =
  f((x^\alpha + t)^{1/\alpha})$ on $L^{p,\alpha}(\mathbb{R}_+)$ satisfies
  $\|\mathcal{T}_\alpha(t) f\|_{p,\alpha} = \|f\|_{p,\alpha}$ for every $t \ge 0$ and is a
  $C_0$-$\alpha$-semigroup in the sense of Section 2.
- **Discrepancies**:
  1. *Contraction rather than strict isometry*: As shown in `Confshyon.tex:1094-1097`, substituting
     $\eta = \xi + t$ yields $\alpha^{-1}\int_t^\infty |f(\eta^{1/\alpha})|^p\,d\eta \le
     \|f\|_{p,\alpha}^p$; the discarded interval $(0, t)$ contributes nonzero mass whenever $t > 0$
     and $f$ does not vanish a.e. on $(0, t^{1/\alpha})$. Thus $\mathcal{T}_\alpha(t)$ (and
     likewise the half-line classical left shift $\tau(t)$ on $L^p(0, \infty)$) is a contraction,
     not an isometry for $t > 0$.
  2. *Classical semigroup law rather than $\alpha$-semigroup law*: By the paper's own calculation
     (`Confshyon.tex:1070-1079`) and Remark 6 (L1110–1122),
     $\mathcal{T}_\alpha(s)\mathcal{T}_\alpha(t) = \mathcal{T}_\alpha(s + t)$, which is the
     classical additive semigroup law $S(s + t) = S(s)S(t)$ rather than the conformable
     $\alpha$-semigroup law $S((r + q)^{1/\alpha}) = S(r^{1/\alpha}) S(q^{1/\alpha})$ when
     $\alpha \in (0, 1)$. (Passing from $\mathcal{T}_\alpha$ via `ofClassicalSemigroup` yields
     the reparametrized $C_0$-$\alpha$-semigroup $t \mapsto \mathcal{T}_\alpha(t^\alpha / \alpha)$.)
- **Counterexamples**:
  - `Papers.arxiv_2601_04105.erratum3_semigroup_isometry_counterexample`
    (`ErrataCounterexamples.lean`): for $\alpha = 1/2$, $p = 1$, $t = 1$, and
    $f = U_1^{-1}(\mathbf{1}_{(0, 1)}) \in L^{1,1/2}(\mathbb{R}_+)$, $\|f\|_{1,1/2} = 1$ while
    $\mathcal{T}_{1/2}(1) f = 0$.
  - `Papers.arxiv_2601_04105.erratum3_not_conformableSemigroup_half`
    (`ErrataCounterexamples.lean`): for $\alpha = 1/2$ and $p = 1$,
    $f = U_1^{-1}(\mathbf{1}_{(2, 3)})$ satisfies
    $\mathcal{T}_{1/2}((1 + 1)^2) f = \mathcal{T}_{1/2}(4) f = 0$, whereas
    $\|\mathcal{T}_{1/2}(1)(\mathcal{T}_{1/2}(1) f)\|_{1,1/2} = 1$, so $\mathcal{T}_{1/2}$ is not a
    `ConformableC0Semigroup ℂ (1 / 2)`.
- **Repair formalized**: In `ConformableTranslation.lean`, $\mathcal{T}_\alpha$ is formalized as
  a classical `TauCeti.Semigroups.StronglyContinuousSemigroup`
  (`Papers.arxiv_2601_04105.conformableTranslationSemigroup`) satisfying the contraction bound
  `norm_conformableTranslationOp_le`, the classical semigroup law `conformableTranslationOp_add`,
  and exact similarity `conformableTranslationSemigroup_eq_similar` with
  `classicalLeftTranslation`.

### 4. Missing $\alpha^{-1}$ Factor in the Conformable Translation Generator (Proposition 11)

- **Location**: `Confshyon.tex:1128-1148` (Proposition 11,
  `arXiv:2601.04105v1`).
- **Source statement**: Proposition 11 states that for
  $1 \le p < \infty$, the infinitesimal generator $\mathcal{G}_\alpha$ of
  $\{\mathcal{T}_\alpha(t)\}_{t \ge 0}$ on $L^{p,\alpha}(\mathbb{R}_+)$ acts as
  $\mathcal{G}_\alpha f = \partial_x^\alpha f$ (with $\partial_x^\alpha f(x) = x^{1-\alpha} f'(x)$
  for smooth $f$).
- **Discrepancy**: Under the substitution $\xi = x^\alpha$ intertwining $\mathcal{T}_\alpha(t)$ with
  $(\tau(t)g)(\xi) = g(\xi + t)$ (`U_p \mathcal{T}_\alpha(t) U_p^{-1} = \tau(t)`), the chain
  rule gives
  $$\frac{d}{d\xi}\bigl(f(\xi^{1/\alpha})\bigr)
    = \frac{1}{\alpha}\,\xi^{\frac{1}{\alpha} - 1}\,f'\bigl(\xi^{1/\alpha}\bigr)
    = \frac{1}{\alpha}\,x^{1-\alpha}\,f'(x)
    = \frac{1}{\alpha}\,\partial_x^\alpha f(x).$$
  Consequently, for $\alpha \in (0, 1)$, the generator of $\{\mathcal{T}_\alpha(t)\}_{t \ge 0}$
  is $\mathcal{G}_\alpha f = \alpha^{-1}\,\partial_x^\alpha f$ rather than $\partial_x^\alpha f$
  (matching $\partial_x^\alpha f$ at $\alpha = 1$).
- **Counterexample**:
  - `Papers.arxiv_2601_04105.erratum4_generator_conf_translation_counterexample`
    (`ErrataCounterexamples.lean`): for $\alpha = 1/2$ and $p = 1$, a $C^1$ compactly supported
    bump function $u$ on $(0, \infty)$ represents $f \in D(\mathcal{G}_{1/2})$ satisfying
    $\mathcal{G}_{1/2} f = 2\,\partial_x^{1/2} u$ almost everywhere with respect to $d\mu_{1/2}$,
    and $\mathcal{G}_{1/2} f \ne \partial_x^{1/2} u$ both $d\mu_{1/2}$-a.e. and in
    $L^{1,1/2}(\mathbb{R}_+)$.
- **Repair formalized**: In `ConformableTranslationGenerator.lean`,
  `Papers.arxiv_2601_04105.conformableTranslation_generator_iff_hasWeakConformableDerivOn`
  establishes the exact distributional characterization $\mathcal{G}_\alpha f = g$ iff
  `HasWeakConformableDerivOn α f (fun x ↦ α • g x)` (i.e., $U_p f \in W^{1,p}(0, \infty)$ with
  weak derivative $U_p g$, with no boundary trace restriction at $0$), and
  `conformableTranslation_generator_of_contDiffOn` proves $\mathcal{G}_\alpha f = \alpha^{-1}
  \partial_x^\alpha u$ a.e. for $u \in C^1_c((0, \infty))$ (specializing to
  `conformableTranslation_generator_one_of_contDiffOn` at $\alpha = 1$).

### Minor Notation & Cross-Reference Notes

- **Example 2 function space (`Confshyon.tex:351`)**: The space $C([0, \infty))$ equipped with the
  supremum norm is formalized as the Banach space of bounded continuous functions
  $C_b([0, \infty), \mathbb{R})$ (`BoundedContinuousFunction (Set.Ici (0 : ℝ)) ℝ`) in
  `shiftHalfSemigroup` (`ConformableSemigroups.lean`), ensuring finiteness of the supremum norm.
- **Generator definition in Section 2.2 (`Confshyon.tex:367-378`)**: Section 2.2 defines
  $\mathcal{A} x = \lim_{t \to 0^+} \mathcal{D}_t^\alpha S(t) x$, whereas Lemmas
  1 and 3 use the conformable difference
  quotient $(t^\alpha / \alpha)^{-1}(S(t)x - x)$. Both formulations are proved equivalent on
  Banach spaces in `alphaGenerator_tendsto_conformableDeriv` and
  `alphaGenerator_iff_tendsto_conformableDeriv` (`TimeReparametrizationDynamics.lean`).
- **Internal TeX cross-references (`Confshyon.tex:1143, 1147`)**: `Confshyon.tex:1143` cites
  Proposition 2 (`prop:isometry`) when intending Proposition 10 (`prop:semigroup_isometry`), and
  `Confshyon.tex:1147` cites `Lemma lem:conf_to_classical`, which is not separately labeled
  in the manuscript and corresponds to the chain-rule/Sobolev transfer verified directly in
  `ConformableTranslationGenerator.lean`.

---

## Module Map

| Module | Source Coverage (`Confshyon.tex`) | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2601_04105.ConformableSemigroups` | Sections 2.1–2.2, 4.1–4.2 (Theorem 4, Theorem 5) | `conformableMeasure`, `conformableIntegral`, `hasConformableDerivAt_of_contDiffOn`, `conformableDeriv_eq_of_contDiffOn`, `conformableClock`, `conformableClockInv`, `canonical_factorization`, `canonical_factorization_existsUnique`, `conformableDifferentiableAt_iff_differentiableAt_comp_clockInv`, `conformableDeriv_eq_deriv_comp_clockInv`, `hasConformableDerivAt_iff_hasDerivAt_comp_clockInv`, `ConformableSemigroup`, `ConformableC0Semigroup`, `expHalfSemigroup`, `shiftHalfSemigroup`, `alphaGenerator`, `alphaGenerator_one_eq_generator` |
| `Papers.arxiv_2601_04105.ConformableLebesgue` | Sections 3, 4.3 (Proposition 2, Theorem 6) | `ConformableLp`, `conformableMeasure_one_of_subset_Ioi`, `sigmaFinite_conformableMeasure`, `norm_rpow_conformableLp_eq_integral`, `norm_conformableLp_eq_integral`, `inner_conformableLp_two_eq_integral`, `conformableLp_completeSpace`, `conformableIntegral_eq_integral_clock`, `conformableIntervalIntegral_eq_intervalIntegral_clock`, `integrableOn_conformable_iff_integrableOn_clock`, `conformableLpIsometry`, `inner_conformableLpIsometry_two`, `conformableLpUnscaled`, `norm_conformableLpUnscaled`, `conformableLpIntervalIsometry`, `conformableLpIntervalUnscaled`, `norm_conformableLpIntervalUnscaled`, `prop_isometry_unscaled_counterexample` |
| `Papers.arxiv_2601_04105.TimeReparametrizationDynamics` | Sections 2.2, 4.4, 5.2 (Lemma 1, Proposition 8, Lemma 3) | `toClassicalSemigroup`, `ofClassicalSemigroup`, `ofClassicalSemigroupComplex`, `toClassicalSemigroup_apply_clock`, `eq_toClassicalSemigroup_of_reparam`, `alphaGenerator_eq_classical_generator`, `alphaGenerator_eq_complexGenerator`, `alphaGenerator_iff_tendsto_conformableDeriv`, `alphaGenerator_complex_iff_tendsto_conformableDeriv`, `IsConformableMildSolution`, `IsClassicalMildSolution`, `isConformableMildSolution_iff_isClassicalMildSolution` |
| `Papers.arxiv_2601_04105.ConformableChaos` | Sections 5.1, 5.3 (Lemma 2, Theorem 9) | `alphaOrbit`, `IsAlphaHypercyclicVector`, `IsAlphaHypercyclic`, `alphaPeriodicPts`, `IsAlphaChaotic`, `alphaStableSet`, `alphaEscapeSet`, `IsAlphaTopologicallyTransitive`, `alphaOrbit_eq_classicalOrbit`, `alphaStableSet_eq_classicalStableSet`, `alphaEscapeSet_eq_classicalEscapeSet`, `alphaPeriodicPts_eq_classicalPeriodicPts`, `isAlphaHypercyclic_iff_isClassicalHypercyclic`, `isAlphaChaotic_iff_isClassicalChaotic`, `isAlphaTopologicallyTransitive_iff_isClassicalTopologicallyTransitive`, `desch_schappacher_webb_classical`, `desch_schappacher_webb_alpha`, `desch_schappacher_webb_alpha_isAlphaHypercyclic`, `desch_schappacher_webb_alpha_isAlphaTopologicallyTransitive` |
| `Papers.arxiv_2601_04105.ConformableTranslation` | Section 6.1 (Definition 6, Proposition 10, Remark 6) | `LpHalfLine`, `classicalLeftTranslationOp`, `classicalLeftTranslation`, `conformableTranslationOp`, `conformableTranslationOp_ae_eq`, `norm_conformableTranslationOp_le`, `conformableTranslationSemigroup`, `conformableLpIsometry_conj_conformableTranslation`, `conformableTranslationSemigroup_eq_similar` |
| `Papers.arxiv_2601_04105.ClassicalTranslationGenerator` | Section 6.2 (classical ingredient, `Confshyon.tex:1145-1146`) | `classicalLeftTranslation_generator_iff_hasWeakLineDerivOn`, `mem_classicalLeftTranslation_generator_domain_iff` |
| `Papers.arxiv_2601_04105.ConformableTranslationGenerator` | Section 6.2 (Proposition 11) | `HasWeakConformableDerivOn`, `conformableTranslation_generator_conj`, `conformableTranslation_generator_iff_hasWeakConformableDerivOn`, `mem_conformableTranslation_generator_domain_iff`, `conformableTranslation_generator_of_contDiffOn`, `conformableTranslation_generator_of_contDiffOn_deriv`, `conformableTranslation_generator_one_of_contDiffOn` |
| `Papers.arxiv_2601_04105.WeightedConformableTranslation` | Section 6.3 (Definition 7, Proposition 12) | `weightedConformableTranslationOp`, `weightedConformableTranslationSemigroup`, `exists_exp_eq_of_aemeasurable_mul_add`, `weightedConformableTranslationSemigroup_eq_exp_of_measurable`, `expWeightedConformableTranslationSemigroup`, `conformableLpIsometry_conj_weightedConformableTranslation`, `orbit_dense_weightedConformableTranslation_iff`, `periodicPts_weightedConformableTranslation_iff`, `isClassicalHypercyclic_weightedConformableTranslation_iff`, `isClassicalChaotic_weightedConformableTranslation_iff`, `expWeightedConformableTranslationSemigroup_nonvacuity` |
| `Papers.arxiv_2601_04105.ErrataCounterexamples` | Formal counterexamples & non-vacuity witnesses (see Formalization Notes) | `erratum1_prop_isometry_counterexample`, `erratum1_no_unscaled_isometry_of_lt_one`, `erratum2_dsw_alpha_disconnected_counterexample`, `erratum3_semigroup_isometry_counterexample`, `erratum3_not_conformableSemigroup_half`, `erratum4_generator_conf_translation_counterexample`, `desch_schappacher_webb_alpha_nonvacuity` |
| `Papers/arxiv_2601_04105.lean` | Umbrella module | Re-exports all nine modules above |

---

## Verification

Verified on Lean `v4.36.0` via:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2601_04105`
