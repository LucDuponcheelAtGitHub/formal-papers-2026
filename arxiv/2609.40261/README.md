# Linear-Fractional Rotational Interval Exchange Transformations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexey Teplinsky, *Linear-fractional rotational interval exchange
transformations* (`arXiv:2609.40261`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record four mathematical statement and example discrepancies encountered while
formalizing the compiled source `LF_eng.tex` of Alexey Teplinsky,
*Linear-fractional rotational interval exchange transformations* (`arXiv:2609.40261`). Each item
includes the exact source location in `arXiv:2609.40261`, a mathematical explanation under the
paper's definitions, a compiling Lean 4 counterexample on genuine carriers satisfying all standing
and local assumptions, and the corresponding amended statement proved under standard Lean axioms.

---

### 1. Multi-segment linear scheme positivity in Proposition 1 (`LF_eng.tex:279–281`)

- **Source location**: Section 2.3 (*Induction for nonlinear positive IRE*), Proposition 1,
  `LF_eng.tex` lines 279–281 (`arXiv:2609.40261`).
- **Source statement**: *"Any elementary induction step that is applicable to a given nonlinear
  interval exchange transformation transforms it into a nonlinear interval exchange transformation,
  which is the first return map onto the appropriately cropped disjoint union of segments."*
- **Note**: In Section 2.1 (`LF_eng.tex:142`) and Section 2.2 (`LF_eng.tex:184`), an
  *interval exchange scheme* $\sigma$ is defined as a **(linearly) positive** two-arc IRE scheme
  (`Dynamics.IsIETScheme`), and a *nonlinear interval exchange transformation* $(\sigma, \mathbf{x},
  \mathbf{f})$ is defined as a nonlinear positive IRE whose underlying scheme $\sigma$ is an
  interval exchange scheme. On a single segment, every two-arc scheme is automatically linearly
  positive, and for linear shift IETs any applicable step preserves linear positivity. However, on
  **multiple segments**, beginning and ending intervals with the same label $\alpha$ in a nonlinear
  (even affine) IET can have unequal Euclidean lengths, allowing an applicable elementary induction
  step to produce a two-arc scheme $\sigma' = \Pi \sigma$ whose linear cycle-balance equations admit
  no positive solution. For instance, on $\mathcal{A} = \{0, 1, 2\}$ (`Fin 3`), the two-cycle scheme
  $$\sigma = \left\{\left[\begin{array}{cc} 0 & 2 \\ 0 & 1 \end{array}\right],\;
  \left[\begin{array}{c} 1 \\ 2 \end{array}\right]\right\}$$
  is linearly positive ($v_0 = v_1 = v_2 = 1$), and with endpoints $x_{0\mathrm{b}} = 0$,
  $x_{2\mathrm{b}} = 2$, $x_{1\mathrm{e}} = 3$, $x_{0\mathrm{e}} = 1$ on $[0, 3)$ and
  $x_{1\mathrm{b}} = 0$, $x_{2\mathrm{e}} = 1$ on $[0, 1)$ together with affine branches
  $f_0(t) = t/2$, $f_1(t) = 2t + 1$, $f_2(t) = t - 2$, the step $\Pi_{2,1}^{\mathrm{re}}$ is
  applicable ($x_{\sigma(1\mathrm{e})} = 1 < 2 = x_{2\mathrm{b}}$). Applying $\Pi_{2,1}^{\mathrm{re}}$
  yields $\sigma' = \{[0;\, 0, 1],\; [1, 2;\, 2]\}$, whose first cycle requires
  $v'_0 = v'_0 + v'_1$, forcing $v'_1 = 0$ and giving a counterexample to linear positivity of $\sigma'$.
- **Lean counterexample**: `Papers.arxiv_2609_40261.prop1_multiSegment_counterexample` in
  `Papers/arxiv_2609_40261/FirstReturn.lean`.
- **Amended statements**:
  1. Unconditionally for every two-arc nonlinear positive IRE (without needing linear positivity of
     $\sigma'$), any applicable step produces a two-arc nonlinear positive IRE realizing the exact
     first-return map on the cropped disjoint union of segments:
     `Papers.arxiv_2609_40261.IsNonlinearPositiveIRE.step`,
     `Papers.arxiv_2609_40261.isTwoArcIRScheme_applyIRStep_of_isApplicable`, and
     `Papers.arxiv_2609_40261.nonlinearIETMap_step_firstReturn`.
  2. Whenever $\sigma'$ is linearly positive (in particular, unconditionally whenever $\sigma'$ has
     a single cycle or when $(\sigma, \mathbf{x}, \mathbf{f})$ is a linear shift IET), the stepped
     system is a nonlinear IET:
     `Papers.arxiv_2609_40261.IsNonlinearIET.step_of_isPositiveIRScheme`,
     `Papers.arxiv_2609_40261.IsNonlinearIET.step_of_subsingleton_cycles`, and
     `Papers.arxiv_2609_40261.IsPositiveIRE.step_shiftBranches`.

---

### 2. Count of defined and non-prohibited steps in Section 3.3 (`LF_eng.tex:428–429`)

- **Source location**: Section 3.3 (*On the possibility of non-existence of an allowed step for a given interval exchange transformation*), Example,
  `LF_eng.tex` lines 428–429 (`arXiv:2609.40261`).
- **Source statement**: *"For this scheme $\sigma$, exactly four elementary induction steps are
  defined, namely $\Pi_{\beta\omega_2}^{\mathrm{lb}}$, $\Pi_{\beta\omega_2}^{\mathrm{le}}$,
  $\Pi_{\omega_2\omega_1}^{\mathrm{rb}}$, $\Pi_{\omega_2\omega_1}^{\mathrm{re}}$ (see Subsection
  2.3), and only two of them, namely $\Pi_{\beta\omega_2}^{\mathrm{lb}}$ and
  $\Pi_{\omega_2\omega_1}^{\mathrm{rb}}$, are not prohibited (see Subsection 3.2)."*
- **Note**: In the example scheme
  $\sigma = \{(\omega_1\mathrm{b}, \alpha\mathrm{e}),\; (\beta\mathrm{b}, \alpha\mathrm{b},
  \omega_2\mathrm{b}, \omega_1\mathrm{e}, \beta\mathrm{e}, \omega_2\mathrm{e})\}$, in addition to
  the transitions $\omega_2\mathrm{b} \mapsto \omega_1\mathrm{e}$ and
  $\omega_2\mathrm{e} \mapsto \beta\mathrm{b}$ in the 6-cycle, the 2-cycle
  $(\omega_1\mathrm{b}, \alpha\mathrm{e})$ satisfies both $\sigma(\omega_1\mathrm{b}) =
  \alpha\mathrm{e}$ and $\sigma(\alpha\mathrm{e}) = \omega_1\mathrm{b}$. By the domain criterion of
  Section 2.3 (`LF_eng.tex:231`), the four steps $\Pi_{\omega_1\alpha}^{\mathrm{rb}}$,
  $\Pi_{\omega_1\alpha}^{\mathrm{re}}$, $\Pi_{\omega_1\alpha}^{\mathrm{lb}}$, and
  $\Pi_{\omega_1\alpha}^{\mathrm{le}}$ are also defined on $\sigma$, giving $8$ defined steps rather
  than $4$. Among these four additional steps, $\Pi_{\omega_1\alpha}^{\mathrm{rb}}$ is not
  prohibited (`LF_eng.tex:351` excludes no `rb` steps), giving $3$ defined non-prohibited steps
  rather than $2$. However, applying $\Pi_{\omega_1\alpha}^{\mathrm{rb}}$ leaves $\omega_1\mathrm{b}$
  as a fixed point of $\sigma'$, breaking positiveness (`LF_eng.tex:351`), so the set of *allowed*
  steps remains $\{\Pi_{\beta\omega_2}^{\mathrm{lb}}, \Pi_{\omega_2\omega_1}^{\mathrm{rb}}\}$ of
  cardinality $2$, leaving the main conclusion of Section 3.3 unaffected.
- **Lean counterexample & repaired characterization**:
  `Papers.arxiv_2609_40261.card_definedSteps_sec3ExampleScheme` (`= 8`),
  `Papers.arxiv_2609_40261.card_definedSteps_sec3ExampleScheme_ne_four`,
  `Papers.arxiv_2609_40261.card_nonProhibitedSteps_sec3ExampleScheme` (`= 3`),
  `Papers.arxiv_2609_40261.card_nonProhibitedSteps_sec3ExampleScheme_ne_two`,
  `Papers.arxiv_2609_40261.isRuiningPositivityStep_sec3ExampleScheme_rb_zero_two`,
  `Papers.arxiv_2609_40261.filter_isAllowedIRStep_sec3ExampleScheme`, and
  `Papers.arxiv_2609_40261.card_allowedSteps_sec3ExampleScheme` (`= 2`) in
  `Papers/arxiv_2609_40261/AllowedInduction.lean`.

---

### 3. Translation entry of $F_\beta$ in Section 3.3 (`LF_eng.tex:448–450`)

- **Source location**: Section 3.3 (*On the possibility of non-existence of an allowed step for a given interval exchange transformation*), Example,
  `LF_eng.tex` lines 448–450 (`arXiv:2609.40261`).
- **Source statement**: Displays $F_\beta = \begin{pmatrix} 1 & 3 \\ 0 & 1 \end{pmatrix}$ for the
  linear interval exchange $(\sigma, \mathbf{x})$ of lines 432–438.
- **Note**: For the endpoint vector $x_{\beta\mathrm{b}} = -4$, $x_{\alpha\mathrm{b}} = -3$,
  $x_{\omega_2\mathrm{e}} = -2$, $x_{\beta\mathrm{e}} = -1$ with $\sigma(\beta\mathrm{b}) =
  \alpha\mathrm{b}$ and $\sigma(\beta\mathrm{e}) = \omega_2\mathrm{e}$, the beginning interval
  $I_{\beta\mathrm{b}} = [-4, -3)$ is shifted onto $I_{\beta\mathrm{e}} = [-2, -1)$ by
  $\ell_\beta = x_{\sigma(\beta\mathrm{e})} - x_{\beta\mathrm{b}} = -2 - (-4) = 2$, rather than $3$.
  Likewise, the first dual cycle $z_1 = [\alpha, \omega_1;\, \beta]$ (`LF_eng.tex:419–421`) gives
  the commutation relation $F_{\omega_1} \circ F_\alpha = F_\beta$, where $F_\alpha(t) = t + 3$ and
  $F_{\omega_1}(t) = t - 1$ compose to $t + 2$. With shift $3$, both the commutation relation and
  the endpoint mapping fail.
- **Lean counterexample**:
  `Papers.arxiv_2609_40261.not_isCommutingCollection_sec3PrintedCollection` and
  `Papers.arxiv_2609_40261.not_isStationaryLFRealization_sec3PrintedCollection` in
  `Papers/arxiv_2609_40261/AllowedInduction.lean`.
- **Amended statements**: With $F_\beta = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}$
  (`sec3RepairedCollection`), all commutation relations and endpoint mappings hold, and no
  elementary induction step is simultaneously allowed and applicable:
  `Papers.arxiv_2609_40261.isCommutingCollection_sec3RepairedCollection`,
  `Papers.arxiv_2609_40261.isStationaryLFRealization_sec3RepairedCollection`, and
  `Papers.arxiv_2609_40261.not_isAllowedIRStep_and_isApplicableIRStep_sec3Example` in
  `Papers/arxiv_2609_40261/AllowedInduction.lean`.

---

### 4. Vertical rectangle height formula in Section 4.1 (`LF_eng.tex:507–508`)

- **Source location**: Section 4.1 (*Patchwork surface of the natural extension*),
  `LF_eng.tex` lines 507–508 (`arXiv:2609.40261`).
- **Source statement**: Writes the vertical size of rectangle $R_\alpha$ as
  $w_\alpha = y_{\sigma(\alpha\mathrm{b})} - y_{\alpha\mathrm{b}} =
  y_{\alpha\mathrm{e}} - y_{\sigma(\alpha\mathrm{e})}$.
- **Note**: Because $\mathbf{y} \in \mathbb{R}^{\bar{\mathcal{A}}}$ is an allowed positive
  endpoint vector for the **dual** scheme $\sigma^*$ (`LF_eng.tex:495–502`), and the left and right
  vertical sides of $R_\alpha$ are identified on lines 511–516 with
  $[y_{\alpha\mathrm{b}}, y_{\sigma^*(\alpha\mathrm{b})})$ and
  $[y_{\sigma^*(\alpha\mathrm{e})}, y_{\alpha\mathrm{e}})$, the vertical size is governed by
  $\sigma^*$ rather than $\sigma$:
  $$w_\alpha = y_{\sigma^*(\alpha\mathrm{b})} - y_{\alpha\mathrm{b}} =
  y_{\alpha\mathrm{e}} - y_{\sigma^*(\alpha\mathrm{e})} =
  y_{\sigma(\alpha\mathrm{e})} - y_{\alpha\mathrm{b}} =
  y_{\alpha\mathrm{e}} - y_{\sigma(\alpha\mathrm{b})}.$$
  On the $N = 2$ rotational benchmark scheme of Section 4.1 (`LF_eng.tex:528–546`), positive
  allowed dual endpoints exist for which $y_{\sigma(\alpha\mathrm{b})} - y_{\alpha\mathrm{b}} = -2 <
  0$.
- **Lean counterexample**:
  `Papers.arxiv_2609_40261.n2PatchY_printed_vertical_length_eq_neg_two` and
  `Papers.arxiv_2609_40261.n2Patch_erratum4_counterexample` in
  `Papers/arxiv_2609_40261/PatchworkSurface.lean`.
- **Formalized statement**: `Papers.arxiv_2609_40261.dual_ireLength_eq_and_pos` in
  `Papers/arxiv_2609_40261/PatchworkSurface.lean` (and the patchwork surface construction
  `Papers.arxiv_2609_40261.PatchworkRectPiece` using `ireLength (dualIRScheme σ) y α`).

## Source & Attribution

- **Title**: *Linear-fractional rotational interval exchange transformations*
- **Author(s)**: Alexey Teplinsky
- **Copyright**: Copyright © 2026 Alexey Teplinsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.40261 (`arXiv:2609.40261v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview and Scope

In renormalization theory for orientation-preserving circle homeomorphisms with $N \ge 1$
derivative break points, successive renormalizations approach linear-fractional rotational interval
exchange transformations governed by $2N$ elements of $\mathrm{PSL}(2, \mathbb{R})$ satisfying
cycle-wise commutation relations weighted by the break sizes $\nu_1, \dots, \nu_N > 0$. Extending
the $N = 1$ commuting-pair duality used by Khanin and Teplinsky to prove $C^1$-rigidity for circle
diffeomorphisms with a single break, Teplinsky (`arXiv:2609.40261`) introduces *commuting
collections* on rotational interval exchange schemes of special type, defines an involutive duality
$\mathcal{I} : \mathbf{F} \mapsto \mathbf{F}^*$ via $8N$ nodal functions on a toroidal rectangular
patchwork surface, and proves that $\mathcal{I}$ conjugates all four elementary Rauzy–Veech–Teplinsky
induction steps to their dual inverse steps:
$$\Pi^{-1} = \mathcal{I} \Pi^* \mathcal{I} \qquad (\text{equivalently, } \Pi^* \mathcal{I} \Pi \mathbf{F} = \mathcal{I} \mathbf{F}).$$

### Scope and Coverage

- **Coverage**: Sections 2.1–2.3, 3.1–3.3, 4.1–4.3, 5.1–5.3, and 6.1 of
  `LF_eng.tex` — including every numbered proposition and theorem
  (Propositions 1, 2, 3 and Theorem 1), all TikZ patchwork-surface and local corner-surgery
  constructions, the $N = 2$ non-existence example of Section 3.3, and the $N = 1$
  Khanin–Teplinsky parameter-space comparison of Section 6.1 — are formalized. Section 6.2
  (`LF_eng.tex:1708–1719`) consists of qualitative programmatic discussion of infinite induction and
  Zorich-type accelerated renormalization algorithms explicitly deferred by the author to subsequent
  papers (`LF_eng.tex:1716–1719`) and states no formal theorems.
- **Statement discrepancies**: Four minor discrepancies in compiled formulas and example counts are
  documented with compiling Lean counterexamples and sharp amended theorems in
  `## Formalization Notes`.

## Section-to-Module Mapping

### Shared `PaperLib` Prerequisites

- `PaperLib/LinearAlgebra/GeneralLinearGroup/ProjectiveSpecialLinear.lean`: transposition on
  $\mathrm{SL}(n, R)$ and $\mathrm{PSL}(n, R)$, the positive-determinant projective descent
  $\mathrm{GL}_2^+(\mathbb{R}) \to \mathrm{PSL}(2, \mathbb{R})$ with center-quotient isomorphism
  `Matrix.GeneralLinearGroup.glPosQuotCenterEquivPSL2R`, and diagonal scaling elements
  `Matrix.ProjectiveSpecialLinearGroup.scaleDiag` and `Matrix.ProjGenLinGroup.scaleDiag`.
- `PaperLib/LinearAlgebra/GeneralLinearGroup/RealMobius.lean`: projective line action bridges on
  `OnePoint ℝ` and intrinsic coordinate-free real Möbius interval calculus
  (`HasNoPoleAt`, `HasNoPoleOn`, `evalReal`, strict monotonicity, continuity, and half-open interval
  bijectivity).
- `PaperLib/Dynamics/Interval/Rearrangement/{Defs,TwoArc,PhaseSpace,Induction}.lean` (Section 2.1
  and Section 2.3 scheme background): interval rearrangement schemes on $\mathcal{A} \times
  \{\mathrm{b}, \mathrm{e}\}$, linear cycle-balance positivity, two-arc cycles and ordered spatial
  arc lists (`cycleTopArc`, `cycleBotArc`), disjoint-union phase spaces (`IRPhaseSpace`) and linear
  shift bijections (`ireShiftMap`), elementary induction steps (`IRStepKind`, `IRElemStep`,
  `applyIRStep`, `invApplyIRStep`), domain-to-target scheme bijections (`irStepEquiv`), and
  time-reversing scheme duality (`invApplyIRStep_eq_dual_applyIRStep_dual`).

### Paper Formalization (`namespace Papers.arxiv_2609_40261`)

| Paper section | Module(s) | Main formalized content |
|:--- |:--- |:--- |
| §2.2 Nonlinear & LF IREs | `NonlinearIRE.lean` | `IsNonlinearPositiveIRE`, `IsNonlinearIET`, `IsNonlinearRotationalIET`, shift / affine / linear-fractional specializations, branch inverses `invBranchOn`, and phase-space bijection `nonlinearIETEquiv` |
| §2.3 Nonlinear induction & Prop. 1 | `NonlinearInduction.lean`, `FirstReturn.lean` | `stepNonlinearEndpoints`, `stepNonlinearFuncs`, `IsNonlinearPositiveIRE.step`, `isTwoArcIRScheme_applyIRStep_of_isApplicable`, first-return theorem `nonlinearIETMap_step_firstReturn`, amended Proposition 1 (`IsNonlinearIET.step_of_isPositiveIRScheme`), and `prop1_multiSegment_counterexample` |
| §3.1 Special schemes & commuting collections | `CommutingCollection.lean` | `IsSpecialRotationalScheme`, `IsPositiveBreakSizes`, `adjustedFunc`, `chainComp`, `IsCommutingCollection`, endpoint recovery `IsStationaryLFRealization.eq_of_isSpecialRotationalScheme`, and non-affine $N = 1$ / $N = 2$ witnesses |
| §3.2 Allowed steps & Prop. 2 | `AllowedSteps.lean`, `SpecialPreservation.lean`, `AllowedInduction.lean` | `IsProhibitedStep`, `IsRuiningPositivityStep`, `IsAllowedIRStep`, inverse linear lifts `invStepLinearEndpoints`, `IsSpecialRotationalScheme.applyIRStep`, `stepCommutingCollection`, `invStepCommutingCollection`, and Proposition 2 (`IsCommutingCollection.step`) |
| §3.3 Non-existence example | `AllowedInduction.lean` | $N = 2$ `Fin 4` scheme `sec3ExampleScheme`, step-count verifications, `sec3RepairedCollection`, and `not_isAllowedIRStep_and_isApplicableIRStep_sec3Example` |
| §4.1 Patchwork surface & nodes | `PatchworkNodes.lean`, `PatchworkSurface.lean` | Node types `IRNodeType` (`L`, `MB`, `R`, `ME`), node counts `= N`, `RectCorner`, `adjCorner`, quotient space `PatchworkSurface`, diagonal reflection `dualPatchworkSurfaceHomeomorph`, and $N = 2$ TikZ surface benchmark |
| §4.2–4.3 Nodal array, Prop. 3 & duality | `NodalFunctions.lean`, `NodalDuality.lean` | `IsNodalArray` (Rules 1–3), constructive `nodalArray`, Proposition 3 (`existsUnique_isNodalArray`, `IsNodalArray.isCommutingCollection`), `dualNodalArray`, `dualCommutingCollection`, and involutivity `dualCommutingCollection_dualCommutingCollection` |
| §5.1–5.3 Nodal induction & Theorem 1 | `TimeReversal.lean` | Simultaneous positive natural extensions, `stepNodalArray`, corner-renaming preservation `stepNodalArray_stepRenameCorner`, 3-of-4 corner recovery, Theorem 1 (`stepCommutingCollection_dual_dualCommutingCollection_step`, `invStepCommutingCollection_eq_dual_step_dual`, `invStepCommutingCollection_rb/_re/_lb/_le_eq_dual`), and $N = 2$ multi-break non-affine witness `fin4Witness_timeReversal` |
| §6.1 Verification for $N = 1$ | `SingleBreak.lean` | `singleBreakPair`, explicit 8 nodal functions, dual pair entries, Khanin–Teplinsky involution `khaninTeplinskyInv`, `khaninTeplinskyDualPair`, and coordinate-renormalization conjugacies in $\mathrm{PSL}(2, \mathbb{R})$ and $\mathrm{PGL}(2, \mathbb{R})$ |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2609_40261
lake exe axioms --module Papers.arxiv_2609_40261
```
