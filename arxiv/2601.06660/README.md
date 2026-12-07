# Relative Invariants from Moving Frames on an Extended Manifold (`arXiv:2601.06660`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Leonid Bedratyuk, *Relative Invariants from Moving Frames on an Extended Manifold* (`arXiv:2601.06660`, `2026-01-10`).

## Source & Attribution

- **Title**: *Relative Invariants from Moving Frames on an Extended Manifold*
- **Author(s)**: Leonid Bedratyuk
- **Copyright**: Copyright © 2026 Leonid Bedratyuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.06660 (`arXiv:2601.06660v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Paper-Independent Moving-Frame Prerequisites (`PaperLib`)

* [`PaperLib/Geometry/Lie/MovingFrame/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Lie/MovingFrame/Basic.lean) — algebraic and smooth local right moving frames (`MovingFrame.IsRightMovingFrame`, `MovingFrame.IsRightMovingFrameOn`, `MovingFrame.IsSmoothRightMovingFrameOn`), freeness and regularity predicates, orbit normalization (`MovingFrame.orbitNormalize`), invariantization (`MovingFrame.invariantization`), uniqueness on cross-sections, and the forward Fels–Olver regularity criterion.
* [`PaperLib/Geometry/Lie/MovingFrame/FelsOlver.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Lie/MovingFrame/FelsOlver.lean) — full Fels–Olver existence criterion (`MovingFrame.existsSmoothMovingFrameNear_of_free_of_regularAt`, `MovingFrame.existsSmoothMovingFrameNear_iff_free_and_regularAt`, `MovingFrame.existsSmoothMovingFrameNear_iff_free_and_regularNear`) proved via Frobenius involutive distributions and the implicit function theorem, together with concrete Lie-group witnesses.

### Paper Formalization (`Papers/arxiv-2601.06660`)

* [`Papers/arxiv_2601_06660.lean`](Papers/arxiv_2601_06660/) — root umbrella re-exporting all six formalization submodules.
* [`Papers/arxiv_2601_06660/Defs.lean`](Papers/arxiv_2601_06660/Defs.lean) — Section 1 and Section 2.1–2.2 foundations: multipliers (`IsMultiplier`, `IsSmoothMultiplier`), absolute and relative invariants (`IsAbsoluteInvariant`, `IsRelativeInvariant`, `IsWeightedRelativeInvariant`, `IsPosRatWeightedRelativeInvariant`, `IsAlgRatWeightedRelativeInvariant`), the twisted function action `twistedFunAction` and non-descent (`twistedFunAction_not_induced_by_point_action`), and the smooth extended manifold `ExtendedManifold μ` with diffeomorphism `ExtendedManifold.diffeomorphProd` to `M × ℝˣ`.
* [`Papers/arxiv_2601_06660/Cohomology.lean`](Papers/arxiv_2601_06660/Cohomology.lean) — Section 1.2 bar complex `(Cochain G M n, dBar G M n)`, `dBar_comp_dBar`, cocycle and coboundary groups (`cocycleGroup`, `coboundaryGroup`, `groupActionCohomology`), characterization of multipliers as `1`-cocycles (`cocycle1_iff_isMultiplier`), contracting homotopy `homotopy` from a right moving frame (`subsingleton_groupActionCohomology`), Theorem 2 (`theorem_two_i`, `theorem_two_ii`, `theorem_two_ii_smooth`, `theorem_two_ii_global`), and multiplier realizability (`IsRealizableMultiplier`, `isRealizableMultiplier_iff_mem_coboundary1`).
* [`Papers/arxiv_2601_06660/ExtendedManifold.lean`](Papers/arxiv_2601_06660/ExtendedManifold.lean) — Theorem 1 (`theorem_one_fels_olver`, `theorem_one_fels_olver_at`), Theorem 3 (`twistedExtendedMulAction`, `twistedExtended_isSmooth`, `proj_smul_equivariant`, `theorem_three_iii`), Theorem 4 (`liftMovingFrame`, `isSmoothRightMovingFrameOn_liftMovingFrame`, `liftMovingFrame_unique_of_section`, `liftMovingFrame_gauge_preserved`, `not_mem_section_weight_one_of_ne`), Theorem 5 (`invMultiplier`, `isWeightedRelativeInvariant_invMultiplier`, `invariantization_invMultiplier`), and Theorem 6 (`weightedRelativeInvariantEquiv`, `evalPolyOnExtended_injective`, `evalPolyAt_injective_iff`, `weightedRelativeInvariant_eq_invMultiplier_mul_invariantization`, `weightedRelativeInvariant_factors_through`, plus rational-weight normal-form and factorization theorems `posRatWeightedRelativeInvariant_*` and `algRatWeightedRelativeInvariant_*`).
* [`Papers/arxiv_2601_06660/ProjectiveFrame.lean`](Papers/arxiv_2601_06660/ProjectiveFrame.lean) — Sections 3.1–3.2: planar projective action of `GL(3, ℝ)` and `PGL(3, ℝ)`, Fréchet derivative `projActFDeriv` and Jacobian cocycle (`singleJacobian`, `totalJacobian`), homogeneous `3`-point determinants `delta` and transformation law `delta_projActMat`, the `4`-point moving frame `frameMatrix` / `framePGL`, uniqueness and right equivariance (`frameMatrix_unique_scalar`, `framePGL_right_equivariant`), and generation of joint absolute invariants for `n = 4` (`invariant_four_points_eq_const`) and `n ≥ 4` (`projInvI1`, `projInvI2`, `invariant_factors_through_projInvs`).
* [`Papers/arxiv_2601_06660/ProjectiveJacobian.lean`](Papers/arxiv_2601_06660/ProjectiveJacobian.lean) — Sections 3.1–3.3: invariantized projective Jacobians (`singleJacobian_frameMatrix_*`, `invTotalJacobian`, `invTotalJacobian_four`, repaired `invTotalJacobian_eq`), weight-`-1` law (`invTotalJacobian_projActMat`), relative invariant factorization (`relInvariant_four_points_eq`, `relInvariant_factors_through_normalized_frame`, `relInvariant_factors_through_projInvs`), `n = 3` non-freeness (`dim_three_points_lt_pgl3`, `nontrivial_stabilizer_three_points`) and weight `+1/3` (`delta_three_points_weight_one_third`, `delta_three_points_rpow_one_third`), Euclidean integral invariants (`integral_invariant_of_abs_jacobian_weight`, `integral_invariant_of_weightedRelativeInvariant`), and projective image integral invariants `ℐ_{α, β}` (`integral_image_projIntegrandAbs_eq`, `integral_image_projIntegrand_eq_of_pos_jacobian`).
* [`Papers/arxiv_2601_06660/ErrataCounterexamples.lean`](Papers/arxiv_2601_06660/ErrataCounterexamples.lean) — joint standing-hypothesis non-vacuity witnesses (`standing_hypotheses_extended_manifold_nonvacuous`, `standing_hypotheses_projective_frame_nonvacuous`) and compiling genuine-carrier counterexamples for all six source discrepancies.

## Formalization Notes

Six statement and formula discrepancies in `Relative_invariant_by_moving_frames_eng.tex` (`arXiv:2601.06660`) are documented with compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes):
1. Overdetermined lifted cross-section `K ∩ {x_{m+1} = 1}` and gauge normalization in the proof of Theorem `\ref{rho}`.
2. Unqualified field equality `F(M)^G_μ = F(M̂)^G` and transcendence hypothesis in Theorem `\ref{gt}`(i).
3. Typographical row duplication in the Section 3.2 formula for `Δ`.
4. Incorrect exponent `2n - 1` (vs. `2n - 9`) and omitted sign `(-1)^(n - 4)` in `\eqref{n>4}`.
5. Sign error `-1/3` (vs. `+1/3`) for the weight of `δ_{123}` when `n = 3`.
6. Omitted absolute value `|·|` around the Jacobian factor in the Section 3.1 and Section 3.3 integral-invariant formulas.

This file documents mathematical and typographical statement discrepancies found in Leonid Bedratyuk, *Relative Invariants from Moving Frames on an Extended Manifold* (`arXiv:2601.06660`, source file `Relative_invariant_by_moving_frames_eng.tex`). Each discrepancy has a compiling genuine-carrier counterexample in [`ErrataCounterexamples.lean`](Papers/arxiv_2601_06660/ErrataCounterexamples.lean) under all standing assumptions, together with a proved sharp repair. Joint satisfaction of all standing hypotheses for Sections 1–2 and Section 3 is established in `standing_hypotheses_extended_manifold_nonvacuous` and `standing_hypotheses_projective_frame_nonvacuous`.

---

### 1. Overdetermined lifted cross-section in the proof of Theorem `\ref{rho}`

* **Source location**: `arXiv:2601.06660`, Proof of Theorem `\ref{rho}`, `Relative_invariant_by_moving_frames_eng.tex:657–660`, `:670–682`, `:712–718`.
* **Statement discrepancy**: The proof defines the lifted cross-section on $\widehat{\mathcal{M}} = \mathcal{M} \times \mathbb{R}^\times$ as $\widehat{\mathcal{K}} = \mathcal{K} \cap \{x_{m+1} = 1\}$, adding an extra scalar constraint $x_{m+1} \mu(\widehat{\rho}(\widehat{\boldsymbol{x}}), \boldsymbol{x}) = 1$, and later claims that the gauge condition $x'_{m+1} \mu(\widehat{\rho}(\widehat{\boldsymbol{x}}'), \pi(\widehat{\boldsymbol{x}}')) = 1$ holds along orbits. Because $\dim G = r$ matches only $\operatorname{codim} \mathcal{K} = r$, imposing both $\widehat{\rho}(\widehat{\boldsymbol{x}}) \cdot \boldsymbol{x} \in \mathcal{K}$ and $x_{m+1} \mu(\widehat{\rho}(\widehat{\boldsymbol{x}}), \boldsymbol{x}) = 1$ gives $r + 1$ equations in $r$ parameters, which has no solution off the hypersurface $x_{m+1} = \mu(\rho(\boldsymbol{x}), \boldsymbol{x})^{-1}$.
* **Counterexample**: [`erratum_one_naive_slice_counterexample`](Papers/arxiv_2601_06660/ErrataCounterexamples.lean) instantiates `(G, M) = (ℝˣ, ℝˣ)` with smooth multiplier `μ g _ = g`, cross-section `K = {1}`, global smooth right moving frame `ρ x = x⁻¹`, and point `p = ⟨1, 2⟩ : ExtendedManifold μ`, proving `¬ ∃ g : ℝˣ, (g • p).proj ∈ K ∧ (g • p).weight = 1` and `p.weight * μ (liftMovingFrame ρ p) p.proj ≠ 1`.
* **Sharp repair**: Take the preimage cross-section $\widehat{\mathcal{K}} = \pi^{-1}(\mathcal{K}) = \mathcal{K} \times \mathbb{R}^\times$, for which uniqueness and orbit invariance of the gauge quantity $x_{m+1} \mu(\widehat{\rho}(\widehat{\boldsymbol{x}}), \pi(\widehat{\boldsymbol{x}}))$ hold unconditionally (`liftMovingFrame_unique_of_section` and `liftMovingFrame_gauge_preserved` in [`ExtendedManifold.lean`](Papers/arxiv_2601_06660/ExtendedManifold.lean)).

### 2. Unqualified field equality and transcendence in Theorem `\ref{gt}`(i)

* **Source location**: `arXiv:2601.06660`, Theorem `\ref{gt}`(i), `Relative_invariant_by_moving_frames_eng.tex:804–807`, `:858–878`.
* **Statement discrepancy**: Part (i) states without qualification that $\mathcal{F}(\mathcal{M})^G_\mu = \mathcal{F}(\widehat{\mathcal{M}})^G$, and the proof evaluates $\widehat{\iota}(\boldsymbol{\widehat{x}})$ in $\Phi(\iota(\boldsymbol{x}), \mu(\rho(\boldsymbol{x}), \boldsymbol{x}))$ while omitting the fiber coordinate $x_{m+1}$ (whereas line 831 correctly has $x_{m+1} \cdot \mu(\rho(\boldsymbol{x}), \boldsymbol{x})$). As a consequence:
  1. Genuine $G$-invariants on $\widehat{\mathcal{M}}$ such as $x_{m+1} \mu(\rho(\boldsymbol{x}), \boldsymbol{x})$ depend nontrivially on $x_{m+1}$ and therefore cannot belong to a ring of functions of $\boldsymbol{x}$ alone.
  2. Even as a field/ring isomorphism sending $x_{m+1}^{-1}$ to $\mu(\rho(\boldsymbol{x}), \boldsymbol{x})$ (equivalently evaluating polynomials over $\mathcal{F}(\mathcal{M})^G$ at $\mu(\rho(\boldsymbol{x}), \boldsymbol{x})$), injectivity fails whenever $\mu(\rho(\boldsymbol{x}), \boldsymbol{x})$ is algebraic over $\mathcal{F}(\mathcal{M})^G$ (for instance when $\mu \equiv 1$).
* **Counterexample**: [`erratum_two_invariant_field_counterexample`](Papers/arxiv_2601_06660/ErrataCounterexamples.lean) exhibits `(G, M) = (ℝˣ, ℝˣ)` with `μ₁ ≡ 1` and `ρ x = x⁻¹`, showing that `invWeightCoord μ₁ ρ` is a `G`-invariant on `ExtendedManifold μ₁` taking distinct values `1 ≠ 2` on the fiber over `1` (hence not factoring through `proj`), and that `evalPolyOnExtended μ₁ ρ` is injective whereas `evalPolyAt μ₁ ρ` is not injective.
* **Sharp repair**: Unconditionally, weight-$\omega$ relative invariants on $\mathcal{M}$ are in bijection with $\omega$-homogeneous $G$-invariants on $\widehat{\mathcal{M}}$ via $A(\boldsymbol{x}) \mapsto x_{m+1}^{-\omega} A(\boldsymbol{x})$ (`weightedRelativeInvariantEquiv`), every $G$-invariant on $\widehat{\mathcal{M}}$ factors through $(\iota(\boldsymbol{x}), x_{m+1} \mu(\rho(\boldsymbol{x}), \boldsymbol{x}))$ (`extended_invariant_factors_through_orbitNormalize`), and polynomial evaluation `evalPolyAt μ ρ` on $\mathcal{M}$ is injective if and only if `invMultiplier μ ρ` is transcendental over `absInvSubring G M` (`evalPolyAt_injective_iff` in [`ExtendedManifold.lean`](Papers/arxiv_2601_06660/ExtendedManifold.lean)). Part (ii) (`weightedRelativeInvariant_eq_invMultiplier_mul_invariantization`, `weightedRelativeInvariant_factors_through`) remains valid unconditionally.

### 3. Row duplication in the Section 3.2 denominator `Δ`

* **Source location**: `arXiv:2601.06660`, Section 3.2, `Relative_invariant_by_moving_frames_eng.tex:1057`.
* **Statement discrepancy**: The printed formula writes
  $$\Delta = \delta_{123}\delta_{234}\det\begin{pmatrix}x_1 & y_1 \\ x_4 & y_4\end{pmatrix} + \delta_{134}\delta_{124}\det\begin{pmatrix}x_2 & y_2 \\ x_2 & y_2\end{pmatrix},$$
  repeating row $(x_2, y_2)$ in the second $2 \times 2$ determinant so that it vanishes identically.
* **Counterexample**: `printedFrameDelta` and [`erratum_three_printed_frameDelta_counterexample`](Papers/arxiv_2601_06660/ErrataCounterexamples.lean) show that on the general-position points `(0, 0), (1, 0), (0, 1), (2, 3)` (`IsGeneralPosition4`), `printedFrameDelta` vanishes while `frameDelta ≠ 0`.
* **Sharp repair**: Replacing the second row `(x₂, y₂)` by `(x₃, y₃)` gives `frameDelta` in [`ProjectiveFrame.lean`](Papers/arxiv_2601_06660/ProjectiveFrame.lean), yielding an invertible normalization matrix (`det_frameMatrix`) and exact `PGL(3, ℝ)` right equivariance (`framePGL_right_equivariant`).

### 4. Exponent and sign in equation `\eqref{n>4}`

* **Source location**: `arXiv:2601.06660`, Section 3.2, equation `\eqref{n>4}`, `Relative_invariant_by_moving_frames_eng.tex:1096–1104`.
* **Statement discrepancy**: Combining the invariantized single-point Jacobians on lines 1086–1092 produces `D = δ_{123} δ_{124} δ_{134} δ_{234}` with exponent $(-1) + 2(n - 4) = 2n - 9$ and sign $(-1)^{n-4}$, whereas `\eqref{n>4}` prints `D^{2n - 1}` without sign. The exponent `2n - 1` violates the weight-`-1` transformation law under `PGL(3, ℝ)`.
* **Counterexample**: `printedInvTotalJacobian` and [`erratum_four_printed_invTotalJacobian_counterexample`](Papers/arxiv_2601_06660/ErrataCounterexamples.lean) evaluate `n = 5` at `![(0, 0), (2, 0), (0, 2), (3, 5), (4, 1)]`, showing that all general-position and nonzero denominator hypotheses hold, `invTotalJacobian` differs from `±printedInvTotalJacobian`, and `printedInvTotalJacobian` fails weight-`-1` equivariance under `diag(2, 2, 1) ∈ GL(3, ℝ)`.
* **Sharp repair**: `invTotalJacobian_eq` in [`ProjectiveJacobian.lean`](Papers/arxiv_2601_06660/ProjectiveJacobian.lean) establishes the exact formula with sign `(-1)^(n - 4)` and exponent `2 * (n : ℤ) - 9`, and `invTotalJacobian_projActMat` proves its weight-`-1` transformation law.

### 5. Sign of the weight of `δ₁₂₃` for `n = 3`

* **Source location**: `arXiv:2601.06660`, Section 3.2, `Relative_invariant_by_moving_frames_eng.tex:1174`.
* **Statement discrepancy**: The text states that for `n = 3`, `δ_{123}` is a relative invariant of weight `-1/3`. Since `δ_{123}(g · x) = (det g / (s₁ s₂ s₃)) δ_{123}(x)` while `J_3(g, x) = (det g)³ / (s₁ s₂ s₃)³`, one has `δ_{123}(g · x)³ = J_3(g, x)¹ δ_{123}(x)³`, so its true weight is `+1/3`, and `δ_{123}⁻¹` has weight `-1/3`.
* **Counterexample**: [`erratum_five_three_point_weight_counterexample`](Papers/arxiv_2601_06660/ErrataCounterexamples.lean) exhibits `![(0, 0), (1, 0), (0, 1)]` under `diag(2, 2, 1)` (`det = 4 > 0`, positive denominators, nontrivial in `PGL(3, ℝ)`), where `totalJacobian = 64` and `delta` scales from `1` to `4`, refuting both the real-power `rpow (-1/3)` and algebraic `p = -1, q = 3` weight `-1/3` identities.
* **Sharp repair**: `delta_three_points_weight_one_third` and `delta_three_points_rpow_one_third` establish weight `+1/3` for `delta`, while `delta_inv_three_points_weight_neg_one_third` establishes weight `-1/3` for `delta⁻¹` in [`ProjectiveJacobian.lean`](Papers/arxiv_2601_06660/ProjectiveJacobian.lean).

### 6. Omitted absolute value in the signed integral-invariant formulas

* **Source location**: `arXiv:2601.06660`, Section 3.1 (`Relative_invariant_by_moving_frames_eng.tex:950`, `:956–961`) and Section 3.3 (`:1199–1204`).
* **Statement discrepancy**: The change-of-variables formula on line 950 and the projective image invariant `ℐ_{α, β}` on lines 1199–1204 write the signed Jacobian `J(g, x)` (and `J(g · x, x)`) without absolute values (even though line 964 later writes `|J(g, x)|^{-1}`). Under orientation-reversing transformations (`det DΦ < 0` or `totalJacobian g x < 0`, e.g., when `det g < 0` and `n` is odd), the change-of-variables factor is `|det DΦ|` rather than `det DΦ`, so the signed integral reverses sign.
* **Counterexamples**: [`erratum_six_euclidean_signed_integral_counterexample`](Papers/arxiv_2601_06660/ErrataCounterexamples.lean) refutes the Euclidean signed formula (`:950`) on `ℝ` via `Φ x = -x`, `s = [1, 2]`, and `F x = if 0 ≤ x then 1 else -1`; [`erratum_six_projective_signed_integral_counterexample`](Papers/arxiv_2601_06660/ErrataCounterexamples.lean) refutes the projective signed integral (`:1199–1204`) for `n = 5` on `canonBox5` with `imageIndicator` under the reflection `diag(-1, 1, 1) ∈ GL(3, ℝ)`.
* **Sharp repair**: `integral_invariant_of_abs_jacobian_weight` and `integral_image_projIntegrandAbs_eq` in [`ProjectiveJacobian.lean`](Papers/arxiv_2601_06660/ProjectiveJacobian.lean) hold unconditionally with `|J|`, while `integral_invariant_of_pos_jacobian_weight` and `integral_image_projIntegrand_eq_of_pos_jacobian` hold for the signed integrand whenever the Jacobian is nonnegative/positive on the domain.
