# Norm-Optimal Model Order Reduction in Reproducing Kernel Hilbert Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Norm-optimal model order reduction in reproducing kernel Hilbert spaces* (`arXiv:2610.28224`).

## Formalization Notes

The notes below record formalization findings for *Norm-optimal model order reduction in reproducing kernel Hilbert spaces* by Tamás Dózsa, Andrea Angino, Rolf Krause, and Matthias Voigt (`arXiv:2610.28224`), based on the compiled LaTeX source (the source archive). For each discrepancy below, the Lean formalization provides both a compiling counterexample on canonical RKHS carriers and an amended theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Embedded finite-dimensional RKHS spanning (Lemma 3.8, `thm:embeddedRKHS`, `eq:spaneq`)

- **Source location**: `sections/preliminaries.tex:132-172` (Lemma 3.8 / `thm:embeddedRKHS`, Eq. `eq:spaneq`).
- **Note**: Lemma 3.8 asserts that for any $r$-dimensional subspace $V_r = \operatorname{span}\{\varphi_0, \dots, \varphi_{r-1}\} \subseteq \mathcal{H}$ of functions $\Omega \to \mathbb{C}$ and any tuple $(\tilde{\lambda}_0, \dots, \tilde{\lambda}_{r-1}) \in \Omega_{\neq}^r$ of pairwise distinct points,
  $$V_r = \operatorname{span}\{\xi_{\tilde{\lambda}_0}, \dots, \xi_{\tilde{\lambda}_{r-1}}\}$$
  holds automatically. In the proof, linear independence of $\{\xi_{\tilde{\lambda}_j}\}$ is invoked via Theorem 3.7 (`thm:posdef`), which requires $\xi$ to be strictly positive definite on $\Omega$ (or equivalently requires $\{\xi_{\tilde{\lambda}_j}\}_{j=0}^{r-1}$ to be linearly independent). Without strict positive definiteness of the embedded kernel $\xi$ (or linear independence of the kernel slices), the span of the slices can be strictly smaller than $V_r$.
- **Lean witness & repair ([`ModelSpace.lean`](Papers/arxiv_2610_28224/ModelSpace.lean))**:
  - `embeddedSpan_strict_lt_counterexample` exhibits $H = \operatorname{span}\{1, z^2\}$ on $\mathbb{C}$ with orthonormal basis $\{1, z^2\}$ and distinct points $\tilde{\lambda} = (1/2, -1/2)$, where $\xi_{1/2} = \xi_{-1/2}$ so $\dim\operatorname{span}\{\xi_{1/2}, \xi_{-1/2}\} = 1 < 2 = \dim V_2$.
  - `span_embeddedSlice_eq_iff` proves that Eq. `eq:spaneq` holds if and only if the slices $\xi_{\tilde{\lambda}_j}$ are linearly independent.

---

### 2. Kernel antiholomorphicity and order bounds in Section 4 (Theorems 4.3, 4.4, 4.6, 3.10, 3.14)

- **Source location**: `sections/necessary_conditions.tex:213-490` (Theorems 4.3, 4.4, 4.6: `thm:orthocond`, `thm:MLcRKHS`, `thm:equivMlcOrtho`), `sections/preliminaries.tex:226-283` (Theorems 3.10, 3.14: `thm:MLc`, `thm:equib`).
- **Discrepancy (real $C^m$ vs. antiholomorphicity)**: Theorems 4.3, 4.4, and 4.6 assume only real differentiability $(\lambda \mapsto \xi_\lambda) \in C^m(\Omega, \mathcal{H})$ together with $\partial^i_{\overline{\lambda}}\xi_\lambda \in \mathcal{H}$, without assuming that $\lambda \mapsto \xi_\lambda$ is antiholomorphic ($\partial \xi_\lambda / \partial \lambda = 0$, or equivalently that every function in $\mathcal{H}$ is holomorphic on open $\Omega$). Without $\partial \xi_\lambda / \partial \lambda = 0$, the proof's complex-step variation rules out $\langle G - G_r, \partial_{\overline{\lambda}} \xi_\lambda \rangle = 0$ even at a strict local minimizer, and the Wirtinger derivative $\partial_{\overline{\lambda}} \xi_\lambda$ mixes $\partial/\partial \operatorname{Re}\lambda$ and $i\,\partial/\partial \operatorname{Im}\lambda$.
- **Additional precision on multiplicity and order**:
  - Theorems 4.3 and 4.4 state $1 \le m_j < m$, whereas the repaired argument holds for $1 \le m_j \le m$ (allowing $m_j = m$).
  - As noted in the paper's own footnote to Theorem 3.14 (`sections/preliminaries.tex:276`), both Theorem 3.10 (`preliminaries.tex:228`) and Theorem 3.14 (`preliminaries.tex:279`) require $G_r$ to have exact order $r$ (nonzero residues and distinct centers).
- **Lean witnesses & repairs ([`NecessaryConditionsCore.lean`](Papers/arxiv_2610_28224/NecessaryConditionsCore.lean), [`NecessaryConditions.lean`](Papers/arxiv_2610_28224/NecessaryConditions.lean), [`HalfPlaneHardySpecializations.lean`](Papers/arxiv_2610_28224/HalfPlaneHardySpecializations.lean), [`HardySpecializations.lean`](Papers/arxiv_2610_28224/HardySpecializations.lean))**:
  - `erratum2_orthocond_mlc_counterexample` constructs a 5-dimensional real-$C^2$ polynomial RKHS on $\mathbb{C}$ spanned by $\{1, x, 2x + x^2, y, y + y^2\}$ ($z = x + iy$) in which $G_r = \xi_0$ is a strict local minimizer of $\|G - \cdot\|_{\mathcal{H}}$ on $\mathfrak{G}_\xi^1$, yet $\langle G - G_r, \partial_{\overline{\lambda}}\xi_0 \rangle_{\mathcal{H}} \neq 0$ and $(G)'(0) \neq (G_r)'(0)$.
  - `wirtingerDeriv_kernelSliceExt_eq_zero_of_differentiableOn` proves that kernel antiholomorphicity follows automatically whenever every $F \in \mathcal{H}$ is complex-differentiable on open $\Omega$.
  - `orthocond_full`, `orthocond`, `mlcRKHS_full`, `mlcRKHS`, `equiv_ortho_mlc_full`, `halfPlaneHardy_mlc`, `diskHardy_mlc`, and `diskHardy_equib_eq_zero` formalize the amended conditions under kernel antiholomorphicity (with $1 \le m_j \le m$) and exact order $r$.

---

### 3. Matrix representation in the multiplier theorem (Theorem 4.10, `thm:mzMLc`)

- **Source location**: `sections/necessary_conditions.tex:530-666` (Theorem 4.10 / `thm:mzMLc`).
- **Note**: In the proof of Theorem 4.10 (`necessary_conditions.tex:610-635`), the action of the restricted shifted adjoint $(M_{\mathrm{id}}^* - \overline{\tilde{\lambda}_j} I)|_{Y_r^{\tilde{\boldsymbol{\lambda}}}}$ on the basis $\{v_{2k} = \partial_{\overline{\lambda}}\xi_{\tilde{\lambda}_k}, v_{2k+1} = \xi_{\tilde{\lambda}_k}\}_{k=0}^{r-1}$ is represented as $A = I_r \otimes \begin{bsmallmatrix} 0 & 0 \\ 1 & 0 \end{bsmallmatrix}$. However, for $k \neq j$, the equations $M_{\mathrm{id}}^*[\xi_{\tilde{\lambda}_k}] = \overline{\tilde{\lambda}_k}\xi_{\tilde{\lambda}_k}$ and $M_{\mathrm{id}}^*[\partial_{\overline{\lambda}}\xi_{\tilde{\lambda}_k}] = \xi_{\tilde{\lambda}_k} + \overline{\tilde{\lambda}_k}\partial_{\overline{\lambda}}\xi_{\tilde{\lambda}_k}$ yield block-diagonal entries $\begin{bsmallmatrix} \overline{\tilde{\lambda}_k} - \overline{\tilde{\lambda}_j} & 0 \\ 1 & \overline{\tilde{\lambda}_k} - \overline{\tilde{\lambda}_j} \end{bsmallmatrix}$ on block $k$ rather than $\begin{bsmallmatrix} 0 & 0 \\ 1 & 0 \end{bsmallmatrix}$. In addition, the Moore–Penrose pseudoinverse on $Y_r^{\tilde{\boldsymbol{\lambda}}}$ uses the ambient Hilbert inner product of $\mathcal{H}$ rather than the coordinate Euclidean inner product on $\mathbb{C}^{2r}$ (where $\{v_m\}$ is generally non-orthonormal).
- **Lean verification & proof ([`NecessaryConditionsMultipliers.lean`](Papers/arxiv_2610_28224/NecessaryConditionsMultipliers.lean))**:
  - `mzRestrictedOp_apply_spanning` formalizes the exact shifted block action with the diagonal terms $(\overline{\tilde{\lambda}_k} - \overline{\tilde{\lambda}_j}) I_2$.
  - `mzMLc` proves the theorem's orthogonality conclusion under distinct centers by showing directly via minimal polynomials that $\ker((M_{\mathrm{id}}^* - \overline{\tilde{\lambda}_j} I)|_{Y_r}) \subseteq \operatorname{span}\{\xi_{\tilde{\lambda}_j}\} \subseteq V_r^{\tilde{\boldsymbol{\lambda}}}$.

---

### 4. Distinct-center equilibrium equivalence (Theorem 4.14, `thm:equibCondDistinct`)

- **Source location**: `sections/necessary_conditions.tex:726-764` (Theorem 4.14 / `thm:equibCondDistinct`).
- **Note**: Theorem 4.14 states that for $\tilde{\boldsymbol{\lambda}} \in \Omega_{\neq}^r$ and any $G_r \in V_r^{\tilde{\boldsymbol{\lambda}}}$, $G_r$ satisfies the Hermite/Meier–Luenberger conditions (`eq:MLcRKHS` with $m_j = 1$) if and only if $\mathcal{D}(\tilde{\boldsymbol{\lambda}}) = 0$. Since $\mathcal{D}(\tilde{\boldsymbol{\lambda}})$ depends only on $G$ and $\tilde{\boldsymbol{\lambda}}$ (through $P_{V_r^{\tilde{\boldsymbol{\lambda}}}}[G]$), vanishing of $\mathcal{D}(\tilde{\boldsymbol{\lambda}})$ does not constrain an arbitrary $G_r \in V_r^{\tilde{\boldsymbol{\lambda}}}$ unless $G_r = P_{V_r^{\tilde{\boldsymbol{\lambda}}}}[G]$.
- **Lean witness & repair ([`NecessaryConditionsEquilibrium.lean`](Papers/arxiv_2610_28224/NecessaryConditionsEquilibrium.lean))**:
  - `equibCondDistinct_not_iff_without_proj` gives a 2-dimensional polynomial RKHS example where $\mathcal{D}(\tilde{\lambda}) = 0$ holds while an order-$1$ model $G_r = \frac{1}{2}\xi_{\tilde{\lambda}_0} \in V_1^{\tilde{\lambda}}$ fails $G(\tilde{\lambda}_0) = G_r(\tilde{\lambda}_0)$.
  - `equibCondDistinct_iff` proves the equivalence when $G_r = P_{V_r^{\tilde{\boldsymbol{\lambda}}}}[G]$.

---

### 5. Biorthogonal GMT projector corollary (Corollary 5.20, `§5.2`)

- **Source location**: `sections/gmt_systems.tex:303-312` (Corollary 5.20, following Lemma 5.19 / `thm:biorExp`).
- **Note**: Corollary 5.20 asserts unconditionally that in an $M_{\mathrm{id}}$-invariant RKHS with $\xi(\lambda_k, \lambda_k) \neq 0$, the biorthogonal GMT projector $\mathcal{B}_n^{\boldsymbol{\lambda}}[G] = \sum_{k=0}^{n-1} \langle G, \psi_k^{\boldsymbol{\lambda}} \rangle_{\mathcal{H}} \xi_{\lambda_k}$ equals the orthogonal projector $\mathcal{P}_{V_n^{\boldsymbol{\lambda}}}$. Because $\mathcal{B}_n^{\boldsymbol{\lambda}}$ is idempotent with range $V_n^{\boldsymbol{\lambda}}$ and nullspace $\{\psi_0, \dots, \psi_{n-1}\}^\perp$, it is an orthogonal projector if and only if every $\psi_k^{\boldsymbol{\lambda}}$ belongs to $V_n^{\boldsymbol{\lambda}}$, which can fail even in $H_2(\mathbb{D})$.
- **Lean witness & characterization ([`GmtSystems.lean`](Papers/arxiv_2610_28224/GmtSystems.lean))**:
  - `bgmtProjector_eq_starProjection_iff` proves $\mathcal{B}_n^{\boldsymbol{\lambda}} = \mathcal{P}_{V_n^{\boldsymbol{\lambda}}}$ if and only if $\psi_k^{\boldsymbol{\lambda}} \in V_n^{\boldsymbol{\lambda}}$ for all $k$.
  - `diskHardy_bgmtProjector_ne_starProjection` constructs an explicit counterexample in `DiskHardy` (`H_2(\mathbb{D})`) with $n = 2$, centers $\lambda = (0, 1/2)$, and $G(z) = z^2 - z/2$, proving $\psi_0^{\boldsymbol{\lambda}} \notin V_2^{\boldsymbol{\lambda}}$ and $\mathcal{B}_2^{\boldsymbol{\lambda}}[G] \neq \mathcal{P}_{V_2^{\boldsymbol{\lambda}}}[G] = 0$.

---

### 6. Divided-difference basis and existence of local minimizers (Theorem 5.30, `thm:ExistLocalOpt`, `eq:divDiffBasis`)

- **Source location**: `sections/gmt_systems.tex:974-1036` (Theorem 5.30 / `thm:ExistLocalOpt`, Eq. `eq:divDiffBasis`).
- **Discrepancies**:
  1. **Conjugate denominators in `eq:divDiffBasis`**: Because the kernel slice map $z \mapsto \xi_z$ in a complex analytic RKHS is antiholomorphic ($z \mapsto \xi_{\overline{z}}$ is holomorphic, so $\partial_{\overline{\lambda}}\xi_\lambda$ differentiates with respect to $\overline{\lambda}$), the divided differences $\tau[\tilde{\lambda}_j, \dots, \tilde{\lambda}_{j+q}]$ defined with unconjugated denominators $\tilde{\lambda}_{j+q} - \tilde{\lambda}_j$ do not agree continuously with $\frac{1}{q!}\partial^q_{\overline{\lambda}}\xi_{\tilde{\lambda}_j}$ on coalescing nodes; the denominators must be conjugated: $\overline{\tilde{\lambda}_{j+q}} - \overline{\tilde{\lambda}_j}$.
  2. **Kernel antiholomorphicity for projection continuity**: Real $C^r$ differentiability of $\lambda \mapsto \xi_\lambda$ does not ensure continuity of $\tilde{\boldsymbol{\lambda}} \mapsto \mathcal{P}_{V_r(\tilde{\boldsymbol{\lambda}})}[G]$ as centers coalesce, because real directional difference quotients depend on direction unless $\partial \xi_\lambda / \partial \lambda = 0$.
  3. **Constant-rank assumption on $\Omega^r$**: Even for a $C^\infty$ antiholomorphic kernel with nowhere-vanishing slices $\xi_\lambda \neq 0$, coalescing centers can drop $\dim V_r(\tilde{\boldsymbol{\lambda}})$ below $r$, rendering $\tilde{\boldsymbol{\lambda}} \mapsto \mathcal{P}_{V_r(\tilde{\boldsymbol{\lambda}})}[G]$ discontinuous at the rank-drop locus.
- **Lean witnesses & repairs ([`ExistLocalOpt.lean`](Papers/arxiv_2610_28224/ExistLocalOpt.lean))**:
  - `diskHardy_divDiff_not_continuous` proves that the unconjugated divided difference `tauPaper` on `DiskHardy` is discontinuous at $(0, 0)$ (radial real vs. imaginary limits give $1/2$ vs. $-1/2$).
  - `rawSliceProjection_not_continuous` proves discontinuity of the raw kernel-slice span projection at $(0, 0)$ on `DiskHardy`.
  - `rankDrop_equibProjection_not_continuous` constructs a 3-dimensional holomorphic polynomial RKHS $\operatorname{span}\{1, z^2, z^3\}$ on $\mathbb{C}$ whose Hermite subspace $V_2(0, 0) = \operatorname{span}\{1\}$ has dimension $1 < 2$ (because $\partial_{\overline{\lambda}}\xi_0 = 0$) and where $\tilde{\boldsymbol{\lambda}} \mapsto \mathcal{P}_{V_2(\tilde{\boldsymbol{\lambda}})}[e_1]$ is discontinuous at $(0, 0)$.
  - `tauHG`, `continuousOn_tauHG`, `sub_smul_tauHG_succ`, `span_tauHG_eq_hermiteSpan`, `continuousOn_equibProjection`, `exists_min_equibProjection`, `equibFun_eq_zero_of_isLocalMin_equibProjection`, `thm_existLocalOpt_repaired`, and `exists_min_realHermiteProjection` prove the repaired conjugate-denominator Hermite–Genocchi continuity, existence of a minimizer on compact $K^r \subseteq U^r$, and interior equilibrium under antiholomorphicity and constant rank $\dim V_r(\tilde{\boldsymbol{\lambda}}) = r$.

---

### 7. Pole ordering in the tail Parseval identity (`§6`, Remark (d))

- **Source location**: `sections/mor_methods.tex:83-91` (Remark (d) after `alg:cdcRKHS`).
- **Note**: Remark (d) writes the error formula
  $$\mathcal{E}_\xi^r(G_r) = \sqrt{\sum_{k=r}^{n+r-1} \left|\langle \hat{G}, \tilde{\varphi}_k^{\boldsymbol{\mu}} \rangle_{H_2(\mathbb{D})}\right|^2}$$
  using the FOM-first sequence $\boldsymbol{\mu} = (\lambda_0, \dots, \lambda_{n-1}, \tilde{\lambda}_0, \dots, \tilde{\lambda}_{r-1})$. Because $\hat{G}_r = \mathcal{P}_{\hat{V}_r^{\hat{\boldsymbol{\lambda}}}}[\hat{G}]$ projects onto the span of the $r$ ROM poles $\tilde{\lambda}_0, \dots, \tilde{\lambda}_{r-1}$, it aligns with the first $r$ GMT basis vectors only when the ROM centers precede the FOM centers, i.e. under the ROM-first concatenation $\boldsymbol{\nu} = (\tilde{\lambda}_0, \dots, \tilde{\lambda}_{r-1}, \lambda_0, \dots, \lambda_{n-1})$.
- **Lean witness & repair ([`GmtTransform.lean`](Papers/arxiv_2610_28224/GmtTransform.lean))**:
  - `diskHardy_morError_tail_parseval_fomFirst_counterexample` constructs a `DiskHardy` counterexample with $n = 2$, $r = 1$, $\boldsymbol{\lambda} = (0, 1/2)$, $\tilde{\boldsymbol{\lambda}} = (1/4)$, and $G = \hat{G} = \rho_0$, where the FOM-first tail sum vanishes while the MOR error is nonzero.
  - `morError_eq_sqrt_tail_parseval_romFirst` proves the exact tail Parseval formula under the ROM-first ordering $\boldsymbol{\nu}$.

---

### 8. Euler–Bernoulli beam test function (`eq:trueSol` vs. `eq:bc`) and DWR Jacobian (Lemma 7.6, `thm:dwr`, `§7.4`)

- **Source location**: `sections/experiments.tex:986-1000` (`eq:bc`, `eq:trueSol`), `sections/experiments.tex:1118-1122` (Lemma 7.6 / `thm:dwr`).
- **Discrepancies**:
  1. **Free-end boundary values of `eq:trueSol`**: The prescribed test solution $G(x) = x^2(1-x)^2 e^{-(x-3/4)^2/(2\sigma^2)}$ ($\sigma = 1/20$) satisfies the clamped boundary conditions $G(0) = G'(0) = 0$ (as well as $G(1) = G'(1) = 0$) and belongs to the beam RKHS, while its second and third derivatives at $x = 1$ are small but nonzero: $G''(1) = 2 e^{-25/2}$ and $G'''(1) = -588 e^{-25/2}$, rather than identically zero as in `eq:bc`.
  2. **Diagonal Jacobian entry in Lemma 7.6 (`thm:dwr`)**: For the Galerkin projection $G_r = \sum_{k=0}^{r-1} c_k(\tilde{\boldsymbol{\lambda}})\,\xi_{\tilde{\lambda}_k}$, differentiating $\mathcal{D}_j(\tilde{\boldsymbol{\lambda}}) = G'(\tilde{\lambda}_j) - G_r'(\tilde{\lambda}_j)$ with respect to $\tilde{\lambda}_j$ requires applying the chain rule to both the evaluation point $\tilde{\lambda}_j$ and the parameter dependence of $G_r$ (through both the coefficients $c_k(\tilde{\boldsymbol{\lambda}})$ and the kernel slice $\xi_{\tilde{\lambda}_j}$). The diagonal entry in Lemma 7.6 gives $G''(\tilde{\lambda}_j) - G_r''(\tilde{\lambda}_j)$, omitting the parameter-variation derivative $-(\partial_{\tilde{\lambda}_j} G_r')(\tilde{\lambda}_j)$.
- **Lean witnesses & repairs ([`BeamSpace.lean`](Papers/arxiv_2610_28224/BeamSpace.lean), [`BeamApplication.lean`](Papers/arxiv_2610_28224/BeamApplication.lean))**:
  - `beamPrescribedSol_bc_zero` and `beamPrescribedSol_not_clampedFree_bc` verify `G(0) = G'(0) = G(1) = G'(1) = 0` alongside $G''(1) = 2 e^{-25/2} \neq 0$ and $G'''(1) = -588 e^{-25/2} \neq 0$.
  - `dwr_diag_jacobian_counterexample` proves that for $r = 1$, constant load $F(x) = 1$, and $\tilde{\lambda}_0 = 1/2$, the true derivative is $\mathcal{D}'(1/2) = -3/64$, whereas $G''(1/2) - G_1''(1/2) = 1/8$.
  - `thm_dwr_jacobian_repaired`, `dwr_diag_jacobian_repaired_unitLoad`, and `dwr_jacobian_repaired_twoNodes_unitLoad` formalize the exact Jacobian (defining the Galerkin projection coefficients canonically via `(beamGalerkinMatrix μ)⁻¹` under `Function.Injective lam`, proving their differentiability from kernel smoothness off the diagonal and along the diagonal, connecting the diagonal integral form `∫_{λ_j}^1 F(x)(x - λ_j) dx`, and recovering `1/8 - 0 - 11/64 = -3/64` at `r = 1` as well as verifying the multi-node `r = 2` case at `λ̃ = (1/3, 2/3)`).

---

### 9. Minor indexing notes in Sections 7.2 and 7.3

- **SVM FOM order (`sections/experiments.tex:214` vs. `experiments.tex:592`)**: The text of `§7.2` states $n = N_{\mathrm{SV}} = 5841$ on line 214 and $n = 2928$ on line 592. [`SvmClassification.lean`](Papers/arxiv_2610_28224/SvmClassification.lean) formalizes all SVM bounds and consistency certificates for arbitrary order $n \in \mathbb{N}$.
- **ReLU network layer bias/shift dimensions (`sections/experiments.tex:639-644`, `eq:reLUNet`)**: The text writes $\mathbf{b}^{(\ell)}, \mathbf{c}^{(\ell)} \in \mathbb{R}^{k_\ell}$ for $\ell = 1, \dots, N$, whereas for $\ell \ge 2$ the expression $\operatorname{ReLU}(\mathbf{F}_{\ell-1}(t) + t\mathbf{c}^{(\ell)} + \mathbf{b}^{(\ell)})$ precedes multiplication by $\mathbf{A}^{(\ell)} \in \mathbb{R}^{k_\ell \times k_{\ell-1}}$, requiring $\mathbf{b}^{(\ell)}, \mathbf{c}^{(\ell)} \in \mathbb{R}^{k_{\ell-1}}$ for $\ell \ge 2$ and $\mathbf{b}^{(1)} \in \mathbb{R}^{k_1}$. [`SplineReLU.lean`](Papers/arxiv_2610_28224/SplineReLU.lean) uses these well-typed dimensions in `reLUNetLayer` and `reLUNetHidden`.

## Source & Attribution

- **Title**: *Norm-optimal model order reduction in reproducing kernel Hilbert spaces*
- **Author(s)**: Tamás Dózsa, Andrea Angino, Rolf Krause, Matthias Voigt
- **Copyright**: Copyright © 2026 Tamás Dózsa, Andrea Angino, Rolf Krause, Matthias Voigt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.28224 (`arXiv:2610.28224v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All 21 leaf modules and the root umbrella module [`Papers/arxiv_2610_28224.lean`](Papers/arxiv_2610_28224/) are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiom pillars. Every declaration is placed inside `namespace Papers.arxiv_2610_28224`.

- **Formalized mathematical content**: All definitions, theorems, lemmas, corollaries, concrete domain realizations (`H_2(\mathbb{C}_+)`, `H_2(\mathbb{D})`, `H_{2,\mathbb{R}}`, polynomial, Gaussian RBF, first-order Taylor–Sobolev ReLU/CPL, and fourth-order clamped–free beam spaces), and single-step transition operators, domain-preservation invariants, and fixed-point characterizations for the five algorithms (`alg:hybrid_equilibrium`, `alg:irkaRKHS`, `alg:cdcRKHS`, `alg:eim`, `alg:pdeSolver`) in the compiled TeX of `arXiv:2610.28224` (`rkhsmor.tex` and `sections/*.tex`).
- **Source clarifications and repairs**: Where a compiled statement omits a required hypothesis or uses an unconjugated/incomplete formula, both a compiling counterexample on genuine RKHS carriers and an amended theorem are provided and documented in `## Formalization Notes`.
- **Out-of-scope empirical artifacts**: Numerical runtime timings, empirical accuracy tables, and external figure files referenced by `rkhsmor.tex` (which are absent from the staged TeX source archive) are outside theorem-proving scope; the mathematical theorems, consistency certificates, and step invariants underlying those experiments are formalized.

## Canonical Shared Carriers

Statements are built directly on upstream canonical types rather than bespoke local surrogates:

- **RKHS & kernels**: `RKHS` (`Mathlib.Analysis.InnerProductSpace.Reproducing`) and `RKHS.scalarKer` (`PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel`).
- **Hardy spaces**: Paley–Wiener Laplace space on `Complex.openRightHalfPlane` (`PaperLib.Analysis.Complex.HardySpace.HalfPlane`, `PaleyWiener`, `ModelSpace`) and unit-disk Szegő Hardy space (`TauCeti.Analysis.Fourier.Hardy.*`, `PaperLib.Analysis.Fourier.TakenakaMalmquist`).
- **Wirtinger & simplex calculus**: `TauCeti.wirtingerDeriv` / `TauCeti.conjWirtingerDeriv` (`TauCeti.Analysis.Complex.Wirtinger.*`), `Lagrange.hermiteGenocchi` / `Lagrange.simplexAverage` (`PaperLib.Analysis.Calculus.HermiteGenocchi.*`), and `TauCeti.MeasureTheory.Integral.FullSimplex`.
- **Linear algebra & approximation spaces**: `ContinuousLinearMap.moorePenrose` (`PaperLib.Analysis.InnerProductSpace.MoorePenrose`), `TaylorSobolev.TaylorSobolevSpace` (`PaperLib.Analysis.ReproducingKernel.TaylorSobolev.Basic`), `RadialBasis.gaussianKernel` (`PaperLib.NumericalAnalysis.Approximation.Kernel`, `PolyharmonicSpline.Basic`), `TauCeti.Analysis.Matrix.LDL`, and `TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho`.

## Module Guide

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| [`ModelSpace.lean`](Papers/arxiv_2610_28224/ModelSpace.lean) | `§2`, `§3.1` | Generalized/weak model spaces, model order, MOR error, Wirtinger kernel derivatives, kernel density, feature spaces, finite-dim RKHSs, strictly positive definite independence, embedded finite-dim RKHS characterization + counterexample (Lemma 3.8), Hilbert isomorphism theorem. |
| [`HalfPlaneHardy.lean`](Papers/arxiv_2610_28224/HalfPlaneHardy.lean) | `§3.2` | `HalfPlaneHardy` (`H_2(\mathbb{C}_+)`), Paley–Wiener Laplace & boundary integral inner product, Cauchy kernel `ζ(s, w) = (s + conj w)⁻¹`, continuous-time LTI transfer functions (`eq:transfun`). |
| [`DiskHardy.lean`](Papers/arxiv_2610_28224/DiskHardy.lean) | `§3.2` | `DiskHardy` (`H_2(\mathbb{D})`), Haar boundary integrals, Szegő kernel `ρ(z, λ) = (1 - conj λ * z)⁻¹`, discrete-time LTI systems (`eq:disctransfun`), Toeplitz equilibrium function `F_G`, `DiskHardyOnInterval` and `RealDiskHardy` (`eq:realH2`). |
| [`NecessaryConditionsCore.lean`](Papers/arxiv_2610_28224/NecessaryConditionsCore.lean) | `§4` | `genModelSpaceDiff` (`def:gmodspacediff`), kernel antiholomorphicity propagation, real-variation calculus, sharp repaired orthogonality (Theorem 4.3) and Hermite interpolatory conditions (Theorem 4.4). |
| [`NecessaryConditionsEquilibrium.lean`](Papers/arxiv_2610_28224/NecessaryConditionsEquilibrium.lean) | `§4` | Multiplicity-aware `equibSubspace`, `equibFun` (`def:EquibFun`), Theorem 4.13, and Theorem 4.14 equivalence under `G_r = P_{V_r}[G]` with counterexample showing necessity of the projection hypothesis. |
| [`NecessaryConditionsMultipliers.lean`](Papers/arxiv_2610_28224/NecessaryConditionsMultipliers.lean) | `§4` | `IsMultiplierInvariant` (`def:multipliers`), Closed-Graph bounded multiplier operators, adjoint action of `M_id^*`, restricted shifted adjoint block formula, Moore–Penrose optimality (Theorem 4.10). |
| [`NecessaryConditions.lean`](Papers/arxiv_2610_28224/NecessaryConditions.lean) | `§4` | Entrypoint for `§4`; Hilbert-not-RKHS variant (`rem:opticonds`), full equivalence `equiv_ortho_mlc_full` (Theorem 4.6), and 5-dimensional `C²` counterexample `erratum2_orthocond_mlc_counterexample`. |
| [`HalfPlaneHardySpecializations.lean`](Papers/arxiv_2610_28224/HalfPlaneHardySpecializations.lean) | `§3.2`, `§4`, `App. A.1–A.2` | Difference-quotient holomorphic criterion, `H_2(\mathbb{C}_+)` kernel antiholomorphicity, Meier–Luenberger (Theorem 3.10), GAB (Theorem 3.11), and four-way equivalence (Lemma 4.7, Theorem A.1, Appendix A.2). |
| [`HardySpecializations.lean`](Papers/arxiv_2610_28224/HardySpecializations.lean) | `§3.2`, `§4` | Re-exports `HalfPlaneHardySpecializations` and proves `H_2(\mathbb{D})` kernel smoothness/antiholomorphicity, `diskHardy_mlc`, and Blaschke–Toeplitz equilibrium theorem `diskHardy_equib_eq_zero` (Theorem 3.14). |
| [`GmtOrthonormal.lean`](Papers/arxiv_2610_28224/GmtOrthonormal.lean) | `§5.1–§5.2` | Multiplicity-aware GMT input vectors, orthonormal GMT systems (Lemma 5.5), Hermite zeros (Theorem 5.7), real Chebyshev–Haar property (Theorem 5.9), orthogonal projection identity (Lemma 5.11), and Hermite interpolation (Theorem 5.12). |
| [`GmtSystems.lean`](Papers/arxiv_2610_28224/GmtSystems.lean) | `§5.2` | Lagrange–GMT bases (`def:Lagrange`, Theorem 5.14), complete GMT Hilbert bases (Theorem 5.15), biorthogonal GMT systems (Theorem 5.17, Lemma 5.19), and necessary/sufficient condition + `DiskHardy` counterexample for Corollary 5.20. |
| [`GmtTransformCore.lean`](Papers/arxiv_2610_28224/GmtTransformCore.lean) | `§5.3` | Causal prefix agreement for concatenated center sequences, unitary GMT transformation (`def:GMTtransform`, Theorem 5.23), `weakRom` (`eq:weakROM`), and isometric realization in `weakModelSpace`. |
| [`GmtProjectionError.lean`](Papers/arxiv_2610_28224/GmtProjectionError.lean) | `§5.3` | Orthogonal complement `(V_n^\lambda)^\perp`, restricted bridge operators (`eq:opers`), graph decomposition, weak-to-strong distance bound (Theorem 5.25), attainment (Corollary 5.26), and projected ROM bound (Theorem 5.27). |
| [`GmtTransform.lean`](Papers/arxiv_2610_28224/GmtTransform.lean) | `§5.3`, `§6` | Basis-free Cholesky GMT transformation (Theorem 5.28), `§6` assumptions (`ass:IRKAass`, `ass:CDCRKHS`), unitary error equality, ROM-first tail Parseval identity, and FOM-first counterexample. |
| [`ExistLocalOpt.lean`](Papers/arxiv_2610_28224/ExistLocalOpt.lean) | `§5.3` | Counterexamples (`tauPaper`, raw slice discontinuity, rank drop) and repaired conjugate-denominator Hermite–Genocchi bridge (`tauHG`), projection continuity, existence and interior equilibrium (Theorem 5.30), and real-interval specialization. |
| [`PolynomialFitting.lean`](Papers/arxiv_2610_28224/PolynomialFitting.lean) | `§7.1`, `App. A.3` | `PolyRKHS` (`ℙ_n((-1, 1))`), orthonormal monomials, exact Vandermonde interpolation, pointwise and MSE error bounds (Lemma 7.1, `eq:MSE`), and Moore–Penrose least-squares baseline (`eq:lsqFit`). |
| [`SvmClassification.lean`](Papers/arxiv_2610_28224/SvmClassification.lean) | `§7.2`, `App. A.4–A.5` | Gaussian RBF Kolmogorov RKHS, relative/pointwise decision errors, pointwise/uniform/projection-based margin agreement certificates (Lemma 7.2, Corollary 7.3, Lemma 7.4), and GMT projection norm formula (`eq:psumForRBF`). |
| [`SplineReLU.lean`](Papers/arxiv_2610_28224/SplineReLU.lean) | `§5.3`, `§7.3` | `[0, 1]` first-order spline GMT transformation example (`eq:snorm`–`eq:weakSolEx`), ReLU networks (`eq:reLUNet`), CPL representation (`eq:CPL`), `TaylorSobolevSpace 1` kernel decomposition (`eq:sob1Ker`, `eq:kerNet`), pruning score, grid MSE, and kernel-EIM construction (`alg:eim`). |
| [`BeamSpace.lean`](Papers/arxiv_2610_28224/BeamSpace.lean) | `§7.4` | Clamped–free Euler–Bernoulli beam subspace of `TaylorSobolevSpace 2`, reproducing kernel (`eq:sobker`), coercive/continuous weak PDE (`eq:weakpde`), Galerkin SPD system, Cea's lemma, boundary-augmented subspace (`eq:Vr1`), and evaluation of `eq:trueSol` vs `eq:bc`. |
| [`BeamApplication.lean`](Papers/arxiv_2610_28224/BeamApplication.lean) | `§7.4`, `App. A.6` | Dual weighted residual (DWR) equilibrium evaluation (Lemma 7.6), explicit `-3/64 ≠ 1/8` diagonal Jacobian counterexample, and repaired parameter-variation Jacobian formula `thm_dwr_jacobian_repaired`. |
| [`AlgorithmSteps.lean`](Papers/arxiv_2610_28224/AlgorithmSteps.lean) | `§3.2`, `§6`, `§7.3–§7.4` | Step operators, domain preservation, interpolation, monotonicity, and fixed-point properties for `alg:hybrid_equilibrium`, `alg:irkaRKHS`, `alg:cdcRKHS`, `alg:eim`, and `alg:pdeSolver`. |
