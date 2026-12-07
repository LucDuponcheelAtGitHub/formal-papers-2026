# Formalization of `arXiv:2609.20632v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies and minor source clarifications were identified while formalizing the compiled source (`main.tex`, `arXiv:2609.20632v2`). Each mathematical discrepancy includes a formalized counterexample under the paper's standing assumptions and the exact corrected formula proved in our Lean modules.

---

### 1. Missing $R^2 = -a/c$ Scale Factor in First-Order Cubic Phase Reductions (Eqs. (12) and (14), Results, `main.tex` lines 354–377)

- **Compiled statement**: For three identical Stuart–Landau oscillators (Eq. (5), $\dot{z}_j = (a + ib)z_j + (c + id)|z_j|^2 z_j$ with $a > 0, c < 0$ and limit-cycle radius $R = \sqrt{-a/c}$) with straight isochrones ($d = 0$) and cubic couplings (Eqs. (11) and (13))
  $$G_j^{\mathrm{nln}} = \mathrm{e}^{i\xi}\sum_{k,l\neq j} w_{jklk} z_k^2 \bar{z}_l \quad \text{and} \quad G_j^{\mathrm{nln}} = \mathrm{e}^{i\xi}\sum_{k,l\neq j} w_{jkjl} z_k z_l \bar{z}_j \quad (w_{jkjl} = w_{jljk}),$$
  Eqs. (12) and (14) state the first-order phase equations without any factor of $R^2$:
  $$\dot{\theta}_1 = \omega + \varepsilon\bigl(w_{1232}\sin(2\theta_2 - \theta_3 - \theta_1 + \xi) + w_{1323}\sin(2\theta_3 - \theta_2 - \theta_1 + \xi)\bigr),$$
  $$\dot{\theta}_1 = \omega + 2\varepsilon w_{1213}\sin(\theta_2 + \theta_3 - 2\theta_1 + \xi).$$
- **Why this fails for $R \neq 1$**: Along the unperturbed torus $\vec{e}^{(0)}(\theta)_m = R\,\mathrm{e}^{i\theta_m}$, each cubic monomial $z_p z_q \bar{z}_r$ contributes a factor $R^3$, while the tangent pseudo-inverse $\mathbf{T}^+(\theta)$ (Methods) contributes a factor $R^{-1}$. Their product is $R^2 = -a/c$, so Eqs. (12) and (14) hold only when $R = 1$ (i.e., $a = -c$, as assumed in the coupling design section, Eq. (18)).
- **Formalized counterexamples & adjusted formulations** (`Papers/arxiv_2609_20632/CubicPhaseReduction.lean`):
  - Counterexamples: `not_slAsymmetricCubicPhase1_eq_unscaled` and `not_slSymmetricCubicPhase1_eq_unscaled` construct explicit Stuart–Landau parameters with $a = 2, c = -1$ ($R^2 = 2 \neq 1$) where the unscaled formulas differ from the exact first-order phase reductions.
  - Adjusted formulations: `slAsymmetricCubicPhase1` and `slSymmetricCubicPhase1` include the exact factor $R^2 = -a/c$ (`homologicalLHS_stuartLandau_cubic1`), and `slAsymmetricCubicPhase1_fin3_of_unitRadius` / `slSymmetricCubicPhase1_fin3_of_unitRadius` recover Eqs. (12) and (14) verbatim when $a = -c$.

---

### 2. Extraneous Factor of $K = \sqrt{1 + d^2/c^2}$ in the Tangential Projection of $\vec{V} = -(\vec{e}^{(1)})'\cdot\vec{f}^{(1)}$ (Methods, `main.tex` lines 996–1028)

- **Compiled statement**: In the Methods computation of the second-order inhomogeneity for general shear $d \in \mathbb{R}$, after defining $\vec{f}^{(1)}$ with the factor $K = \sqrt{1 + d^2/c^2}$ (Methods, `main.tex` line 889), `main.tex` line 999 writes
  $$\vec{V} = -\frac{(c+id)KR}{2ac}\begin{bmatrix}\mathrm{e}^{i\theta_1}(i\tilde{h}_{11}f_1^{(1)} + \mathcal{Y}_1) \\ \vdots\end{bmatrix},$$
  and the tangential-projection formula at `main.tex` line 1022 states
  $$\mathbf{T}^+ \circ \Pi \circ \vec{V} = -\frac{K}{2ac}\begin{bmatrix}(c + d^2/c)\tilde{h}_{11} f_1^{(1)} \\ (c + d^2/c)\tilde{h}_{12} f_2^{(1)} \\ (c + d^2/c)\tilde{h}_{13} f_3^{(1)}\end{bmatrix},$$
  which carries an extra factor of $K = \sqrt{1 + d^2/c^2}$ (producing $K^3$ rather than $K^2 = (c + d^2/c)/c = 1 + d^2/c^2$ multiplying $-\frac{1}{2a}\tilde{h}_{1j} f_j^{(1)}$, since $f_j^{(1)}$ already contains $K$). Note that `main.tex` line 1264 subsequently writes $[\mathbf{T}^+ \circ \Pi \circ \vec{V}]_1 = -\frac{1}{2a}\tilde{h}_{11} f_1^{(1)}$, dropping the extra factor of $K$, so the final $d = 0$ formula is unaffected.
- **Formalized counterexample & adjusted formulation** (`Papers/arxiv_2609_20632/LinearPhaseReduction.lean`):
  - Counterexample: `not_slLinearProjV_eq_paperKFormula` exhibits a sheared Stuart–Landau oscillator ($d \neq 0$, $K \neq 1$) where the `main.tex` line 1022 formula disagrees with $\mathbf{T}^+(\theta)\cdot \Pi(\theta)\cdot \vec{V}(\theta)$.
  - Adjusted formulation: `slLinearProjV_apply` proves the exact identity
    $$\bigl[\mathbf{T}^+(\theta)\cdot\Pi(\theta)\cdot\vec{V}(\theta)\bigr]_j = -\frac{1}{2a}\left(1 + \frac{d^2}{c^2}\right)\tilde{h}_{1j}(\theta)\,f_j^{(1)}(\theta).$$

---

### 3. Coefficient Error in the Tangential Projection of $\vec{W} = \frac{1}{2}\vec{F}''(\vec{e}^{(0)})[\vec{e}^{(1)}, \vec{e}^{(1)}]$ for $d \neq 0$ (Methods, `main.tex` lines 1135–1149)

- **Compiled statement**: For general shear $d \in \mathbb{R}$, `main.tex` line 1136 drops the outer $(c + id)$ factor and replaces $4a^2c^2$ by $2a^2c^2$ in $\vec{W}$ relative to line 1130, and the tangential-projection formula at `main.tex` line 1144 states
  $$\mathbf{T}^+ \circ \Pi \circ \vec{W} = -d\left(5c - \frac{d^2}{c}\right)\left(\frac{R}{ac}\right)^2\begin{bmatrix}(\tilde{h}_{11})^2 \\ (\tilde{h}_{12})^2 \\ (\tilde{h}_{13})^2\end{bmatrix}.$$
- **Why this fails for $d \neq 0$**: From line 1130, $W_j = \frac{(c + id)(3c^2 + d^2 + 2icd)R^3}{4a^2c^2}\mathrm{e}^{i\theta_j}(\tilde{h}_{1j})^2$. Applying $\mathbf{T}^+(\theta)\cdot \Pi(\theta)$ (Eq. (28) and the Methods pseudo-inverse formulas) multiplies $\mathrm{e}^{-i\theta_j} W_j$ by $\frac{1}{R}\operatorname{Im}\!\left(\frac{c - id}{c}\cdot\right)$:
  $$\operatorname{Im}\!\left(\frac{c - id}{c}(c + id)(3c^2 + d^2 + 2icd)\right) = \operatorname{Im}\!\left(\frac{c^2 + d^2}{c}(3c^2 + d^2 + 2icd)\right) = 2d(c^2 + d^2),$$
  yielding $\frac{1}{2}d(c^2 + d^2)(R/(ac))^2 (\tilde{h}_{1j})^2$ rather than $-d(5c - d^2/c)(R/(ac))^2 (\tilde{h}_{1j})^2$. (Both expressions vanish at $d = 0$, so the $d = 0$ formula at `main.tex` line 1306 is unaffected.)
- **Formalized counterexample & adjusted formulation** (`Papers/arxiv_2609_20632/LinearPhaseReduction.lean`):
  - Counterexample: `not_slLinearProjW_eq_paperFormula` exhibits a sheared Stuart–Landau oscillator ($d \neq 0$) where the `main.tex` line 1144 formula disagrees with $\mathbf{T}^+(\theta)\cdot \Pi(\theta)\cdot \vec{W}(\theta)$.
  - Adjusted formulation: `slLinearProjW_apply` proves the exact formula
    $$\bigl[\mathbf{T}^+(\theta)\cdot\Pi(\theta)\cdot\vec{W}(\theta)\bigr]_j = \frac{d(c^2 + d^2)}{2}\left(\frac{R}{ac}\right)^2\bigl(\tilde{h}_{1j}(\theta)\bigr)^2.$$

---

### 4. Minor Source Clarifications and Adjustments

In addition to the three refutations above, the formalization incorporates five minor typographical and side-condition clarifications from `main.tex`:

- **Unperturbed torus period scaling** (`Papers/arxiv_2609_20632/Defs.lean`, `torusLift`): Results (`main.tex` line 195) writes $\vec{e}_k^{(0)}(\vartheta) = \vec{\gamma}(2\pi\vartheta/T)$ for a $T$-periodic orbit $\vec{\gamma}$, whereas Methods (`main.tex` line 743) writes $\chi(\vartheta) = x_0(\vartheta/\omega)$ with $\omega = 2\pi/T$. To make $\vartheta \mapsto \vartheta + 2\pi$ correspond to one full period $T$, `torusLift` uses the scaling $T\theta_k/(2\pi) = \theta_k/\omega$.
- **Omitted argument in the near-identity transformation** (`Papers/arxiv_2609_20632/Parametrization.lean`, `nearIdentityMap1`): In Eq. (4) (`main.tex` line 217), the $O(\varepsilon)$ term is printed as $\varepsilon\hat{\vec{g}}^{(1)}((\vec{g}^{(0)})^{-1})$ without an explicit $(\vec{\theta})$ argument; `nearIdentityMap1` supplies the argument $\vec{\theta}$ as $\varepsilon\hat{\vec{g}}^{(1)}((\vec{g}^{(0)})^{-1}(\vec{\theta}))$, matching the $O(\varepsilon^2)$ term.
- **Two-oscillator cubic monomial enumeration on `Fin 3`** (`Papers/arxiv_2609_20632/CubicPhaseReduction.lean`, `fin3_cubic_index_trichotomy`): Methods (`main.tex` lines 1390–1396) lists $z_j^2\bar{z}_k$ and $z_j z_k \bar{z}_j$ for two-oscillator cubic couplings on $\{j, k\}$, leaving implicit $z_k^2\bar{z}_k$ ($p = r$) and $z_k^2\bar{z}_j$ ($p = q \wedge r = j$). The exhaustive classification `fin3_cubic_index_trichotomy` includes the $(p = q \wedge r = j)$ case explicitly, while `fin3_cubic_threeBody_index_trichotomy` gives the sharp classification when $\{j, p, q, r\}$ spans all three oscillators.
- **Motif label typo $\mathcal{C}_{1313}$ vs. $\mathcal{D}_{1313}$** (`Papers/arxiv_2609_20632/LinearPhaseReduction.lean`, `slMotifDiagD`, `slLinearProjV_fin3_zero`): Eq. (8) (`main.tex` line 305) prints $w_{13}^2\mathcal{C}_{1313}$ in the $\vec{V}$ contribution, whereas the definitions immediately below Eq. (8) and the assembled formula Eq. (9) use $\mathcal{D}_{1313} = \sin(2(\theta_3 - \theta_1) + 2\varrho)$; the formalization uses $\mathcal{D}_{1313}$.
- **Phase-shift specification and unit-radius condition in coupling design** (`Papers/arxiv_2609_20632/MixedOrderDesign.lean`, `engineeredSLCoupling`, `slEngineeredMixedPhase_eq_pairwise_residual`, `slEngineeredMixedPhase_eq_pairwise_residual_generalRadius`): Eq. (17) (`main.tex` lines 488–499) assigns phase shift $0$ to the asymmetric cubic terms $-(w_{1232} z_2^2 \bar{z}_3 + w_{1323} z_3^2 \bar{z}_2)$ and phase shift $2\varrho$ to the symmetric cubic term $\mathrm{e}^{2i\varrho} w_{1213} z_2 z_3 \bar{z}_1$, whereas the prose below Eq. (17) (`main.tex` line 505) refers to fixing $\xi = \varrho$. The formalization follows Eq. (17) directly (phase $0$ on the asymmetric cubic part and $2\varrho$ on the symmetric cubic part). Moreover, the EN-cancellation scaling $\eta = \varepsilon^2/(4a)$ in Eq. (18) holds under the unit-radius condition $a = -c$ ($R = 1$), which is stated explicitly in `slEngineeredMixedPhase_eq_pairwise_residual` and generalized to $\eta = \varepsilon^2/(4aR^2)$ in `slEngineeredMixedPhase_eq_pairwise_residual_generalRadius`.

## Source & Attribution

- **Title**: *Physical and emergent nonpairwise interactions in oscillator networks: from higher-order phase reduction to coupling design*
- **Author(s)**: Riccardo Muolo, Hiroya Nakao, Christian Bick
- **Copyright**: Copyright © 2026 Riccardo Muolo, Hiroya Nakao, Christian Bick (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.20632v2 (`arXiv:2609.20632v2`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the analytical mathematical framework, higher-order phase reductions, coupling-design cancellation identities, and transverse linear stability analysis of:

> Riccardo Muolo, Hiroya Nakao, Christian Bick, *"Physical and emergent nonpairwise interactions in oscillator networks: from higher-order phase reduction to coupling design"*, `arXiv:2609.20632v2` (2026).

All declarations live in `namespace Papers.arxiv_2609_20632`, reuse canonical carriers from `Mathlib`, `TauCeti`, `PaperLib.Dynamics.Flow.SlowManifold`, and `PaperLib.Dynamics.PhaseReduction.PeriodicAverage`, and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical continuation / root-finding plots (Figs. 3, 4, and 5 via MATLAB `ode45`) are outside the analytical theorem scope, while the exact phase-locked invariant states, transverse Jacobians, traces, and bistability suppression theorems underlying those phase diagrams are formalized in full.

## Module Map

| Module | Source Correspondence | Summary of Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv_2609_20632/Defs.lean`](Papers/arxiv_2609_20632/Defs.lean) | Results (Eq. (5)) & Methods (Eqs. (27)–(28) and pseudo-inverses) | `StuartLandauOscillator` carrier ($a > 0, c < 0$), limit cycle radius $R = \sqrt{-a/c}$, natural frequency $\omega = b - ad/c$, Floquet exponent $\lambda = -2a$, unperturbed circle/torus maps, tangent/normal frames $\mathbf{T}, \mathbf{N}$, oblique projections $\Pi, \mathbf{1}-\Pi$, pseudo-inverses $\mathbf{T}^+, \mathbf{N}^+$, frame decomposition identities, and polar isochron dynamics. |
| [`Papers/arxiv_2609_20632/Parametrization.lean`](Papers/arxiv_2609_20632/Parametrization.lean) | Results (Eqs. (3)–(4)) & Methods (Eqs. (21)–(26) and decoupling) | General conjugacy equation $D\vec{E}(\theta)\vec{f}(\theta) = \vec{F}(\vec{E}(\theta))$, equivalence with `Dynamics.tangencyResidual`, order-by-order homological equations (`homologicalLHS`, `inhomogeneity1`, `inhomogeneity2`), asymptotic $O(\varepsilon^2)$ and $O(\varepsilon^3)$ conjugacy residual theorems, Floquet frame splitting (`IsFloquetSplitting`), near-identity transformations, and equivalence between Method I (isochrone) and Method II (parametrization) at first order. |
| [`Papers/arxiv_2609_20632/CubicPhaseReduction.lean`](Papers/arxiv_2609_20632/CubicPhaseReduction.lean) | Results (Eqs. (11)–(14)) & Methods (polynomial resonance and cubic taxonomy) | General resonant monomial phase-averaging (`slTangentInv_proj_monomialTerm`), odd-degree selection rule, complete 6-class taxonomy of 3-body cubic monomials (`fin3_cubic_index_trichotomy`), first-order phase reductions and $O(\varepsilon^2)$ conjugacy proofs for asymmetric $(2,-1,-1)$ and symmetric $(1,1,-2)$ physical nonpairwise (PN) couplings, unit-radius specialization, and counterexamples to unscaled $R \neq 1$ formulas (`not_slAsymmetricCubicPhase1_eq_unscaled`, `not_slSymmetricCubicPhase1_eq_unscaled`). |
| [`Papers/arxiv_2609_20632/LinearPhaseReduction.lean`](Papers/arxiv_2609_20632/LinearPhaseReduction.lean) | Results (Eqs. (6)–(10)) & Methods (linear first- and second-order reductions) | First-order phase reduction `slLinearPhase1` and normal embedding `slLinearEmbedding1` ($O(\varepsilon^2)$ conjugacy), exact decomposition of the second-order inhomogeneity into $\vec{U}, \vec{V}, \vec{W}$ for arbitrary shear $d$, counterexamples to the $d \neq 0$ intermediate Appendix B formulas (`not_slLinearProjV_eq_paperKFormula`, `not_slLinearProjW_eq_paperFormula`), emergent nonpairwise motifs $C_{jklm}$ and $D_{jkjl}$, and full second-order phase reduction `slLinearPhase2` ($O(\varepsilon^3)$ conjugacy). |
| [`Papers/arxiv_2609_20632/MixedOrderDesign.lean`](Papers/arxiv_2609_20632/MixedOrderDesign.lean) | Results (Eqs. (16), (17), and (18)) | General mixed-order ("1.5") perturbation theorem (`isBigO_conjugacyResidual_mixedOrder_general`) for $\vec{F} + \varepsilon \vec{G}_1 + \kappa \varepsilon^2 \vec{G}_2$, mixed-order reduction `slMixedAsymPhase` combining linear pairwise and asymmetric cubic couplings, non-cancellation of EN and PN motifs (`en_simultaneous_motifs_nonzero`), engineered cubic couplings (`designedAsymWeights`, `designedSymWeights`, `engineeredSLCoupling`), exact cancellation of emergent nonpairwise terms under $\eta = \varepsilon^2/(4a)$ (`slEngineeredMixedPhase_eq_pairwise_residual`), and $O(\varepsilon^3)$ conjugacy (`isBigO_conjugacyResidual_engineeredSL`). |
| [`Papers/arxiv_2609_20632/StabilityAndPhaseDiagram.lean`](Papers/arxiv_2609_20632/StabilityAndPhaseDiagram.lean) | Methods (*Details on the numerical methods*, Fig. 5) | Synchronized (`syncPhase`) and twisted (`twistedPhase`) phase-locked states on all-to-all $N=3$ networks, Kuramoto order parameter values ($1$ and $0$), invariance and phase-shift equivariance under $\varrho \mapsto -\varrho$, synchronized and twisted rotating waves (`hasDerivAt_rotatingWave_mixedAsymSL_syncPhase`, `hasDerivAt_rotatingWave_mixedAsymSL_twistedPhase`) in the full complex Stuart–Landau network, transverse subspace basis (`transverseBasis1`, `transverseBasis2`), transverse trace/determinant stability criteria, and absence of bistability in first-order Kuramoto–Sakaguchi (`firstOrder_no_bistability`). |
| [`Papers/arxiv_2609_20632/TransverseStability.lean`](Papers/arxiv_2609_20632/TransverseStability.lean) | Results (Figs. 4 and 5) & Methods (Eq. (16)) | Exact transverse Jacobian traces and determinants for the mixed-order ("1.5") and engineered mixed-order reductions, emergence of bistability at $\varrho = \pi/2$ (`mixedAsym_bistable_at_pi_div_two`), exact twisted stability threshold at $\varrho = 0$ (`mixedAsym_twisted_trace_zero_threshold`), disappearance of the synchronized-only region for large $\eta$ (`mixedAsym_twisted_stable_all_rho_of_eta_gt_eps`), and complete suppression of bistability in the engineered mixed-order system (`engineered_no_bistability`). |
