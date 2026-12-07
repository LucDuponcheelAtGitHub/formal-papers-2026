# Sharp $L^2$ Estimates for $(2+1)$-Dimensional Oscillatory Integral Operators with Homogeneous Binomial Phases

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chu-hee Cho, Jin Bong Lee, and Chan Woo Yang, *"Sharp $L^2$ Estimates for $(2+1)$-dimensional oscillatory integral operators with homogeneous binomial phases"* (`arXiv:2608.08683`).

## Formalization Notes

Source: Chu-hee Cho, Jin Bong Lee, and Chan Woo Yang, *"Sharp $L^2$ Estimates for $(2+1)$-dimensional oscillatory integral operators with homogeneous binomial phases"*, `arXiv:2608.08683` (`L2-estimate.tex`).

### 1. Connected-Rectangle Non-Degeneracy and Polynomial Degree Uniformity in Lemma 1 (`L2-estimate.tex`, Section 2.1, lines 426--461)

#### Source statement

In Section 2.1 (`L2-estimate.tex`, lines 426--461, compiled **Lemma 1**), the preliminary $(1+1)$-dimensional Phong--Stein oscillatory integral estimate for
$$
  \mathcal{T}_\lambda g(x)
  = \int_{\mathbb{R}} e^{i \lambda \mathcal{S}(x, t)}\,\psi(x, t)\,g(t)\,\mathrm{d}t,
  \qquad \lambda \ge 2,
$$
with $\psi \in C_c^\infty(\mathbb{R}^2)$ and $\mathcal{S} \colon \mathbb{R}^2 \to \mathbb{R}$, assumes:
1. **(Support condition)** $\mathrm{supp}\,\psi(x, \cdot) \subset I_x$ with $|I_x| \le \delta$;
2. **(Derivative bounds in $t$)** $|\partial_t^N \psi(x, t)| \le C \delta^{-N}$ ($C \ge 1$) for all $(x, t) \in \mathbb{R}^2$ and $N = 0, 1, 2$;
3. **(Polynomial phase)** For every fixed $x$, $t \mapsto \mathcal{S}(x, t)$ is a real polynomial;
4. **(Non-degeneracy)** $0 < \mu \le |\partial_{xt}^2 \mathcal{S}(x, t)| \le A \mu$ for all $(x, t) \in \mathrm{supp}\,\psi$,

and concludes that $\|\mathcal{T}_\lambda\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R})} \le C'(\lambda \mu)^{-1/2}$ with $C'$ depending only on $A$ and $C$ (note that line 460 ends mid-sentence after citing the derivative bounds (2.2)).

#### Discrepancy under support-only non-degeneracy

In Phong--Stein (1994, Lemma 1.1), the $T T^*$ integration-by-parts argument applies the mean value theorem in $x$ across a connected product rectangle $J \times I$ containing $\mathrm{supp}\,\psi$ (with $|I| \le \delta$) on which $\partial_{xt}^2 \mathcal{S}$ has non-vanishing magnitude $[\mu, A\mu]$ and constant sign, together with Bézout/Markov control depending on a uniform bound $d$ on the polynomial degree of $t \mapsto \mathcal{S}(x, t)$. In Lemma 1 as written, hypothesis (1) only constrains $\mathrm{supp}\,\psi(x, \cdot) \subset I_x$ fiberwise, hypothesis (3) omits a uniform upper bound $d$ on the polynomial degree in $t$, and — crucially — hypothesis (4) imposes $0 < \mu \le |\partial_{xt}^2 \mathcal{S}(x, t)| \le A \mu$ **only on $\mathrm{supp}\,\psi$** rather than throughout a connected rectangle $J \times I$ containing $\mathrm{supp}\,\psi$. Even when $\mathrm{supp}\,\psi$ lies inside a single product rectangle $J \times [0, 1]$ of height $\delta = 1$ with polynomial degree $d = 1$ in $t$, $\partial_{xt}^2 \mathcal{S}$ can vanish in the $x$-gaps between $M$ disjoint spatial strips in $J$ so that all $M$ strips share the same $t$-frequency while $|\partial_{xt}^2 \mathcal{S}| = 1$ on $\mathrm{supp}\,\psi$, causing $\|\mathcal{T}_\lambda\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R})}$ to grow at rate $\sqrt{M}$ for fixed $(\delta, C, d, \mu, A) = (1, C_0, 1, 1, 1)$.

#### Formal counterexample and amended statement

* **Counterexample**: `MeasureTheory.not_phongStein_with_support_only_nondegeneracy` in `PaperLib/Analysis/HarmonicAnalysis/PhongStein/Witnesses.lean` constructs a fixed constant $C_0 \ge 1$ and, for every $M \in \mathbb{N}$, smooth $\mathcal{S}_M \in C^\infty(\mathbb{R}^2; \mathbb{R})$ and compactly supported $\psi_M \in C_c^\infty(\mathbb{R}^2; \mathbb{C})$ supported in the single product rectangle $[0, 3M + 1] \times [0, 1]$ (hence $\mathrm{supp}\,\psi_M(x, \cdot) \subseteq [0, 1]$ with $\delta = 1$), satisfying $|\partial_t^N \psi_M(x, t)| \le C_0$ ($N \le 2$), polynomial degree $\le 1$ in $t$ for every $x \in \mathbb{R}$, and $|\partial_{xt}^2 \mathcal{S}_M(x, t)| = 1$ ($\mu = 1, A = 1$) throughout $\mathrm{supp}\,\psi_M$, while $\|\mathcal{T}_{2, M}\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R})}^2 \ge M / 64$ at $\lambda = 2 \ge 2$.
* **Formalized statement**: `MeasureTheory.phongStein_L2_bound` in `PaperLib/Analysis/HarmonicAnalysis/PhongStein/Basic.lean` proves $\|\mathcal{T}_\lambda\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R})} \le C'(d, A, C) (\lambda \mu)^{-1/2}$ under product-rectangle support $\mathrm{supp}\,\psi \subseteq [x_1, x_2] \times [a, b]$ ($b - a \le \delta$), uniform polynomial degree $\le d$ in $t$ on $[x_1, x_2] \times [a, b]$, and non-degeneracy $\mu \le |\partial_{xt}^2 \mathcal{S}| \le A \mu$ throughout $[x_1, x_2] \times [a, b]$.
* **Downstream impact**: In Section 3 (`L2-estimate.tex`, lines 655--765), the proof of the oscillatory dyadic bound (compiled **Lemma 3**) invokes this $(1+1)$-dimensional estimate only on sign-split dyadic pieces, each supported in a single connected rectangle $[x_1, x_2] \times [a, b]$ ($b - a \le 2^{n+1}$) on which $|\partial_{xt}^2 \Phi|$ or $|\partial_{yt}^2 \Phi|$ is non-vanishing throughout $[x_1, x_2] \times [a, b]$ and $\Phi$ has fixed polynomial degree $\le k$. Consequently, all downstream lemmas and main theorems of `arXiv:2608.08683` hold as stated without modification (`Papers.arxiv_2608_08683.norm_dyadicOscOp_le_osc`, `Papers.arxiv_2608_08683.upperBound_main`).

## Source & Attribution

- **Title**: *Sharp $L^2$ Estimates for $(2+1)$-dimensional oscillatory integral operators with homogeneous binomial phases*
- **Author(s)**: Chu-hee Cho, Jin Bong Lee, Chan Woo Yang
- **Copyright**: Copyright © 2026 Chu-hee Cho, Jin Bong Lee, Chan Woo Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.08683 (`arXiv:2608.08683v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and geometric remarks in `L2-estimate.tex` are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture hypotheses.

For the $(2+1)$-dimensional oscillatory integral operator
$$
  T_\lambda f(x, y)
  = \int_{\mathbb{R}} e^{i \lambda \Phi(x, y, t)}\,a(x, y, t)\,f(t)\,\mathrm{d}t,
  \qquad
  \Phi(x, y, t) = x^{k - k_P} t^{k_P} + y^{k - k_Q} t^{k_Q},
  \quad k \ge 3,\ 1 \le k_P < k_Q < k,
$$
with $a \in C_c^\infty(\mathbb{R}^3; \mathbb{C})$ supported in $[-1, 1]^3$, the formalization establishes:
- **Sharp upper bound (`upperBound_main`, `upperBound_main_C2`)**: $\|T_\lambda\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R}^2)} \le C \lambda^{-\rho_*} (\log \lambda)^\gamma$ for all $\lambda \ge 2$, where $\rho_* = \min\{\rho_1, \rho_2, \rho_3\}$ and $\gamma \in \{0, 1\}$ equals $1$ solely in the two critical configurations $k = 2 k_P$ and $(k \neq 2 k_P,\ \rho_* = \rho_1,\ \frac{k_P}{k - k_P} + \frac{k_Q}{k - k_Q} = 1)$.
- **Knapp lower bound (`lowerBound_main`, `lowerBound_exists_lam1`)**: when $a(0, 0, 0) \neq 0$, $\|T_\lambda\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R}^2)} \ge c \lambda^{-\rho_*}$ for all $\lambda \ge 2$.
- **Newton polyhedron identity (`rhoStar_eq_inv_two_mul_binomialNewtonDist`)**: $\rho_* = \frac{1}{2 d_{\mathcal{N}}}$, where $d_{\mathcal{N}}$ is the Newton distance of $\Phi$ defined from its Newton polyhedron $\mathcal{N}(\Phi) \subseteq \mathbb{R}_{\ge 0}^3$.
- **Cubic specialization (`cubic_3_1_2_sharp_L2_bounds`)**: for $(k, k_P, k_Q) = (3, 1, 2)$, $\Phi(x, y, t) = x^2 t + y t^2$ has sharp $L^2$ decay $\lambda^{-3/8}$ with $\gamma = 0$.

A statement clarification on connected-rectangle non-degeneracy, product-rectangle support, and polynomial degree uniformity in the preliminary $(1+1)$-dimensional Phong--Stein lemma (Lemma 1) is documented with a formal counterexample and amended theorem in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2608_08683/Defs.lean` | Decay exponents $\rho_1, \rho_2, \rho_3, \rho_*$, critical relations `IsBorderlineA` and `IsBorderlineB`, logarithmic exponent $\gamma$, auxiliary exponents $\theta, \beta$, homogeneous binomial phase `binomialPhase`, operator `binomialOscOp`, dyadic quantities $A_{\ell,m,n}, B_{\ell,m,n}, C_{\ell,m,n}$, `tripleSum`, and base-$2$ comparison equivalences. |
| `Papers/arxiv_2608_08683/DyadicLocalization.lean` | Smooth Littlewood--Paley dyadic partition `dyadicPhi`, localized amplitudes `dyadicAmp` and operators `dyadicOscOp`, uniform $t$-derivative estimates, operator-norm convergence $T_\lambda = \sum_{\ell, m, n \le 0} T_\lambda^{\ell,m,n}$, and Hilbert--Schmidt size bound `norm_dyadicOscOp_le_size`. |
| `Papers/arxiv_2608_08683/OscillatoryBound.lean` | Quadrant sign splitting `dyadicPhiPos`/`dyadicPhiNeg`, Fubini slicing bounds for $L^2(\mathbb{R}^2)$ norms, mixed partial derivative bounds for $\Phi$, and oscillatory dyadic bound `norm_dyadicOscOp_le_osc` via `MeasureTheory.phongStein_L2_bound`. |
| `Papers/arxiv_2608_08683/TripleSumRegions.lean` | Finite and infinite geometric series bounds on $\mathbb{Z}$, summation-by-parts bound for $k_P = 1$, region partition $S_A, S_B, S_C$, and sharp bounds in Region I (`sumRegionA_bound`) and Region III (`sumRegionC_bound`). |
| `Papers/arxiv_2608_08683/TripleSumRegionII.lean` | Sharp Region II estimates (`sumRegionB_bound`) across $k \le 2 k_P$ and $k > 2 k_P$, summability of `dyadicMin`, and full triple-sum estimate `tripleSum_bound`. |
| `Papers/arxiv_2608_08683/LowerBound.lean` | Scale-adapted Knapp test functions `knappTestFn`, spatial rectangles `knappOmega`, phase oscillation control, sector lower bound near the origin, and sharp lower bound `lowerBound_main`. |
| `Papers/arxiv_2608_08683/MainTheorems.lean` | Main upper bound `upperBound_main`, combined two-sided sharp bounds `sharp_L2_bounds`, Newton polyhedron and Newton distance identity `rhoStar_eq_inv_two_mul_binomialNewtonDist`, cubic $(3, 1, 2)$ specialization, and joint intended-domain witnesses. |
| `Papers/arxiv_2608_08683.lean` | Top-level paper module re-exporting all submodules under `namespace Papers.arxiv_2608_08683`. |
| `PaperLib/Analysis/HarmonicAnalysis/PhongStein/Basic.lean` | Reusable scale-dependent $(1+1)$-dimensional Phong--Stein oscillatory integral operator `MeasureTheory.phongSteinOp` and $L^2$ operator-norm bound `MeasureTheory.phongStein_L2_bound`. |
| `PaperLib/Analysis/HarmonicAnalysis/PhongStein/Witnesses.lean` | Quadratic-phase positive witness `MeasureTheory.phongStein_quadratic_phase_witness` and sharpness counterexample `MeasureTheory.not_phongStein_with_support_only_nondegeneracy`. |
