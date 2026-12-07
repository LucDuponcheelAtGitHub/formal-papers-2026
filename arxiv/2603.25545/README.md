# Characterisation of Convergence, Boundedness and Unboundedness in Solutions of Second Order Linear Differential Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of John A. D. Appleby and Subham Pal, *"Characterisation of Convergence, Boundedness and Unboundedness in Solutions of Second Order Linear Differential Equations"* (`arXiv:2603.25545`).

## Source & Attribution

- **Title**: *Characterisation of Convergence, Boundedness and Unboundedness in Solutions of Second Order Linear Differential Equations*
- **Author(s)**: John A. D. Appleby, Subham Pal
- **Copyright**: Copyright © 2026 John A. D. Appleby, Subham Pal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.25545v1 (`arXiv:2603.25545v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, representations, theorems, propositions, lemmas, and explicit examples in `arXiv:2603.25545` (`appleby_pal_2ndorder4.tex`), proved completely with zero `sorry`s and strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Forced second-order linear autonomous ODE**: $x''(t) + a x'(t) + b x(t) = f(t)$ on $[0, \infty)$ with Hurwitz-stable damping and stiffness parameters $a > 0, b > 0$, initial data $(x(0), x'(0)) = (\xi_0, \xi_1) \in \mathbb{R}^2$, and locally integrable forcing $f \in L^1_{\mathrm{loc}}([0, \infty); \mathbb{R})$ (modeled via Carathéodory solutions of the companion first-order system on `EuclideanSpace ℝ (Unit ⊕ Unit)`).
- **Complete convergence characterisations (Theorems 1, 2, and 4)**:
  - $x(t) \to 0$ for all $(\xi_0, \xi_1) \in \mathbb{R}^2$ $\iff$ $y_2(t) = \int_0^t (t - s) e^{-(t - s)} f(s)\,ds \to 0$ $\iff$ $F_{(\theta_1, \theta_2)}(t) \to 0$ uniformly in $(\theta_1, \theta_2) \in [0, 1]^2$ $\iff$ $F_{(\theta_1, \theta_2)}(t) \to 0$ pointwise for every $(\theta_1, \theta_2) \in [0, 1]^2$.
  - $x(t), x'(t) \to 0$ for all $(\xi_0, \xi_1) \in \mathbb{R}^2$ $\iff$ $y_1(t) = \int_0^t e^{-(t - s)} f(s)\,ds \to 0$ $\iff$ $f_\theta(t) = \int_{(t-\theta)^+}^t f(s)\,ds \to 0$ uniformly in $\theta \in [0, 1]$ $\iff$ $f_\theta(t) \to 0$ pointwise for every $\theta \in [0, 1]$.
  - For continuous $f$, $x(t), x'(t), x''(t) \to 0$ for all $(\xi_0, \xi_1) \in \mathbb{R}^2$ $\iff$ $f(t) \to 0$.
- **Boundedness and upper-limit trichotomies (Theorems 3, 10, and 11)**:
  - Uniform boundedness of $(x, x')$ is equivalent to boundedness of $y_1$ and uniform boundedness of $f_\theta$ on $[0, \infty) \times [0, 1]$.
  - For $\bar{X} = \limsup_{t \to \infty} |x(t)|$, $\bar{Y}_2 = \limsup_{t \to \infty} |y_2(t)|$, and $\bar{F} = \limsup_{t \to \infty} \sup_{(\theta_1, \theta_2) \in [0, 1]^2} |F_{(\theta_1, \theta_2)}(t)|$ in $[0, \infty]$, each of $\bar{Y}_2$ and $\bar{F}$ being $0$, in $(0, \infty)$, or $+\infty$ characterizes $\bar{X} = 0$, $\bar{X} \in (0, \infty)$, or $\bar{X} = +\infty$, respectively.
- **Baire-category uniformity upgrade and oscillatory forcing asymptotics (Theorems 12, Lemma 14, Proposition 15, and Section 1 Example)**:
  - Pointwise convergence of $F_\Theta(t) \to 0$ on $[0, 1]^2$ implies uniform convergence via the decomposition identity and the Baire Category Theorem.
  - For $f(t) = A(t) \sin(\int_0^t A(s)\,ds)$ with strictly positive, strictly increasing $A \in C^1([0, \infty))$ and $A(t) \to \infty$, we have $\limsup_{t \to \infty} |f(t)| = +\infty$, $x(t) \to 0$, $\limsup_{t \to \infty} |x'(t)| \in (0, \infty)$, and $\limsup_{t \to \infty} |x''(t)| = +\infty$, instantiated explicitly on $A(t) = 2 e^{2t}$ and $x(t) = e^{-t}\sin(e^{2t} - 1)$ for $a = 5, b = 6$.

## Section-to-Module Map

| Paper Section | Source Results | Lean Module (`Papers.arxiv_2603_25545.*`) |
|:--- |:--- |:--- |
| Sections 1–3 | Companion system, $\Phi(t)$, $k(t)$, $y_1, y_2, f_\theta, \delta f, F_{(\theta_1, \theta_2)}$, $\bar{X}, \bar{Y}_2, \bar{F}$, Theorem 5 | `Defs` (`Papers/arxiv_2603_25545/Defs.lean`) |
| Sections 2 & 4 | Eq. (11)–(12), Lemma 8, Eq. (15), Theorems 2, 3, and 4 | `FirstOrderEquiv` (`Papers/arxiv_2603_25545/FirstOrderEquiv.lean`) |
| Sections 3 & 4 | Theorems 6, 7, Eq. (17), and Theorem 9 | `SecondOrderReps` (`Papers/arxiv_2603_25545/SecondOrderReps.lean`) |
| Section 6 | Lemma 13 (Decomposition Identity) and Theorem 12 (Baire Category uniformity) | `UniformConvergence` (`Papers/arxiv_2603_25545/UniformConvergence.lean`) |
| Sections 1 & 5 | Theorem 1 (main 4-way equivalence) and Theorems 10–11 ($\bar{Y}_2$ and $\bar{F}$ trichotomies) | `MainCharacterisation` (`Papers/arxiv_2603_25545/MainCharacterisation.lean`) |
| Sections 1 & 7 | Lemma 14, Proposition 15, Section 1 explicit example, and non-vacuity witness | `OscillatoryForcing` (`Papers/arxiv_2603_25545/OscillatoryForcing.lean`) |
| All | Umbrella export module | `Papers/arxiv_2603_25545.lean` |
