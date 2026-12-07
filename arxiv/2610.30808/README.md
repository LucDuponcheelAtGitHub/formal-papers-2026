# Global Convergence of Detailed Balanced Mass Action Systems (`arXiv:2610.30808v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Haoran Lv, Chengjin Ni, Manqin Wang, and Shenli He, *Global Convergence of Detailed Balanced Mass Action Systems* (`arXiv:2610.30808v1`), strictly inside `namespace Papers.arxiv_2610_30808` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

There are no source discrepancies or mathematical divergences between the Lean 4 formalization and the source paper (`arXiv:2610.30808v1`). All numbered definitions, lemmas, propositions, theorems, corollaries, remarks, and explicit examples in `main.tex` (Sections 1–3 and 5.1–5.2) are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with two minor, strictly generalizing conventions:

- In Lemma 3.2 (`cut_flux_dominance`), the hypothesis `(Q)` is stated with the non-strict inequality `δ * totalRate N κ ≤ κ e` rather than the strict inequality `δ * κ_tot < κ e`.
- Theorem 1.1 / Theorem 3.21 (`db_unique_equilibrium_attracts`) and Corollary 3.23 (`equilibrium_strict_global_min_on_class`, `equilibrium_lyapunov_stable_on_class`, `equilibrium_globally_asymptotically_stable_on_class`) are proved uniformly for all `d : ℕ`, directly incorporating the `d = 0` case noted in Remark 3.22(2).

## Source & Attribution

- **Title**: *Global Convergence of Detailed Balanced Mass Action Systems*
- **Author(s)**: Haoran Lv, Chengjin Ni, Manqin Wang, Shenli He
- **Copyright**: Copyright © 2026 Haoran Lv, Chengjin Ni, Manqin Wang, Shenli He (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.30808 (`arXiv:2610.30808v1`); arXiv cs.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All mathematical definitions, lemmas, propositions, theorems, corollaries, and exact examples in `main.tex` (Sections 1–3 and 5.1–5.2, including Theorem 1.1, Definition 2.1, Definition 2.2, Lemma 2.3, Remark 2.4, Theorem 3.1, Lemmas 3.2–3.4, Proposition 3.5, Proposition 3.6, Lemmas 3.7–3.14, Corollary 3.15, Lemmas 3.16–3.20, Theorem 3.21, Remark 3.22, Corollary 3.23, Section 5.1 with the five rational initial conditions of Figure 1, and Example 5.1) are proved from Mathlib under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- Figure 1 (`image1.png`) is a numerical ODE solver plot illustrating the five trajectories of Section 5.1; numerical LSODA integration plots are outside the theorem scope, while the exact three-species network, conservation law, equilibrium convergence, and rational coordinates of the five initial conditions in Figure 1 are proved formally in [`Examples.lean`](Papers/arxiv_2610_30808/Examples.lean).

## Module Map

- [`../arxiv_2610_30808.lean`](Papers/arxiv_2610_30808/): top-level umbrella re-exporting all seven submodules.
- [`Defs.lean`](Papers/arxiv_2610_30808/Defs.lean): finite chemical reaction networks [`CRN`](Papers/arxiv_2610_30808/Defs.lean), mass-action vector field [`rateField`](Papers/arxiv_2610_30808/Defs.lean), stoichiometric subspace [`stoichSpan`](Papers/arxiv_2610_30808/Defs.lean), global/finite-interval solutions [`SolvesForward`](Papers/arxiv_2610_30808/Defs.lean) and [`SolvesOnIcc`](Papers/arxiv_2610_30808/Defs.lean), reversibility [`IsReversible`](Papers/arxiv_2610_30808/Defs.lean), weak reversibility [`IsWeaklyReversible`](Papers/arxiv_2610_30808/Defs.lean), detailed balance [`IsDetailedBalanced`](Papers/arxiv_2610_30808/Defs.lean), Wegscheider criterion [`wegscheider_iff_exists_detailedBalanced`](Papers/arxiv_2610_30808/Defs.lean), logarithmic map [`hPow`](Papers/arxiv_2610_30808/Defs.lean), and coordinate boxes [`boxH`](Papers/arxiv_2610_30808/Defs.lean) (Section 2).
- [`NetworkEstimates.lean`](Papers/arxiv_2610_30808/NetworkEstimates.lean): cut-flux dominance (Lemma 3.2), monomial exponent-gap ordering (Lemma 3.3), and sign tolerance (Lemma 3.4) (Section 3.1.3).
- [`AffineCover.lean`](Papers/arxiv_2610_30808/AffineCover.lean): inductive affine label families and active-label approximation along converging exponent sequences (Section 3.1.7, Lemma 3.12).
- [`AffineApproximation.lean`](Papers/arxiv_2610_30808/AffineApproximation.lean): compactness passage from sequential active-label bounds to uniform affine approximation (Section 3.1.4, Proposition 3.5; Section 3.1.7, Corollary 3.13).
- [`BarrierConfinement.lean`](Papers/arxiv_2610_30808/BarrierConfinement.lean): barrier data (Proposition 3.6), plateau geometry (Lemma 3.7), feasible directions (Lemma 3.8), finite-minimum monotonicity (Lemma 3.9), interval confinement (Lemma 3.10), Picard–Lindelöf global existence (Lemma 3.11), logarithmic confinement for weakly reversible systems (Theorem 3.1), stoichiometric compatibility invariance (Lemma 3.14), and common compact containers (Corollary 3.15) (Sections 3.1.5, 3.1.6, 3.1.8).
- [`HornJacksonConvergence.lean`](Papers/arxiv_2610_30808/HornJacksonConvergence.lean): Horn–Jackson entropy [`hornJacksonEntropy`](Papers/arxiv_2610_30808/HornJacksonConvergence.lean), entropy dissipation [`entropyDissipation`](Papers/arxiv_2610_30808/HornJacksonConvergence.lean), dissipation identity (Lemmas 3.16–3.17), exponential parameterization of positive equilibria (Lemma 3.18), uniqueness within compatibility classes (Lemma 3.19), bounded-speed cluster-point descent (Lemma 3.20), global convergence for all `d : ℕ` [`db_unique_equilibrium_attracts`](Papers/arxiv_2610_30808/HornJacksonConvergence.lean) (Theorem 1.1 / Theorem 3.21 / Remark 3.22), and strict global minimality, Lyapunov stability, and global asymptotic stability within the compatibility class (Corollary 3.23) (Sections 3.2–3.3).
- [`Examples.lean`](Papers/arxiv_2610_30808/Examples.lean): Section 5.1 network `A + B ⇌ C`, `2A ⇌ B` (detailed balance for all positive rates, explicit rate values, `S^⊥`, `x_A + 2 x_B + 3 x_C` conservation, convergence to `(1/2, 1/2, 1/2)` from the five Figure 1 rational initial states) and Example 5.1 (`2A ⇌ A + B` logistic ODE, boundary and positive equilibria, and `D → 0` as `a → 0⁺`) (Sections 5.1–5.2).
