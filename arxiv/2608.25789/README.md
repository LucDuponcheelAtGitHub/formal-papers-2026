# Sequential Stability of the Value Function and the Solution Mapping in Berge's Maximum Theorem via Variational Convergence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of John Cotrina, Raúl Fierro, and Rubén López, *"Sequential Stability of
the Value Function and the Solution Mapping in Berge's Maximum Theorem via Variational Convergence"*
(`arXiv:2608.25789`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), without `sorry` or extra axioms.

## Formalization Notes

The notes below record mathematical discrepancies observed in the compiled LaTeX source
(`ArXiv.tex`) of John Cotrina, Raúl Fierro, and Rubén López, *"Sequential Stability of the Value
Function and the Solution Mapping in Berge's Maximum Theorem via Variational Convergence"*
(`arXiv:2608.25789`), together with machine-checked counterexamples and amended statements in
[`FeasibleMaps.lean`](Papers/arxiv_2608_25789/FeasibleMaps.lean).

### 1. Proposition 2.5(b) and (c)

- **Source location**: `ArXiv.tex`, Proposition 2.5, items `(b)` and `(c)`, lines
  494–519.
- **Note**:
  1. Item `(b)` states that if $\Psi_1 \subseteq g\text{-}\liminf_k \Psi_1^k$ and
     $\Psi_2 \subseteq c\text{-}\liminf_k \Psi_2^k$, then
     $(\Psi_2 \circ \Psi_1) \subseteq c\text{-}\liminf_k (\Psi_2^k \circ \Psi_1^k)$. In the proof,
     however, an arbitrary sequence $x^k \to x$ is given first, whereas the graphical inner limit
     hypothesis $\Psi_1 \subseteq g\text{-}\liminf_k \Psi_1^k$ produces *some* sequence
     $(x^k, y^k) \in \mathrm{gph}\,\Psi_1^k$ converging to $(x, y)$, rather than a sequence $y^k$
     for the *given* sequence $x^k \to x$. Consequently, the conclusion proved is only
     $(\Psi_2 \circ \Psi_1) \subseteq g\text{-}\liminf_k (\Psi_2^k \circ \Psi_1^k)$, and the
     stated $c\text{-}\liminf_k$ inclusion fails.
  2. Item `(c)` states that if $\Psi_1^k \xrightarrow{g} \Psi_1$ with $\{\Psi_1^k\}$ elb and
     $\Psi_2^k \xrightarrow{c} \Psi_2$, then
     $\Psi_2^k \circ \Psi_1^k \xrightarrow{c} \Psi_2 \circ \Psi_1$. Because it relies on `(b)`,
     only graphical convergence $\Psi_2^k \circ \Psi_1^k \xrightarrow{g} \Psi_2 \circ \Psi_1$ holds;
     continuous convergence fails when $\Psi_1^k \xrightarrow{g} \Psi_1$ is not continuous
     convergence.
- **Counterexample** (`Papers.arxiv_2608_25789.prop_l1_bc_counterexample` in
  [`FeasibleMaps.lean`](Papers/arxiv_2608_25789/FeasibleMaps.lean)):
  On $\mathbb{R}$, set $\Psi_1^k(x) = \Psi_1(x) = \{0, 1\}$ for $x = 0$ and $\{0\}$ for $x \ne 0$,
  and $\Psi_2^k(y) = \Psi_2(y) = \{y\}$. Since $\mathrm{gph}\,\Psi_1$ is closed in $\mathbb{R}^2$
  and $\Psi_1(\mathbb{R}) \subseteq [0, 1]$, we have $\Psi_1^k \xrightarrow{g} \Psi_1$ and
  $\{\Psi_1^k\}$ is elb; since $\Psi_2$ is continuous and single-valued,
  $\Psi_2^k \xrightarrow{c} \Psi_2$. Yet $1 \in (\Psi_2 \circ \Psi_1)(0) = \{0, 1\}$, while along
  $x^k = 1/(k+1) \to 0$ one has $(\Psi_2^k \circ \Psi_1^k)(x^k) = \{0\}$, so
  $1 \notin \liminf_k (\Psi_2^k \circ \Psi_1^k)(x^k)$ and
  $(\Psi_2 \circ \Psi_1) \not\subseteq c\text{-}\liminf_k (\Psi_2^k \circ \Psi_1^k)$.
- **Amended statements** (formalized in [`FeasibleMaps.lean`](Papers/arxiv_2608_25789/FeasibleMaps.lean)):
  - `prop_l1_b_repaired_g`: under $\Psi_1 \subseteq g\text{-}\liminf_k \Psi_1^k$ and
    $\Psi_2 \subseteq c\text{-}\liminf_k \Psi_2^k$,
    $(\Psi_2 \circ \Psi_1) \subseteq g\text{-}\liminf_k (\Psi_2^k \circ \Psi_1^k)$.
  - `prop_l1_b_repaired_c`: strengthening the first hypothesis to
    $\Psi_1 \subseteq c\text{-}\liminf_k \Psi_1^k$ yields
    $(\Psi_2 \circ \Psi_1) \subseteq c\text{-}\liminf_k (\Psi_2^k \circ \Psi_1^k)$.
  - `prop_l1_c_repaired_g`: under $\Psi_1^k \xrightarrow{g} \Psi_1$ (with $\{\Psi_1^k\}$ elb) and
    $\Psi_2^k \xrightarrow{c} \Psi_2$, the composition satisfies
    $\Psi_2^k \circ \Psi_1^k \xrightarrow{g} \Psi_2 \circ \Psi_1$.
  - `prop_l1_c_repaired_c`: strengthening to $\Psi_1^k \xrightarrow{c} \Psi_1$ (with
    $\{\Psi_1^k\}$ elb) and $\Psi_2^k \xrightarrow{c} \Psi_2$ yields
    $\Psi_2^k \circ \Psi_1^k \xrightarrow{c} \Psi_2 \circ \Psi_1$.

### 2. First assertion of Proposition 2.6(c)

- **Source location**: `ArXiv.tex`, Proposition 2.6, item `(c)`, lines 530–550.
- **Note**: The first sentence of item `(c)` states that if
  $\Phi_1^k \xrightarrow{g} \Phi_1$ and $\Phi_m^k \xrightarrow{c} \Phi_m$ for all
  $m \in \{2, \dots, M\}$, then $\Psi^k \xrightarrow{c} \Psi$ where
  $\Psi^k(x) = \prod_{m=1}^M \Phi_m^k(x)$ and $\Psi(x) = \prod_{m=1}^M \Phi_m(x)$. In item `(b)`,
  however, only $\Psi \subseteq g\text{-}\liminf_k \Psi^k$ (not $c\text{-}\liminf_k$) is
  established (moreover, the proof of `(b)` itself starts by writing "for all $x^k \to x$" and
  then chooses $(x^k, y_1^k) \in \mathrm{gph}\,\Phi_1^k \to (x, y_1)$ from graphical convergence,
  which matches $g\text{-}\liminf_k$ rather than an arbitrary $x^k \to x$). Thus the hypotheses
  yield graphical convergence $\Psi^k \xrightarrow{g} \Psi$, whereas continuous convergence
  $\Psi^k \xrightarrow{c} \Psi$ need not hold. (The second sentence of `(c)`, assuming
  $\Phi_m^k \xrightarrow{c} \Phi_m$ for all $m \in \{1, \dots, M\}$, holds as stated.)
- **Counterexample** (`Papers.arxiv_2608_25789.prop_l2_c_counterexample` in
  [`FeasibleMaps.lean`](Papers/arxiv_2608_25789/FeasibleMaps.lean)):
  Take $M = 2$ on $\mathbb{R}$ with $\Phi_0^k(x) = \Phi_0(x) = \{0, 1\}$ for $x = 0$ and $\{0\}$ for
  $x \ne 0$, and $\Phi_1^k(x) = \Phi_1(x) = \{0\}$. Then $\Phi_0^k \xrightarrow{g} \Phi_0$ and
  $\Phi_1^k \xrightarrow{c} \Phi_1$, yet $(1, 0) \in \Psi(0) = \{0, 1\} \times \{0\}$ while along
  $x^k = 1/(k+1) \to 0$ we have $\Psi^k(x^k) = \{(0, 0)\}$, so
  $(1, 0) \notin \liminf_k \Psi^k(x^k)$ and $\Psi^k$ does not continuously converge to $\Psi$.
- **Amended statements** (formalized in [`FeasibleMaps.lean`](Papers/arxiv_2608_25789/FeasibleMaps.lean)):
  - `prop_l2_c_repaired_g`: under $\Phi_0^k \xrightarrow{g} \Phi_0$ and
    $\Phi_m^k \xrightarrow{c} \Phi_m$ for $m \ge 1$, $\Psi^k \xrightarrow{g} \Psi$.
  - `prop_l2_c_repaired_c`: under $\Phi_m^k \xrightarrow{c} \Phi_m$ for all $m$,
    $\Psi^k \xrightarrow{c} \Psi$.

## Source & Attribution

- **Title**: *Sequential Stability of the Value Function and the Solution Mapping in Berge's Maximum Theorem via Variational Convergence*
- **Author(s)**: John Cotrina, Raúl Fierro, Rubén López
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2608.25789 (`arXiv:2608.25789v1`); arXiv math.OC (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers Sections 2–4 of the preprint, including:

- Extended-real domains, hypographs, epigraphs, Painlevé–Kuratowski set convergence, eventual
  boundedness (`eub`, `elb`, `selb`), and Proposition 2.1.
- Hypo-limits, epi-limits, continuous convergence, Proposition 2.3 (extending the setting
  from finite-dimensional spaces to general metric/first-countable topological spaces, with
  `ProperSpace` used where compactness of closed bounded sets is needed), and equivalence bridges
  to `TauCeti.gammaLiminf`, `TauCeti.gammaLimsup`, and `TauCeti.TendstoGamma`.
- Interval, constant, and inequality feasible mappings (Proposition 2.4), multifunction
  composition (Proposition 2.5 — counterexamples and amended versions under graphical/continuous
  convergence, plus image convergence), Cartesian products (Proposition 2.6 — counterexample to
  the first claim of `(c)` and repaired graphical/continuous versions, plus set-product
  convergence), and Propositions 2.7–2.8.
- Stability results for parametric optimization (Propositions 3.1–3.2, Theorem 3.1, Corollary 3.1,
  Theorem 3.2, Corollary 3.2) and all Section 3 counterexamples and sharpness remarks
  (Examples 3.1–3.2, Remarks 3.1–3.4, and the Figure 1–6 tent-map witness).
- Applications to generalized Nash equilibrium problems (Section 4.1: equation `(9)`, Theorem 4.1,
  Corollary 4.1, and equivalence bridges to `GameTheory.IsNashEquilibriumOn`) and finite-horizon
  discrete-time discounted dynamic programming models (Section 4.2: Proposition 4.1,
  Theorems 4.2–4.3), plus concrete non-degenerate witnesses.

Two assertions in Section 2 (`Proposition 2.5(b)-(c)` and the first claim of `Proposition 2.6(c)`)
fail in the stated generality and are documented in `## Formalization Notes` alongside machine-checked
counterexamples and amended theorems.

## Module Structure

| Module | Contents |
|---|---|
| [`Papers.arxiv_2608_25789.VariationalDefs`](Papers/arxiv_2608_25789/VariationalDefs.lean) | Section 2 set convergence, boundedness (`IsEub`/`IsElb`/`IsSelb`), `prop_p2`, graphical/continuous multifunction limits |
| [`Papers.arxiv_2608_25789.FunctionLimits`](Papers/arxiv_2608_25789/FunctionLimits.lean) | Section 2 hypo/epi-limits, `TendstoHypo`/`TendstoEpi`/`TendstoCont`, `TauCeti.TendstoGamma` bridge, `prop_c_convergence_subseq` |
| [`Papers.arxiv_2608_25789.FeasibleMaps`](Papers/arxiv_2608_25789/FeasibleMaps.lean) | Section 2–3 interval/constant/inequality maps (`prop_ex_feas_mappings_*`), composition (`prop_l1_*`), products (`prop_l2_*`), Propositions 2.7–2.8 (`prop_elb_cont`, `prop_elb_cont1`) |
| [`Papers.arxiv_2608_25789.MainStability`](Papers/arxiv_2608_25789/MainStability.lean) | Section 3 Propositions 3.1–3.2 (`prop_main0_*`, `prop_main1`), Theorems 3.1–3.2 (`theorem_MT0_*`, `theorem_MT1_*`), `TendstoContMap.isIsc`, Corollaries 3.1–3.2 (`cor_berge_variant`, `cor_stability_c_g`) |
| [`Papers.arxiv_2608_25789.ExamplesAndRemarks`](Papers/arxiv_2608_25789/ExamplesAndRemarks.lean) | Section 3 Examples 3.1–3.2, Remarks 3.1–3.4, and Figures 1–6 sharpness witnesses |
| [`Papers.arxiv_2608_25789.GeneralizedNash`](Papers/arxiv_2608_25789/GeneralizedNash.lean) | Section 4.1 GNEP/NEP setup, `GameTheory.IsNashEquilibriumOn` bridges, equation `(9)` (`gnepSet_eq_iInter_graph`), Theorem 4.1 (`theorem_GNEP1_a`/`_b`), Corollary 4.1 (`cor_nep`), Euclidean witnesses |
| [`Papers.arxiv_2608_25789.DynamicProgramming`](Papers/arxiv_2608_25789/DynamicProgramming.lean) | Section 4.2 finite-horizon DP setup, Proposition 4.1 (`prop_phi_gamma_*`), Theorems 4.2–4.3 (`theorem_d1_*`, `theorem_dd_*`), 2-period witness |
| [`Papers.arxiv_2608_25789`](Papers/arxiv_2608_25789/) | Umbrella module re-exporting all paper modules |
