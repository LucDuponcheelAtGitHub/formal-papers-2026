# On Csányi's and Arias' Functional for Ground States Energy of Multi-Particle Fermion Systems: Asymptotics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Heinz Siedentop, *"On Csanyi's and Arias' Functional for Ground States Energy of Multi-Particle Fermion Systems: Asymptotics"* (`arXiv:2603.15301v1`, `ca.tex`).

## Formalization Notes

The notes below record source discrepancies found during formalization of Heinz Siedentop, *"On Csanyi's and Arias' Functional for Ground States Energy of Multi-Particle Fermion Systems: Asymptotics"* (`arXiv:2603.15301v1`, `ca.tex`).

### 1. Repeated Argument in the Printed Fefferman–de la Llave Identity (Equation (8), `ca.tex:189`)

- **Compiled source statement (`ca.tex:187-190`)**:
  $$\frac{1}{|\mathbf{x} - \mathbf{y}|} = \frac{1}{\pi} \int_0^\infty \frac{\mathrm{d}r}{r^5} \int_{\mathbb{R}^3} \mathrm{d}\mathbf{z}\; B_{r,\mathbf{z}}(\mathbf{x})\, B_{r,\mathbf{z}}(\mathbf{x}).$$
  (Note also that the immediately following prose at `ca.tex:191` refers to $B_{r,\mathbf{z}}$ as "the unit ball centered around $\mathbf{z}$", which is immediately clarified by Equation (9) on `ca.tex:192-198` defining $B_{r,\mathbf{z}}(\mathbf{x}) = 1$ for $|\mathbf{x} - \mathbf{z}| < r$ and $0$ for $|\mathbf{x} - \mathbf{z}| \ge r$.)
- **Note**:
  The second factor on `ca.tex:189` is printed as $B_{r,\mathbf{z}}(\mathbf{x})$ rather than $B_{r,\mathbf{z}}(\mathbf{y})$, whereas the original Fefferman–de la Llave identity (Rev. Mat. Iberoam. **2** (1986), p. 124) and the proof of Theorem 1 (`ca.tex:224-243`) require the mixed product $B_{r,\mathbf{z}}(\mathbf{x}) B_{r,\mathbf{z}}(\mathbf{y})$. With the repeated argument $B_{r,\mathbf{z}}(\mathbf{x}) B_{r,\mathbf{z}}(\mathbf{x})$, the inner spatial integral equals the ball volume $\frac{4}{3}\pi r^3$ for every $r > 0$ independently of $\mathbf{x}$ and $\mathbf{y}$, so the radial integrand $\frac{4}{3} r^{-2}$ fails to be integrable on $(0, \infty)$ and the extended-real integral diverges to $+\infty$ for all $\mathbf{x}, \mathbf{y} \in \mathbb{R}^3$.
- **Machine-checked counterexample and repair (`Papers/arxiv_2603_15301/Asymptotics.lean`)**:
  Under standard Lean axioms alone, `Papers.arxiv_2603_15301.errata_feffermanDeLaLlave_repeated_arg_diverges` evaluates both formulations at the distinct points $\mathbf{x} = 0$ and $\mathbf{y} = (1, 0, 0) \in \mathbb{R}^3$ (where $\|\mathbf{x} - \mathbf{y}\|^{-1} = 1$) and proves:
  1. The extended-real integral with the repeated factor $B_{r,\mathbf{z}}(\mathbf{x}) B_{r,\mathbf{z}}(\mathbf{x})$ equals $\infty \ne 1$ (via `LiebThirring.lintegral_ballIndicator_self_eq_top`).
  2. The radial Bochner integrand $r \mapsto r^{-5} \int_{\mathbb{R}^3} B_{r,\mathbf{z}}(\mathbf{x})^2\, d\mathbf{z}$ is not integrable on $(0, \infty)$, so its totalized Bochner integral equals $0 \ne 1$.
  3. With the intended mixed factor $B_{r,\mathbf{z}}(\mathbf{x}) B_{r,\mathbf{z}}(\mathbf{y})$, both the Bochner and extended-real Fefferman–de la Llave integrals equal $1 = \|\mathbf{x} - \mathbf{y}\|^{-1}$ (via `LiebThirring.feffermanDeLaLlave_zero_single` and `LiebThirring.feffermanDeLaLlave_ennreal`).

## Source & Attribution

- **Title**: *On Csanyi's and Arias' Functional for Ground States Energy of Multi-Particle Fermion Systems: Asymptotics*
- **Author(s)**: Heinz Siedentop
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2603.15301 (`arXiv:2603.15301v1`); arXiv math-ph (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All definitions and theorems in `Papers/arxiv_2603_15301/Defs.lean`, `Papers/arxiv_2603_15301/Sandwich.lean`, and `Papers/arxiv_2603_15301/Witness.lean`—as well as `csanyiAriasGroundStateEnergy_sub_hartreeFockGroundStateEnergy_isLittleO`, the vacuum base cases, the $O(Z^3)$ growth bound, and the Fefferman–de la Llave discrepancy disproof in `Papers/arxiv_2603_15301/Asymptotics.lean`—depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In particular, `LiebThirring.siedentop_muller_sub_hartreeFock_isLittleO` (Siedentop 2009, 2014; Equation (21)) is proved unconditionally in `PaperLib` under standard Lean axioms.

The quantum-comparison and third-order asymptotic corollaries in `Papers/arxiv_2603_15301/Asymptotics.lean` (`atomicGroundStateEnergy_sub_csanyiAriasGroundStateEnergy_isLittleO`, `csanyiAriasGroundStateEnergy_asymptotics`, and `csanyiArias_main_asymptotic_formula`, Equation (18)) additionally rely on one published external megatheorem declared in `PaperLib.Analysis.LiebThirring.AtomicAsymptotics`:

- `PaperLib.LiebThirring.feffermanSeco_atomic_thirdOrder_bounds` (Fefferman–Seco 1989–1994, Bach 1993), from which `PaperLib` derives the two cited corollaries (`ca.tex:271-285`):
  - `LiebThirring.feffermanSeco_atomicGroundState_asymptotics` (Fefferman–Seco 1989–1994; Equation (19)):
    $$E_{\mathrm{Q}}(2, Z) = e_{\mathrm{TF}} Z^{7/3} + \frac{1}{2} Z^2 - c_{\mathrm{S}} Z^{5/3} + o(Z^{5/3}).$$
  - `LiebThirring.bach_atomicGroundState_sub_hartreeFock_isLittleO` (Bach 1993; Equation (20)):
    $$E_{\mathrm{Q}}(q, Z) - E_{\mathrm{HF}}(q, Z) = o(Z^{5/3}).$$

## Formalization Scope

- **Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`)**:
  All definitions and theorems in `Papers/arxiv_2603_15301/Defs.lean`, `Papers/arxiv_2603_15301/Sandwich.lean`, and `Papers/arxiv_2603_15301/Witness.lean`—including the scalar lemma (Lemma 1, Equation (6)), the Fefferman–de la Llave ball-localized exchange inequality (Equation (12)), both the atomic and general `(T, V)` sandwich bounds $\mathcal{E}^{\mathrm{M}}(\gamma) \le \mathcal{E}^{\mathrm{CA}}(\gamma) \le \mathcal{E}^{\mathrm{HF}}(\gamma)$ (Theorem 1, Equation (11)), uniform semiboundedness on $\mathfrak{Q}_N$, ground state energy sandwiching $E_{\mathrm{M}}(q, Z) \le E_{\mathrm{CA}}(q, Z) \le E_{\mathrm{HF}}(q, Z)$, the vacuum base case $E_{\mathrm{CA}}(q, 0) = 0$, and the joint non-vacuity and strict separation witness (`exists_admissible_csanyiAriasEnergy_lt_hartreeFockEnergy`)—are proved strictly under standard Lean axioms. Likewise, `csanyiAriasGroundStateEnergy_sub_hartreeFockGroundStateEnergy_isLittleO` ($E_{\mathrm{CA}}(q, Z) - E_{\mathrm{HF}}(q, Z) = o(Z^{5/3})$), the vacuum difference identities, the $O(Z^3)$ growth bound (`csanyiAriasGroundStateEnergy_sub_hartreeFockGroundStateEnergy_isBigO_cube`), and the formalization notes counterexample (`errata_feffermanDeLaLlave_repeated_arg_diverges`) in `Papers/arxiv_2603_15301/Asymptotics.lean` use only standard Lean axioms.
- **Large-$Z$ asymptotic corollaries (Equation (18))**:
  In `Papers/arxiv_2603_15301/Asymptotics.lean`, the quantum comparison and large-$Z$ third-order expansions are deduced from Theorem 1 (`csanyiAriasGroundStateEnergy_sandwich`) together with the unconditionally proved Siedentop Müller–Hartree–Fock theorem (`LiebThirring.siedentop_muller_sub_hartreeFock_isLittleO`) and the published Fefferman–Seco–Bach megatheorem `PaperLib.LiebThirring.feffermanSeco_atomic_thirdOrder_bounds` listed under `## Axioms` above.
- **Historical background prose and formalization notes**:
  Descriptive remarks in the introduction (`ca.tex:138-161`) referencing prior literature (such as the two-electron lower bound discussion for the Müller functional and the numerical benchmark table of Jara-Cortés et al.) are non-theorem commentary. See `## Formalization Notes` for the typographical discrepancy in Equation (8) (`ca.tex:189`).

## Module Map

| Module | Contents | Source (`ca.tex`) |
|:--- |:--- |:--- |
| [`Papers/arxiv_2603_15301/Defs.lean`](Papers/arxiv_2603_15301/Defs.lean) | `csanyiAriasEnergy`, `csanyiAriasGroundStateEnergy`, general `(T, V)` functionals and atomic specializations | Equations (1), (2), (3), (17) |
| [`Papers/arxiv_2603_15301/Sandwich.lean`](Papers/arxiv_2603_15301/Sandwich.lean) | `scalar_ca_ineq`, `exchangeEnergy_add_posSqrt_comp_one_sub_le`, `csanyiAriasEnergy_sandwich`, `generalCsanyiAriasEnergy_sandwich`, `csanyiAriasGroundStateEnergy_sandwich`, `csanyiAriasGroundStateEnergy_zero` | Lemma 1 (Equation (6)), Theorem 1 (Equation (11)), Equation (12) |
| [`Papers/arxiv_2603_15301/Witness.lean`](Papers/arxiv_2603_15301/Witness.lean) | `exists_admissible_csanyiAriasEnergy_lt_hartreeFockEnergy` (joint non-vacuity and strict separation witness in $\mathfrak{Q}_1$) | Theorem 1 |
| [`Papers/arxiv_2603_15301/Asymptotics.lean`](Papers/arxiv_2603_15301/Asymptotics.lean) | `atomicGroundStateEnergy_sub_csanyiAriasGroundStateEnergy_isLittleO`, `csanyiAriasGroundStateEnergy_sub_hartreeFockGroundStateEnergy_isLittleO`, `csanyiAriasGroundStateEnergy_asymptotics`, `csanyiArias_main_asymptotic_formula`, $Z = 0$ and $O(Z^3)$ bounds, and `errata_feffermanDeLaLlave_repeated_arg_diverges` | Equations (8), (18) |

All formalizations sit on the shared canonical carriers in `PaperLib.Analysis.LiebThirring` (`SpinDensityMatrix`, `CoulombBallIdentity`, `CoulombExchange`, `HartreeFockMuller`, `ThomasFermiHydrogen`, `AtomicHamiltonian`, and `AtomicAsymptotics`).
