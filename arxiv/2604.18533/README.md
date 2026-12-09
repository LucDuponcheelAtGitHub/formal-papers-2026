# Hamiltonian Dynamics from Pure Dissipation (`arXiv:2604.18533`)

> This formalization is of a specific arXiv version of the paper — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Hamiltonian dynamics from pure dissipation** by Zhong-Xia Shang and
Daniel Stilck França (`arXiv:2604.18533`). All definitions, theorems, propositions, lemmas,
constructive variants, implications, counterexamples, and joint non-vacuity witnesses are proved
unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Hamiltonian dynamics from pure dissipation*
- **Author(s)**: Zhong-Xia Shang, Daniel Stilck França
- **Copyright**: Copyright © 2026 Zhong-Xia Shang, Daniel Stilck França (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.18533 (`arXiv:2604.18533`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2604_18533/Defs.lean`: finite-dimensional GKSL Lindbladian generators
  (`hamiltonianSuperop`, `dissipator`, `pureDissipativeLindbladian`, `gkslLindbladian`,
  `IsLindbladian`, `IsPurelyDissipativeLindbladian`), unitary channels (`unitaryChannel`),
  ancilla stabilization (`stabilize`), and the Watrous diamond norm (`diamondNorm`), built on
  canonical `Mathlib`, `TauCeti`, and `CslibFrontier` carriers (`Matrix.traceNorm`,
  `Cslib.Quantum.pureState`, `Matrix.Norms.L2Operator`).
- `Papers/arxiv_2604_18533/Contraction.lean`: Duhamel formula (`duhamel_exp_sub`), CPTP trace-norm
  contractivity of GKSL semigroups (`traceNorm_exp_gkslLindbladian_le`, via
  `Cslib.Quantum.traceNorm_kraus_le`), diamond-norm contractivity
  (`diamondNorm_exp_lindbladian_le_one`), and **Lemma 1** (`lemma_daml`).
- `Papers/arxiv_2604_18533/UpperBound.lean`: **Theorem 1** (`theorem_1`), general single-jump
  exact `F = I - δ A` (`theorem_1_general_jump`) and general `F = I - δ A + O(δ²)`
  (`theorem_1_general_jump_order_two`), unitary-jump (`theorem_1_unitary_jump`), multi-jump
  (`theorem_1_multi_jump`), and general-Lindbladian (`corollary_general_lindbladian`)
  constructions, plus Zeno-adjacent freezing (`implication_zeno_freezing`,
  `implication_zeno_freezing_bound`), Lindblad gauge invariance (`implication_gauge_invariance`,
  `implication_gauge_invariance_pure_dissipation`), and the counterexample for the omitted
  leading `H` term in `main.tex:204` (`implication_gauge_invariance_literal_counterexample`).
- `Papers/arxiv_2604_18533/Rigidity.lean`: **Proposition 1** (`prop_rigidity_generator`),
  uniqueness up to $O(\delta^2)$ (`prop_rigidity_uniqueness`), exact impossibility
  (`no_exact_purely_dissipative_hamiltonian`), **Proposition 2** (`prop_rigidity_jumps`), and the
  compiling counterexample for literal equality in the first-order jump constraint
  (`prop_rigidity_jump_constraint_counterexample`).
- `Papers/arxiv_2604_18533/LowerBound.lean`: Bloch-sphere geometric lower bound **Theorem 3**
  (`theorem_uniform_qubit_lb`) and **Theorem 2** (`theorem_2`), built on `TauCeti.pauli`,
  `TauCeti.crossProductMatrix`, `Matrix.det_exp`, and `Mathlib` spectral singular-value bounds.
- `Papers/arxiv_2604_18533/Witnesses.lean`: compiling counterexample for literal `δ = ε / t`
  (`theorem_1_literal_delta_counterexample`) and joint non-vacuity witnesses
  (`theorem_1_nonvacuous`, `theorem_1_general_jump_order_two_nonvacuous`, `theorem_2_nonvacuous`,
  `prop_rigidity_nonvacuous`).

## Formalized Results

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2604_18533.*`) |
| :--- | :--- |
| Exact impossibility (Eq. (2) `eqvi`, `main.tex:63-66`) | `no_exact_purely_dissipative_hamiltonian`, `pureDissipativeLindbladian_eq_zero_iff` |
| Theorem 1 (`the1`, `main.tex:86-91`) | `theorem_1`, `theorem_1_pointwise` |
| General single-jump with $O(\delta^2)$ remainder (Eq. (6) `gen1`, `main.tex:94-97`) | `theorem_1_general_jump_order_two`, `theorem_1_general_jump` |
| Unitary-jump variant (`main.tex:98`) | `theorem_1_unitary_jump` |
| Multi-jump local variant (`main.tex:100-103`, `290-302`) | `theorem_1_multi_jump` |
| Proposition 1 (`mainprop:rigidity`, `main.tex:107-132`) | `prop_rigidity_generator` |
| General Lindbladian via pure dissipation (`main.tex:136-140`, `304-317`) | `corollary_general_lindbladian` |
| Theorem 2 (`the2`, `main.tex:144-159`) | `theorem_2` |
| Implication 2: Zeno-adjacent freezing (`main.tex:191-195`) | `implication_zeno_freezing`, `implication_zeno_freezing_bound` |
| Implication 4: Lindblad gauge invariance (`main.tex:201-206`) | `implication_gauge_invariance`, `implication_gauge_invariance_pure_dissipation` |
| Lemma 1 (`daml`, `main.tex:253-270`) | `lemma_daml` |
| Appendix A general single-jump construction (`main.tex:226-288`) | `theorem_1_general_jump`, `general_jump_error_le` |
| Theorem 3 (`thm:uniform_qubit_lb`, `main.tex:342-560`) | `theorem_uniform_qubit_lb` (Steps 1–5: `pureDissipativeLindbladian_pauli_eq`, `eucNorm_blochOmega_sq_le`, `l2OpNorm_exp_blochB_sub_rotZ_le`, `neg_trace_blochS_le_of_uniform`, `pathLength_ge_of_uniform`, `eucNorm_blochOmega_ge_of_uniform`) |
| Proposition 2 (`prop:rigidity`, `main.tex:564-788`) | `prop_rigidity_generator`, `prop_rigidity_uniqueness`, `prop_rigidity_jumps` |

## Formalization Notes

1. **First-order jump constraint holds up to an additive real scalar shift**
   (Proposition 2, Eq. (85) `eq:rigidity_first_order_jump_constraint`, `main.tex:606-612`,
   `arXiv:2604.18533`): The source displays literal matrix equality
   $\sum_j (c_j G_j^\dagger - c_j^* G_j)/(2i) = H$ (and similarly for the gauge-reduced sum
   $\sum_{c_j \ne 0} \gamma_j (A_j - A_j^\dagger)/(2i) = H$, Eq. (86) `main.tex:614-621`).
   Because the first-order expansion of $\mathcal{L}_{D,\delta}$ fixes only the commutator
   superoperator $\mathcal{L}_H(\rho) = -i[H, \rho]$, the matrix equality holds up to an additive
   real scalar multiple of the identity, $H + \mu I$ ($\mu \in \mathbb{R}$). In Lean,
   `Papers.arxiv_2604_18533.prop_rigidity_jump_constraint_counterexample` proves that the
   traceless Hermitian qubit Hamiltonian $H = \sigma_z$ with the smooth single-jump family
   $F_\delta = I - i\delta(\sigma_z + I)$ ($c = 1$, $G = -i(\sigma_z + I)$) satisfies all
   hypotheses of Proposition 2 while yielding $(c G^\dagger - c^* G)/(2i) = \sigma_z + I \ne \sigma_z$.
   `Papers.arxiv_2604_18533.prop_rigidity_jumps` proves the sharp statement with `= H + (μ : ℂ) • 1`
   together with exact equality of Hamiltonian superoperators
   `hamiltonianSuperop (∑ j, ...) = hamiltonianSuperop H`.

2. **Step-size scaling in Theorem 1 prose, general-Lindbladian time bound, and $O(\delta^2)$ remainder**
   (Theorem 1, `main.tex:86-91`; Eq. (6) `gen1`, `main.tex:94-97`; general-Lindbladian corollary,
   `main.tex:136-140`, `arXiv:2604.18533`): The main-text statement of Theorem 1 writes "setting
   $\delta = \epsilon / t$" alongside the evolution-time bound $T = O(\|H\|_\infty^2 t^2 \epsilon^{-1})$,
   whereas Appendix A (`main.tex:277`) explicitly selects $\delta \le \epsilon / (t \|\mathcal{D}_A\|_\diamond)$,
   which for $A = i H$ gives $\delta = \epsilon / (2 \|H\|_\infty^2 t)$ and
   $T = t / \delta = 2 \|H\|_\infty^2 t^2 / \epsilon$. For literal $\delta = \epsilon / t$ when
   $\|H\|_\infty$ is large ($H = 10 \sigma_z$, $t = 1$, $\epsilon = 1 / 100$), no evolution time
   $T \ge 0$ achieves uniform diamond-distance error $\le \epsilon$, as proved in
   `Papers.arxiv_2604_18533.theorem_1_literal_delta_counterexample`. The sharp norm-scaled
   construction is proved in `Papers.arxiv_2604_18533.theorem_1` (and Appendix A's
   `Papers.arxiv_2604_18533.theorem_1_general_jump` for exact $F = I - \delta A$). For general
   $F(\delta) = I - \delta A + R(\delta)$ with $\|R(\delta)\|_\infty \le C \delta^2$ on $[0, \delta_0)$
   (`main.tex:94-97`), `Papers.arxiv_2604_18533.theorem_1_general_jump_order_two` proves uniform
   approximation within $\epsilon$ in time
   $T \le \max\bigl(2t/\delta_0,\; t(\|A\|_\infty + C + 1),\; (2\|A\|_\infty^2 + 8C) t^2 / \epsilon\bigr)$,
   scaling as $O_{A,C}(t^2 / \epsilon)$ as $\epsilon \to 0^+$ (and $O(\|A\|_\infty^2 t^2 / \epsilon)$
   when $C = O(\|A\|_\infty^2)$, e.g. $F = e^{-i \delta H}$ in `theorem_1_unitary_jump`).
   In the general-Lindbladian corollary (`main.tex:136-140`,
   `Papers.arxiv_2604_18533.corollary_general_lindbladian`), when $H = 0$ the target Lindbladian
   is already purely dissipative and runs for time $T = t$ ($\delta = 1$), so the uniform total-time
   bound is stated sharply as $T \le \max(t, 2 \|H\|_\infty^2 t^2 / \epsilon)$ (with $0 < \delta \le 1$,
   and $T = 2 \|H\|_\infty^2 t^2 / \epsilon$ whenever $H \ne 0$ and $\epsilon \le 2 \|H\|_\infty^2 t$).

3. **Missing leading $H$ term in Lindblad gauge invariance**
   (Implication 4, `main.tex:201-206`, `arXiv:2604.18533`): The display at `main.tex:204` writes
   $H' = -\frac{i}{2} \sum_i (c_i^* F_i' - c_i F_i'^\dagger)$, omitting the initial Hamiltonian $H$
   (which vanishes in the $H = 0$ special case immediately following at `main.tex:206`). For general
   $H$, invariance of the GKSL generator requires $H' = H - \frac{i}{2}\sum_i (c_i^* F_i' - c_i F_i'^\dagger)$.
   `Papers.arxiv_2604_18533.implication_gauge_invariance_literal_counterexample` proves that literal
   `main.tex:204` fails for $H = \mathrm{diag}(1, -1)$, $F = 0$, $U = I$, $c = 0$, whereas
   `Papers.arxiv_2604_18533.implication_gauge_invariance` proves exact invariance with the leading $H$
   term restored (and `Papers.arxiv_2604_18533.implication_gauge_invariance_pure_dissipation`
   verifies the $H = 0$ specialization of `main.tex:206`).

## Joint Non-Vacuity Witnesses

- `Papers.arxiv_2604_18533.theorem_1_nonvacuous`: inhabits `theorem_1` on the non-scalar qubit
  Hamiltonian $H = \frac{1}{2}\sigma_z$ ($t = 1$, $\epsilon = 1 / 200$).
- `Papers.arxiv_2604_18533.theorem_1_general_jump_order_two_nonvacuous`: inhabits
  `theorem_1_general_jump_order_two` on $H = \frac{1}{2}\sigma_z$, $A = i H$, and
  $F(\delta) = I - i\delta H + \delta^2 \sigma_z$ ($C = 1$, $\delta_0 = 1$, $t = 1$, $\epsilon = 1 / 200$).
- `Papers.arxiv_2604_18533.theorem_2_nonvacuous`: simultaneously inhabits `theorem_1`,
  `theorem_uniform_qubit_lb`, and `theorem_2` on $H = \frac{1}{2}\sigma_z$ ($t = 1$,
  $\epsilon = 1 / 200$, $m = 1$, $C = 2$), certifying matching bounds $25 / 192 \le T \le 100$.
- `Papers.arxiv_2604_18533.prop_rigidity_nonvacuous`: inhabits `prop_rigidity_generator` and
  `prop_rigidity_jumps` on $H = \sigma_z$ with $F_\delta = I - i \delta \sigma_z$.
