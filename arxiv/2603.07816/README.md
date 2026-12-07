# Formalization of *Infinite Words with very Low Factor Complexity: an introduction to Combinatorics on Words* (`arXiv:2603.07816`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the statement discrepancies identified in the compiled LaTeX source `Valpo_Lecture.tex` (`arXiv:2603.07816`, Mélodie Andrieu, *Infinite Words with very Low Factor Complexity: an introduction to Combinatorics on Words*). Every item is paired with compiling counterexamples on genuine carriers in [`Errata.lean`](Papers/arxiv_2603_07816/Errata.lean) and repaired formalizations in the corresponding module.

### 1. Chapter 1, Section 3.4, Example `ex:def_fibo` (lines 618–622): Displayed Fibonacci Prefixes

- **Source statement**: Defines $u_n := s_1 \circ s_2 \circ \cdots \circ s_n(1)$ for the alternating directive sequence $(s_n)_n = \sigma_1, \sigma_2, \sigma_1, \sigma_2, \ldots$ and prints:
  - $u_4 = u_5 = 12112$ (length $5$),
  - $u_5 = u_6 = 1211212112112$ (length $13$),
  - $u_7 = u_8 = 1211212112112121121211211212112112$ (length $34$).
- **Note**: For $n \ge 4$, the images of the first letter $1$ (`dirComp altDirSeq n 0`) actually have $u_4 = u_5 = 12112121$ of length $8$, $u_6 = u_7$ of length $21$, and $u_8 = u_9$ of length $55$. Apart from the repeated label $u_5$, the displayed words of lengths $5$, $13$, and $34$ are instead the images $s_1 \circ \cdots \circ s_n(2)$ (`dirComp altDirSeq n 1` for $n = 4, 6, 8$).
- **Formalization & Counterexample**: [`SturmianStandard.lean`](Papers/arxiv_2603_07816/SturmianStandard.lean) establishes convergence of `dirComp altDirSeq n 0` (and `1`) to `fiboWord` (`standardSturmian_altDirSeq_eq_fiboWord`). [`Errata.lean`](Papers/arxiv_2603_07816/Errata.lean) proves `erratum_ex_def_fibo_dirComp_four` and `erratum_ex_def_fibo_printed_words` verifying the exact lists and lengths of `dirComp altDirSeq n 0` versus `dirComp altDirSeq n 1`.

### 2. Chapter 1, Section 3.5, Exercise `exo:all_rotations_are_sturmian` (line 1083): Missing $\alpha \in (0, 1)$ Hypothesis

- **Source statement**: Assumes only $\alpha \in \mathbb{R} \setminus \mathbb{Q}$ when asking to prove that $y \in [0, 1) \mapsto w_{\mathrm{rotation}}(y, \alpha)$ is injective and that $2 \cdot w_0$ is Sturmian but not a rotation word of angle $\alpha$ (whereas Remark `rk:sturmian_neq_rotation` at line 943 and Exercise `exo:sturmian_rotation` at line 1058 restrict $\alpha$ to $[0, 1) \setminus \mathbb{Q}$ / $[0, 1] \setminus \mathbb{Q}$).
- **Note**: Under the Coding of Rotations definition (`w_rotation(y, α)[n] = 1` iff $\{y + n\alpha\} \in [0, 1 - \alpha)$ and `2` otherwise), any irrational $\alpha > 1$ yields $1 - \alpha < 0$, making `w_rotation(y, α) = 2^\omega` for every $y \in [0, 1)$, and any irrational $\alpha < 0$ yields $1 - \alpha > 1$, making `w_rotation(y, α) = 1^\omega` for every $y \in [0, 1)$. Neither constant word is Sturmian, and $y \mapsto w_{\mathrm{rotation}}(y, \alpha)$ fails to be injective on $[0, 1)$.
- **Formalization & Counterexample**: [`SturmianRotation.lean`](Papers/arxiv_2603_07816/SturmianRotation.lean) formalizes the exercise under the intended hypothesis $\alpha \in (0, 1)$ and `Irrational α` (`wRotation_injective_on_Ico`, `cons_one_standardSturmian_not_wRotation`). [`Errata.lean`](Papers/arxiv_2603_07816/Errata.lean) proves `erratum_all_rotations_sqrt_two` ($\alpha = \sqrt{2}$), `erratum_all_rotations_neg_inv_sqrt_two` ($\alpha = -1/\sqrt{2}$), `erratum_all_rotations_not_inj_on_Ico`, and `erratum_all_rotations_repaired_inv_sqrt_two` ($\alpha = 1/\sqrt{2} \in (0, 1)$).

### 3. Chapter 2, Section 2, Minimal Non-Eventually-Periodic $d$-ary Complexity (line 1196): Sign Typo in $n - d - 1$

- **Source statement**: The existential part of the theorem at line 1196 prints: "there exists a non eventually-periodic $d$-ary word $w$ such that $p_w(n) = n - d - 1$ for all $n \in \mathbb{N}_{>0}$."
- **Note**: As confirmed by the theorem's own introduction (line 1193), its lower bound $p_w(n) \ge n + d - 1$ (line 1196), and its proof (lines 1199–1202), $n - d - 1$ is a sign typo for $n + d - 1$. For $d \ge 2$, any $d$-ary word has $p_w(1) = d \ne 1 - d - 1 = -d$, and any non-eventually-periodic $d$-ary word satisfies $p_w(n) \ge n + d - 1 > n - d - 1$ for all $n \ge 1$.
- **Formalization & Counterexample**: [`QuasiSturmian.lean`](Papers/arxiv_2603_07816/QuasiSturmian.lean) formalizes the corrected theorem `exists_non_eventuallyPeriodic_dAry_complexity` with $p_w(n) = n + d - 1$. [`Errata.lean`](Papers/arxiv_2603_07816/Errata.lean) proves `erratum_dary_minimal_complexity_sign_typo` and `erratum_dary_minimal_complexity_witness_ne`.

### 4. Chapter 3, Section 3, Theorem of Andrieu and Cassaigne (`sect:comparison_proof_tijdeman`, line 1825): Field $K = \mathbb{Q}$ vs. $K = \mathbb{R}$ for Frequency Vectors

- **Source statement**: States for $K \in \{\mathbb{Q}, \mathbb{R}\}$ that:
  1. $\ker_K(M^t) = \mathrm{Span}((1, \dots, 1)^t)$,
  2. $\dim \ker_K(M) = p_w(n+1) - p_w(n) + 1$,
  3. any limit $(f_v)_{v \in \mathcal{L}_{n+1}(w)}$ of empirical factor frequencies satisfies $(f_v)_{v \in \mathcal{L}_{n+1}(w)} \in \ker_K(M)$.
- **Note**: Parts (1) and (2) hold over both $\mathbb{Q}$ and $\mathbb{R}$ (indeed over any field), whereas $(f_v)$ is real-valued and need not have rational entries. In particular, for the Fibonacci word `fiboWord` at $n = 0$ ($n + 1 = 1$), the exact factor frequency $f_{[0]} = 1/\varphi$ is irrational, so $(f_v)$ belongs to $\ker_{\mathbb{R}}(M)$ rather than $\mathbb{Q}^{\mathcal{L}_1(w)}$ or $\ker_{\mathbb{Q}}(M)$.
- **Formalization & Counterexample**: [`RauzyFlowMatrix.lean`](Papers/arxiv_2603_07816/RauzyFlowMatrix.lean) proves parts (1)–(2) over any field `K` and part (3) in $\ker_{\mathbb{R}}(M)$ (`andrieu_cassaigne_flowMatrix_theorem`). [`Errata.lean`](Papers/arxiv_2603_07816/Errata.lean) proves `erratum_flowMatrix_rat_kernel_fiboWord` and `erratum_flowMatrix_rat_kernel_fiboWord_not_mem_ker_rat`.

## Source & Attribution

- **Title**: *Infinite Words with very Low Factor Complexity: an introduction to Combinatorics on Words*
- **Author(s)**: Mélodie Andrieu
- **Copyright**: Copyright © 2026 Mélodie Andrieu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.07816 (`arXiv:2603.07816v1`; `Valpo_Lecture.tex`, arXiv math.CO, March 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Overview

This directory contains a complete Lean 4 (`v4.36.0`) formalization of the mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, examples, and exercises in all three chapters of `Valpo_Lecture.tex` (`arXiv:2603.07816`), all enclosed within `namespace Papers.arxiv_2603_07816`.

- **Open problems & source notes**: Expository open problems mentioned as motivation in the lecture notes (such as Borel's 1950 normality conjecture for algebraic irrationals in Chapter 1, Section 1; Hermite's 1850 question on cubic/algebraic continued fractions in Chapter 1, Section 3.2; and the open problem of characterizing all Tijdeman-minimal $d$-ary words for $d \ge 3$ in Chapter 2, Section 5) are not claims proved in the source text and remain open context. Four minor statement discrepancies identified in the compiled LaTeX source are documented with repairs and compiling counterexamples in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2603_07816/Errata.lean).

## Module Map

| Module | Chapter / Section (`Valpo_Lecture.tex`) | Main Formalized Content |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2603_07816/Defs.lean) | Chapters 1–3 | Shared factor-complexity, Sturmian, $d$-ary, frequency, irrationality-degree, substitution, renormalization, rotation-word, Rauzy digraph, flow-matrix, and extension-graph definitions |
| [`MorseHedlund.lean`](Papers/arxiv_2603_07816/MorseHedlund.lean) | Ch. 1 §§1–2, §3.1 | Complexity examples (`1^\omega`, `(12)^\omega`, `(1233)^\omega`, Champernowne word `w_C` and first `02`), Morse–Hedlund theorem (`MH38`), `rk:MH38`, Exercise L300, `prop:basics`, unique left-special factors |
| [`ContinuedFractions.lean`](Papers/arxiv_2603_07816/ContinuedFractions.lean) | Ch. 1 §3.2 | Positive continued fractions, rational termination, best approximations, bijection $\mathbb{R}_{>0} \setminus \mathbb{Q} \simeq \mathbb{N} \times (\mathbb{N}_{\ge 1})^\mathbb{N}$, Lagrange's theorem (`prop:reminder_CF`), $17/6$ and $\varphi$ |
| [`SturmianRenorm.lean`](Papers/arxiv_2603_07816/SturmianRenorm.lean) | Ch. 1 §3.3 | Type $1/2$ dichotomy, desubstitution (`exo:resubstitute` (2) & shift failure), stability (`th:stability_sturmian`), run-lengths, uniform recurrence (`exo_UR`) |
| [`SturmianFrequencies.lean`](Papers/arxiv_2603_07816/SturmianFrequencies.lean) | Ch. 1 §3.3 | Connection to continued fractions and rational independence (`th:connection_CF`), `exo:not_one_half`, Fibonacci derivations & frequencies (`1/φ`, `1 - 1/φ`) |
| [`SturmianStandard.lean`](Papers/arxiv_2603_07816/SturmianStandard.lean) | Ch. 1 §3.4 | Directive compositions `dirComp`, standard Sturmian construction (`th:standard_sturmian`), `ex:def_fibo` (`fiboWord`), `exo:resubstitute` (1), Fibonacci concatenation sequence |
| [`SturmianSubshift.lean`](Papers/arxiv_2603_07816/SturmianSubshift.lean) | Ch. 1 §3.4–3.5 | `IsStandardSturmian`, subshift characterization (`exo:subshif`), irrational frequency-ratio parametrization, exponential prefix growth, left-special prefix characterization (`exo:sturmian_rotation` (3)) |
| [`SturmianRotation.lean`](Papers/arxiv_2603_07816/SturmianRotation.lean) | Ch. 1 §3.5 | Rotation word frequencies, Sturmianness, standardness of `w_rotation(α, α)` (`exo:sturmian_rotation`), injectivity & non-rotation Sturmian words (`exo:all_rotations_are_sturmian`, `rk:sturmian_neq_rotation`), combinatorial & dynamical mirror invariance (Exercise L926) |
| [`SturmianDynamics.lean`](Papers/arxiv_2603_07816/SturmianDynamics.lean) | Ch. 1 §3.5 | Reflected square billiard `wBilliard`, line cutting `wLine`, torus Poincaré flow `wFlow`, oblique projection, `th:sturmian_dynamics`, minimality–irrationality equivalences (`rk:minimal_equiv_irratinality`) |
| [`QuasiSturmian.lean`](Papers/arxiv_2603_07816/QuasiSturmian.lean) | Ch. 2 §§2–3 | Absolute minimal complexity (`th:absolute_minimum`), minimal non-eventually-periodic complexity `n + d - 1` (amended Theorem L1195), disguised Sturmian words (`exo:disguised_sturmian_word`), `prop:MH_equiv_RI` |
| [`FerencziMauduit.lean`](Papers/arxiv_2603_07816/FerencziMauduit.lean) | Ch. 2 §2 | Ferenczi–Mauduit partition/substitution, uniform recurrence transfer, backward complexity proof `p_w(n) = n + d - 1` |
| [`FerencziMauduitTheorem.lean`](Papers/arxiv_2603_07816/FerencziMauduitTheorem.lean) | Ch. 2 §§2–3 | Full Ferenczi–Mauduit characterization (`th:quasi_Sturmians`) and frequency irrationality dimension `= 2` (Exercise L1291–1293, Fact 4) |
| [`RauzyFlowMatrix.lean`](Papers/arxiv_2603_07816/RauzyFlowMatrix.lean) | Ch. 3 §§1, 3 | Rauzy digraphs (`ex:Rauzy_graph`), semi/strong/uniform recurrence, extension & flow matrices (`ex:flow_matrix`), kernel dimensions, Kirchhoff law (`lemma:eigenvector`, `lemma:kerM`), `lemma:linear_algebra`, repaired Andrieu–Cassaigne theorem |
| [`Tijdeman.lean`](Papers/arxiv_2603_07816/Tijdeman.lean) | Ch. 2 §§4–7, Ch. 3 §2 | Rational-subspace bound (`lemma:dimQ`), original (`th:Tij_optimal`) and strengthened (`th:Tij_ameliore`) Tijdeman lower bounds, `th:Tijdeman` lower bound, `prop:tijdeman_recurrent`, Remark L1438 |
| [`TijdemanDBonacci.lean`](Papers/arxiv_2603_07816/TijdemanDBonacci.lean) | Ch. 2 §4 | $d$-bonacci substitution `dbonacciSubst`, `dbonacciWord`, $d$-ary property, exact factor complexity `(d - 1)n + 1` |
| [`TijdemanPisot.lean`](Papers/arxiv_2603_07816/TijdemanPisot.lean) | Ch. 2 §4 | Rouché-based Perron/Pisot root analysis and $\mathbb{Q}$-irreducibility of $X^d - \sum_{k < d} X^k$ (Brauer's theorem) |
| [`TijdemanTightness.lean`](Papers/arxiv_2603_07816/TijdemanTightness.lean) | Ch. 2 §4 | Exact $d$-bonacci frequencies `λ^{-(j + 1)}`, rational independence, tightness and full `tijdeman_theorem` (`th:Tijdeman`) for all `d ≥ 1` |
| [`TijdemanIrratGap.lean`](Papers/arxiv_2603_07816/TijdemanIrratGap.lean) | Ch. 2 §7 | Binary and Fibonacci-substituted ternary words separating minimal and maximal irrationality degrees (`δ_w < Δ_w`, Exercise `exo:delta_neq_Delta`) |
| [`SturmianRauzy.lean`](Papers/arxiv_2603_07816/SturmianRauzy.lean) | Ch. 3 §1 | Rauzy-digraph neighbor/degree equivalences, explicit length-4 Rauzy graph of `fiboWord`, general Sturmian Rauzy-graph shape (Exercise L1566–1570) |
| [`Dendric.lean`](Papers/arxiv_2603_07816/Dendric.lean) | Ch. 2 §5, Ch. 3 §4 | Extension-graph trees (`ex:extension_graphs`, Exercises L1924/L1931/L1966, `prop:charac_dendric`), split Rauzy graph `G'`, `lemma:connectedness_Gprime`, `lemma:three_lemmas_adapted`, `th:dendric`, Corollary L1362 |
| [`Errata.lean`](Papers/arxiv_2603_07816/Errata.lean) | Ch. 1–3 | Compiling genuine-carrier counterexamples for the four compiled source discrepancies |
| [`../arxiv-2603.07816.lean`](Papers/arxiv_2603_07816/) | Root | Root module re-exporting all 21 formalization modules |

## Canonical Upstream Foundations Reused

The formalization builds directly upon canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, including:
- `PaperLib.Combinatorics.Words.InfiniteWord`, `BlockSubstitution`, `FibonacciWord`, and `Normal` for one-sided and bi-infinite languages, complexities, factor frequencies, uniform recurrence, and the Fibonacci word;
- `PaperLib.Combinatorics.Digraph.Connectivity` and `Mathlib.Combinatorics.SimpleGraph.Acyclic` for Rauzy digraphs and extension-graph trees;
- `PaperLib.Algebra.ContinuedFractions.*`, `PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.*`, and `TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic` for continued fractions, best approximations, and Lagrange's theorem;
- `PaperLib.Dynamics.SymbolicDynamics.{Sturmian,SturmianFactor,Subshift,UniqueErgodicity}`, `PaperLib.Dynamics.Torus.KroneckerClosure`, and `PaperLib.NumberTheory.Equidistribution.Polynomial` for symbolic Sturmian subshifts, Kronecker density on `UnitAddTorus`, and Weyl equidistribution;
- `TauCeti.Analysis.Complex.Conformal.Rouche` (`TauCeti.rouche_add`) for complex root localization in Brauer's irreducibility proof of the $d$-bonacci polynomial.
