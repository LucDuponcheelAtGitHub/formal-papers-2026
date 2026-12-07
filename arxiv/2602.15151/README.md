# Revisiting Transportation Problems Under Monge Costs with Applications to the Discrete Ordered Median Problem

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Stefan Nickel, Justo Puerto, Simon Ramoser, and Alberto Torrejon, *Revisiting transportation problems under Monge costs with applications to the Discrete Ordered Median Problem* (`arXiv:2602.15151v3`).

All mathematical definitions, algorithms, observations, propositions, lemmas, theorems, corollaries, benchmark objective weight families (`Table 1`), and the model-independent initialization lower bound in `arXiv:2602.15151v3` are formalized without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorems.

## Formalization Notes

The definitions, algorithms, propositions, lemmas, theorems, and corollaries of Stefan Nickel, Justo Puerto, Simon Ramoser, and Alberto Torrejon, *Revisiting transportation problems under Monge costs with applications to the Discrete Ordered Median Problem* (`arXiv:2602.15151v3`), are mathematically valid and formalized under standard Lean axioms. One minor proof-remark discrepancy in Section 2 is recorded below.

### 1. Observation 2.1 Bottom-Row Rightward-Move Remark (`main.tex:170`)

- **Source location**: `main.tex`, Section 2, line 170 (`arXiv:2602.15151v3`), inside the proof of Observation 2.1.
- **Source claim**: When characterizing the rightward transition `(iii)` from `(i, j - 1) ∈ 𝒜` to `(i, j) ∈ 𝒜` under the condition `∑_{k=1}^i s_k > ∑_{k=1}^{j-1} d_k` or `i = p`, the proof remarks:
  > *"Note that in the latter case, it holds $\sum_{k=1}^{i} s_k = \sum_{k=1}^{j-1} d_k$."*
  (Line 170 also writes *"total demand up to $j$"* in prose while displaying $\sum_{k=1}^{j-1} d_k$.)
- **Note**: In the bottom row `i = p`, balancedness gives `∑_{k=1}^p s_k = ∑_{k=1}^q d_k ≥ ∑_{k=1}^{j-1} d_k`. Whenever any subsequent demand `d_j, …, d_q` is strictly positive, the strict inequality `∑_{k=1}^p s_k > ∑_{k=1}^{j-1} d_k` holds simultaneously with `i = p`, so equality `∑_{k=1}^p s_k = ∑_{k=1}^{j-1} d_k` need not hold on a rightward move along the bottom row.
- **Lean formalization**:
  - `Papers.arxiv_2602_15151.mem_nwPath_iff_obs` (`Papers/arxiv_2602_15151/StaircasePath.lean`) proves Observation 2.1 unconditionally for all balanced nonnegative supplies and demands, because the statement itself uses the valid disjunction `(∑_{k=1}^i s_k > ∑_{k=1}^{j-1} d_k) ∨ (i = p)`.
  - `Papers.arxiv_2602_15151.obs_2_1_proof_remark_counterexample` (`Papers/arxiv_2602_15151/StaircasePath.lean`) constructs an explicit strictly positive balanced `2 × 3` counterexample (`s = ![1, 2]`, `d = ![1, 1, 1]`) in which `((1, 0), (1, 1))` is a bottom-row rightward transition (`i.val + 1 = 2`) with `TauCeti.prefixSum 2 s ≠ TauCeti.prefixSum 1 d`.
  - `Papers.arxiv_2602_15151.obs_2_1_proof_remark_repair` (`Papers/arxiv_2602_15151/StaircasePath.lean`) proves the adjusted formulation: equality `∑_{k=1}^p s_k = ∑_{k=1}^{j-1} d_k` holds in the bottom row `i = p` whenever the strict-inequality disjunct fails (`¬ TauCeti.prefixSum j.val d < TauCeti.prefixSum (i.val + 1) s`).
- **Downstream impact**: None. Every downstream result in Sections 2 and 3 (Proposition 2.2, Lemmas 2.3–2.4, Theorems 2.5–2.6, Corollary 2.7, Lemma 2.8, Lemma 3.2, Theorems 3.3–3.4, Lemmas 3.5–3.6, and Algorithm 4) holds without modification.

## Source & Attribution

- **Title**: *Revisiting transportation problems under Monge costs with applications to the Discrete Ordered Median Problem*
- **Author(s)**: Stefan Nickel, Justo Puerto, Simon Ramoser, Alberto Torrejon
- **Copyright**: Copyright © 2026 Stefan Nickel, Justo Puerto, Simon Ramoser, Alberto Torrejon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.15151 (`arXiv:2602.15151v3`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

### Supporting Reusable Library Modules (`PaperLib/`)

- `PaperLib/Optimization/LinearProgramming/Transportation.lean`: balanced transportation polytope `(TP)`, dual LP feasibility, weak LP duality, primal/dual optimality via complementary slackness, strong LP duality (`sInf`/`sSup` and finite attainment), total unimodularity integrality of basic/primal optima, and Monge cost matrices (`Matrix.IsMonge`) with bilinear `Antitone * Monotone` constructors.
- `PaperLib/Combinatorics/Enumerative/MonotoneMaps.lean`: subtype equivalence `OrderHom.equivSubtypeMonotone`, pointed-bottom finite-chain equivalences `OrderHom.pointedBotFinSuccEquiv`/`OrderHom.pointedBotFinEquiv`, pointed stars-and-bars cardinalities, and discrete Galois chain duality `OrderHom.pointedZeroFinEquiv : {f : Fin n →o Fin (g + 1) // f ⟨0, hn⟩ = 0} ≃ (Fin g →o Fin n)`.

### Paper Modules (`Papers/arxiv_2602_15151/`)

- `Papers/arxiv_2602_15151/DompDefs.lean`: Section 3 foundations — ordered median function (Definition 3.1), combinatorial `(DOMP)`, backward differences `vecDiff`, `p`-median polytope `X` (`pMedianPolytope`) and integer lattice `X_I` (`pMedianIntSet`), sorted cost levels `c_{(0)} < c_{(1)} < ⋯ < c_{(g)}`, client demand counts `costLevelDemand`, and equivalence of the staircase MILP `(DOMP_s)` with combinatorial DOMP (`sInf_dompS_eq_dompOptVal`, `exists_dompS_optimal`).
- `Papers/arxiv_2602_15151/MonotoneStaircase.lean`: Lemma 3.2 establishing validity of the compact monotone staircase model `(mDOMP_s)` for non-increasing weights `Antitone lam` (`sInf_mDompS_eq_dompOptVal`, `exists_mDompS_optimal_in_dompS`), Benders transportation subproblem strong duality, `staircaseBendersCut`, sharpness of `Antitone lam` (`exists_not_antitone_sInf_mDompS_lt_dompOptVal`), and a `2 × 2` witness.
- `Papers/arxiv_2602_15151/NorthwestCorner.lean`: Algorithm 1 (`NW_corner_rule`), cell/move/remaining-supply/demand invariants, prefix-sum step inequalities, primal feasibility in `Matrix.transportPolytope`, and integrality for integer marginals.
- `Papers/arxiv_2602_15151/StaircasePath.lean`: Observation 2.1 (`mem_nwPath_iff_obs`), staircase monotonicity, Proposition 2.2 (`nwPath_eq_nwPathCharSet`), and counterexample/repair for the Observation 2.1 bottom-row proof remark (`obs_2_1_proof_remark_counterexample`, `obs_2_1_proof_remark_repair`).
- `Papers/arxiv_2602_15151/StaircaseIndices.lean`: row-start `nwRowStart` (`j_i`) and column-end `nwColEnd` (`i_j`), Galois connection (`galoisConnection_nwRowStart_nwColEnd`), Corollary 2.7 prefix-sum extrema (`nwRowStart_eq_min_prefixSum`, `nwColEnd_eq_max_prefixSum`), and `OrderHom.pointedZeroFinEquiv` realization (`pointedZeroFinEquiv_nwRowStartOrderHom_eq`).
- `Papers/arxiv_2602_15151/DualRecursion.lean`: Algorithm 2 (`dualBackward`), Algorithm 3 (`dualForward`, `dualForwardWithInitU`, `dualForwardWithInitV`), Lemma 2.3 (`dualForward_eq_dualBackward_shift`), Lemma 2.4 (`dualForwardWithInitU_eq_shift`, `dualForwardWithInitV_eq_shift`), Monge primal/dual optimality (`isTransportPrimalOptimal_nwMatrix_of_isMonge`), compact closed-form dual formulas in Theorem 2.5 (`dualForward_fst_eq`, `dualForward_snd_eq`) and Theorem 2.6 (`dualForwardInitV_fst_eq`, `dualForwardInitV_snd_eq`, `dualForwardInitV_zero_eq_dualForward_shift`), and a `2 × 3` Monge witness.
- `Papers/arxiv_2602_15151/BendersFormulations.lean`: Section 3 dual potentials `(uB1, vB1)` and `(uB2, vB2)`, Benders cut rearrangements, Theorem 3.3 validity/attainment for `(mDOMP_{sB1})` (`transport_domp_formulation`), Theorem 3.4 validity/attainment for `(mDOMP_{sB2})` (`transport_domp_formulation_alternative`), and a joint `n = 3, p = 2` witness.
- `Papers/arxiv_2602_15151/BenchmarkWeights.lean`: Section 3.2 model-independent initialization lower bound (`initLowerBound`, `initLowerBound_le_dompCombObj`, `initLowerBound_le_dompOptVal`, `initLowerBound_le_dompSObj`), all ten Section 4.1 Table 1 non-increasing weight vectors `λ_1`–`λ_10` (`lamObnoxPMedian`, `lamObnoxPCenter`, `lamObnoxKCentrum`, `lamKMin`, `lamObnoxKRange`, `lamObnoxRange`, `lamReverse`, `lamNegReverse`, `lamSortedRandom`, `lamPMedian`), and strict-gap witnesses.
- `Papers/arxiv_2602_15151/CutEquivalence.lean`: Section 3.1 Lemma 3.5 (`lemma_num_constraints`, `(n + g - 1).choose (n - 1)` constraint count for both models) and Lemma 3.6 (`bendersConstraintEquiv`, `staircaseOfRowMap_eq_staircaseOfColMap`, equal dual potentials `uB1 = uB2` and `vB1 = vB2`, identical cut ranges `bendersCut_constraintSets_eq`, and identical feasible sets `mDompSB1Feasible_iff_mDompSB2Feasible`).
- `Papers/arxiv_2602_15151/CutSeparation.lean`: Section 3.2 Algorithm 4 (`sepRhsB1`, `sepRhsB2`, `sepShouldAddCut`), closed-form separation indices `(i)-(ii)` (`sepRowStart`, `sepColEnd`, `sepColEnd_val_add_one_eq_min`), cut-violation and exact (`ε = 0`) separation theorems (`cutSeparation_violated_B1`/`_B2`, `cutSeparation_exact_iff_B1`/`_B2`), initialization lower bounds (`initLowerBound_le_of_mDompSB1Feasible`/`_mDompSB2Feasible`), and a non-degenerate `n = 5, p = 2` witness with `lamObnoxKRange 5 2` and `ε = 0.01`.

## Formalization Context

- **Scope**: Sections 4.2–4.3 (reference models, empirical runtime/gap `Tables 2–7` and `Figures 1–7`) and Section 5 describe computational MILP benchmarks (Python/Gurobi runs) and future research rather than mathematical theorems; the mathematical benchmark weight definitions (`Table 1`), `ε = 0.01` tolerance, and non-degenerate witnesses are included in `BenchmarkWeights.lean` and `CutSeparation.lean`.
- **Formalization notes**: One minor proof-remark discrepancy in the proof of Observation 2.1 (`main.tex:170`) is documented in `## Formalization Notes` with counterexample `Papers.arxiv_2602_15151.obs_2_1_proof_remark_counterexample` and adjusted formulation `Papers.arxiv_2602_15151.obs_2_1_proof_remark_repair`. All lemmas, propositions, theorems, and corollaries of the paper hold as stated.
