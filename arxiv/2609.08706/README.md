# Minimal Asymptotic Bases of Order `h` with Prescribed Density (`arXiv:2609.08706`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of **Shi-Qiang Chen and Quan-Hui Yang**, *On a problem of Erdős and
Nathanson related to minimal asymptotic bases of order $h$* (`arXiv:2609.08706`), solving the
1988 Erdős–Nathanson problem: for every integer $h \ge 3$ and every real $\alpha \in (0, 1/h)$,
there exists a minimal asymptotic basis $A'$ of order $h$ having asymptotic density $d(A') = \alpha$.

## Formalization Notes

### 1. Missing Cofinality Hypothesis in Lemma 1 (`\label{lem1}`, Condition `(4)(a)`)

- **Source reference**: `Chenyang20260908.tex:122–169`
  (specifically branch `(4)(a)` at line `149`, `arXiv:2609.08706`).
- **Nature of discrepancy**: Repairable local statement omission in Lemma 1 (adding the missing
  cofinality condition restores Lemma 1 without affecting any downstream theorem of the paper).

### Literal source statement

In Lemma 1 (`\label{lem1}`, citing Erdős–Nathanson 1988, Theorem 1), condition `(4)` requires
that for every `b₁ ∈ B`, at least one of `(4)(a)` or `(4)(b)` occurs for infinitely many `w`.
In `Chenyang20260908.tex:149–154`, branch `(4)(a)` asks literally that there exist infinitely
many `w` for which:

> there are `b₂, ..., b_{h-1} ∈ B` and `c ∈ C` such that
> `w = b₁ + ... + b_{h-1} + c ∈ W \ hB` and `c' > δ w` for every `c' ∈ Ω(w) \ {c}`.

Because the quantifier `∃ c ∈ C` sits inside the infinitely-many-`w` quantifier without requiring
`c` itself to vary (or avoid arbitrary finite subsets `E ⊆ C`), a single element `b₁ ∈ B` can
satisfy `(4)(a)` for infinitely many `w` using the **same** fixed element `c ∈ C` infinitely
many times (by varying `b₂, ..., b_{h-1} ∈ B`). Once an earlier pruning step removes that `c` from
`C'`, every later `w` formed from that `c` becomes unavailable for certifying the essentiality
of `b₁` in `B ∪ C'`.

### Formal refutation (standard Lean axioms)

In [`Papers/arxiv_2609_08706/ErdosNathansonCounterexample.lean`](Papers/arxiv_2609_08706/ErdosNathansonCounterexample.lean),
theorem `Papers.arxiv_2609_08706.exists_counterexample_erdos_nathanson` proves under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that the literal statement
`ErdosNathansonHypotheses` is false for `h = 3`, `δ = 1 / 10`:

- `Papers.arxiv_2609_08706.erdosNathansonHypotheses_CE`
  ([`CounterexampleHypotheses.lean`](Papers/arxiv_2609_08706/CounterexampleHypotheses.lean)) establishes all hypotheses of
  literal Lemma 1 for the `4`-lacunary set `B_CE = Set.range b_CE` and disjoint set `C_CE`:
  `(B_CE ∪ C_CE).IsAsymptoticBasisOfOrder 3`, `disjointRepCount 3 B_CE C_CE → ∞`, condition `(3)`,
  and condition `(4)` (where each `b*_k ∈ B_CE` satisfies `(4)(a)` infinitely often using the
  single fixed element `c*_k ∈ C_CE` across stages `r > k`).
- For every subset `C' ⊆ C_CE` with `(C_CE \ C')(x) ≤ 2 B_CE(x)²` eventually:
  - if some `c*_j ∉ C'`, then `(B_CE ∪ C') \ {b*_j}` remains an asymptotic basis of order `3`
    (`case_not_cStar_in_C'`);
  - if all `c*_k ∈ C'`, then `(B_CE ∪ C') \ {85}` remains an asymptotic basis of order `3`
    (`case_all_cStar_in_C'`).
- Consequently no `C' ⊆ C_CE` with `(C_CE \ C')(x) ≤ 2 B_CE(x)²` makes `B_CE ∪ C'` a minimal
  asymptotic basis of order `3`.

### Adjusted formulation and impact on Theorem 1

Adding cofinality in `(4)(a)`—requiring that for every finite subset `E ⊆ C` and every threshold
`W₀`, there exists `w ≥ W₀` admitting `b₂, ..., b_{h-1} ∈ B` and `c ∈ C \ E` satisfying `(4)(a)`—
fully restores the Erdős–Nathanson pruning theorem:

- [`Papers/arxiv_2609_08706/ErdosNathansonPruning.lean`](Papers/arxiv_2609_08706/ErdosNathansonPruning.lean):
  `Papers.arxiv_2609_08706.erdos_nathanson_pruning` proves the full conclusion of Lemma 1 under
  `ErdosNathansonHypotheses h B C b δ` together with the explicit cofinality hypothesis
  `hcond4_cofinal`.
- [`Papers/arxiv_2609_08706/MainTheorem.lean`](Papers/arxiv_2609_08706/MainTheorem.lean):
  `Papers.arxiv_2609_08706.hcond4_cofinal_ASet` verifies that the explicit construction
  `ASet h θ α = BSet h θ ∪ CSet h θ α` satisfies this strengthened cofinal hypothesis (because
  in `Chenyang20260908.tex:406–435`, branch `(4)(a)` chooses `c ∈ C ∩ (2 b_t - b_u, 3 b_t - b_u)`
  with `b_t` arbitrarily large, forcing `c → ∞`), so `Papers.arxiv_2609_08706.theorem1` holds
  unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *On a problem of Erdős and Nathanson related to minimal asymptotic bases of order $h$*
- **Author(s)**: Shi-Qiang Chen, Quan-Hui Yang
- **Copyright**: Copyright © 2026 Shi-Qiang Chen, Quan-Hui Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.08706 (`arXiv:2609.08706v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` /
  `## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Scope

- **Axioms**: Every theorem in this formalization—including Weyl's 1916 equidistribution theorem
  (`tendsto_fract_count_Ico`), the repaired Erdős–Nathanson pruning lemma
  (`erdos_nathanson_pruning`), Theorem 1 (`theorem1`), and the Lemma 1 counterexample
  (`exists_counterexample_erdos_nathanson`)—is proved solely under **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external
  axiomatizations.
- **Formalization note Disclosed & Repaired**: As detailed in
  [Formalization Notes](#formalization-notes), the literal statement of Lemma 1 (`\label{lem1}`,
  `Chenyang20260908.tex:122–169`, condition `(4)(a)` at line `149`) omits the requirement that
  the witness `c ∈ C` in branch `(4)(a)` avoid any finite subset `E ⊆ C` (equivalently, vary
  cofinally). `Papers.arxiv_2609_08706.exists_counterexample_erdos_nathanson` constructs an
  explicit counterexample (`h = 3`, `δ = 1 / 10`) refuting literal `ErdosNathansonHypotheses`.
  `Papers.arxiv_2609_08706.erdos_nathanson_pruning` proves Lemma 1 under the repaired cofinal
  condition `hcond4_cofinal`, and `Papers.arxiv_2609_08706.hcond4_cofinal_ASet` verifies it for
  the paper's construction `ASet h θ α`, completing `Papers.arxiv_2609_08706.theorem1` in full.

## Canonical Shared Carriers Reused

- **Asymptotic bases & minimal bases**: `Set.IsAsymptoticBasisOfOrder`,
  `Set.IsMinAsymptoticBasisOfOrder`,
  `Set.IsMinAsymptoticBasisOfOrder.not_isAsymptoticBasisOfOrder_diff_singleton`, and
  `Set.mem_nsmul_iff_fin` from `PaperLib.Combinatorics.Additive.AsymptoticBasis.Basic`.
- **$B_k$-sequences**: `Set.IsAddSidonOfOrder` from
  `PaperLib.Combinatorics.Additive.HigherSidon` (supporting `IsBkSequence`).
- **Counting functions & asymptotic density**: `Dynamics.prefixCardIcc` and
  `ProbabilityTheory.HasAsymptoticDensity` from
  `PaperLib.Combinatorics.Additive.ProgressionDensity` and
  `PaperLib.NumberTheory.RomanoffSumset.Basic`.
- **Irrational-rotation equidistribution**: `AddCircle.tendstoUniformly_cesaro_add_left` from
  `PaperLib.Dynamics.Ergodic.UniqueErgodicity`.

## Module Map

- `Papers/arxiv_2609_08706.lean` — Root export importing all modules in the formalization.
- [`Papers/arxiv_2609_08706/Defs.lean`](Papers/arxiv_2609_08706/Defs.lean) — Core definitions: `prefixCount`,
  `IsBkSequence`, `IsRepTuple`, `IsDisjointRepFamily`, `disjointRepCount`, `uniqueCSummandSet`,
  `omegaSet`, and `ErdosNathansonHypotheses`.
- [`Papers/arxiv_2609_08706/WeylEquidistribution.lean`](Papers/arxiv_2609_08706/WeylEquidistribution.lean) — Proof of
  Weyl's equidistribution theorem (`\label{lem2}`: `tendsto_fract_count_Ico`,
  `infinite_fract_mem_Ioo`) and density `hasAsymptoticDensity_mul_fract_lt` of `C₀`.
- [`Papers/arxiv_2609_08706/LacunarySequence.lean`](Papers/arxiv_2609_08706/LacunarySequence.lean) — Exponential growth,
  `O(log x)` counting bound (`prefixCount_le_log_of_lacunary`), `$B_k$`-sequence property
  (`isBkSequence_of_lacunary`), and disjoint difference uniqueness (`unique_diff_of_lacunary`).
- [`Papers/arxiv_2609_08706/PruningHelpers.lean`](Papers/arxiv_2609_08706/PruningHelpers.lean) — Normalized lacunary
  counting bounds (`tendsto_prefixCount_B_pow_div_zero`), `|Ω(w)|` estimates
  (`atMostOne_omegaSet_of_ne`, `omegaSet_prefixCount_le`), and essentiality criteria.
- [`Papers/arxiv_2609_08706/ErdosNathansonPruning.lean`](Papers/arxiv_2609_08706/ErdosNathansonPruning.lean) —
  Inductive pruning construction and repaired Erdős–Nathanson pruning lemma
  (`erdos_nathanson_pruning`).
- [`Papers/arxiv_2609_08706/SequenceConstruction.lean`](Papers/arxiv_2609_08706/SequenceConstruction.lean) —
  Construction of `qSeq`, `bSeq`, `BSet`, `CSet`, and `ASet`, density `d(C) = d(A) = α`, and
  unbounded disjoint representations `tendsto_disjointRepCount`.
- [`Papers/arxiv_2609_08706/MainTheorem.lean`](Papers/arxiv_2609_08706/MainTheorem.lean) — Verification of `(1)`–`(4)`
  including cofinality (`erdosNathansonHypotheses_ASet`, `hcond4_cofinal_ASet`) and main proof
  of Theorem 1 (`theorem1`).
- Counterexample to literal Lemma 1 (`\label{lem1}`, condition `(4)(a)` without cofinality):
  - [`CounterexampleMod39.lean`](Papers/arxiv_2609_08706/CounterexampleMod39.lean) — Base modulus `39` arithmetic.
  - [`CounterexampleMod48001.lean`](Papers/arxiv_2609_08706/CounterexampleMod48001.lean) — Fixed modulus `48001`
    arithmetic.
  - [`CounterexampleModR.lean`](Papers/arxiv_2609_08706/CounterexampleModR.lean) — Parametric stage modulus `R = 48 S + 1`
    arithmetic.
  - [`CounterexampleCRT.lean`](Papers/arxiv_2609_08706/CounterexampleCRT.lean) — Iterated CRT solvers and lacunary list
    builders.
  - [`CounterexampleStages.lean`](Papers/arxiv_2609_08706/CounterexampleStages.lean) — Inductive stage sequence
    `stageState`, `stageEntry`, `stageBBlock`, and invariants `stageStateInv`.
  - [`CounterexampleStageSpec.lean`](Papers/arxiv_2609_08706/CounterexampleStageSpec.lean) — Full stage entry
    specifications `stageEntry_spec` and prefix stabilization.
  - [`CounterexampleStageProps.lean`](Papers/arxiv_2609_08706/CounterexampleStageProps.lean) — Sets `b_CE`, `B_CE`,
    `C_CE`, lacunarity, and modular classifications.
  - [`CounterexampleCounting.lean`](Papers/arxiv_2609_08706/CounterexampleCounting.lean) — Logarithmic upper bound and
    arithmetic-progression pigeonhole lemma `exists_good_c_pair_in_progression`.
  - [`CounterexampleHypotheses.lean`](Papers/arxiv_2609_08706/CounterexampleHypotheses.lean) — Proof of
    `erdosNathansonHypotheses_CE` showing all hypotheses of literal Lemma 1 hold for `h = 3`,
    `δ = 1 / 10`.
  - [`ErdosNathansonCounterexample.lean`](Papers/arxiv_2609_08706/ErdosNathansonCounterexample.lean) — Proof of
    `exists_counterexample_erdos_nathanson` refuting literal Lemma 1.

## Source Correspondence

| Source Reference (`Chenyang20260908.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1 (`lines 65–91`, `A(x)`, `d(A)`) | `prefixCount`, `hasAsymptoticDensity_iff_tendsto_prefixCount_div` |
| Section 1 (`lines 111–118`, `$B_k$`-sequences & `O(log x)`) | `IsBkSequence`, `isBkSequence_of_lacunary`, `prefixCount_le_log_of_lacunary` |
| Theorem 1 (`\label{thm1}`, `lines 106–109`, `334–448`) | `theorem1` |
| Lemma 1 (`\label{lem1}`, `lines 122–169`, repaired) | `erdos_nathanson_pruning`, `erdosNathansonHypotheses_ASet`, `hcond4_cofinal_ASet` |
| Lemma 1 (`\label{lem1}`, `line 149`, literal refutation) | `exists_counterexample_erdos_nathanson`, `erdosNathansonHypotheses_CE` |
| Lemma 2 (`\label{lem2}`, `lines 171–181`, Weyl 1916) | `tendsto_fract_count_Ico`, `infinite_fract_mem_Ioo` |
| `\eqref{eq1}`–`\eqref{eq3}` (`lines 216–242`) | `bSeq_lacunary`, `infinite_qSeq_fract_mem_Ioo`, `hasAsymptoticDensity_CSet`, `hasAsymptoticDensity_ASet` |
| `\eqref{eq4}`–`\eqref{eq7}` (`lines 250–333`) | `tendsto_disjointRepCount` |
| `\eqref{eq8}`–`\eqref{eq14}` (`lines 335–436`) | `mem_uniqueCSummandSet_of_mod_eq_sub_one`, `bSeq_sub_prev_gt`, `exists_c_in_CSet_Ioo`, `erdos_condition3`, `erdos_condition4_b0`, `erdos_condition4_b1_cofinal` |
