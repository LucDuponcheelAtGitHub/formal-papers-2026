# Generalized Zeckendorf Expansions of the 2nd Order

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Sungkon Chang's paper *"Generalized Zeckendorf
expansions of the 2nd order"* (`arXiv:2609.06795`, `v1`). All definitions, lemmas, propositions,
theorems, corollaries, worked examples, and Appendix Table 1 classifications in the compiled LaTeX
source (`Zec-Expansions-2nd-Order-6-arXiv.tex`) are formalized in
`namespace Papers.arxiv_2609_06795` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

During the Lean 4 formalization of Sungkon Chang, *"Generalized Zeckendorf expansions of the 2nd
order"* (`Zec-Expansions-2nd-Order-6-arXiv.tex`, `arXiv:2609.06795`,
`v1`), five minor, locally repairable boundary or indexing discrepancies were identified. None of
these affect the paper's main asymptotic conclusions once adjusted at the boundary; all five are
repaired in `namespace Papers.arxiv_2609_06795` alongside explicit counterexample theorems
witnessing the literal statements under standard Lean axioms.

---

### 1. Boundary Value `(G₁, G₂) = (1, g + 1)` in `thm:g-golden` (`Zec-Expansions-2nd-Order-6-arXiv.tex:388–395`)

- **Compiled statement (`Zec-Expansions-2nd-Order-6-arXiv.tex:391`)**: For `G ∈ H` satisfying the
  `g`-golden ratio recurrence (`h = 1`), *"if `G₁ = 1` and `G₂ > g`, then `G` has the unique
  expansion property, and `p = r < 1` as described in Theorem `thm:main-1`."*
- **Observation**: When `(G₁, G₂) = (1, g + 1)`, the sequence `G` belongs to `H` (`1 ≠ g + 1` and
  `gcd(1, g + 1) = 1` for every `g ≥ 1`) and coincides with the fundamental sequence `H`. Thus `G`
  does have the unique expansion property and `p = r`, but
  `r = ((g + 1) α + 1) / (G₂ α + 1) = 1`, not `< 1`. Indeed, the remark immediately following the
  theorem (`Zec-Expansions-2nd-Order-6-arXiv.tex:398–403`) notes separately that `G = H` with
  `#R(X) = X` when `(G₁, G₂) = (1, g + 1)` and derives `p < 1` for `G₂ ≥ g + 2`.
- **Formalization**:
  - Amended statement: `Papers.arxiv_2609_06795.main_theorem_3` (`GoldenRatio.lean`) proves
    `HasUniqueExpansion g 1 G ∧ p = r ∧ r ≤ 1 ∧ (r < 1 ↔ g + 2 ≤ G 1)` whenever `G 0 = 1` and
    `g < G 1`.
  - Counterexample witness: `Papers.arxiv_2609_06795.thm_g_golden_r_lt_one_counterexample`
    (`GoldenRatio.lean`) proves that for every `0 < g`, `G = HSeq g 1` satisfies
    `InHClass g 1 G`, `G 0 = 1`, `g < G 1`, `HasUniqueExpansion g 1 G`, `p = 1`, and `r = 1`.

---

### 2. Equality Case `g = h` in `lem:ell-bounds` Part (1) (`Zec-Expansions-2nd-Order-6-arXiv.tex:1033–1051`)

- **Compiled statement (`Zec-Expansions-2nd-Order-6-arXiv.tex:1050`)**: Under `g ≥ h`, Part (1)
  writes `ℓ < g (G₂ + G₁) / (g G₂ + h G₁) < g / h`.
- **Observation**: When `g = h`, the quotient `ℓ₀ = g (G₂ + G₁) / (g G₂ + h G₁)` equals `1 = g / h`
  identically (`G₁, G₂ > 0`), so the second inequality is `≤` rather than `<` (with strict
  inequality `ℓ₀ < g / h` iff `h < g`). Because `ℓ` is a non-negative integer and `ℓ < ℓ₀` holds
  strictly (`m > 0`), the integer bound `ℓ < g / h` (hence `ℓ = 0` when `g = h`) remains valid.
- **Formalization**:
  - Amended statement: `Papers.arxiv_2609_06795.ell_bounds` (`TransitionGraph.lean`) proves
    `(ℓ : ℝ) < ellZero g h G ∧ ellZero g h G ≤ (g : ℝ) / (h : ℝ) ∧ (ℓ : ℝ) < (g : ℝ) / (h : ℝ)`
    for all `h ≤ g` (together with `ellZero g h G < (g : ℝ) / (h : ℝ)` when `h < g`).
  - Counterexample witness: `Papers.arxiv_2609_06795.ell_bounds_equal_gh_counterexample`
    (`ExpansionDensity.lean`) exhibits `(g, h) = (1, 1)`, `G = recSeq 1 1 2 1 ∈ HClass 1 1`, and
    colliding expansions `ε = [1, 0, 1] < [0, 1, 0, 1] = δ` in `E 1 1` (both evaluating to `5`)
    for which `ellZero 1 1 G = 1 = g / h`.

---

### 3. Zero-Tuple Contribution in `eq:R(X)` (`Zec-Expansions-2nd-Order-6-arXiv.tex:1788–1790`)

- **Compiled statement (`Zec-Expansions-2nd-Order-6-arXiv.tex:1788–1789`, cf. line `1939`)**:
  `#R(X) = #{ε ∈ E : ε · G ≤ X} - ∑_{[ε] ∈ E*(X)} (#[ε] - 1)`.
- **Observation**: By definition (`def:R`, `Zec-Expansions-2nd-Order-6-arXiv.tex:258`), `R_G ⊆ ℕ`
  consists of *positive* expandable integers (`0 ∉ R_G`), whereas the zero tuple `0 ∈ E` satisfies
  `0 · G = 0 ≤ X` for every `X` and forms a singleton equivalence class `[0] = {0}` (since every
  non-zero tuple in `E` has positive evaluation against `G ∈ H`). Consequently, `#{ε ∈ E : ε · G ≤ X}`
  exceeds `#R_G(X) + ∑_{[ε] ∈ E*(X)} (#[ε] - 1)` by `1`. Because `1 = O(E(X))`, all asymptotic
  statements (`#R_G(X) = p X + O(E(X))`) are unaffected.
- **Formalization**:
  - Amended identity: `Papers.arxiv_2609_06795.rCard_add_one_eq_sCard_sub_vStar`
    (`ExpansionDensity.lean`) proves `rCard g h G X + 1 + (VStarSet g h G ∩ SSet g h G X).ncard =
    sCard g h G X`.
  - Counterexample witness: `Papers.arxiv_2609_06795.eq_rCard_literal_counterexample`
    (`ExpansionDensity.lean`) shows that for all `0 < g`, `0 < h`, `X : ℕ`, and `G = HSeq g h`,
    `rCard = X`, `sCard = X + 1`, and `∑ (#[ε] - 1) = 0`.

---

### 4. Regime `β₀ < 1` in the Second Claim of `cor:un` (`Zec-Expansions-2nd-Order-6-arXiv.tex:1994–1997`)

- **Compiled statement (`Zec-Expansions-2nd-Order-6-arXiv.tex:1996`)**: *"For `n ∈ ℕ`, we have
  `U_n - v H_{n+1} = O(β₀^n)`. If `X = H_{n+1} - 1`, then `#T_p(X) = v X + O(β₀^n)`."*
- **Observation**: Since `#T_p(H_{n+1} - 1) = U_n`, rewriting `v H_{n+1} = v X + v` yields
  `#T_p(X) - v X = (U_n - v H_{n+1}) + v = v + O(β₀^n)`. When `β₀ ≥ 1` (`h ≥ g + 1`), the constant
  shift `v` is absorbed into `O(β₀^n)`, so the claim holds verbatim; when `β₀ < 1` (`h ≤ g`, e.g.
  `(g, h) = (2, 1)` where `β₀ = √2 - 1 < 1`), `β₀^n → 0` while `#T_p(X) - v X → v > 0`, so the
  error bound across all `(g, h)` is `O(1 + β₀^n)` (consistent with `O(∑_{k=1}^n β₀^k)` in
  `thm:Tp(X)` just below on line `2004`).
- **Formalization**:
  - Amended statements (`CountingAsymptotics.lean`):
    `Papers.arxiv_2609_06795.USeq_sub_vConst_mul_HSeq_isBigO` proves `U_n - v H_{n+1} = O(β₀^n)`
    for all `0 < g, 0 < h`; `Papers.arxiv_2609_06795.tpCard_HSeq_sub_one_asymptotic` proves the
    unconditional `O(1 + β₀^{n+1})` bound; and
    `Papers.arxiv_2609_06795.tpCard_HSeq_sub_one_asymptotic_of_one_le_betaAbs` proves the literal
    `O(β₀^{n+1})` bound whenever `1 ≤ β₀`.
  - Counterexample witness: `Papers.arxiv_2609_06795.cor_un_tpCard_counterexample`
    (`CountingAsymptotics.lean`) proves `betaAbs 2 1 < 1` and refutes the existence of `C > 0`
    bounding `|#T_p(HSeq 2 1 n - 1) - v (HSeq 2 1 n - 1)| ≤ C * β₀^{n+1}` for all `n`.

---

### 5. Summation Exponent Typo in `cor:Sp` (`Zec-Expansions-2nd-Order-6-arXiv.tex:2055–2060`)

- **Compiled statement (`Zec-Expansions-2nd-Order-6-arXiv.tex:2057`)**: *"For `n ∈ ℕ`, we have
  `#S_p(X) = v r X + O(∑_{k=1}^n β₀^n)` if `H_n ≤ X < H_{n+1}`."*
- **Observation**: The summand writes `β₀^n` instead of `β₀^k` (compare `thm:Tp(X)` on line `2004`,
  `O(∑_{k=1}^n β₀^k)`). When `β₀ < 1` (for instance `(g, h) = (2, 1)` and `G = H`),
  `∑_{k=1}^n β₀^n = n β₀^n → 0` as `n → ∞`, whereas at `X_n = H_{n+1} - 1 ∈ [H_n, H_{n+1})` one
  has `|#S_p(X_n) - v r X_n| = |U_n - v (H_{n+1} - 1)| → v > 0`. Replacing the exponent `n` by the
  summation index `k` restores the intended `O(∑_{k=1}^n β₀^k)` bound, and the second sentence
  `#S_p(X) = v r X + O(E(X))` holds unchanged.
- **Formalization**:
  - Amended statements (`CountingAsymptotics.lean`):
    `Papers.arxiv_2609_06795.spCard_sub_vConst_rConst_bound` proves the `O(∑_{k=1}^n β₀^k)`
    bound on `[HSeq g h (n - 1), HSeq g h n)`, and
    `Papers.arxiv_2609_06795.spCard_isBigO_errTerm` proves `#S_p(X) = v r X + O(E(X))`.
  - Counterexample witness: `Papers.arxiv_2609_06795.cor_sp_literal_sum_counterexample`
    (`ExpansionDensity.lean`) proves that for `(g, h) = (2, 1)` and `G = HSeq 2 1`, no constant
    `C > 0` satisfies `|#S_p(X) - v r X| ≤ C * ∑_{k=1}^n β₀^n` on `[HSeq 2 1 (n - 1), HSeq 2 1 n)`
    for all `n ≥ 1`.

## Source & Attribution

- **Title**: *Generalized Zeckendorf expansions of the 2nd order*
- **Author(s)**: Sungkon Chang
- **Copyright**: Copyright © 2026 Sungkon Chang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.06795 (`arXiv:2609.06795v1`, `v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope and Conventions

- **Axiomatic foundation**: Every declaration in `Papers.arxiv_2609_06795` depends only on
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or
  unproved assumptions.
- **0-based indexing**: Sequences `G : ℕ → ℕ` and finitely supported coefficient tuples
  `ε : ℕ →₀ ℕ` are indexed from `0` (`G 0 = G₁`, `G 1 = G₂`, `ε 0 = ε₁`), matching
  `LinearRecurrence.orderTwo`, `Colex (ℕ →₀ ℕ)`, and `Finset.range`. Accordingly, the paper's
  `n`-th fundamental term `H_n` (`n ≥ 1`) corresponds to `HSeq g h (n - 1)`, and the pair
  `ε[2, 3] = (ε₂, ε₃)` corresponds to `pair23 ε = (ε 1, ε 2)`.
- **Statement notes and boundary repairs**: Five local boundary/exponent discrepancies in the
  preprint have been repaired so that all main and downstream results hold in full generality,
  accompanied by formal counterexample witnesses to the literal unadjusted statements; see
  `## Formalization Notes` for details.

## Module Structure and Paper Correspondence

| Lean Module | Paper Sections & Labels | Principal Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | §1–§2, §5–§6 (`def:cf`, `def:Z-collection`, `def:expansions-eval`, `def:3-recurrence`, `def:char-poly`, `def:R`, `eq:E(X)`, `thm:main-1` constants) | `ord`, `ofList`, `toList`, `prependList`, `shiftLeft`, `pair23`, `evalSeq`, `IsSemiProperBlock`, `Ep`, `Em`, `E`, `Eo`, `Ebar`, `InHClass`, `HSeq`, `HasUniqueExpansion`, `IsFundamentalSeq`, `RSet`, `rCard`, `charRootAlpha`, `charRootBeta`, `omegaConst`, `rConst`, `vConst`, `errTerm`, `ellZero`, `pConst` |
| `LexOrder.lean` | §2.1, §3.1 (`exm:cE-base-h`, `exm:cE-g-golden`, `lem:block-decomp`, `thm:well-ordered`, `thm:finiteness`, `cor:well-ordered`, `def:imm-succ`, `lem:find-lub`, `exm:lub`, `lem:add-Gn`) | `mem_e_base_h_iff`, `mem_e_golden_iff`, `blockDecompList_lt_iff`, `evalB_bijOn`, `wellFoundedOn_nnb`, `lub`, `lub_e_prepend_single`, `lub_e_prepend_pair_lt`, `lub_e_prepend_pair_max`, `lub_em_eq`, `evalSeq_lub_ep`, `add_gn_prepend_zeros` |
| `SpectralAsymptotics.lean` | §2.2–§2.3, §6.1 (`def:char-poly`, `exm:base-h`, `exm:g-golden`, `eq:G-binet`, `eq:Gk-Hk`, `lem:m`) | `HSeq_binet`, `recSeq_binet`, `charRootAlpha_sub_one`, `HSeq_sub_one`, `HSeq_golden_binet`, `G_eq_ratio_H_add_err`, `H_eq_ratio_G_add_err`, `ord_le_logb_add_const`, `sum_betaAbs_le_mul_errTerm` |
| `UniqueExpansions.lean` | §2.2, §3.2 (`chang-2021`, `thm:initial-unique`, `cor:initial-unique`, `thm:partial-unique`, `cor:eval`, `lem:split`, `lem:find-lub-o`, `lem:s-function`, `exm:lub-o`) | `isFundamentalSeq_HSeq`, `eq_HSeq_of_monotone_isFundamentalSeq`, `toColex_lt_iff_evalSeq_lt_of_initial_lt`, `hasUniqueExpansion_of_initial_lt`, `toColex_lt_iff_evalSeq_lt_on_eo`, `split_of_evalSeq_eq`, `shiftLeft_bijOn_eo`, `lub_eo_eq_prependList_lub_e`, `example_lub_eo_2_1` |
| `TransitionGraph.lean` | §4.1–§4.2 (`prop:cFo-diagram`, `exm:diagram-(2,1)`, `def:graph`, `lem:tail-bounds`, `thm:initial-values`, `cor:G2-unique`, `lem:ell-bounds`, `cor:G1`, `thm:uniform-bound`) | `GammaEdge`, `GammaPath`, `countG2`, `countHG1`, `pathWeight`, `pathOfIterateLubEo`, `tail_bounds`, `initial_values_iff`, `hasUniqueExpansion_of_gt_max`, `ell_bounds`, `hasUniqueExpansion_of_initial_criteria`, `uniform_bound_equivClass` |
| `CountingAsymptotics.lean` | §6.1–§6.2 (`thm:S(X)`, `prop:Un`, `cor:un`, `thm:Tp(X)`, `cor:Sp`, `cor:Gm`, `prop:S(v,X)`) | `tCard_eq_add_one`, `sCard_isBigO_errTerm`, `USeq_eq_recSeq`, `USeq_sub_vConst_mul_HSeq`, `tpCard_HSeq_sub_one_asymptotic`, `tpCard_sub_vConst_bound`, `tpCard_isBigO_errTerm`, `spCard_sub_vConst_rConst_bound`, `spCard_isBigO_errTerm`, `spShiftCard_isBigO_errTerm`, `svCard_isBigO_errTerm`, `cor_un_tpCard_counterexample` |
| `CircuitRoots.lean` | §4.3 (`lem:gamma-length`, `lem:long-short-circuits-0`, `lem:long-short-circuits`, `lem:circuit-roots`) | `longCircuitLen`, `shortCircuitLen`, `gamma_length_bounds`, `longCircuit_iterate_eq`, `shortCircuit_iterate_eq`, `long_short_circuits_summary`, `circuitRoot`, `circuit_roots_invariance` |
| `PrefixClassification.lean` | §4.3–§4.4 (`def:V-circuits`, `prop:V-circuit`, `def:chains`, `lem:long-short-chains`, `lem:chain-roots`, `def:V-chains`, `prop:V-chain`, `def:V-ep`, `alg:steps`) | `HasCollision`, `VCircuitSet`, `collision_iff_vCircuit`, `shortChain_iterate_eq`, `longChain_iterate_eq`, `chainRoot`, `chain_roots_invariance`, `VChainSet`, `collision_iff_vChain`, `VEpSet`, `algoVEpFinset`, `coe_algoVEpFinset_eq_vEpSet`, `vPrefixFinset` |
| `ExpansionDensity.lean` | §2.4, §5.1–§5.2, §7 (`eq:R(X)`, `eq:v:w`, `thm:main-1`, `cor:S(X)`, §7 ratio functions) | `equivClassesLe`, `VStarSet`, `rCard_add_one_eq_sCard_sub_vStar`, `rCard_sub_pConst_isBigO_errTerm`, `tendsto_rCard_div_atTop`, `pConst_pos`, `uniqueExpansion_iff_vCountByLen_eq_zero`, `main_theorem_1`, `NprmSet`, `ratioFun`, `ratioFun_eq_closed_form_outside_box`, `NprmBox`, `ell_bounds_equal_gh_counterexample`, `eq_rCard_literal_counterexample`, `cor_sp_literal_sum_counterexample` |
| `ChainExamples.lean` | §1.1, §2.2, §4.2, §4.5–§4.6, §5.3 (`exm:(81,5)`, `thm:main-2` Parts (2)–(3)) | `lucas_example_1_3`, `oddSeq_binary_illustration`, `example_seven_golden_49`, `vPrefixFinset_one_h`, `main_theorem_2_part2`, `main_theorem_2_part3` |
| `SmallParameters.lean` | §2.5, §4.4–§4.5, §5.3, Appendix Table 1 (`exm:(4,6,7)`, `exm:short-circuit`, `prop:list-A`, `eq:=1`, `thm:main-2`) | `betaAbs_lt_one_of_h_one`, `errTerm_one_eq_one`, `example_alg_steps_long_2_1`, `example_alg_steps_short_2_1`, `nonUniquePairs21`, `table1Prefixes`, `prop_list_A`, `example_2_1_details`, `main_theorem_2_part1`, `main_theorem_2` |
| `GoldenRatio.lean` | §2.5, §6 (`thm:g-golden`, `eq:case-2`, `eq:case-1`, `prop:[0,g]`) | `eq_case_2`, `golden_case_two`, `eq_case_1`, `golden_case_one_small`, `prop_zero_g`, `golden_case_one`, `main_theorem_3`, `thm_g_golden_r_lt_one_counterexample` |
