# Recursion and Proof-Theoretical Characterizations of Small Circuit Classes with Modulo Counting via Discrete Differential Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Melissa Antonelli, Arnaud Durand, and Rui Li, *Recursion and proof theoretical characterizations of small circuit classes with modulo counting via discrete differential equations (long version)* (`arXiv:2605.23805`), built on `Mathlib`, `Cslib`, and `CslibFrontier` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All sound definitions, characterizations, and proofs across Sections 2–4 of `arXiv:2605.23805` are formalized with zero `sorry`s, together with machine-checked refutations of three false claims in Section 4.3 concerning the rule-based system `TAC⁰[n]` (`Theorem completeness`, `Lemma precompleteness`, and `Proposition p-LIND*`, see [Formalization Notes](#formalization-notes) below).

## Source & Attribution

- **Title**: *Recursion and proof theoretical characterizations of small circuit classes with modulo counting via discrete differential equations (long version)*
- **Author(s)**: Melissa Antonelli, Arnaud Durand, Rui Li
- **Copyright**: Copyright © 2026 Melissa Antonelli, Arnaud Durand, Rui Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.23805v1 (`arXiv:2605.23805v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

During formalization of `arXiv:2605.23805`, a few localized slips in the source text were noted and verified by compiling Lean witnesses under standard Lean axioms:

- **Smash notation (`ArXiv_ICALP.tex:243` vs. `ArXiv_ICALP.tex:2184`)**: The preliminaries write `x # y = 2^{ℓ(y)} · x + y` rather than Buss's smash `2^{ℓ(x) · ℓ(y)}`. The former is neither commutative nor satisfies `ax13` (`ℓ(x # y) = ℓ(x) · ℓ(y) + 1`), as verified by `Papers.arxiv_2605_23805.smash_typo_noncomm_and_length`. The formalization uses Buss's standard smash `2^{len x * len y}` throughout, matching `BASIC` axioms `ax13`–`ax17`.
- **`BASIC` axiom `ax17` (`ArXiv_ICALP.tex:2188`)**: The printed formula `|a| = |b| → a # b = b # c` is false in `ℕ` at `(1, 1, 0)` (`Papers.arxiv_2605_23805.ax17_literal_false_in_nat`). We formalize the intended congruence `|a| = |b| → a # c = b # c`.
- **Remark `remark:minimisation` (`ArXiv_ICALP.tex:712`)**: The displayed minimization ODE uses `∃ i ≤ ℓ(x + 1)` rather than `∃ i ≤ ℓ(x)`, which is off by one at `x = 1` for `R(i) ↔ i = 1`; `Papers.arxiv_2605_23805.mu_off_by_one_and_repair` verifies both the discrepancy and the corrected recurrence with `ℓ(x)`.
- **Remark `remark:nonstrict` (`ArXiv_ICALP.tex:1712-1718`)**: Allowing arbitrary `ℕ`-valued `k : ℕ^{p+1} → ℕ` in the non-strict `ℓ-nODE` recurrence drives the state negative at `n = 3, g = 0, k = 2, x = 2` (`Papers.arxiv_2605_23805.remark_nonstrict_unbounded_k_false`). Restricting `k` to `{0, 1}`-valued functions restores exact equivalence with `FAC⁰[n]` (`Papers.arxiv_2605_23805.cor_nonstrict`).
- **Rule-based `TAC⁰[n]` collapse (`ArXiv_ICALP.tex:2990-3321`)**: In Section 4.3 of `arXiv:2605.23805`, the rule-based bounded arithmetic theory `TAC⁰[n]` adds the inference rule `n-PIND(B)` (`ArXiv_ICALP.tex:2990-3011`) to `TAC⁰`. Because `n-PIND(B)` replaces `0` by `⌊a/2⌋` only when `b < n`, and the step premise already proves existence of a successor for every `b < n` via `modStepEq`, every instance of `n-PIND(B)` is already derivable in `TAC⁰` (`Papers.arxiv_2605_23805.tac0Rule_derives_iff_tac0_derives`, `Papers.arxiv_2605_23805.tac0Rule_esb_iff_tac0_esb`, `Papers.arxiv_2605_23805.tac0Rule_esbDefinable_iff`). Consequently, `TAC⁰[n]` `esb`-defines the exact same function class `FAC⁰` as `TAC⁰`, strictly smaller than `FAC⁰[n]` for every `n > 1` (`Papers.arxiv_2605_23805.cmodn_not_inFAC0`), which refutes three compiled claims in Section 4.3 under all standing and local hypotheses on standard Lean axioms:
  - **Theorem `completeness` (`ArXiv_ICALP.tex:3017-3019`, `arXiv:2605.23805`)** — negated in `Papers.arxiv_2605_23805.not_completeness`: for every `n > 1`, the class of functions `esb`-definable in `TAC⁰[n]` is strictly contained in `FAC⁰[n]` (witnessed by `x ↦ cmodn n x x`).
  - **Lemma `precompleteness` (`ArXiv_ICALP.tex:3290-3292`, `arXiv:2605.23805`)** — negated in `Papers.arxiv_2605_23805.not_precompleteness`: for every `n > 1`, `esb`-definability in `TAC⁰[n]` is not closed under `ℓ-nODE` from `b = 0` and an `esb`-definable `{0, 1}`-valued `k` (witnessed by `k(x, y) = bit(|x|, y)` and `f(x, y) = cmodn n x y`).
  - **Proposition `p-LIND*` (`ArXiv_ICALP.tex:3128-3130`, `arXiv:2605.23805`)** — negated in `Papers.arxiv_2605_23805.not_pLIND_star`: for every `n > 1`, the extended rule `n-PIND*(B)` is neither derivable nor admissible in `TAC⁰[n]`, witnessed by the explicit sharply bounded `esb`-formula `Papers.arxiv_2605_23805.BHist` satisfying all three premises (`Papers.arxiv_2605_23805.BHist_premise1`, `Papers.arxiv_2605_23805.BHist_premise21`, `Papers.arxiv_2605_23805.BHist_premise22`) while failing the conclusion (`Papers.arxiv_2605_23805.BHist_no_conclusion`).
  - **Non-vacuity and consistency witness**: `Papers.arxiv_2605_23805.tac0Rule_nonvacuous` proves unconditionally that `TAC⁰`, `TAC⁰[n]`, and `TACn⁰` are all consistent (`⊬ ⊥`) and that for every `n > 1`, `x ↦ cmodn n x x` belongs to `FAC⁰[n]` while failing `IsEsbDefinable (tac0RuleSpec n) 0`.
  - **Downstream results not formalized**: None — no further claims in `ArXiv_ICALP.tex` depend on these three statements. Every sound result in Section 4.3 (`prop_conservext`, `lemma_witness`, `prop_seq`, `encodeBitHist` / `decodeBitHist`, `prop_phif`, `cor_esb`) and the full language-extension characterization `TACn⁰` of Section 4.2 (`Papers.arxiv_2605_23805.th_TACn`, `Papers.arxiv_2605_23805.th_TACt`) are proved in full and are sound and complete for `FAC⁰[n]`.

## Upstream `Cslib` / `CslibFrontier` Reuse

- `CslibFrontier.Logics.FirstOrder.Ordered.Basic` & `CslibFrontier.Logics.FirstOrder.Ordered.Tuples`: canonical ordered `FO(≤, BIT)` syntax, semantics, and `k`-tuple interpretations (`FullTupleInterpretation`) used to define DLOGTIME/`FO(≤, BIT)`-uniform circuit families in `UniformCircuits.lean`.
- `CslibFrontier.Computability.Circuit.Boolean.AC0`, `ModGates`, `ModMajority`, `ACC0.Basic`, `Hastad`, `Smolensky`: nonuniform `AC⁰`, `AC⁰[n]`, `TC⁰` classes and parity / `MOD_n` lower bounds, bridged from uniform function classes in `CircuitBounds.lean` to prove `cmod2_not_inFAC0` and `cmodn_not_inFAC0`.

## Statement Mapping

| Paper Item (`ArXiv_ICALP.tex`) | Lean Declaration (`Papers.arxiv_2605_23805.*`) | Module |
|---|---|---|
| Sec. 2.1–2.2 (`ℓ-ODE₁`, `ACDL`, `ℬ₀`, `ℓ-ODE₂↑`) | `IsLengthODE1`, `InACDL`, `IsLengthODEUp`, `inFAC0_iff_inACDL`, `prop_ODEup` | `Defs`, `ACDLToolkit`, `Algebras` |
| Prop. `prop:2ODE`, Thm. `theorem:ACCt` (`L1026`, `L1121`) | `InFAC0Mod.nODE`, `theorem_ACCt` | `CircuitClosures`, `Algebras` |
| Rem. `remark:2ODEvs1BRN` (`L1219`) | `InAlg1BRN`, `remark_2ODEvs1BRN` | `NonUniformAlgebras` |
| Prop. `prop:nonUnif`, Lem. `lemma:3nonUnif` (`L1303`, `L1526`) | `NonUnifLayeredCircuit`, `nonUnif_inODEAlg`, `prop_nonUnif`, `lemma_3nonUnif` | `NonUniformAlgebras` |
| Prop. `prop:3ODE`, Lem. `lemma:3ODE` (`L1471`, `L1516`) | `InFAC0Mod.nODE`, `lemma_3ODE` | `CircuitClosures`, `Algebras` |
| Prop. `prop:nODE`, Thm. `th:FACCn` (`L1573`, `L1657`) | `InFAC0Mod.nODE`, `th_FACCn` | `CircuitClosures`, `Algebras` |
| Cor. `cor:nODE`, non-strict Cor. (`L1768`, `L1800`) | `cor_nODE`, `cor_nonstrict` | `Algebras` |
| Prop. `prop:0ODE`, Thm. `th:TC`, Rem. `remark:ODEzgen` (`L1863`, `L1922`, `L1931`) | `InFTC0.zeroODE`, `th_TC`, `cor_TC_gen` | `ThresholdGadgets`, `ThresholdClosures`, `Algebras` |
| Prop. `prop:nODEzODE`, Cor. `cor:TC` (`L1875`, `L1891`) | `prop_nODEzODE`, `cor_TC` | `Algebras` |
| Def. `def:TAC`, `def:TACax`, Prop. `prop:sbf` (`L2092`, `L2163`, `L2268`) | `tac0Spec`, `Derives`, `IsEsb`, `prop_sbf` | `BoundedArith`, `EsbDefinabilityBase` |
| Prop. Clote–Takeuti conservative ext. (`L2302`) | `prop_conservext_TAC0` | `ConservExt` |
| Lem. `lemma:FACTAC`, Lem. `lemma:TACFAC` (i–ii), Thm. `th:TAC` (`L2123`, `L2314`, `L2445`) | `lemma_FACTAC`, `lemma_TACFAC_i`, `lemma_TACFAC_ii`, `th_TAC` | `TAC0`, `Witnessing` |
| Def. `df:TACn`, Thm. `th:TACn`, Thm. `th:TACt` (`L2548`, `L2582`, `L2670`) | `tacNSpec`, `th_TACn`, `th_TACt` | `BoundedArith`, `TACn` |
| Prop. `conservext`, Lem. `witness` (`L3070`, `L3078`) | `prop_conservext`, `lemma_witness` | `ConservExt`, `TACRuleCollapse` |
| Prop. `seq`, Lem. `wx`, Prop. `phif`, Cor. `esb` (`L3166`, `L3194`, `L3268`, `L3282`) | `prop_seq`, `encodeBitHist`, `decodeBitHist`, `prop_phif`, `cor_esb` | `TACRuleSeq`, `TACRuleHistory` |
| Thm. `completeness`, Lem. `precompleteness`, Prop. `p-LIND*` (`L3017`, `L3128`, `L3290`) | **Refuted**: `not_completeness`, `not_precompleteness`, `not_pLIND_star` (with `tac0Rule_nonvacuous`) | `TACRuleCollapse`, `TACRulePindStar` |

## Module Structure

- **Discrete ODEs & Circuit Algebras**: `Defs`, `UniformCircuits`, `CircuitBounds`, `CircuitBasics`, `CircuitClosures`, `ThresholdGadgets`, `ThresholdClosures`, `ACDLToolkit`, `Algebras`, `NonUniformAlgebras`.
- **Bounded Arithmetic & Witnessing**: `BoundedArith`, `FormulaSubst`, `SequentRules`, `WitnessingBase`, `WitnessingSoundHelpers`, `WitnessingReprHelpers`, `Witnessing`, `EsbDefinabilityBase`, `EsbDefinabilityComp`, `EsbDefinabilityODE1`, `TAC0`, `TACn`.
- **Conservative Extensions**: `ConservExtBase`, `ConservExtGraph`, `ConservExtGraph2`, `ConservExtElim`, `ConservExtElim2`, `ConservExtSound`, `ConservExt`.
- **Rule-Based `TAC⁰[n]` Analysis**: `TACRuleCollapse`, `TACRuleSeq`, `TACRuleHistory`, `TACRuleBasicHelpers`, `TACRuleBHist`, `TACRulePindStar`.
- **Top-level export**: `Papers/arxiv-2605.23805.lean`.
