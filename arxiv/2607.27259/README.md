# CircuitProver: Parameterized Hardware Semantics and Carry-Skip Adder Formalization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the compiled mathematical definitions, reusable hardware proof-library
lemmas, and Carry-Skip Adder correctness theorem in `arXiv:2607.27259` (*CircuitProver: Agentic
Lean 4 Theorem Proving with Reusable Circuit Proof Library for Hardware Verification* by Ziyi
Yang, Wenji Fang, Chen Chen, Zhiyao Xie, and Hongce Zhang).

## Source & Attribution

- **Title**: *CircuitProver: Agentic Lean 4 Theorem Proving with Reusable Circuit Proof Library for Hardware Verification*
- **Author(s)**: Ziyi Yang, Wenji Fang, Chen Chen, Zhiyao Xie, Hongce Zhang
- **Copyright**: Copyright © 2026 Ziyi Yang, Wenji Fang, Chen Chen, Zhiyao Xie, Hongce Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.27259 (`arXiv:2607.27259v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The source paper `arXiv:2607.27259` presents an agentic Lean 4 hardware verification framework,
a 63-task Chisel benchmark, and empirical LLM evaluations, alongside a compiled mathematical
formulation of parameterized hardware transition systems (`Section: Methodology`,
`main.tex:372-386, 478-483`), reusable hardware proof-library lemmas (`Section: Phase III`,
`main.tex:522-530`, and `Section: Case Study`, `main.tex:555-587`), and the full four-phase
Carry-Skip Adder correctness proof (`Section: Case Study: Proving Carry-Skip Adder`,
`main.tex:533-588`).

This formalization covers all compiled mathematical definitions, lemmas, and theorems in
`main.tex` under standard Lean axioms. Software engineering
components (the Chisel-to-Lean translator implementation, LLM agent prompts, and empirical
benchmark tables in `Section: Experiment`) are outside the scope of mathematical theorem proving.

## Modules and Upstream Reuse

All public declarations live in `namespace Papers.arxiv_2607_27259` and are re-exported by
`Papers/arxiv_2607_27259.lean`.

- **`Papers/arxiv_2607_27259/TransitionSystem.lean`**: formalizes the parameterized hardware
  transition system $D = (P, I, O, R, T)$ (`main.tex:374`) as `ParameterizedHardware`, connects
  each instantiated design to upstream `Cslib.LTS` (`Cslib.Foundations.Semantics.LTS.Basic`),
  proves determinism and exact reachability correspondence (`canReach_iff_exists_runReg`),
  specializes to combinational circuits (`combinational`, `main.tex:478-479`), and proves
  sequential inductive-invariant lifting (`inductive_invariant_reachable`,
  `temporal_safety_of_inductive`, `main.tex:481-483`) directly via `Cslib.LTS.mtrInv_of_trInv`,
  together with a non-degenerate parameterized bounded-counter witness
  (`nonvacuity_sequential_inductive_invariant`).
- **`Papers/arxiv_2607_27259/BlockArithmetic.lean`**: formalizes the reusable library lemmas
  distilled in `Phase III` and the Carry-Skip Adder case study (`main.tex:522-530, 555-587`),
  building on `Mathlib.Data.Nat.Digits.Defs` (`Nat.ofDigits`) and
  `CslibFrontier.Foundations.Data.Nat.Radix` (`Cslib.Radix.digit`, `Nat.ofDigits_ofFn_eq_sum`,
  `Nat.ofDigits_lt_base_pow_length_of_pos`):
  1. Carry-skip propagate arithmetic (`xor_eq_allOnes_iff_forall_bit`,
     `toNat_add_eq_pow_sub_one_iff_xor_allOnes`, `carry_skip_quotient_eq_cin`,
     `widenedSum_getLsbD_top_of_xor_allOnes`).
  2. Low-to-high `List.foldl` read-back (`BlockFoldAcc`, `foldl_range_readback`,
     `foldl_range_carry`, `foldl_range_carries_getElem`, `foldl_range_sumBlocks_getElem`).
  3. Module-independent radix-$D$ and radix-$2^b$ closure (`radix_closure_arith`,
     `radix_closure_sum`, `radix_closure_mod_div`, `radix_two_pow_closure`).
  4. Reverse-Horner packing (`reverseHornerNat_eq_ofDigits`, `packBlocksFold_toNat`,
     `packBlocksFold_ofFn_toNat`).
- **`Papers/arxiv_2607_27259/CarrySkipAdder.lean`**: formalizes the typed adder specification
  `adderSpec`, generic blocked-adder fold architecture `blockedAdderImpl`, reusable lifting
  theorem `blockedAdder_impl_eq_spec`, Carry-Skip Adder block `csaBlock` with skip/non-skip
  correctness (`csaBlock_correct`), the main case-study theorem `csa_impl_eq_spec` (and
  `csaHardware_outputAt_eq_spec`), cross-design library reuse on a blocked ripple-carry adder
  (`rippleBlocked_impl_eq_spec`, `csaImpl_eq_rippleBlockedImpl`), and concrete 16-bit 4-block
  non-vacuity witnesses (`nonvacuity_csa_16x4_skip_and_nonskip`, `nonvacuity_csa_16x4_overflow`).

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2607_27259`) | Notes |
| :--- | :--- | :--- |
| Parameterized design $D=(P,I,O,R,T)$ (`main.tex:372-376`) | `ParameterizedHardware`, `ParameterizedHardware.toLTS`, `toLTS_deterministic`, `canReach_iff_exists_runReg` | Connected to `Cslib.LTS` |
| Combinational circuit semantics (`main.tex:478-479`) | `ParameterizedHardware.combinational`, `combinational_outputAt` | Stateless `PUnit` specialization |
| Sequential inductive invariant lifting (`main.tex:481-483`) | `IsInductiveInvariant`, `inductive_invariant_reachable`, `temporal_safety_of_inductive` | Uses `Cslib.LTS.mtrInv_of_trInv` |
| Carry-skip propagate identity $A_k + B_k = 2^b - 1$ and skip carry (`main.tex:561-562, 580-583`) | `xor_eq_allOnes_iff_forall_bit`, `toNat_add_eq_pow_sub_one_iff_xor_allOnes`, `carry_skip_quotient_eq_cin` | Exact `↔` characterization on `BitVec b` |
| Phase 2 block sum and carry equations (`main.tex:555-562`) | `csaBlock`, `csaBlock_sum_toNat`, `csaBlock_carry_skip`, `csaBlock_carry_nonskip`, `csaBlock_carry_toNat`, `csaBlock_correct` | Covers both skip and non-skip paths |
| Phase 3a fold read-back lemma (`main.tex:550-552, 564-566, 583-584`) | `BlockFoldAcc`, `foldl_range_readback`, `blockedAdder_fold_readback` | Recovers $C_0, \dots, C_n$ and $s_0, \dots, s_{n-1}$ |
| Phase 3b module-independent radix closure (`main.tex:523, 566-569, 584-586`) | `radix_closure_arith`, `radix_closure_mod_div`, `radix_two_pow_closure`, `blockedAdder_full_width_lift` | General radix $D > 0$ via `Cslib.Radix.digit` and `Nat.ofDigits` |
| Phase 4 reverse-Horner packing (`main.tex:573-575`) | `reverseHornerNat_eq_ofDigits`, `packBlocksFold`, `packBlocksFold_toNat` | Hardware shift-and-OR reverse-Horner fold |
| Main case-study theorem `impl_eq_spec` (`main.tex:533-576`) | `adderSpec`, `csaImpl`, `csa_impl_eq_spec`, `csa_impl_eq_spec_geom`, `csaHardware_outputAt_eq_spec` | Proved for all `b ∣ w` (`GENERALIZES` $b > 0$) |
| Cross-design blocked-adder reuse (`main.tex:586-587`) | `blockedAdder_impl_eq_spec`, `rippleBlocked_impl_eq_spec`, `csaImpl_eq_rippleBlockedImpl` | Instantiated on both Carry-Skip and Ripple-Carry blocked adders |

## Formalization Notes

- **Block-width divisibility generality**: The case study (`main.tex:537`) splits two $w$-bit
  operands into $n = w / b$ blocks of $b$ bits (`0 < b` and `b ∣ w`). In `CarrySkipAdder.lean`,
  the geometry structure `BlockAdderGeometry` explicitly enforces `0 < blockWidth` and
  `blockWidth ∣ width`, while the core arithmetic theorem `csa_impl_eq_spec` requires only
  `hdvd : b ∣ w` (since `0 ∣ w` forces `w = 0`, where both implementation and specification
  agree trivially on 0-bit operands).
- **Non-vacuity witnesses**: `nonvacuity_sequential_inductive_invariant`,
  `nonvacuity_csa_16x4_skip_and_nonskip`, and `nonvacuity_csa_16x4_overflow` verify joint
  satisfiability of all custom structures and predicates on non-degenerate objects, including a
  16-bit 4-block execution exercising both skip and non-skip multiplexer branches and carry-out
  overflow.
