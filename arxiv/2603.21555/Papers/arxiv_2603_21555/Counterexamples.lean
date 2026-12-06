module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Kawalec, "On the series expansion of
   the secondary zeta function about $s=1$ and its coefficients", arXiv:2603.21555v2,
   https://arxiv.org/abs/2603.21555. Original paper copyright (c) 2026 Artur Kawalec, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2603_21555.BrentImprovement

/-!
# Shared-Carrier Boundary Witnesses for Intermediate Discrepancies

This module records compiled, shared-carrier boundary witnesses for intermediate omissions and
constant rounding in `secondary_zeta_stieljes_paper_22mar26_final_update2.tex`
(`arXiv:2603.21555v2`), each paired with its repaired bound or certified enclosure in
`BrentImprovement.lean`:

1. **`counterexample_eq42_main_term_vanishes_at_exp_one`**: In Equation (42) (`L344-L346`), the
   strict inequality is printed without absolute-value bars on $E_2(T)$ and without Brent–Platt–
   Trudgian's monotonicity threshold $\log T \ge m + 1$. At $m = 1, T = e$ ($\log T = 1 < m + 1 =
   2$), the main derivative term of `bptBoundRHS 1 (exp 1)` collapses to $0$. Repaired by
   `abs_bptErrorE2_le_of_bounds` under $m = 0 \vee m + 1 \le \log T$.
2. **`counterexample_section4_rounded_bpt_constants`**: Evaluating `bptBoundRHS m bptTestHeightT0`
   with the 3-decimal rounded constants $A_0 = 2.067, A_1 = 0.059, A_2 = 0.007$ printed in `L347`
   exceeds the 5-significant-digit numbers reported in `L372, L376, L381` (which come from
   unrounded Trudgian/BPT constants). Paired with the sharp certified enclosures
   `bptBoundRHS_zero_testHeight_bounds`, `bptBoundRHS_one_testHeight_bounds`, and
   `bptBoundRHS_two_testHeight_bounds`.
-/

@[expose] public section

open Asymptotics Filter Real Set Topology
open scoped BigOperators

namespace Papers.arxiv_2603_21555

/-- At $m = 1$ and $T = e$ ($\log T = 1 < m + 1 = 2$), the main derivative term of `bptBoundRHS`
in Equation (42) (`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L344-L346`) vanishes
identically (`|(1 : ℝ) * (log e)^0 / e^2 - (log e)^1 / e^2| = 0`), illustrating why
Brent–Platt–Trudgian's threshold $\log T \ge m + 1$ is structurally required for $\psi_m'(t)$ to
avoid changing sign on $[T, \infty)$. -/
theorem counterexample_eq42_main_term_vanishes_at_exp_one :
    |(1 : ℝ) * (Real.log (Real.exp 1)) ^ 0 / (Real.exp 1) ^ 2 -
      (Real.log (Real.exp 1)) ^ 1 / (Real.exp 1) ^ 2| = 0 ∧
      bptBoundRHS 1 (Real.exp 1) = (bptA1 + bptA2) / (Real.exp 1) ^ 2 := by
  simp [bptBoundRHS_def, Real.log_exp]

/-- Exact numerical discrepancy witness for Section 4
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L347` vs `L372, L376, L381`): evaluating
`bptBoundRHS m bptTestHeightT0` with the 3-decimal rounded constants $A_0 = 2.067, A_1 = 0.059,
A_2 = 0.007$ printed in `L347` yields values strictly exceeding the 5-digit numbers reported in
`L372` ($4.5614 \times 10^{-12}$), `L376` ($5.9073 \times 10^{-11}$), and `L381`
($7.6058 \times 10^{-10}$), which correspond to unrounded BPT constants. -/
theorem counterexample_section4_rounded_bpt_constants :
    ¬ bptBoundRHS 0 bptTestHeightT0 < (45614 / 10000000000000000 : ℝ) ∧
      ¬ bptBoundRHS 1 bptTestHeightT0 < (59073 / 1000000000000000 : ℝ) ∧
      ¬ bptBoundRHS 2 bptTestHeightT0 < (76058 / 100000000000000 : ℝ) := by
  have h0 := bptBoundRHS_zero_testHeight_bounds.1
  have h1 := bptBoundRHS_one_testHeight_bounds.1
  have h2 := bptBoundRHS_two_testHeight_bounds.1
  refine ⟨not_lt.mpr (by linarith), not_lt.mpr (by linarith), not_lt.mpr (by linarith)⟩

end Papers.arxiv_2603_21555
