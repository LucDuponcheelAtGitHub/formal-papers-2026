# Formalization of `arXiv:2609.06047v1`: Non-Foster LCR Network Synthesis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Andrew Mackay, *Representation of arbitrary rational functions and polynomials by non-Foster Resistor-Capacitor-Inductor networks* (`arXiv:2609.06047v1`).

## Formalization Notes

The following five statement discrepancies were identified in `rational_non_foster.tex` (`arXiv:2609.06047v1`) while formalizing the results on finite `ElectricalNetwork.LCRCircuit` and `ElectricalNetwork.LCRNetwork` carriers in `RatFunc ℝ`. Each item includes a machine-checked counterexample in `Papers/arxiv_2609_06047/ErrataWitnesses.lean` and a verified repair across the companion modules.

### 1. Component-Count Scaling for Iterated $Z_b$-Halving Wheatstone Trees
- **Location**: `rational_non_foster.tex`, Section 2 (line 136), Section 6 (lines 373–375), and Section 7 (lines 429–432).
- **Source statement**: Claims that when degeneracies of order $p = O(\max(N, M))$ are halved using the $Z_b$ arm of the special Wheatstone bridge at every generation, the total number of LCR components is bounded by a factor scaling as $\max(N, M) \log(\max(N, M))$.
- **Note**: Each unbalanced Wheatstone bridge node replaces four outer bridge arms with copies of $Z_b$, giving `count = 4 + 4 * cb.count + cL.count`. Consequently, nesting $k$ generations along $Z_b$ forces at least $4^k$ components (`ErrataWitnesses.pow_four_zbNestDepth_le_count`, `ErrataWitnesses.pow_four_le_count_of_isZbHalvingTree`). When $p = 2^k$ is halved down to $1$ in $k = \log_2 p$ generations, the *tree depth* scales as $O(\log p)$ (`ExamplesAndComplexity.halving_depth_le_log`), whereas the actual component count is at least $4^k = p^2 = \Omega(N^2)$ (`ErrataWitnesses.sq_two_pow_le_count_of_isZbHalvingTree`).
- **Counterexample (`ErrataWitnesses.lean`)**: `halvingPow2Circuit_refutes_logLinear_bound` (via `not_logLinear_bound_for_pow_four`) constructs `halvingPow2Circuit k` realizing $Z(s) = s^{2^k}$ (`N = 2^k`, `M = 0`) and proves that for every constant $C \in \mathbb{N}$ there exists $k$ with $C \cdot 2^k (\lfloor \log_2(2^k) \rfloor + 1) < (2^k)^2 \le (\mathrm{halvingPow2Circuit}\,k).\mathrm{count}$.
- **Verified repairs**:
  1. The parity-split iterated Wheatstone bridge construction `WheatstoneBridge.paritySplitCircuit` satisfies the sharp quadratic upper bound `count ≤ 30 * (N + M)^2 + 7` (`WheatstoneBridge.paritySplitCircuit_count_le`).
  2. Avoiding Wheatstone bridges altogether via polynomial Euclidean division and series-parallel duality yields a purely series-parallel `LCRNetwork` for every rational function with a linear bound `count ≤ 6 * max N M + 1` (`ExamplesAndComplexity.arbitrary_ratFunc_linear_seriesParallel`), establishing a stronger linear bound than the paper's stated $O(\max(N, M) \log \max(N, M))$.

### 2. Section 7 Example 2: Second-Generation Load Denominator $Z_{L,2}$
- **Location**: `rational_non_foster.tex`, Section 7, Equation `(391)` and lines 394–400.
- **Source statement**: For $f(s) = Q_1(s)^3 (a_2 s + b_2) / Q_2(s)^4$ with $Q_1(s) = a_1 s^2 + b_1 s + c_1$ and $Q_2(s) = a_1' s^2 + b_1' s + c_1'$ having no real roots, assigns $Z_{b,2}(s) = R_0 Q_1(s)^2 / Q_2(s)^2$ and $Z_{L,2}(s) = (a_2 s + b_2) / Q_2(s)$.
- **Note**: Substituting those expressions into $(Z_{b,2} / R_0)^2 Z_{L,2}$ gives $Q_1(s)^4 (a_2 s + b_2) / Q_2(s)^5$ rather than $Q_1(s)^3 (a_2 s + b_2) / Q_2(s)^4$ (`ErrataWitnesses.sec7_ex2_stated_bridge_eq`).
- **Counterexample (`ErrataWitnesses.lean`)**: `sec7_ex2_stated_bridge_counterexample` takes $R_0 = 1$, irreducible $Q_1(s) = s^2 + 1$, irreducible $Q_2(s) = s^2 + 2$, $a_2 = 0$, $b_2 = 1$, and proves $(Z_{b,2}/R_0)^2 Z_{L,2} \neq Q_1^3 (a_2 s + b_2) / Q_2^4$.
- **Verified repair**: Taking $Z_{L,2}(s) = (a_2 s + b_2) / Q_1(s)$ (`ExamplesAndComplexity.example2RepairedZL`) with the same $Z_{b,2}(s) = R_0 Q_1^2 / Q_2^2$ (`example2Gen2Zb`) produces the exact target `f(s)` (`ErrataWitnesses.sec7_ex2_repaired_bridge_eq`, synthesized in `ExamplesAndComplexity.example2RepairedCircuit_realizes`).

### 3. Section 6: Even-Power Quadratic Splitting Factor and Bridge Assignment
- **Location**: `rational_non_foster.tex`, Section 6, lines 356–357.
- **Source statement**: For $(A s + B)/(s^2 + a s + b)^p$ with $p$ even, writes $g(s) = A s + b$ and identifies $f(s) = Z_L(s)$ and $g(s) = (Z_b(s)/R_0)^2$.
- **Discrepancies**:
  1. $g(s)$ has constant term $b$ instead of $B$, so $g(s) h(s) = (A s + b)/(s^2 + a s + b)^p \neq f(s)$ whenever $b \neq B$.
  2. Assigning $Z_L = f$ and $(Z_b / R_0)^2 = g$ yields bridge impedance $g \cdot f$ instead of $f = g \cdot h$.
- **Counterexamples (`ErrataWitnesses.lean`)**: `sec6_even_power_g_counterexample` (`A = 1`, `B = 2`, `a = 0`, `b = 1`, `p = 2`) and `sec6_swapped_bridge_identification_ne` / `sec6_swapped_bridge_counterexample`.
- **Verified repair**: Setting $g(s) = A s + B$, $Z_L(s) = g(s)$, and $Z_b(s)/R_0 = 1/(s^2 + a s + b)^{p/2}$ recovers $(A s + B)/(s^2 + a s + b)^p$ for even $p \ge 2$ (`WheatstoneBridge.degQuadTermCircuit_even_eq`).

### 4. Section 5: Non-Squarefree Polynomial Quotients After Parity Splitting
- **Location**: `rational_non_foster.tex`, Section 5, lines 313–320.
- **Source statement**: Splits $f(s) = g(s) h(s)$ so that $g(s)$ has no repeated roots in its numerator or denominator, and concludes that $g(s)$ is non-degenerate in the sense of Section 3 (where the polynomial part $P(s)$ in the partial-fraction expansion was assumed squarefree).
- **Note**: Having squarefree numerator and squarefree denominator does not guarantee that the Euclidean polynomial quotient $P_g = g_{\mathrm{num}} / g_{\mathrm{denom}}$ is squarefree.
- **Counterexample (`ErrataWitnesses.lean`)**: `sec5_squarefree_quotient_repeated_root` shows that $g(s) = (s^3 + s^2 + 1)/(s + 1) \in \mathrm{RatFunc}\,\mathbb{R}$ has squarefree numerator $s^3 + s^2 + 1$ and squarefree denominator $s + 1$, while its polynomial quotient is $g_{\mathrm{num}} / g_{\mathrm{denom}} = s^2$, which is not squarefree.
- **Verified repair**: For any non-constant polynomial $P$, choose $c \neq 0$ such that $P - c$ is squarefree, synthesize $P - c$ by the reciprocal-dual construction, and add a series resistor $c$ (`NonDegenerate.polySeriesParallelCircuit`, `NonDegenerate.squarefreeDenom_realizable`, `WheatstoneBridge.squarefreeDenomCircuit`).

### 5. Section 3: Vanishing-Coefficient Topology Gaps in `RC` and `RRC_type2`
- **Location**: `rational_non_foster.tex`, Section 3, lines 157–170 (Figure `RC`) and lines 181–212 (`\label{Ti2}`, Figure `RRC_type2`).
- **Source statement**: Represents $T_i^{(1)} = D_i / (s - d_i)$ by parallel $C_i \parallel R_i$ with $C_i = 1/D_i$, $R_i = -D_i/d_i$, and $T_i^{(2)} = (A_i s + B_i) / (s^2 + a_i s + b_i)$ by the four-component Configuration 1 (`C₁ || R₁ || (C₂ + R₂)`) or Configuration 2 (`C₁ || R₁' || (L₁' + R₂')`).
- **Note**:
  1. When $d_i = 0$ ($D_i \neq 0$), no parameter choice for parallel $C \parallel R$ ($C \neq 0$) realizes $D_i / s$.
  2. When $A_i = 0$ ($B_i \neq 0$), neither parallel association of Configuration 1 ($C_1, C_2 \neq 0$) nor Configuration 2 can realize $B_i / (s^2 + a_i s + b_i)$; moreover, Configuration 2 cannot realize $s / (s^2 + 1)$ (where $A_i a_i - B_i = 0$) for any $C_1 \neq 0$ and real $R_1', L_1', R_2'$.
- **Counterexamples (`ErrataWitnesses.lean`)**: `gap1_parallelRC_ne_div_X`, `gap2_rrcConfig1Right_ne_const_div_quadratic`, `gap2_rrcConfig1Left_ne_const_div_quadratic`, `gap3_rrcConfig2Right_ne_const_div_quadratic`, `gap3_rrcConfig2Left_ne_const_div_quadratic`, `gap3_rrcConfig2Right_ne_X_div_sq_add_one`, and `gap3_rrcConfig2Left_ne_X_div_sq_add_one`.
- **Verified repairs**:
  - For $T_i^{(1)}$ with $d_i = 0$, replace $C_i \parallel R_i$ by a single capacitor $C = 1/D_i$ (`NonDegenerate.rcTermCircuit`).
  - For $T_i^{(2)}$ with $B_i = 0$, realize the reciprocal $(s^2 + a_i s + b_i)/(A_i s)$ in series and dualize; for $A_i = 0, B_i \neq 0$, decompose $(s^2 + a_i s + b_i)/B_i$ into a real-pole or zero-pole sum plus a series resistor and dualize (`NonDegenerate.rrcType2TermCircuit`, requiring at most 5 components in all cases).

## Source & Attribution

- **Title**: *Representation of arbitrary rational functions and polynomials by non-Foster resistor-capacitor-inductor networks*
- **Author(s)**: Andrew Mackay
- **Copyright**: Copyright © 2026 Andrew Mackay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.06047 (`arXiv:2609.06047v1`); arXiv physics.optics (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All mathematical assertions, constructions, partial-fraction realizations, duality arguments, iterated Wheatstone bridge constructions, and degenerate/non-degenerate examples in Sections 2–7 of `rational_non_foster.tex` (and companion figures `RC.eps`, `RC_chain.eps`, `RRC_type2.eps`, `P_form.eps`, `P_quadratic.eps`, `Wheat.eps`) are formalized and proved on concrete finite directed `ElectricalNetwork.LCRNetwork` graphs over `RatFunc ℝ`. Section 1 (introductory background) and Section 8 (informal engineering remarks on active/NIC physical stability, which the paper explicitly notes remain open to future exploration) contain no formal mathematical claims to prove.
- **Repairs and sharper bounds**: Five statement discrepancies in `arXiv:2609.06047v1` are witnessed by explicit counterexamples in `ErrataWitnesses.lean` and detailed with verified repairs in `## Formalization Notes`. In particular, while recursive halving along the Wheatstone bridge arm `Z_b` forces at least $4^k = N^2$ components (`halvingPow2Circuit_refutes_logLinear_bound`), a Euclidean continued-fraction construction yields a purely series-parallel `LCRNetwork` realization of every rational function `f : RatFunc ℝ` with linear component bound `6 * max f.num.natDegree f.denom.natDegree + 1` (`arbitrary_ratFunc_linear_seriesParallel`).

## Module Map

- **`Papers/arxiv_2609_06047.lean`**: Root umbrella importing all four paper modules.
- **`Papers/arxiv_2609_06047/NonDegenerate.lean`** (Sections 3–4):
  - First partial-fraction sum `rcUnitCircuit`, `rcTermCircuit`, `seriesChain`, `rcChainCircuit`.
  - Second partial-fraction sum `rrcType2Config1`, `rrcType2Config2`, `rrcType2TermCircuit`.
  - Reciprocal dual realization `squarefreePolyCircuit`, `polySeriesParallelCircuit`, `nonDegenerate_realizable`, and `squarefreeDenom_realizable`.
  - Distinct real-root quadratic example `quadPolyCircuit` and vanishing-component limit `quadPolyCircuit_tendsto_zero`.
- **`Papers/arxiv_2609_06047/WheatstoneBridge.lean`** (Sections 2, 5, and 6):
  - General five-edge Wheatstone impedance `paperWheatstoneFormula`, special unbalanced multiplier `specialWheatstone_eq`, and circuit realization `wheatstoneBridgeCircuit_realizes`.
  - Parity-split recursion `paritySplit_exists`, `paritySplitCircuit`, quadratic bound `paritySplitCircuit_count_le` (`≤ 30 * (deg num + deg denom)^2 + 7`), and general realization theorems `arbitrary_ratFunc_realizable_wheatstone` and `arbitrary_poly_realizable_wheatstone`.
  - Section 6 degenerate constructions: `superinductorCircuit`, `supercapacitorCircuit`, `powerSCircuit`, `shiftedPowerCircuit`, `shiftedPowerBinomialCircuit`, `shiftedPower_p2_witness`, `invShiftedPowerCircuit`, `degQuadTermCircuit`, and `degQuadTerm_split_sum`.
- **`Papers/arxiv_2609_06047/ExamplesAndComplexity.lean`** (Section 7 & Euclidean linear bound):
  - Section 7 Example 1 (`example1ZbCircuit`, `example1FormulaCircuit`, `example1CircuitGeneral`).
  - Repaired Section 7 Example 2 (`example2Gen1Zb`, `example2Gen2Zb`, `example2RepairedZL`, `example2RepairedCircuit`).
  - Order-reduction halving chains `halving_p15`, `halving_p17`, `halving_p103`, logarithmic depth `halving_depth_le_log`, and depth-vs.-count comparison `halving_depth_vs_pow_four_count`.
  - Linear $O(\max(N, M))$ Euclidean continued-fraction synthesis `euclideanProper`, `euclideanRatCircuit`, and `arbitrary_ratFunc_linear_seriesParallel`.
- **`Papers/arxiv_2609_06047/ErrataWitnesses.lean`**:
  - Exponential $4^k$ lower bound for $Z_b$-halving Wheatstone trees (`pow_four_zbNestDepth_le_count`, `pow_four_le_count_of_isZbHalvingTree`, `halvingPow2Circuit_refutes_logLinear_bound`) and compiling counterexamples for the five compiled-source discrepancies.
