# Off-diagonal Rado number for $x+y+c=z$ and $x+qy=z$ (`arXiv:2602.23954v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rajat Adak, Yash Bakshi, L. Sunil Chandran, and Saraswati Girish Nanoti,
*Off-diagonal Rado number for $x+y+c=z$ and $x+qy=z$* (`arXiv:2602.23954v1`).

## Formalization Notes

All numbered claims (`Claim 3.1`–`Claim 3.5`) and the main theorem (`Theorem 1`) in `main.tex` (`arXiv:2602.23954v1`, 2026-02-27) hold as stated under their intended hypotheses. The four notes below record minor discrepancies in compiled proof steps and headings together with their compiling Lean witnesses and repairs.

### 1. Case 3 heading condition (`main.tex:294`)

- **Source location**: Section 3, Case 3 heading (`main.tex:294`).
- **Note**: The Case 3 heading states *"At least one among $c$ and $q$ is even and $c > 1$"*, whereas the intended hypothesis is $q > 1$ (as confirmed by the statement of `Theorem 1` at `main.tex:161–166`, the reminder inside Claim 3.5 at `main.tex:329`, and the concluding line at `main.tex:544`).
- **Lean witness**: `Papers.arxiv_2602_23954.erratum_case3_heading_c_eq_one_witness` in `Papers/arxiv_2602_23954/MainTheorem.lean` verifies that $(c, q) = (1, 2)$ satisfies `1 ≤ c`, `1 < q`, and `Even c ∨ Even q` while failing `1 < c`, and satisfies $R_2(1, 2) = 11 = (2 + 1)(1 + 2) + 1 + 1$.

### 2. Upper-range remark in Claim 3.1 (`main.tex:225`)

- **Source location**: Proof of Claim 3.1 (`main.tex:225`).
- **Note**: Under $x, y \in R = \{1, \dots, c + 1\}$ in Case 2 ($1 \le c$ even), the proof deduces $z = x + y + c \ge c + 2$ and concludes $z \in B = \{c + 2, \dots, 2c + 3\}$. However, for every even $c \ge 2$, taking $x = y = c + 1 \in R$ gives $z = 3c + 2 > 2c + 3$, so $z$ can exceed the interval $[1, 2c + 3]$.
- **Lean witness and repair**: `Papers.arxiv_2602_23954.erratum_claim31_upper_range_witness` verifies `2 * c + 3 < (c + 1) + (c + 1) + c` for all positive even $c$, while showing `c + 2 ≤ (c + 1) + (c + 1) + c`. In `Papers.arxiv_2602_23954.avoidsRadoSystem_linearCaseLowerColoring` (`Papers/arxiv_2602_23954/ParityAndLinearCase.lean`), the lower bound $z \ge c + 2$ alone already places $z$ outside $R$, so Claim 3.1 holds as stated.

### 3. Triple and typographical slips in Claim 3.5, Subcase 2 (`main.tex:328, 491, 499`)

- **Source locations**: Proof of Claim 3.5 (`main.tex:328, 491, 499`).
- **Note**:
  1. At `main.tex:491` (Subcase 2, `Odd c`, `Even q`, `1` red), the printed forcing step reads $(1, \tfrac{c+5}{2}, \tfrac{q(c+5)}{2} + c + 4)_c$, whereas $1 + \tfrac{c+5}{2} + c \neq \tfrac{q(c+5)}{2} + c + 4$ (for example, $1 + 3 + 1 = 5 \neq 11$ at $c = 1, q = 2$). The valid red premise is $\tfrac{q(c+5)}{2} + 3$ established on the immediately preceding line (`main.tex:490`), giving the triple $(1, \tfrac{q(c+5)}{2} + 3, \tfrac{q(c+5)}{2} + c + 4)_c$.
  2. At `main.tex:328`, the prose refers to the blue equation as $x + y = z$ rather than $x + qy = z$; at `main.tex:499`, the third entry of $(2c + 4, 2, 2c + 4)_q$ omits the leading $2q$ term from $2q + 2c + 4$.
- **Lean witness and repair**: `Papers.arxiv_2602_23954.erratum_claim34_line491_triple_mismatch` verifies the inequality at $(1, 2)$ and proves exact divisibility `2 ∣ q * (c + 5)` and the amended identity `1 + (q * (c + 5) / 2 + 3) + c = q * (c + 5) / 2 + c + 4` for all $c$ and even $q$.

### 4. Out-of-range forcing terms at $c = 1$ in Claim 3.5, Subcase 2 (`main.tex:501–502`)

- **Source location**: Proof of Claim 3.5, Subcase 2 (`Odd c`, `Even q`, `1` red, `main.tex:501–502`).
- **Note**: Lines 501–502 force colors on $4q$ and $4q + c + 1$ as elements of $[1, N]$ where $N = (q + 1)(c + 2) + c + 1$. When $c = 1$, $N = 3q + 5$, so $4q + c + 1 = 4q + 2 > 3q + 5$ for every even $q \ge 4$, and $4q > 3q + 5$ for every even $q \ge 6$.
- **Lean witness and repair**: `Papers.arxiv_2602_23954.erratum_claim34_four_mul_q_exceeds_bound` confirms `17 < 18` at $(c, q) = (1, 4)$ and `23 < 24` at $(c, q) = (1, 6)$ while verifying that `offDiagRado 1 4 = 17` and `offDiagRado 1 6 = 23` still hold. In `Papers/arxiv_2602_23954/GeneralBounds.lean`, `general_upper_odd_c_even_q_red_one_of_c_eq_one` handles $c = 1$ directly inside $[1, 3q + 5]$ (a 7-step chain for $q = 2$ and a 10-step chain ending at $(q - 3, q + 5, 2q + 3)_c$ for even $q \ge 4$), while `general_upper_odd_c_even_q_red_one_of_three_le_c` carries out the paper's 39-step chain for odd $c \ge 3$ where $4q + c + 1 \le N$ holds uniformly.

## Source & Attribution

- **Title**: *Off-diagonal Rado number for $x+y+c=z$ and $x+qy=z$*
- **Author(s)**: Rajat Adak, Yash Bakshi, L. Sunil Chandran, Saraswati Girish Nanoti
- **Copyright**: Copyright © 2026 Rajat Adak, Yash Bakshi, L. Sunil Chandran, Saraswati Girish Nanoti (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2602.23954> (`arXiv:2602.23954v1`); arXiv `math.CO` (2026-02-27)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, claims, the main theorem, and the `c = 0` boundary remarks in the compiled LaTeX source (`main.tex`, strictly prior to `\end{document}` and excluding commented draft material):

- **Shared foundation**: Built on `PaperLib.Combinatorics.Ramsey.OffDiagonalRado`, which supplies the general off-diagonal Rado number infrastructure (`Combinatorics.offDiagRadoNumber`, `Combinatorics.LinearEquation`, `Combinatorics.offDiagRadoNumber_self`, and `Combinatorics.offDiagRadoNumber_schurLinearEq_eq_five`). All paper-specific definitions and results live inside `namespace Papers.arxiv_2602_23954`.
- **Main theorem**: For positive integers `c ≥ 1` and `q ≥ 1`, `Papers.arxiv_2602_23954.offDiagRado_eq` proves that the two-color off-diagonal Rado number $R_2(c, q)$ for $x + y + c = z$ (red, color `0`) and $x + qy = z$ (blue, color `1`) equals:
  - `⊤` ($\infty$) when both $q$ and $c$ are odd;
  - $2c + 4$ when $q = 1$ and $c$ is even;
  - $(q + 1)(c + 2) + c + 1$ otherwise.
- **Proof-step formalization notes**: Every numbered claim (`Claim 3.1`–`Claim 3.5`) and `Theorem 1` holds verbatim under its intended hypotheses. Four proof-step and case-heading discrepancies in the source preprint are documented with compiling Lean witnesses and repairs in `## Formalization Notes`.

## Module Map

| Source section / result | Lean module | Main declarations |
|:--- |:--- |:--- |
| Shared off-diagonal Rado number foundation | `PaperLib/Combinatorics/Ramsey/OffDiagonalRado.lean` | `Combinatorics.LinearEquation`, `Combinatorics.offDiagRadoNumber`, `Combinatorics.offDiagRadoNumber_self`, `Combinatorics.offDiagRadoNumber_schurLinearEq_eq_five` |
| Sec. 1, Rado & off-diagonal Rado definitions (`main.tex:106–115`) | `Papers/arxiv_2602_23954/Defs.lean` | `Papers.arxiv_2602_23954.LinearEquation`, `Papers.arxiv_2602_23954.radoNumber`, `Papers.arxiv_2602_23954.offDiagonalRadoNumber`, `Papers.arxiv_2602_23954.offDiagonalRadoNumber_self`, `Papers.arxiv_2602_23954.schurLinearEq`, `Papers.arxiv_2602_23954.shiftSchurEq`, `Papers.arxiv_2602_23954.dilateSumEq`, `Papers.arxiv_2602_23954.offDiagRado`, `Papers.arxiv_2602_23954.AvoidsRadoSystem` |
| Sec. 3, Case 1 (`c, q` odd) & Case 2 (`q = 1`, `c` even; Claims 3.1–3.2, `main.tex:170–292`) | `Papers/arxiv_2602_23954/ParityAndLinearCase.lean` | `Papers.arxiv_2602_23954.parityColoring`, `Papers.arxiv_2602_23954.offDiagRado_eq_top_of_odd`, `Papers.arxiv_2602_23954.linearCaseLowerColoring`, `Papers.arxiv_2602_23954.two_mul_add_four_le_offDiagRado_one`, `Papers.arxiv_2602_23954.offDiagRado_one_le_two_mul_add_four`, `Papers.arxiv_2602_23954.offDiagRado_one_eq_of_even`, `Papers.arxiv_2602_23954.offDiagRado_zero_one_ne_four` |
| Sec. 3, Case 3 (`q > 1`, `c` or `q` even; Claims 3.4–3.5, `main.tex:293–548`) | `Papers/arxiv_2602_23954/GeneralBounds.lean` | `Papers.arxiv_2602_23954.generalLowerColoring`, `Papers.arxiv_2602_23954.add_one_le_offDiagRado_of_one_lt_q`, `Papers.arxiv_2602_23954.offDiagRado_le_of_one_lt_q`, `Papers.arxiv_2602_23954.offDiagRado_eq_of_one_lt_q`, `Papers.arxiv_2602_23954.offDiagRado_zero_three_ne_nine` |
| Sec. 3, Theorem 1 (`main.tex:150–168`, `549–550`) & formalization notes witnesses | `Papers/arxiv_2602_23954/MainTheorem.lean` | `Papers.arxiv_2602_23954.offDiagRado_eq`, `Papers.arxiv_2602_23954.exists_nontrivial_offDiagRado_branch_witnesses`, `Papers.arxiv_2602_23954.offDiagRado_branch_separation`, `Papers.arxiv_2602_23954.erratum_*` |
| Umbrella export | `Papers/arxiv_2602_23954.lean` | Re-exports all four paper modules inside `namespace Papers.arxiv_2602_23954` |
