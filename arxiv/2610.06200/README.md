# Formalization of arXiv:2610.06200v1 (*On Reversible Rings, Their Generalization and Quasi-Idempotent Elements*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Corollary 2.11 (`main.tex`, lines 368–373)

- **Source location (`arXiv:2610.06200v1`)**: Section 2, Corollary 2.11 (`main.tex`, lines 368–373, citing M. Saad and M. Zailaee, *An Idempotent-Based Generalization of Semicommutative Rings*, Mathematics 14(11):1837, 2026, Theorem 1).
- **Note**: The displayed statement of Corollary 2.11 reads:
  > *A ring $R$ is semi-commutative if and only if for every $a, b \in R$ such that $ab$ is an idempotent, we have that $(k - ab)aRb(k - ab) = 0$.*

  Here the symbol $k$ is not bound by the hypotheses of Corollary 2.11 (carried over typographically from Theorem 2.10, , where $(ab)^2 = k(ab)$ for a central unit $k \in R$). As confirmed immediately by the accompanying proof on line 372 (*"The proof is direct by setting $k = 1$ in the proof of Theorem 2.10"*) and by Saad–Zailaee (2026, Theorem 1), the intended factor for idempotent products $ab$ is $1 - ab$, i.e., $(1 - ab)aRb(1 - ab) = 0$.
- **Lean counterexample to the literal unbound-$k$ expression**: `Ring.not_isSemicommutative_iff_sub_mul_eq_zero_int` in [`SemicommutativeIDomain.lean`](Papers/arxiv_2610_06200/SemicommutativeIDomain.lean) verifies on the commutative (hence semicommutative) unital ring $R = \mathbb{Z}$ that even for the central unit $k = -1 \in \mathbb{Z}$, taking $a = b = r = 1$ gives an idempotent product $ab = 1$ with
  $$(-1 - 1 \cdot 1) \cdot 1 \cdot 1 \cdot 1 \cdot (-1 - 1 \cdot 1) = 4 \neq 0,$$
  so the equivalence fails if $k$ is not specialized to $1$.
- **Formalized statement**: `Ring.isSemicommutative_iff_one_sub_mul_eq_zero` in [`SemicommutativeIDomain.lean`](Papers/arxiv_2610_06200/SemicommutativeIDomain.lean) proves the intended $k = 1$ characterization for every unital associative ring $R$:
  $$\text{$R$ is semicommutative} \iff \forall a, b \in R,\; (ab)^2 = ab \implies \forall r \in R,\; (1 - ab) a r b (1 - ab) = 0.$$

## Source & Attribution

- **Title**: *On Reversible Rings, Their Generalization and Quasi-Idempotent Elements*
- **Author**: Vivek Bhabani Lama (Department of Mathematics, Indian Institute of Technology Kharagpur)
- **Copyright**: Copyright © 2026 Vivek Bhabani Lama, retained under Creative Commons Attribution 4.0 International (`CC BY 4.0`).
- **Source**: https://arxiv.org/abs/2610.06200 (`arXiv:2610.06200v1`, `math.RA`, 2026-10-05; TeX source in `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed on an "as-is" and "as-available" basis without warranties or representations of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2610_06200.lean` and `Papers/arxiv_2610_06200/*.lean`) together with `README.md` are an AI-generated formalization adapted from `arXiv:2610.06200v1`, translating and formalizing its mathematical definitions, theorems, corollaries, examples, and proofs in Lean 4. No endorsement by, or affiliation with, the original author is implied.

## Mathematical Scope

This directory provides a formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of every definition, remark, example, theorem, and corollary in `arXiv:2610.06200v1`. Zero `megatheorem` axioms and zero conditional or open-conjecture hypotheses are used.

Following the paper's standing convention (`main.tex`, line 279), all ring-theoretic statements are formulated over general unital associative rings `[Ring R]` without commutativity restrictions. Canonical upstream structures are reused directly:

- `IsIdempotentElem`, `IsUnit`, `Subring.center`, `TwoSidedIdeal.span`, `Quaternion`, and `Matrix` from `Mathlib`.
- `Ring.IsReversible` and `Ring.IsSemicommutative` from `PaperLib.RingTheory.Nilpotent.ReducedHierarchy`, together with `Matrix.IsUpperTriangular` and `Matrix.IsStrictlyUpperTriangular` from `PaperLib.RingTheory.Nilpotent.UpperTriangular`.

One minor typographical statement discrepancy in Corollary 2.11 (where `k` appears unbound in place of `1`, as noted in the paper's own proof `"by setting k = 1"`) is documented in `## Formalization Notes` alongside a machine-checked counterexample on `ℤ` and the intended `k = 1` theorem.

## Module Structure

| Module | Scope |
|:--- |:--- |
| [`Papers/arxiv_2610_06200.lean`](Papers/arxiv_2610_06200/) | Paper umbrella module (`Papers.arxiv_2610_06200`) re-exporting all three submodules |
| [`QuasiIdempotent.lean`](Papers/arxiv_2610_06200/QuasiIdempotent.lean) | Quasi-idempotent elements (`Ring.IsQuasiIdempotentElem`), central-unit normalization to idempotents, invariance under `RingEquiv`/`MulOpposite`/`Prod`, Remark 2.2, Example 2.3, and benchmarks on `Quaternion ℤ × Quaternion ℤ` and `ℤ` |
| [`Reversible.lean`](Papers/arxiv_2610_06200/Reversible.lean) | Idempotent and quasi-idempotent characterizations of `Ring.IsReversible` (Theorem 2.5, Theorem A / Theorem 2.6), i-reversible rings (`Ring.IsIReversible`, `Ring.IsReversible.toIsIReversible`), Theorem B / Theorem 2.8, and separation witnesses on `Quaternion ℤ`, `Matrix.constDiagUpperTri3Int`, and `Matrix (Fin 3) (Fin 3) ℤ` |
| [`SemicommutativeIDomain.lean`](Papers/arxiv_2610_06200/SemicommutativeIDomain.lean) | Quasi-idempotent and idempotent characterizations of `Ring.IsSemicommutative` (Theorem 2.10, Corollary 2.11 + `ℤ` counterexample), i-domains (`Ring.IsIDomain`, `Ring.instIsIDomainOfNoZeroDivisors`), Theorem 2.13, and witnesses on `Quaternion ℤ`, `ZMod 4`, and `ℤ × ℤ` |

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Mathematical Statement | Lean Module & Declarations |
|:--- |:--- |:--- |
| Definition 2.1 (, L280–L283) | Quasi-idempotent element $e^2 = k e$ for a central unit $k \in R$ | `QuasiIdempotent.lean`: `Ring.IsQuasiIdempotentElem`, `Ring.isQuasiIdempotentElem_iff`, `Ring.isQuasiIdempotentElem_iff_mul_self`, `Ring.isQuasiIdempotentElem_iff_centerUnits` |
| Remark 2.2 (, L284–L286) | Every idempotent (in particular $0$ and $1$) is quasi-idempotent with $k = 1$ | `QuasiIdempotent.lean`: `IsIdempotentElem.isQuasiIdempotentElem`, `Ring.IsQuasiIdempotentElem.zero`, `Ring.IsQuasiIdempotentElem.one` |
| Example 2.3 (L291–L293) | For idempotent $e$ and central unit $k$ with $e \neq k e$, $x = e k$ is quasi-idempotent and not idempotent | `QuasiIdempotent.lean`: `IsIdempotentElem.isQuasiIdempotentElem_mul_of_mem_center`, `IsIdempotentElem.not_isIdempotentElem_mul_of_ne`, `IsIdempotentElem.isQuasiIdempotentElem_and_not_isIdempotentElem_mul`, `Quaternion.isQuasiIdempotentElem_prod_neg_one_zero` |
| Definition 2.4 (L256, L297–L299) | Reversible ring ($a b = 0 \implies b a = 0$) | `PaperLib.RingTheory.Nilpotent.ReducedHierarchy`: `Ring.IsReversible`, `Ring.isReversible_iff` |
| Theorem 2.5 (, L258, L304–L306) | $R$ is reversible iff $a b$ idempotent implies $b a$ idempotent | `Reversible.lean`: `Ring.IsReversible.isIdempotentElem_mul_comm`, `Ring.isReversible_iff_isIdempotentElem_mul_comm` |
| Theorem A / Theorem 2.6 (, L261–L262, L310–L321) | $R$ is reversible iff $a b$ quasi-idempotent implies $b a$ quasi-idempotent | `Reversible.lean`: `Ring.IsReversible.isQuasiIdempotentElem_mul_comm`, `Ring.isReversible_iff_isQuasiIdempotentElem_mul_comm` |
| Definition 2.7 & Introduction (L265–L266, L325–L327) | i-reversible ring ($a b$ nonzero idempotent implies $b a$ idempotent); every reversible ring is i-reversible | `Reversible.lean`: `Ring.IsIReversible`, `Ring.isIReversible_iff`, `Ring.isIReversible_of_isReversible`, `Ring.IsReversible.toIsIReversible`, `Matrix.isIReversible_and_not_isReversible_constDiagUpperTri3Int` |
| Theorem B / Theorem 2.8 (, L270–L271, L328–L353) | $R$ is i-reversible iff $a b$ nonzero quasi-idempotent implies $b a$ quasi-idempotent | `Reversible.lean`: `Ring.IsIReversible.isQuasiIdempotentElem_mul_comm_of_ne_zero`, `Ring.isIReversible_iff_isQuasiIdempotentElem_mul_comm` |
| Definition 2.9 (L357–L359) | Semicommutative ring ($a b = 0 \implies a R b = 0$) | `PaperLib.RingTheory.Nilpotent.ReducedHierarchy`: `Ring.IsSemicommutative`, `Ring.isSemicommutative_iff` |
| Theorem 2.10 (, L360–L365) | $R$ is semicommutative iff $(k - a b) a R b (k - a b) = 0$ for quasi-idempotent $a b$ with $(a b)^2 = k(a b)$ | `SemicommutativeIDomain.lean`: `Ring.isSemicommutative_iff_sub_mul_center_unit_eq_zero`, `Ring.isSemicommutative_iff_exists_center_unit_sub_mul_eq_zero` |
| Corollary 2.11 (L368–L373) | $R$ is semicommutative iff $(1 - a b) a R b (1 - a b) = 0$ whenever $a b$ is idempotent | `SemicommutativeIDomain.lean`: `Ring.isSemicommutative_iff_one_sub_mul_eq_zero`, `Ring.not_isSemicommutative_iff_sub_mul_eq_zero_int` |
| Definition 2.12 (L377–L379) | i-domain ($a b$ idempotent implies $a \in I(b)$ or $b \in I(a)$ for two-sided principal ideals) | `SemicommutativeIDomain.lean`: `Ring.IsIDomain`, `Ring.isIDomain_iff`, `Ring.instIsIDomainOfNoZeroDivisors` |
| Theorem 2.13 (L381–L387) | $R$ is an i-domain iff $a b$ quasi-idempotent implies $a \in I(b)$ or $b \in I(a)$ | `SemicommutativeIDomain.lean`: `Ring.IsIDomain.mem_span_or_mem_span_of_isQuasiIdempotentElem_mul`, `Ring.isIDomain_iff_isQuasiIdempotentElem_mul` |
