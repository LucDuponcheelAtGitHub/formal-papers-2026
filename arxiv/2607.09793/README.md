# A Counterexample to a Subadditivity Conjecture of Cohen for Sophie Germain Cyclic Numbers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Josué Alexander Ibarra, *"A counterexample to a subadditivity conjecture of Cohen for Sophie Germain cyclic numbers"* (`arXiv:2607.09793`).

## Source & Attribution

- **Title**: *A counterexample to a subadditivity conjecture of Cohen for Sophie Germain cyclic numbers*
- **Author(s)**: Josué Alexander Ibarra
- **Copyright**: Copyright © 2026 Josué Alexander Ibarra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.09793 (`arXiv:2607.09793v1`, submitted 2026-07-09, updated 2026-07-14; unversioned in local source metadata); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, statements, computations, and proofs in `arXiv:2607.09793` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), without external axioms or `native_decide`:

1. **Cyclic integers and Szele's characterization**: Definition of cyclic integers $n \ge 1$ via $\gcd(n, \varphi(n)) = 1$ (OEIS A003277), structural properties (squarefreeness, divisor closure, multiplicativity, and uniqueness of $2$ among even cyclic integers), initial enumeration on $[1, 23]$, and a proof in both directions of Szele's 1947 theorem that $\gcd(n, \varphi(n)) = 1$ holds if and only if every group of order $n$ is cyclic.
2. **Sophie Germain cyclic numbers and counting API**: Definition of Sophie Germain cyclic integers (both $n$ and $2n + 1$ cyclic, OEIS A397387), the counting function $C_\sigma(N)$ on $[1, N]$, its equivalence with `Nat.count` below $N + 1$ and `Set.ncard`, interval splitting across $(A, B]$, and the initial enumeration on $[1, 31]$ giving $C_\sigma(31) = 10$.
3. **Counterexample to Cohen's Conjecture 66 and exact verification**: Formalization of Cohen's subadditivity conjecture $C_\sigma(m + n) \le C_\sigma(m) + C_\sigma(n)$ for $1 \le m \le n$ and its window-density reformulation, the worked factorization $2 \cdot 3929 + 1 = 7859 = 29 \cdot 271$ ($\varphi(7859) = 7560$), exact enumeration of the eleven Sophie Germain cyclic integers in $(3928, 3959]$, the window comparison $C_\sigma(3959) = C_\sigma(3928) + 11 > C_\sigma(31) + C_\sigma(3928)$ at $(m, n) = (31, 3928)$ within $m, n \le 10^6$, kernel-checked cumulative counts $C_\sigma(598) = 120$, $C_\sigma(3928) = 686$, and $C_\sigma(3959) = 697$, and a companion refutation of Cohen's Conjecture 65 for ordinary cyclic numbers.

## Section-to-Module Mapping

| Source Section (`arXiv:2607.09793`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Abstract & Section 1 (Cyclic and Sophie Germain cyclic numbers, Szele's theorem, OEIS A003277 & A397387) | `Papers/arxiv-2607.09793/CyclicNumbers.lean` | `IsCyclicNumber`, `isCyclicNumber_iff_forall_finite_group_isCyclic`, `isCyclicNumber_iff_forall_group_isCyclic`, `IsSophieGermainCyclic`, `sophieGermainCyclicCount`, `sophieGermainCyclicCount_thirtyOne` |
| Section 1 (Conjecture 66 & Theorem 1) | `Papers/arxiv-2607.09793/Counterexample.lean` | `CohenConjecture66`, `counterexample_cohen_conjecture_66`, `not_cohenConjecture66`, `exists_counterexample_cohen_conjecture_66_le_ten_pow_six` |
| Section 2 (Window analysis on $(3928, 3959]$ & worked example $n = 3929$) | `Papers/arxiv-2607.09793/Counterexample.lean` | `cohenConjecture66_iff_window`, `totient_7859`, `isSophieGermainCyclic_3929`, `filter_isSophieGermainCyclic_Ioc_3928_3959`, `sophieGermainCyclicCount_3959_eq_add_eleven`, `sophieGermainCyclicCount_add_lt_31_3928` |
| Section 3 & Remark (`Nat.count` formulation, $C_\sigma(598) = 120$, cumulative counts, Conjecture 65) | `Papers/arxiv-2607.09793/CyclicNumbers.lean`, `Papers/arxiv-2607.09793/Counterexample.lean` | `sophieGermainCyclicCount_eq_count`, `sophieGermainCyclicCount_598`, `sophieGermainCyclicCount_3928`, `sophieGermainCyclicCount_3959`, `cyclicNumberCount`, `CohenConjecture65`, `not_cohenConjecture65` |
| Paper Umbrella | `Papers/arxiv-2607.09793.lean` | Re-exports `CyclicNumbers` and `Counterexample` |
