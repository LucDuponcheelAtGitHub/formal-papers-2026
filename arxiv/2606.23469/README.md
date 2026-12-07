# Beating the Ahlswede–Khachatrian Bound for the Erdős–Frankl–Pach Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Tuan Tran and Zixiang Xu, *"Beating the Ahlswede–Khachatrian bound for the Erdős–Frankl–Pach problem"* (`arXiv:2606.23469`, 2026-06-22), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Source & Attribution

- **Title**: *Beating the Ahlswede--Khachatrian bound for the Erdős--Frankl--Pach problem*
- **Author(s)**: Tuan Tran, Zixiang Xu
- **Copyright**: Copyright © 2026 Tuan Tran, Zixiang Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.23469 (`arXiv:2606.23469v1`); arXiv math.CO (2026), submitted 2026-06-22 (`improved_lower_bounds_frankl_pach.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Main Results

For $d \ge 0$ and $n \ge 0$, let $M_d(n)$ (`Finset.efpExtremal d n`) denote the maximum cardinality of a $(d+1)$-uniform set family $\mathcal{F} \subseteq \binom{[n]}{d+1}$ with VC-dimension $\mathrm{VC}(\mathcal{F}) \le d$. In 1997, Ahlswede and Khachatrian constructed a $(d+1)$-uniform family of size
$$\mathrm{AK}_d(n) = \binom{n-1}{d} + \binom{n-4}{d-2}$$
with $\mathrm{VC}(\mathcal{F}) \le d$, disproving the 1980s star conjecture of Erdős and Frankl–Pach. In 2007, Mubayi and Zhao conjectured that $M_d(n) = \mathrm{AK}_d(n)$ for every fixed $d \ge 2$ and all sufficiently large $n$ (confirmed for $d = 2$ and $n \ge 7$ by Wang, Xu, and Zhang).

Tran and Xu disprove the Mubayi–Zhao conjecture for **every** $d \ge 3$ via an explicit $6$-point core gadget $\mathcal{B} = \bigsqcup_{i=1}^6 \mathcal{B}_i$ on $[6]$ with level sizes $(1, 5, 11, 13, 6, 1)$ and two missing $4$-element core patterns $R_1 = 1245$ and $R_2 = 2356$ that host recursive $(d-3)$-uniform families $\mathcal{H}_1, \mathcal{H}_2$ on $[n] \setminus [6]$:

1. **Missing-Trace Criterion (`Fact 2.1`)**: Every $(d+1)$-uniform family $\mathcal{F}$ in which each $F \in \mathcal{F}$ contains a subset $T_F \subseteq F$ absent from the trace $\mathrm{Tr}_{\mathcal{F}}(F)$ satisfies $\mathrm{VC}(\mathcal{F}) \le d$ (`Finset.vcDim_le_of_forall_exists_subset_notMem_trace`, `Papers.arxiv_2606_23469.missing_trace_vcDim_le`).
2. **General Recursive Construction (`Section 2`, `Proposition 2.2`)**: For $n \ge 6$, $d \ge 4$, and $(d-3)$-uniform families $\mathcal{H}_1, \mathcal{H}_2$ on $\mathrm{Fin}\,(n-6)$ with $\mathrm{VC}(\mathcal{H}_i) \le d - 4$, the family $\mathcal{F}_6 = \mathrm{generalFamily}$ is $(d+1)$-uniform, has cardinality
   $$|\mathcal{F}_6| = \binom{n-1}{d} + \binom{n-4}{d-2} + \binom{n-6}{d-3} + |\mathcal{H}_1| + |\mathcal{H}_2|,$$
   and satisfies $\mathrm{VC}(\mathcal{F}_6) \le d$ via the explicit certificate map $\sigma : \mathcal{B} \setminus \{1345, 3456\} \to 2^{[6]}$ and missing-trace checks on $\{1345, 3456, R_1, R_2\}$.
3. **$4$-Uniform Construction (`Appendix A`, `Theorem 1.2(i)`)**: Omitting the recursive parts yields a $4$-uniform family $\mathcal{F}_3$ (`threeUniformFamily`) on $n \ge 6$ vertices with $\mathrm{VC}(\mathcal{F}_3) \le 3$ and size $\binom{n-1}{3} + n - 3$, establishing
   $$M_3(n) \ge \binom{n-1}{3} + n - 3 \qquad (n \ge 6).$$
4. **Recursive Lower Bound & Mubayi–Zhao Disproof (`Theorem 1.2(ii)`)**: For every $d \ge 4$ and $n \ge 2d$,
   $$M_d(n) \ge \binom{n-1}{d} + \binom{n-4}{d-2} + \binom{n-6}{d-3} + 2 M_{d-4}(n-6).$$
   Consequently, $M_d(n) \ge \mathrm{AK}_d(n) + \binom{n-6}{d-3} > \mathrm{AK}_d(n)$ for all $d \ge 3$ and $n \ge 2d$ (`ahlswedeKhachatrianBound_lt_efpExtremal`), refuting `Finset.MubayiZhaoConjecture` (`not_mubayiZhaoConjecture`), and yielding the $d = 6, n \ge 13$ seed bound `efpExtremal_six_seed_bound` via $M_2(n-6) \ge \mathrm{AK}_2(n-6)$.
5. **Open $4$-Uniform Conjecture (`Conjecture 3.1`) & $1$-Based Correspondence**: Formalizes `Finset.ErdosFranklPachThreeUniformConjecture` ($M_3(n) = \binom{n-1}{3} + n - 3$ for sufficiently large $n$), proves its equivalence to the asymptotic upper bound `erdosFranklPachThreeUniformConjecture_iff_le`, establishes full equivalence with $1$-based families on `Finset.Icc 1 n` (`main_theorem_icc`, `card_le_efpExtremal_of_subset_icc`, `exists_subset_icc_eq_efpExtremal`), and verifies concrete witnesses at $(n, d) = (6, 3), (8, 3), (8, 4), (13, 6)$ (`intended_domain_witnesses`).

## Module Structure

| Paper Section / Topic | Module | Key Declarations |
|:--- |:--- |:--- |
| Extremal function $M_d(n)$, `Fact 2.1`, $\mathrm{AK}_d(n)$, conjectures | `PaperLib.Combinatorics.SetFamily.ErdosFranklPach` | `Finset.efpExtremal`, `Finset.vcDim_le_of_forall_exists_subset_notMem_trace`, `Finset.ahlswedeKhachatrianBound_le_efpExtremal`, `Finset.MubayiZhaoConjecture`, `Finset.ErdosFranklPachThreeUniformConjecture` |
| $6$-point core $\mathcal{B}$, patterns $R_1, R_2$, certificate $\sigma$, binomial identities | `Papers.arxiv_2606_23469.CoreGadget` | `coreB`, `coreR1`, `coreR2`, `coreSigma`, `coreSigma_certificate`, `liftPair`, `core_binomial_sum_four_le`, `core_binomial_sum_three` |
| General family $\mathcal{F}_6$, cardinality, `Proposition 2.2` ($\mathrm{VC}(\mathcal{F}_6) \le d$) | `Papers.arxiv_2606_23469.Construction` | `missing_trace_vcDim_le`, `generalFamily`, `sized_generalFamily`, `card_generalFamily`, `vcDim_generalFamily_le` |
| `Appendix A` ($\mathcal{F}_3$), `Theorem 1.2(i)–(ii)`, Mubayi–Zhao disproof, $d=6$ seed, `Conjecture 3.1`, $[n] = [1,n]$ bridge | `Papers.arxiv_2606_23469.MainTheorems` | `threeUniformFamily`, `vcDim_threeUniformFamily_le`, `main_theorem`, `ahlswedeKhachatrianBound_lt_efpExtremal`, `not_mubayiZhaoConjecture`, `efpExtremal_six_seed_bound`, `main_theorem_icc`, `intended_domain_witnesses` |
| Top-level paper export | `Papers.arxiv_2606_23469` | Public re-export of all paper modules |
