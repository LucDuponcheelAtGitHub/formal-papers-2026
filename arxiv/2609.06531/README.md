# A Counterexample to the Gowers $U^k$ Uncertainty Conjecture for $k \ge 6$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Iana Vranesko
- **Source**: `arXiv:2609.06531v1` (`Gowers_Counterexample_k6.tex`)
- **Umbrella module**: `Papers.arxiv_2609_06531` (`Papers/arxiv_2609_06531.lean`)

## Formalization Notes

- **Paper**: Iana Vranesko, *A counterexample to the Gowers $U^k$ uncertainty conjecture for $k \ge 6$* (`arXiv:2609.06531v1`, `Gowers_Counterexample_k6.tex`).
- **Status**: All proved theorems, propositions, lemmas, and remark identities in `arXiv:2609.06531v1` hold as stated without modification. One wording discrepancy in the equality clause of the open restricted conjecture in Section 4 is recorded below.

---

### 1. Conjecture 4.1 (`Gowers_Counterexample_k6.tex`, lines 356–358, `arXiv:2609.06531v1`)

#### Source statement

Immediately after introducing the signal-free minimum-weight set reformulation Eq. (10) (lines 350–353),
\[
  T_k(\Sigma) \ge \left(\frac{N^d}{m(\Sigma)}\right)^{k + 1}
  \qquad \text{for every nonempty } \Sigma \subseteq \mathbb{Z}_N^d,
\]
Conjecture 4.1 (lines 356–358) states:

> *Conjecture 1.2 holds for $2 \le k \le 5$, with equality if and only if $\Sigma$ is a coset of a subgroup of $\mathbb{Z}_N^d$.*

#### Note

Read literally at the signal level of Conjecture 1.2 (lines 115–120), where $f : \mathbb{Z}_N^d \to \mathbb{C}$ is an arbitrary nonzero signal with physical support $E = \mathrm{supp}(f)$ and Fourier support $\Sigma = \mathrm{supp}(\hat{f})$, the "if" direction of the equality clause fails for every $k \ge 2$ (including the proved case $k = 2$). Specifically, whenever $\Sigma$ is a coset of a subgroup $K \le \mathbb{Z}_N^d$, one has $\|1_\Sigma\|_{U^k}^{2^k / (k + 1)} = |K| / N^d = |\Sigma| / N^d$, so
\[
  |E| \cdot \|1_\Sigma\|_{U^k}^{2^k / (k + 1)} = \frac{|E| \cdot |\Sigma|}{N^d},
\]
which equals $1$ only when $f$ also achieves equality in the Donoho–Stark inequality $N^d \le |E| \cdot |\Sigma|$ (that is, when $f$ is a nonzero modulated multiple of the indicator function of a coset of a subgroup, as noted in Section 1, line 86).

Concretely, for $N = 3$ and $d = 1$, the nonzero signal $f = 2\delta_0 + \delta_1 + \delta_2 : \mathbb{Z}_3^1 \to \mathbb{C}$ satisfies $N \ge 2$, $d \ge 1$, $E = \mathbb{Z}_3^1$ ($|E| = 3$), and $\hat{f} = \frac{1}{\sqrt{3}}(4\delta_0 + \delta_1 + \delta_2)$, so $\Sigma = \mathbb{Z}_3^1$ is a coset of $\mathbb{Z}_3^1$, yet $|E| \cdot \|1_\Sigma\|_{U^k}^{2^k / (k + 1)} = 3 \ne 1$ for every $k$.

By contrast, in the signal-free minimum-weight set formulation Eq. (10) on lines 350–353 immediately preceding Conjecture 4.1, equality $T_k(\Sigma) = (N^d / m(\Sigma))^{k + 1}$ *is* a property of $\Sigma$ alone and holds at $k = 2$ if and only if $\Sigma$ is a coset of a subgroup of $\mathbb{Z}_N^d$.

#### Counterexample and Equivalent Amended Formulations in Lean

In `Papers/arxiv_2609_06531/SurvivingCases.lean`:

1. **Counterexample to the literal signal-level wording**:
   - `Papers.arxiv_2609_06531.LiteralRestrictedSignalConjectureAt` and `Papers.arxiv_2609_06531.LiteralRestrictedSignalConjecture` encode the literal signal-level statement.
   - `Papers.arxiv_2609_06531.cosetFourierNonExtremalSignal : (Fin 1 → ZMod 3) → ℂ` defines $f = 2\delta_0 + \delta_1 + \delta_2$ on $\mathbb{Z}_3^1$ ($N = 3 \ge 2$, $d = 1 \ge 1$), and `Papers.arxiv_2609_06531.not_literalRestrictedSignalConjectureAt` / `Papers.arxiv_2609_06531.not_literalRestrictedSignalConjecture` prove that its Fourier support is the coset $\mathbb{Z}_3^1$ while $|E| \cdot \|1_\Sigma\|_{U^k}^{2^k / (k + 1)} = 3 \ne 1$ for every $k$ (in particular at $k = 2$).
2. **Set-level and signal-level amended formulations (proved equivalent for all $k$ and proved unconditionally at $k = 2$)**:
   - `Papers.arxiv_2609_06531.RestrictedSetUncertaintyAt` / `Papers.arxiv_2609_06531.RestrictedSetUncertaintyConjecture`: formulates Conjecture 4.1 on Eq. (10) with equality $T_k(\Sigma) = (N^d / m(\Sigma))^{k + 1}$ iff $\Sigma$ is an additive coset (`Finset.IsAddCoset`), proved unconditionally at $k = 2$ in `Papers.arxiv_2609_06531.restrictedSetUncertaintyAt_two`.
   - `Papers.arxiv_2609_06531.RestrictedSignalUncertaintyAt` / `Papers.arxiv_2609_06531.RestrictedSignalUncertaintyConjecture`: formulates Conjecture 4.1 on signals $f \ne 0$ with equality $1 = |E| \cdot \|1_\Sigma\|_{U^k}^{2^k / (k + 1)}$ iff $f$ is a modulated coset indicator (`ZMod.IsModulatedCosetIndicator`), proved unconditionally at $k = 2$ in `Papers.arxiv_2609_06531.restrictedSignalUncertaintyAt_two`.
   - `Papers.arxiv_2609_06531.restrictedSignalUncertaintyAt_iff_restrictedSetUncertaintyAt` and `Papers.arxiv_2609_06531.restrictedSignalUncertaintyConjecture_iff_restrictedSetUncertaintyConjecture` prove that these two amended formulations are logically equivalent at every order $k$.

## Source & Attribution

- **Title**: *A counterexample to the Gowers $U^k$ uncertainty conjecture for $k\ge 6$*
- **Author(s)**: Iana Vranesko
- **Copyright**: Copyright © 2026 Iana Vranesko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.06531v1 (`arXiv:2609.06531v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, and remark identities of `arXiv:2609.06531v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no imported megatheorems and no unformalized sections. Open conjectures discussed in the paper (such as the unresolved cases $3 \le k \le 5$ of the higher-order Gowers $U^k$ uncertainty problem) are formalized as `Prop` definitions (`ZMod.GowersUncertaintyConjectureAt`, `Papers.arxiv_2609_06531.RestrictedSetUncertaintyConjecture`, `Papers.arxiv_2609_06531.RestrictedSignalUncertaintyConjecture`).

Specifically, the formalization proves unconditionally under standard Lean axioms:
- the Donoho–Stark uncertainty inequality $N^d \le |E| \cdot |\Sigma|$ with its Matolcsi–Szűcs modulated-coset equality characterization (`ZMod.donoho_stark_uncertainty`, `ZMod.donoho_stark_eq_iff`), together with the $k = 2$ additive energy uncertainty inequality $N^d \le |E| \cdot \Lambda_2(\Sigma)^{1/3}$ / $1 \le |E| \cdot \|1_\Sigma\|_{U^2}^{4/3}$ and its equality rigidity (`ZMod.additive_energy_uncertainty`, `ZMod.gowers_u2_uncertainty`, `ZMod.gowers_u2_uncertainty_eq_iff`, `ZMod.gowersUncertaintyConjectureAt_two`);
- **Theorem 1.3**: for $f = \delta_0 - \delta_1$ on $\mathbb{Z}_3$, $|E| \cdot \|1_\Sigma\|_{U^k}^{2^k / (k + 1)} = \frac{2}{3}(2(k + 1))^{1 / (k + 1)}$, which decreases strictly to $2 / 3$ as $k \to \infty$ and is strictly less than $1$ if and only if $k \ge 6$, refuting Conjecture 1.2 for every $k \ge 6$ (`Papers.arxiv_2609_06531.counterexample_zmod_three_main`, `Papers.arxiv_2609_06531.not_gowersUncertaintyConjectureAt_of_six_le`, `Papers.arxiv_2609_06531.not_gowersUncertaintyConjecture`);
- **Theorem 1.4**: for every prime $p \ge 3$ and $f = \delta_0 - \delta_1$ on $\mathbb{Z}_p$, $\lim_{k \to \infty} |E| \cdot \|1_\Sigma\|_{U^k}^{2^k / (k + 1)} = 2 / p$, violating Conjecture 1.2 for all sufficiently large $k$ (`Papers.arxiv_2609_06531.tendsto_twoPointDiffProd_prime_uncertainty`, `Papers.arxiv_2609_06531.tendsto_twoPointDiff_prime_uncertainty`, `Papers.arxiv_2609_06531.exists_prime_counterexample_threshold`);
- **Lemma 2.2**, **Lemma 2.3**, and **Proposition 3.1**: the subset-sum cube-count identities, the exact count $T_k(\{1, 2\}) = 2(k + 1)$ in $\mathbb{Z}_3$, the iterated Cauchy–Davenport polynomial bound $T_k(\mathbb{Z}_p \setminus \{0\}) \le p^p k^{p - 2}$, and the maximal-coset lower bound and polynomial-growth limit mechanism;
- **Section 4 reformulations, sharp exponents, and $U^3$ self-duality**: the minimum Fourier weight reformulation (`ZMod.minFourierWeight`, `ZMod.gowersUncertaintyConjectureAt_iff_minFourierWeight`), the sharp admissible exponent sequence $e_k$ (`Papers.arxiv_2609_06531.sharpGowersExponent`, attaining $e_2 = 4 / 3$ and $e_k < 2^k / (k + 1)$ for $k \ge 6$, together with the prime-family logarithmic upper bound), and exact Fourier self-duality $\|\hat{f}\|_{U^3}^8 = \|f\|_{U^3}^8$ via $H_3 = L_3$ (`ZMod.cubeSubgroup_eq_dualCubeSubgroup_iff`, `ZMod.gowersNorm_three_prodDFT`, `Papers.arxiv_2609_06531.gowersUncertaintyConjectureAt_three_iff_dual`).

See `## Formalization Notes` for a note on the equality condition in Conjecture 4.1.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Contents |
|:--- |:--- |:--- |
| General foundations (Sections 1–4) | `PaperLib.Combinatorics.Additive.GowersUncertainty` (`CubeCount`, `SelfDuality`, `Uncertainty`) | Combinatorial $k$-cube counts $T_k(A)$, subset sums $S(h)$, maximal coset size $c(A)$, unitary DFT on $(\mathbb{Z}/N\mathbb{Z})^d$, Donoho–Stark & Matolcsi–Szűcs rigidity, $k = 2$ additive energy uncertainty, canonical conjecture predicates, minimum Fourier weight $m(\Sigma)$, and $U^3$ self-duality |
| Sections 1 & 2 | `Papers.arxiv_2609_06531.Z3Counterexample` | Two-point signal $f = \delta_0 - \delta_1$, Lemma 2.2, Lemma 2.3 ($T_k(\{1, 2\}) = 2(k + 1)$), Theorem 1.3 (closed form, strict monotonicity, limit $2 / 3$, $< 1 \iff k \ge 6$, refutation for $k \ge 6$), and Section 2 table evaluations |
| Theorem 1.4 & Section 3 | `Papers.arxiv_2609_06531.PrimeMechanism` | Iterated Cauchy–Davenport subset-sum bound, polynomial bound $T_k(\mathbb{Z}_p \setminus \{0\}) \le p^p k^{p - 2}$, Proposition 3.1, Theorem 1.4 ($\lim_{k \to \infty} = 2 / p$ and eventual failure), and Remarks 3.2–3.3 |
| Section 4 | `Papers.arxiv_2609_06531.SurvivingCases` | Minimum-weight reformulation, Conjecture 4.1 analysis (counterexample to literal signal equality and equivalent set/signal formulations proved at $k = 2$), Question 4.2 (`Papers.arxiv_2609_06531.sharpGowersExponent`), and Remark 4.3 ($H_k, L_k$ annihilator duality and $k = 3$ Fourier invariance) |
| Paper umbrella | `Papers.arxiv_2609_06531` | Re-exports all paper modules plus cross-section corollaries `Papers.arxiv_2609_06531.sharpGowersExponent_lt_two_pow_div_succ_of_six_le` and `Papers.arxiv_2609_06531.sharpGowersExponent_le_prime_log_bound` |
