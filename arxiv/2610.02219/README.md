# Existence of an Infinite Family of Substrates Satisfying All the Postulates of Integrated Information Theory, Exclusion Included, with Arbitrarily Large Integrated Information

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2610.02219v1** (`int-lb.tex`).

## Formalization Notes

### 1. Rescaled System Integrated Information Formula on Singular Proper Subsystems

- **Source location**: Section 4, Proposition 4.2 (`int-lb.tex`, lines 484–493 of `arXiv:2610.02219v1`).
- **Source statement**: For every nonempty proper subsystem $S \subsetneq \mathbb{Z}/N\mathbb{Z}$ at the all-ones state $\mathbf{1}$,
  $$\varphi_s(S, \mathbf{1}) = 2^{-\operatorname{corank}(C_S)} \cdot \operatorname{dmgval}(S),$$
  where $C_S$ is the principal submatrix of $C = I + P + P^2$ on $S$ and $\operatorname{dmgval}(S)$ maximizes $\operatorname{dmg}(\theta)$ over partitions minimizing $\operatorname{dmg}(\theta)/\mathcal{N}(\theta)$.
- **Note**: When $\operatorname{corank}(C_S) = 0$ (i.e. $C_S$ is invertible over $\mathbb{F}_2$), the conditioned transition map $F_S$ is bijective and the identity $\varphi_s(S, s) = \operatorname{dmgval}(S)$ holds in every state $s$. However, when $\operatorname{corank}(C_S) > 0$, a directional partition $\theta$ can sever a live input of a unit $j \in S$ (giving $\varphi_e(\theta) = \operatorname{dmg}(\theta) \ge 1$) whose row in $C_S$ lies in the row space of the uncut rows. In that case, dropping the damaged row does not enlarge the kernel: $\ker(\operatorname{uncut}(C_S, \theta)) = \ker(C_S)$ (which is nonzero, of dimension $\operatorname{corank}(C_S) > 0$), so $\dim \ker(\operatorname{uncut}(C_S, \theta)) - \dim \ker(C_S) = 0$. Consequently, the partitioned cause repertoire agrees with the unpartitioned cause repertoire ($\varphi_c(\theta) = 0$), giving $\varphi(\theta) = \min\{\varphi_e(\theta), \varphi_c(\theta)\} = 0$ on a partition with $\mathcal{N}(\theta) > 0$ and forcing $\varphi_s(S, \mathbf{1}) = 0 < 2^{-\operatorname{corank}(C_S)} \cdot \operatorname{dmgval}(S)$. Neither Theorem 3.4 nor Theorem 3.5 relies on Proposition 4.2 (Theorem 3.4 uses Lemma 5.4 and Lemma 5.5, which bound $\varphi_s(S, s)$ via the effect side alone).
- **Lean counterexamples**:
  - `Papers.arxiv_2610_02219.prop_competitor_counterexample_mod_three` in [`DamageModel.lean`](Papers/arxiv_2610_02219/DamageModel.lean): for $N = 6$ and $S = \{0, 1, 3, 4\} \subsetneq \mathbb{Z}/6\mathbb{Z}$ at $\mathbf{1}$, $\operatorname{corank}(C_S) = 1$, $\operatorname{dmgval}(S) \ge 1$, and $\varphi_s(S, \mathbf{1}) = 0 < \frac{1}{2}\operatorname{dmgval}(S)$.
  - `Papers.arxiv_2610_02219.prop_competitor_counterexample_not_dvd_three` in [`DamageModel.lean`](Papers/arxiv_2610_02219/DamageModel.lean): for $N = 5$ ($3 \nmid 5$) and $S = \{1, 2, 3, 4\} \subsetneq \mathbb{Z}/5\mathbb{Z}$ at $\mathbf{1}$, $\operatorname{corank}(C_S) = 1$, $\operatorname{dmgval}(S) \ge 1$, and $\varphi_s(S, \mathbf{1}) = 0 < \frac{1}{2}\operatorname{dmgval}(S)$.
- **Amended formalization**: `Papers.arxiv_2610_02219.sysPhiPart_circNet_sub_of_bijective` and `Papers.arxiv_2610_02219.sysPhi_circNet_sub_of_bijective` (along with the explicit two-gap criterion `Papers.arxiv_2610_02219.sysPhi_circNet_sub_of_two_adj_notMem`) in [`DamageModel.lean`](Papers/arxiv_2610_02219/DamageModel.lean) prove $\varphi_s(S, s) = \operatorname{dmgval}(S)$ whenever $C_S$ is bijective ($\operatorname{corank}(C_S) = 0$).

### 2. Damage Count of the Shielded Partition Witness

- **Source location**: Section 5, Lemma 5.4 (`int-lb.tex`, `arXiv:2610.02219v1`).
- **Source statement**: For $N \ge 3$, a proper subsystem $S \subsetneq \mathbb{Z}/N\mathbb{Z}$, a deleted unit $d \notin S$ with $d - 1 \in S$, and $1 \le T \le N - 2$ such that $P = S \cap A$ (where $A$ is the arc of length $T$ running backwards from $d - 1$) and $S \setminus P$ are both nonempty, the shielded two-block partition damages exactly one unit of $S$.
- **Note**: As stated in the preprint, the shielded witness can damage $0$ units rather than $1$ whenever $d + 1 \notin S$: the only unit in $P$ whose window extends past $d$ is $d - 1$ (reading $d$ and $d + 1$), so when both $d \notin S$ and $d + 1 \notin S$, $d - 1$ has no live input outside $P$ and no unit of $S$ is damaged (for example, $N = 5$, $S = \{1, 2, 3\}$, $d = 4$, $T = 2$ gives $0$ damaged units). Lemma 5.5 (and hence Theorem 3.4) requires only the upper bound $\operatorname{dmg}(\theta) \le 1$, which holds under the exact hypotheses of the preprint.
- **Amended formalization**: In [`CycleExclusion.lean`](Papers/arxiv_2610_02219/CycleExclusion.lean), `Papers.arxiv_2610_02219.damagedCount_shield_le_one` establishes the $\le 1$ bound under the exact preprint hypotheses (sufficient for Lemma 5.5, `Papers.arxiv_2610_02219.sysPhi_circNet_sub_lt_four`), while `Papers.arxiv_2610_02219.damagedCount_shield_eq_one` establishes exact equality $= 1$ under the added hypothesis $d + 1 \in S$.

## Source & Attribution

- **Title**: *Existence of an infinite family of substrates satisfying all the postulates of integrated information theory, exclusion included, with arbitrarily large integrated information*
- **Author(s)**: A. Mayeux
- **Copyright**: Copyright © 2026 A. Mayeux (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.02219 (`arXiv:2610.02219v1`); arXiv q-bio.NC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, intermediate lemmas, propositions, and main theorems are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms, built directly on canonical finite binary substrate, directional system partition ($\varphi_s$, complexes), and mechanism/relation integrated information ($\varphi_e, \varphi_c, \varphi_d, \varphi_r, \Phi_{\max}$) definitions in `PaperLib.InformationTheory.Entropy`:

- **Section 3 (Cyclic substrate $\mathscr{A}_N$)**: Formalizes $\mathscr{A}_N$ on $\mathbb{Z}/N\mathbb{Z}$ with transition $(F_N s)_z = s_z \oplus s_{z+1} \oplus s_{z+2}$, $\mathbb{F}_2$-circulant linearity, bijectivity iff $3 \nmid N$, all-ones fixed point, and rotational equivariance.
- **Section 4 (Combinatorial damage reduction)**: Proves exact damage reduction $\varphi(\theta) = \mathrm{dmg}(\theta)$ and $\varphi_s(\mathscr{A}_N, s) = \mathrm{dmgval}(\mathbb{Z}/N\mathbb{Z})$ on the full cycle whenever $N \ge 3$ and $3 \nmid N$, as well as on every proper subsystem $S \subsetneq \mathbb{Z}/N\mathbb{Z}$ with nonsingular principal submatrix $C_S$ ($\mathrm{corank}(C_S) = 0$). For singular proper subsystems ($\mathrm{corank}(C_S) > 0$), documents and proves concrete counterexamples showing that equality with $2^{-\mathrm{corank}(C_S)} \cdot \mathrm{dmgval}(S)$ does not hold in general (see `## Formalization Notes`).
- **Section 5 (Partition classification & Exclusion Theorem)**: Proves the $D = 1$, $D = 2$, and $D = 3$ ($N \ge 8$) cut-count floors, constructs the three-arc witness $\vartheta^*$ yielding $\varphi_s(\mathscr{A}_N, s) \ge 4$, constructs the balanced shielded two-block witness yielding $\varphi_s(S', s) < 4$ for every nonempty proper $S' \subsetneq \mathbb{Z}/N\mathbb{Z}$, and establishes the Exclusion Theorem (`isComplex_circNet_univ`) in every background $u$ and every state $s$.
- **Section 6 (Distinctions of the cycle)**: Proves that every contiguous arc of length $L \ge 3$ is a distinction mechanism at the all-ones state (`isDistinctionMech_arc`) with congruent purview support containing the arc and $\varphi_d \ge (1/2)^N$, and also formalizes the complete classification and count $N(N - 3) + 1$ of all distinction mechanisms at the all-ones state (`isDistinctionMech_iff_arc`, `card_distinctionMechs_circNet`).
- **Section 7 (Quadratic exponential lower bound)**: Proves the common-stated-unit distinction family bound and constructs $\bigl(\lfloor N/2 \rfloor - 1\bigr)\bigl(N - \lfloor N/2 \rfloor - 1\bigr) \ge \lfloor N^2/8 \rfloor$ contiguous arcs through unit $0$, establishing $\Phi_{\max}(\mathscr{A}_N, \mathbf{1}) \ge 2^{\lfloor N^2/8 \rfloor} \cdot (2^{-N} / (2N)) - 1$ (`two_pow_sq_le_PhiMax_circNet`).

## Module Map

| Source Section / Statement | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3 (Definition 3.1, Lemma 3.2) | [`CycleSubstrate.lean`](Papers/arxiv_2610_02219/CycleSubstrate.lean) | `State`, `allOnes`, `circStep`, `circNet`, `circWindow`, `arcAt`, `circLinMap`, `circStep_linear`, `circStep_bijective_iff`, `circStep_allOnes` |
| Section 4 (Proposition 4.1, Proposition 4.2) | [`DamageModel.lean`](Papers/arxiv_2610_02219/DamageModel.lean) | `liveInputs`, `isDamaged`, `damagedCount`, `dmgVal`, `sysPhiPart_circNet_univ`, `sysPhi_circNet_univ`, `sysPhi_circNet_sub_of_bijective`, `prop_competitor_counterexample_mod_three`, `prop_competitor_counterexample_not_dvd_three` |
| Section 5 (Lemma 5.1, Lemma 5.2) | [`CyclePartitions.lean`](Papers/arxiv_2610_02219/CyclePartitions.lean) | `sysCutCount_eq_of_damagedCount_one`, `sysCutCount_of_damagedCount_two` |
| Section 5 & Theorem 3.4 (Lemma 5.3, Lemma 5.4, Lemma 5.5) | [`CycleExclusion.lean`](Papers/arxiv_2610_02219/CycleExclusion.lean) | `sysCutCount_of_damagedCount_three`, `threeArcPartition`, `four_le_sysPhi_circNet`, `shieldPartition`, `damagedCount_shield_le_one`, `damagedCount_shield_eq_one`, `sysPhi_circNet_sub_lt_four`, `isComplex_circNet_univ` |
| Section 6 (Effect repertoires & arc geometry) | [`ArcRepertoires.lean`](Papers/arxiv_2610_02219/ArcRepertoires.lean) | `interiorUnits`, `arcAt_injOn`, `eq_univ_or_arcAt_of_interior_irreducible`, `mechEffectRep_circNet_allOnes`, `one_le_mechPhiE_arc`, `interior_irreducible_of_pos_mechPhiE` |
| Section 6 (Proposition 6.1, Proposition 6.2) | [`ArcDistinctions.lean`](Papers/arxiv_2610_02219/ArcDistinctions.lean) | `causeDetMechSet`, `one_div_two_pow_le_mechPhiCausePurview_arc`, `isDistinctionMech_arc`, `mem_support_of_isCongruentMaxPair_arc`, `one_div_two_pow_le_mechPhiD_arc`, `isDistinctionMech_iff_arc`, `card_distinctionMechs_circNet` |
| Section 7 & Theorem 3.5 (Lemma 7.1) | [`LowerBound.lean`](Papers/arxiv_2610_02219/LowerBound.lean) | `le_phiMax_circNet_of_statedUnit_family`, `arcFamilyThroughZero`, `eight_le_card_arcFamilyThroughZero`, `two_pow_sq_le_PhiMax_circNet` |

## Related formalizations

- **Integ-Circ (Lean 4 formalization by Arnaud Mayeux)** ([https://github.com/rndmx/Integ-Circ](https://github.com/rndmx/Integ-Circ)) — Author's original Lean 4/Mathlib formalization (release v1, built on the author's companion IIT 4.0 library https://github.com/rndmx/Integ) proving exclusion and the quadratic-exponent integrated-information lower bound accompanying arXiv:2610.02219 (2026); this Lean 4 package is an independent AI-generated formalization from the paper.
