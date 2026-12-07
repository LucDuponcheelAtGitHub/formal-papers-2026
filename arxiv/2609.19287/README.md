# Formalization of `arXiv:2609.19287`: *Sum of self-commutators of commuting operators*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies encountered when formalizing *Sum of self-commutators of commuting operators* (`arXiv:2609.19287v1`) in Lean 4, together with compiling counterexamples on canonical Hilbert-space carriers and the proved repairs shipped in `Papers/arxiv_2609_19287/`.

---

### 1. Remark 1.2(b) and the chain-decomposition step in Remark 3.4

#### Source statement
> "If ${\bf T}$ is sum-hyponormal (resp. sum-normal), then ${\bf T}|_{\mathcal M}$ is sum-hyponormal (resp. sum-normal) for every invariant subspace $\mathcal M$ of ${\bf T}$."

In Remark 3.4, the chain-decomposition argument applies Remark 1.2(b) to a monotone chain $\mathcal M_0 \subset \mathcal M_1 \subset \cdots$ of invariant subspaces of a sum-normal tuple ${\bf T}$ to conclude that ${\bf T}|_{\mathcal M_j}$ is sum-normal from ${\bf T}|_{\mathcal M_{j+1}}$ being sum-normal.

#### Note
While the sum-hyponormal assertion is true and proved (`Defs.lean`: `IsSumHyponormal.tupleRestrict`), the parenthetical "(resp. sum-normal)" does not hold for general closed invariant subspaces in any positive dimension $d \ge 1$ (even when ${\bf T}$ is normal), because an invariant subspace need not be reducing. Moreover, in Remark 3.4, compactness is not invoked in the restriction step; without compactness (or explicitly assuming reducing / sum-normal restrictions), a dense chain $\mathcal M_0 \subset \mathcal M_1 \subset \cdots$ with one-dimensional orthogonal gaps $\dim(\mathcal M_{j+1} \ominus \mathcal M_j) = 1$ still need not have sum-normal restrictions ${\bf T}|_{\mathcal M_j}$.

#### Compiling counterexamples & repairs
- **Invariant-subspace counterexample (`Defs.lean`)**: `exists_isSumNormal_invariant_not_isSumNormal_restrict` constructs for every $d \ge 1$ the normal (hence sum-normal) operator tuple $(U, 0, \dots, 0)$ on $\ell^2(\mathbb{N}) \oplus \ell^2(\mathbb{N})$, where $U$ is the unitary bilateral shift, restricted to the closed invariant Hardy subspace $\ell^2(\mathbb{N}) \oplus \{0\}$ (where $U$ restricts to the non-sum-normal unilateral shift $S$).
- **Dense-chain counterexample (`Splitting.lean`)**: `exists_isSumNormal_denseChain_not_isSumNormal_restrict` constructs the bilateral shift $U$ on $\ell^2(\mathbb{N}) \oplus \ell^2(\mathbb{N})$ together with a monotone dense chain $\mathcal M_0 \subset \mathcal M_1 \subset \cdots$ of closed invariant subspaces satisfying $\dim(\mathcal M_{j+1} \ominus \mathcal M_j) = 1$ for every $j \ge 0$ and $\overline{\bigcup_{j \ge 0} \mathcal M_j} = \mathcal H$, yet ${\bf T}|_{\mathcal M_0}$ fails to be sum-normal.
- **Repairs**:
  - When $\mathcal M$ reduces ${\bf T}$, sum-normality is preserved (`Defs.lean`: `IsSumNormal.tupleRestrict_of_reducing`).
  - In `Splitting.lean` (`IsSumNormal.chain_decomposition`), the inductive splitting holds under the explicit hypothesis that each ${\bf T}|_{\mathcal M_{j+1}}$ is sum-normal (and the spectral peeling argument at the end of Remark 3.4 is established cleanly via `IsSumHyponormal.peel_nonzero_taylorSpectrum_of_isCompactOperator` and `IsSumNormal.peel_nonzero_taylorSpectrum_of_isCompactOperator`, starting from a reducing decomposition or `IsSumNormal (tupleRestrict hM₀)`).

---

### 2. Lemma 3.6, Lemma 3.7, Theorem 2.4, Proposition 4.6, and Proposition 4.7(a)

#### Source statements and proof steps
1. **Lemma 3.6**: For $d = 2^k$, any sum-normal $d$-tuple ${\bf T}$ satisfying $[T_j^*, T_l] = [T_l^*, T_j]$ for all $1 \le j, l \le d$ (equivalently $[\Im(T_j), \Im(T_l)] = 0$) is normal. Its inductive proof sets $N_j = T_{2j-1} + i T_{2j}$ and claims that $[N_j^*, N_l] = [N_l^*, N_j]$ for all $1 \le j, l \le 2^k$.
2. **Lemma 3.7**: For $d = 2^k$, any sum-hyponormal $d$-tuple ${\bf T}$ satisfying $[T_j^*, T_l] = [T_l^*, T_j]$ satisfies equation (3.20):
   $$\|[{\bf T}^*, {\bf T}]\| \le \frac{1}{\pi}\, \mathrm{m}_2\bigl(\sigma(T_1 + i T_2 + \cdots + T_{d-1} + i T_d)\bigr).$$
3. **Theorem 2.4**: For arbitrary $d \ge 1$ and any sum-hyponormal $d$-tuple ${\bf T}$ with commuting imaginary parts $[\Im(T_j), \Im(T_k)] = 0$ (equation (2.3)):
   - equation (2.4): for every $\eta \in \mathfrak{S}_d$, $\|[{\bf T}^*, {\bf T}]\| \le \frac{1}{\pi} \mathrm{m}_2(\sigma(s(\eta \cdot {\bf T})))$, and
   - the spectral-measure consequence: if $\sigma({\bf T}) \subseteq s^{-1}(E)$ with $\mathrm{m}_2(E) = 0$, then ${\bf T}$ is normal (with the remark following Theorem 2.4 noting $E = \{0\}$ for quasinilpotent tuples, and Proposition 4.6 applying this with $E = \mathbb{R}$).

#### Discrepancies
- **Inductive proof step in Lemma 3.6**: Expanding $[N_j^*, N_l]$ from equation (3.17) gives
  $$[N_j^*, N_l] - [N_l^*, N_j] = 2i\bigl([T_{2j-1}^*, T_{2l}] - [T_{2j}^*, T_{2l-1}]\bigr),$$
  which need not vanish when $j \neq l$ ($k \ge 2$). The statement of Lemma 3.6 itself **is true** for all finite tuples (not only powers of two), and is proved unconditionally via a different argument (below).
- **Refutation of Lemma 3.7 ($k \ge 2$) and Theorem 2.4 ($d \ge 3$)**: Both equation (2.4) (even for $\eta = \mathrm{id}$) and the spectral-measure normality consequence in Theorem 2.4 fail for every $d \ge 3$ (and Lemma 3.7 fails for every $k \ge 2$, i.e. $d = 2^k \ge 4$) under $[\Im(T_j), \Im(T_k)] = 0$ alone. Consequently, the unqualified $E = \mathbb{R}$ deduction in Proposition 4.6 and the $2^k$-padding reduction to Lemma 3.6 in Proposition 4.7(a) also require either the repaired proof or additional hypotheses when $d \ge 3$.

#### Compiling counterexamples & repairs
- **Counterexamples on $\ell^2(\mathbb{N})$ (`Putnam.lean`)**:
  Let $S \in \mathcal{B}(\ell^2(\mathbb{N}))$ be the unilateral shift (`lp.unilateralShift`) and take
  $${\bf T} = (S, 0, -S, 0, \dots, 0) \quad (d \ge 3).$$
  Then ${\bf T}$ is commuting and sum-hyponormal with $[{\bf T}^*, {\bf T}] = 2 P_{\mathbb{C} e_0} \ge 0$ ($\|[{\bf T}^*, {\bf T}]\| = 2$), satisfies $[\Im(T_j), \Im(T_l)] = 0$ for all $j, l$, and has alternating sum $s({\bf T}) = S + (-S) = 0$. Thus $\sigma(s({\bf T})) = \{0\}$ has planar measure $0$ and $\sigma({\bf T}) \subseteq s^{-1}(\{0\})$ (since every point $\mu \in \sigma({\bf T})$ satisfies $\mu_1 + \mu_3 = 0$ and $\mu_j = 0$ for $j \notin \{1, 3\}$), yet ${\bf T}$ is non-normal and $\|[{\bf T}^*, {\bf T}]\| = 2 > 0$.
  - `exists_isSumHyponormal_pow_two_commute_imagPart_violates_putnam` (for every $k \ge 2$, giving a counterexample to Lemma 3.7).
  - `exists_isSumHyponormal_commute_imagPart_violates_putnam` (for every $d \ge 3$, giving a counterexample to both equation (2.4) and the zero-measure normality consequence in Theorem 2.4).
- **Repairs**:
  - **General sum-normal theorem (`HeatSmoother.lean`)**: `IsSumNormal.isNormalTuple_of_commute_imagPart` (and `IsSumNormal.isNormalTuple_pow_two_of_commute_imagPart`) proves that **every** sum-normal finite tuple with pairwise commuting imaginary parts is normal, via Gaussian heat-semigroup smoothing along the commuting self-adjoint real parts $\Re(T_j)$. This simultaneously repairs Lemma 3.6 for all $k \ge 1$ and Proposition 4.7(a) for all finite index sets.
  - **Dimension $d \le 2$ (`Putnam.lean`, `PutnamConsequences.lean`)**: Theorem 2.4 (equation (2.4), the zero-measure normality consequence, and the $E = \{0\}$ quasinilpotent corollary) and Proposition 4.6 (both normal and essential cases) hold verbatim for $d \le 2$ (`IsSumHyponormal.putnam_inequality_of_le_two`, `IsSumHyponormal.isNormalTuple_of_taylorSpectrum_subset_preimage_of_le_two`, `IsSumHyponormal.eq_zero_of_isQuasinilpotentTuple_of_commute_imagPart_of_le_two`, `IsSumHyponormal.isNormalTuple_of_taylorSpectrum_subset_altRealImag_of_le_two`).
  - **Doubly commuting and same-parity repairs for all $d$ (`Putnam.lean`, `PutnamConsequences.lean`)**: Lemma 3.7, Theorem 2.4, and Proposition 4.6 hold for arbitrary $d$ whenever ${\bf T}$ is doubly commuting (`putnam_inequality_of_isDoublyCommuting`, `isNormalTuple_of_taylorSpectrum_subset_preimage_of_isDoublyCommuting`, `isNormalTuple_of_taylorSpectrum_subset_altRealImag_of_isDoublyCommuting`, and essential variants), and more generally under the sharp same-parity condition $[T_j^*, T_l] = 0$ for all $j \neq l$ with $j \equiv l \pmod 2$ (`IsSumHyponormal.putnam_inequality_of_sameParity` etc.). Note that under $[T_j^*, T_l] = [T_l^*, T_j]$ and same-parity vanishing, the cross terms $[N_j^*, N_l] - [N_l^*, N_j]$ cancel identically.

---

### 3. Remark 3.10

#### Source statement
> "Therefore, $[{\bf T}^*, {\bf T}]$ cannot be expressed in the form $\lambda I + K,$ where $\lambda \neq 0$ and $K \in \mathcal{C}(\mathcal{H})$."

#### Note
The proof applies a faithful unital $*$-representation of the Calkin algebra $\mathcal{B}(\mathcal{H}) / \mathcal{C}(\mathcal{H})$, which requires $\mathcal{B}(\mathcal{H}) / \mathcal{C}(\mathcal{H})$ to be nontrivial, i.e., $\mathcal{H}$ must be infinite-dimensional. When $\dim \mathcal{H} < \infty$, the identity operator $I$ is itself compact, so any commuting tuple (for instance ${\bf T} = {\bf 0}$ with $\lambda = 1 \neq 0$ and $K = -I \in \mathcal{C}(\mathcal{H})$) satisfies $[{\bf T}^*, {\bf T}] = \lambda I + K$.

#### Compiling counterexamples & repair (`DoublyCommuting.lean`)
- **Finite-dimensional counterexamples**: `exists_tupleCommutator_eq_smul_add_compact_of_finiteDimensional` (for any `[FiniteDimensional ℂ H]`, including `H = {0}` and `H = ℂ`) and `exists_finiteDimensional_tupleCommutator_eq_smul_add_compact` (specialized to `H = ℂ`, `d : ℕ`).
- **Infinite-dimensional repair**: `not_tupleCommutator_eq_smul_add_compact_of_infiniteDimensional` (and `not_tupleCommutator_eq_real_smul_add_compact_of_infiniteDimensional`) proves the exact conclusion whenever `¬ FiniteDimensional ℂ H`.

## Source & Attribution

- **Title**: *Sum of self-commutators of commuting operators*
- **Author(s)**: Sameer Chavan, Md. Ramiz Reza, Shanola S. Sequeira
- **Copyright**: Copyright © 2026 Sameer Chavan, Md. Ramiz Reza, Shanola S. Sequeira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.19287 (`arXiv:2609.19287v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all compiled mathematical definitions, structural lemmas, main theorems, propositions, corollaries, examples, and Appendix A of `arXiv:2609.19287v1`. All declarations in `Papers/arxiv_2609_19287/` live strictly inside `namespace Papers.arxiv_2609_19287` and are built on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

All prerequisites — including Putnam's area inequality for hyponormal operators (`ContinuousLinearMap.IsHyponormal.putnam_inequality`), Taylor's multivariable polynomial spectral mapping theorem (`taylorSpectralMapping_mvPolynomial`), the Berberian–Bunce nonemptiness of the joint approximate point spectrum, Müller–Sołtysiak's joint approximate spectral radius formula (`tendsto_opNorm_cpSum_pow_jointApprox`), Chō–Żelazko's Euclidean joint spectral radius formula (`tendsto_opNorm_cpSum_pow`, derived from `taylorSpectralMapping_mvPolynomial` and Müller–Sołtysiak), Vasilescu's Koszul Laplacian characterization of the Taylor and essential Taylor spectra, Curto's multivariable Atkinson theorem (`taylorSpectrum_comp_calkinStarAlgHom_eq_essentialTaylorSpectrum`), Bhattacharyya's compact Taylor eigenvalue theorem, the Ceauşescu–Vasilescu tensor-product Taylor spectrum formula (`taylorSpectrum_hilbertTensor_pair`), the Kleinecke–Shirokov theorem, Stinespring's dilation theorem, Aronszajn RKHS theory, and Gaussian heat-semigroup smoothing — are proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Scope caveats and source discrepancies**:
- **Three compiled statements/proof steps in the source preprint require amended formulations or hypotheses**, all documented in `## Formalization Notes` with compiling Hilbert-space counterexamples and proved repairs: Remark 1.2(b) (invariant-subspace restriction of sum-normal tuples), Lemma 3.6 ($k \ge 2$ induction sign step, whose statement itself holds and is proved via Gaussian heat-semigroup smoothing) together with Lemma 3.7 ($k \ge 2$) / Theorem 2.4 ($d \ge 3$, refuted on $\ell^2(\mathbb{N})$ and repaired for $d \le 2$, doubly commuting tuples, and same-parity adjoint-commuting tuples), and Remark 3.10 (requiring infinite-dimensional $H$).
- **Side remark on Berger–Shaw multiplicity (Remark 3.8) and open problem (Question 1.3)**: The passing Berger–Shaw rational-multiplicity remark (Remark 3.8) and the open classification Question 1.3 (whose part (ii) is noted open at the end of Section 4) are literature discussion rather than numbered theorems of the paper.

## Module Inventory

| Module | Source Coverage (`arXiv:2609.19287v1`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_19287.lean` | Umbrella re-export | Re-exports all 9 `Papers.arxiv_2609_19287` leaf modules |
| [`Defs.lean`](Papers/arxiv_2609_19287/Defs.lean) | §1 (equations (1.1)–(1.6), Definition 1.1, Remark 1.2), alternating linear polynomial `s` (equation (2.2)) | `opCommutator`, `selfCommutator`, `realPart`, `imagPart`, `tupleCommutator`, `IsSumNormal`, `IsSumHyponormal`, `IsNormalTuple`, `IsEssentiallyNormalTuple`, `IsCompletelyNonnormalTuple`, `IsDoublyCommutingTuple`, `tupleCPMap`, `commutatorBlockOp`, `IsHyponormalTuple`, `exists_isSumNormal_invariant_not_isSumNormal_restrict`, `altLinearPoly`, `altLinearEval` |
| [`Splitting.lean`](Papers/arxiv_2609_19287/Splitting.lean) | §1 (`IsQuasinilpotentTuple`, `IsNormaloidTuple`), §2–§3 Theorem 2.1, Remark 3.1, Lemma 3.2, Theorem 2.2, Remark 3.4 (chain decomposition), Lemma 3.5, Theorem 2.3, §4 Proposition 4.1, Remark 4.2 | `IsSumNormal.splitting_finiteDimensional_orthogonal`, `IsSumHyponormal.isTupleReducing_of_isSumNormal_tupleRestrict`, `IsSumHyponormal.compact_decomposition`, `IsSumNormal.chain_decomposition`, `exists_isSumNormal_denseChain_not_isSumNormal_restrict`, `IsSumHyponormal.eq_zero_of_forall_isNilpotent`, `IsSumHyponormal.isNormalTuple_of_finiteDimensional`, `IsSumHyponormal.operatorTrace_tupleCommutator_eq_zero` |
| [`DoublyCommuting.lean`](Papers/arxiv_2609_19287/DoublyCommuting.lean) | §3 Lemma 3.9, Remark 3.10, Lemma 3.11, Theorem 2.5, §4 Proposition 4.8, Remark 4.9 (Kleinecke–Shirokov), Hardy polydisk counterexample (§4) | `not_pos_smul_one_le_tupleCommutator`, `exists_tupleCommutator_eq_smul_add_compact_of_finiteDimensional`, `not_tupleCommutator_eq_smul_add_compact_of_infiniteDimensional`, `nonneg_of_commute_of_antiTupleCommutator_le`, `IsSumHyponormal.isHyponormal_of_commute_selfCommutator`, `isHyponormalTuple_of_isSumHyponormal_of_isDoublyCommuting`, `IsSumNormal.isNormalTuple_of_commute_selfCommutator`, `spectralRadius_sub_mul_eq_zero_of_commute`, `hardyPolydiskTuple_counterexample` |
| [`HeatSmoother.lean`](Papers/arxiv_2609_19287/HeatSmoother.lean) | §3 equation (3.17), Lemma 3.6 & Gaussian heat-semigroup proof | `selfCommutator_add_I_smul`, `IsSumNormal.isNormalTuple_of_commute_imagPart`, `IsSumNormal.isNormalTuple_pow_two_of_commute_imagPart` |
| [`Putnam.lean`](Papers/arxiv_2609_19287/Putnam.lean) | §2 Theorem 2.4 (equations (2.2)–(2.4)), §3 Lemma 3.7, $k \ge 2$ & $d \ge 3$ counterexamples and adjusted formulations | `volume_preimage_altLinearEval_eq_zero`, `IsSumHyponormal.putnam_inequality_fin_two`, `IsSumHyponormal.putnam_inequality_of_le_two`, `putnam_inequality_of_isDoublyCommuting`, `IsSumHyponormal.putnam_inequality_of_sameParity`, `exists_isSumHyponormal_pow_two_commute_imagPart_violates_putnam`, `exists_isSumHyponormal_commute_imagPart_violates_putnam` |
| [`PutnamConsequences.lean`](Papers/arxiv_2609_19287/PutnamConsequences.lean) | §4 Optimality (4.4), Example 4.5 (equation (4.5)), Proposition 4.6, Proposition 4.7, Corollary 4.10 | `IsHyponormal.putnam_eq_pair_of_putnam_eq`, `putnam_optimal_unilateralShift_witness`, `classicalPutnam_example`, `classicalPutnam_unilateralShift_witness`, `IsSumHyponormal.isNormalTuple_of_taylorSpectrum_subset_altRealImag_of_le_two`, `isNormalTuple_of_taylorSpectrum_subset_altRealImag_of_isDoublyCommuting`, `IsSumHyponormal.isNormalTuple_of_commute_imagPart_of_sumNormal_or_compactImagPart`, `tfae_isEssentiallyNormalTuple_of_isCompactOperator_tupleCommutator` |
| [`WeightedShiftModel.lean`](Papers/arxiv_2609_19287/WeightedShiftModel.lean) | §4 Example 4.3 Part I | `WeightedShiftSpace`, `monomialNormSq`, `qHypoWeight`, `qHypoShift`, `isCommutingTuple_qHypoShift`, `isSumHyponormal_qHypoShift`, `not_isHyponormal_qHypoShift_zero`, `not_isHyponormal_qHypoShift_one` |
| [`WeightedShiftCounterexample.lean`](Papers/arxiv_2609_19287/WeightedShiftCounterexample.lean) | §4 Example 4.3 Part II | `qHypoKernel`, `qHypoRKHS`, `qHypoUnitary`, `qHypoUnitary_intertwines`, `jointSpectralRadius_qHypoShift`, `norm_tupleCPMap_qHypoShift_one`, `not_isNormaloidTuple_qHypoShift`, `qHypoShift_counterexample` |
| [`AppendixAndMixed.lean`](Papers/arxiv_2609_19287/AppendixAndMixed.lean) | §4 Proposition 4.4, equation (1.5), Appendix A Proposition A (equation (A.1)) | `cpMapPow`, `norm_cpMap_iterate_sq_le`, `tendsto_opNorm_cpMap_iterate_one`, `IsNormaloidTuple.of_sq_tupleCPMap_one_le`, `IsHyponormalTuple.isNormaloidTuple`, `IsSumHyponormal.isNormalTuple_of_mixed_cohyponormal` |

## New `PaperLib` Modules Added

- `PaperLib.Analysis.NormaloidOperator.PutnamInequality` — Putnam's area inequality (proved unconditionally under standard Lean axioms), normal/finite-dimensional cases, unilateral shift equality witness, and non-hyponormal sharpness counterexample.
- `PaperLib.Analysis.Spectral.JointApproxSpectrum` — joint approximate point spectrum, Berberian space construction, Bunce nonemptiness, finite-dimensional common eigenvectors, and simultaneous compact self-adjoint diagonalization.
- `PaperLib.Analysis.Spectral.KoszulComplex` — Koszul exterior Hilbert spaces, boundary differentials, codifferentials, and Vasilescu's Koszul Laplacian.
- `PaperLib.Analysis.Spectral.TaylorSpectrum` — Taylor spectrum, reducing-subspace union, compactness/nonemptiness, and Bhattacharyya's compact Taylor eigenvalue theorem.
- `PaperLib.Analysis.Spectral.EssentialTaylorSpectrum` — essential Taylor spectrum and Curto's multivariable Atkinson theorem (`taylorSpectrum_comp_calkinStarAlgHom_eq_essentialTaylorSpectrum`).
- `PaperLib.Analysis.Spectral.JointSpectralRadius` — Euclidean joint approximate spectral radius and Müller–Sołtysiak's operator-norm formula (`tendsto_opNorm_cpSum_pow_jointApprox`), proved under standard Lean axioms via weighted Berberian ultrapowers.
- `PaperLib.Analysis.Spectral.TaylorSpectralMapping` — Taylor polynomial spectral mapping, Chō–Żelazko / Müller–Sołtysiak joint spectral radius, Ceauşescu–Vasilescu tensor-product formula, and sharpness counterexamples (all proved under standard Lean axioms).

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2609_19287
```
