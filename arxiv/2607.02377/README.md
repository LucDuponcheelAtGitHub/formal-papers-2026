# Generalized Rank Weight and Extended Generalized Poset Weight Defined For Codes Over Rings: A Galois Connection Approach

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of **all compiled definitions, constructions, lemmas, propositions, theorems, corollaries, examples, and proofs** from `arXiv:2607.02377v4` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Generalized Rank Weight and Extended Generalized Poset Weight Defined For Codes Over Rings: A Galois Connection Approach*
- **Author(s)**: Jianhua Zheng, Yang Xu, Yidan Chen, Haibin Kan, Guangyue Han
- **Copyright**: Copyright © 2026 Jianhua Zheng, Yang Xu, Yidan Chen, Haibin Kan, Guangyue Han (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.02377 (`arXiv:2607.02377v4`); arXiv cs.IT / math.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: built directly over `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Set.Icc`, `GaloisConnection`, `LowerSet`/`lowerClosure`, `Submodule.spanFinrank`, `Module.length`, `IsPrincipalIdealRing`, `IsFiniteLength`, `Ring.IsQuasiFrobenius`, `Ring.IsLeftChainRing`, `Ring.IsRightChainRing`, `Ring.IsChainRing`, `Ring.IsBilinearPairing`, `Ring.IsNondegeneratePairing`, `Ring.rightOrthogonal`, `Ring.leftOrthogonal`, `TauCeti.LinearCode`, `Submodule.euclideanDual`, `TauCeti.subcodeSupport`, `TauCeti.generalizedHammingWeight`, `TauCeti.IsMDS`).
- **Source discrepancy notes**: two one-sided left chain ring hypotheses (Section 2.2 Lemma 2.4 Part 2 and Section 4.1 Proposition 4.6) fail over infinite noncommutative left chain rings via an explicit skew dual-numbers counterexample `SkewDual SkewFieldCounterexample skewEndo` and are proved under two-sided `[Ring.IsChainRing R]`; in Section 4.7 Remark 4.7, the omitted side condition $h \le p$ fails when $p < h \le m - 2$ via an explicit $\mathbb{F}_{16}/\mathbb{F}_2$ counterexample `exists_remark4_7_counterexample_of_lt_h` and is proved with the sharp guard `h ≤ (Fintype.card κ : ℤ)`; see [Formalization Notes](#formalization-notes).

## Module Map

### Supporting Library Additions (`PaperLib/`)

| Module | Mathematical Content |
| :--- | :--- |
| [PaperLib/RingTheory/QuasiFrobenius/ChainRing.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/QuasiFrobenius/ChainRing.lean) | Left/right/two-sided chain rings (`Ring.IsLeftChainRing`, `Ring.IsRightChainRing`, `Ring.IsChainRing`), quasi-Frobenius inheritance, division rings & `ZMod (p ^ k)` instances, `Submodule.spanFinrank` API over PIRs and projective/chain-ring modules, and two-sided chain-ring free hulls (`Submodule.exists_free_hull_of_isChainRing`) |
| [PaperLib/RingTheory/QuasiFrobenius/BilinearDuality.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/QuasiFrobenius/BilinearDuality.lean) | Unconditional composition-length modular law, two-sided `(R, R)`-bilinear pairings (`Ring.IsBilinearPairing`, `Ring.IsNondegeneratePairing`, `Ring.rightOrthogonal`, `Ring.leftOrthogonal`, `Ring.piPairing`, `Ring.mulPairing`), Anderson–Fuller / Curtis–Reiner quasi-Frobenius module duality, and `ZMod 4` / `ℤ` witnesses |

### Paper Formalization (`Papers/arxiv_2607_02377/`)

| Module | Source Coverage |
| :--- | :--- |
| [GaloisFoundations.lean](Papers/arxiv_2607_02377/GaloisFoundations.lean) | Section 2 preamble (`IsPosetIdeal`, `posetIdealClosure`, Hamming/poset supports), Section 2.1 (`IsIntGaloisConnection`, `dualProfile`, `dualWeight`), Subsections 3.1–3.5 (fibers, scaling, Singleton bounds, generalized Singleton bounds, extremal sum `φ(1) + τ(1) = m + 2`) |
| [GaloisDuality.lean](Papers/arxiv_2607_02377/GaloisDuality.lean) | Subsections 3.6–3.12 (order duality, generalized Singleton equality criterion, MDS discrepancy, `φ(1) + τ(1) = m` and `= m + 1`, `IsEvasiveGalois`, and Wei-type partition `weiSetA`/`weiSetB`) |
| [CodingExamples.lean](Papers/arxiv_2607_02377/CodingExamples.lean) | Section 2.1 Examples 2.1–2.5: Hamming GHWs/DLPs (bridged to `TauCeti.generalizedHammingWeight`), poset GPWs/profiles + antichain reduction, Gabidulin GRWs/DIPs over arbitrary field extensions, Delsarte matrix GMWs/DRPs, and dual-code identities (`Submodule.euclideanDual`, `delsarteDual`) |
| [RingPreliminaries.lean](Papers/arxiv_2607_02377/RingPreliminaries.lean) | Section 2.2: `IsQuasiFrobeniusPaper ↔ Ring.IsQuasiFrobenius`, Lemma 2.4 + `SkewDual` counterexample to one-sided free hulls, Lemma 2.5(1)–(2) orthogonal duality over QF and chain rings |
| [CodingApplications.lean](Papers/arxiv_2607_02377/CodingApplications.lean) | Section 3 Examples 3.1 and 3.3–3.9: security drops, Singleton & generalized Singleton bounds (`TauCeti.IsMDS` bridge), MDS/MRD/$i$-MDS/$i$-MRD/NMDS/NMRD/dually QMRD duality, and MDS/MRD discrepancy invariance |
| [EvasiveSubspaces.lean](Papers/arxiv_2607_02377/EvasiveSubspaces.lean) | Subsection 3.2 Example 3.2 (`associatedDelsarteCode`), Subsection 3.11 evasive subspaces & `[25, Theorem 3.3]` + Remark 3.1, Remarks 4.1–4.3 rank/matrix bridges, Remark 4.7 scattered bound + $\mathbb{F}_{16}/\mathbb{F}_2$ counterexample without $h \le p$, and $\mathbb{F}_8/\mathbb{F}_2$ sharpness witness |
| [RankWeightPIR.lean](Papers/arxiv_2607_02377/RankWeightPIR.lean) | Section 4.1: `genRankWeight`, `rankProfile`, `minRankWeight`, Galois connection & Singleton bounds over principal left ideal rings, MRD/QMRD/NMRD/$i$-MRD & evasive rank-metric codes, repaired Proposition 4.6 over two-sided chain rings, and right-module (`Rᵐᵒᵖ`) specialization |
| [RankWeightChainRing.lean](Papers/arxiv_2607_02377/RankWeightChainRing.lean) | One-sided left chain ring disproof of Proposition 4.6, Subsections 4.2–4.7 over two-sided chain rings (Wei-type duality, MRD/dually QMRD/NMRD/$i$-MRD/evasiveness, scattered bound for non-free codes via free hulls), and non-field `ZMod 4` MRD witness |
| [ExtendedPosetBlocks.lean](Papers/arxiv_2607_02377/ExtendedPosetBlocks.lean) | Section 5 preamble, Lemma 5.1, and ideal-chain step lemmas: bimodule annihilators (`bimodRightAnn`, `bimodLeftAnn`), block submodules (`rhoSubmodule`, `deltaSubmodule`), coordinate product composition lengths, and `posetIdealChains` step extensions |
| [ExtendedPosetGalois.lean](Papers/arxiv_2607_02377/ExtendedPosetGalois.lean) | Subsections 5.1–5.2: left/right EGPWs and profiles (`egpwLeft`, `egppLeft`, `egpwRight`, `egppRight`), Remark 5.1 ideal chains, Propositions 5.1–5.2, Theorem 5.1 Galois connection and step bounds, and Remark 5.2 strict monotonicity |
| [ExtendedPosetDuality.lean](Papers/arxiv_2607_02377/ExtendedPosetDuality.lean) | Subsection 5.3: coordinatewise code pairing (`qfCodePairing`, `qfCodeDualRightOrderDual`), Lemma 5.2 (`dualIdealTuple`, `dualSubsetTuple`), Theorem 5.2 Wei-type duality over QF rings, Remark 5.3 specializations, and non-field `ZMod 4` poset witness |

## Verification

Verified on frozen `HEAD` with zero `sorry`s and zero warnings (`warningAsError = true`):
- `lake build` on `Papers_arxiv_2607_02377` and `PaperLib` dependencies
- `lake exe runLinter --no-build` on `Papers.arxiv_2607_02377.*`
- `lake exe module-system` on `Papers.arxiv_2607_02377.*`
- `lake exe axioms --module` on `Papers.arxiv_2607_02377.*`
- Static, source-option, and proof-cone checks (`scripts/pre_commit.py`)

## Formalization Notes

The following discrepancies were identified while formalizing the compiled source of Jianhua Zheng, Yang Xu, Yidan Chen, Haibin Kan, and Guangyue Han, *Generalized Rank Weight and Extended Generalized Poset Weight Defined For Codes Over Rings: A Galois Connection Approach* (`arXiv:2607.02377v4`, `AB20150039________.tex`) in Lean 4.

### 1. Section 2.2, Lemma 2.4 (Part 2): One-Sided Left Chain Ring Hypothesis for Free Hulls

- **Compiled location**: `AB20150039________.tex`, Section 2.2, Lemma 2.4, lines 307–309 (`arXiv:2607.02377v4`).
- **Paper statement**: Lemma 2.4 asserts that if $R$ is a principal left ideal ring and $M$ is a finitely generated free left $R$-module, and $R$ is additionally a left chain ring, then for every submodule $B \le_R M$ there exists a free left $R$-submodule $H \le_R M$ such that $B \subseteq H$, $\mathrm{rank}_R(H) = \mathrm{rank}_R(B)$, and $\mathrm{rank}_R(B \cap V) = \mathrm{rank}_R(H \cap V)$ for all $V \le_R M$, citing `[19, Section 2]` (which treats finite chain rings, where left and right chain conditions coincide).
- **Discrepancy**: The existence of a rank-preserving free hull fails over infinite noncommutative one-sided left chain rings that are not right chain rings (and hence not two-sided chain rings). Specifically, let $K = \mathbb{Q}(X_0, X_1, \dots)$ (`SkewFieldCounterexample := FractionRing (MvPolynomial ℕ ℚ)`), let $\sigma : K \to K$ be the non-surjective field endomorphism shifting $X_n \mapsto X_{n+1}$ (`skewEndo`), and form the dual-numbers skew ring $R_0 = K \oplus K \varepsilon$ (`SkewDual K σ`) with $\varepsilon^2 = 0$ and $\varepsilon a = \sigma(a) \varepsilon$. Then:
  - $R_0$ is a left chain ring (`SkewDual.instIsLeftChainRing`) with unique nontrivial proper left ideal $R_0 \varepsilon$,
  - the cyclic submodule $B = R_0 \cdot ((0, 1), (0, X_0)) \le_{R_0} R_0^2$ has generator rank $\mathrm{rank}_{R_0}(B) = 1$, yet every free rank-$1$ submodule $V \le_{R_0} R_0^2$ intersects $B$ trivially (`B ⊓ V = ⊥`, proved in `SkewDual.inf_eq_bot_of_free_rank_one`), so no rank-$1$ free hull $H \supseteq B$ exists (`SkewDual.not_exists_free_hull_of_not_mem_range`, packaged globally in `exists_leftChainRing_not_exists_free_hull`).
- **Formalized repair**: Part 2 of Lemma 2.4 holds over any two-sided chain ring (`[Ring.IsChainRing R]`), i.e., a ring that is both a left and a right chain ring (which automatically covers all finite chain rings and commutative chain rings). This sharp statement and proof are formalized in `PaperLib.RingTheory.QuasiFrobenius.ChainRing` (`Submodule.exists_free_hull_of_isChainRing`) and `Papers/arxiv_2607_02377/RingPreliminaries.lean` (`exists_free_hull_spanFinrank`).

### 2. Section 4.1, Proposition 4.6: One-Sided Left Chain Ring Hypothesis for Free-Submodule Rank Profiles and Free Code Hulls

- **Compiled location**: `AB20150039________.tex`, Section 4.1, Proposition 4.6, lines 1131–1139 (`arXiv:2607.02377v4`).
- **Paper statement**: Proposition 4.6 states that if $R$ is a left chain ring and $M$ is a finitely generated free left $R$-module, then for any $C \le_R M^\Omega$ and any $l \in [0, m]$, $\psi(l)$ equals the maximum of $\mathrm{rank}_R(C \cap V^\Omega)$ over free submodules $V \le_R M$ of rank $l$, and there exists a free code $E \le_R M^\Omega$ with $\mathrm{rank}_R(E) = \mathrm{rank}_R(C)$ and $C \subseteq E$ having identical generalized rank weights and rank profiles.
- **Discrepancy**: The proof in `arXiv:2607.02377v4` relies directly on Part 2 of Lemma 2.4. Over the same one-sided left chain ring $R_0 = \mathrm{SkewDual}\ K\ \sigma$, taking $M_0 = R_0^2$, $\Omega_0 = \mathrm{Fin}\,1$, and $C_0 = B^{\Omega_0}$ (`k = 1`), we prove in `skewDual_counterexample_rankProfile_free` and `exists_leftChainRing_counterexample_rankProfile_free` (`Papers/arxiv_2607_02377/RankWeightChainRing.lean`) that:
  - $\psi(1) = \mathrm{rank}_{R_0}(C_0) = 1$, whereas $\mathrm{rank}_{R_0}(C_0 \cap V^{\Omega_0}) = 0$ for every free rank-$1$ submodule $V \le_{R_0} M_0$, so the free-submodule supremum at $l = 1$ equals $0 \neq 1 = \psi(1)$;
  - no free submodule $E \le_{R_0} M_0^{\Omega_0}$ with $\mathrm{rank}_{R_0}(E) = 1$ contains $C_0$.
- **Formalized repair**: Both assertions of Proposition 4.6 hold under the two-sided chain-ring hypothesis `[Ring.IsChainRing R]` (which is also the standing hypothesis already assumed by Section 4.2 immediately following Proposition 4.6). The repaired theorems `rankProfile_eq_sSup_free`, `exists_free_hull_eq_genRankWeight_and_rankProfile`, and `exists_free_hull_same_genRankWeight_and_rankProfile` are proved in `Papers/arxiv_2607_02377/RankWeightPIR.lean` and used throughout Sections 4.2–4.7 in `Papers/arxiv_2607_02377/RankWeightChainRing.lean`.

### 3. Section 4.7, Remark 4.7: Omitted Side Condition $h \le p$ in the Scattered Bound

- **Compiled location**: `AB20150039________.tex`, Section 4.7, Remark 4.7, lines 1390–1392 (`arXiv:2607.02377v4`).
- **Paper statement**: Following Remark 4.3(2), Remark 4.7 states that if $h \in [0, m - 2]$ and the row-span subspace $U \le_{\mathbb{F}} \mathbb{E}^p$ is $(h, h)$-evasive in $\mathbb{E}^p$, then the associated Delsarte code $C$ is $(h, h)$-evasive and either $\dim_{\mathbb{F}}(U) \le \frac{np}{h+1}$ or $A = \mathbb{E}^{[m]}$.
- **Discrepancy**: Remark 4.3(2) relates $(h, r)$-evasiveness of $U \le_{\mathbb{F}} \mathbb{E}^p$ to $(h, r)$-evasiveness of $C$ under the condition $h \le \min\{p - 1, r\}$ (so in particular $h \le p$). When $p < h \le m - 2$, $(h, h)$-evasiveness of $U$ in $\mathbb{E}^p$ holds vacuously (no $\mathbb{E}$-subspace of $\mathbb{E}^p$ has $\mathbb{E}$-dimension $h > p$), while $C$ fails to be $(h, h)$-evasive and both alternatives $\dim_{\mathbb{F}}(U) \le \frac{np}{h+1}$ and $A = \mathbb{E}^{[m]}$ can fail. `exists_remark4_7_counterexample_of_lt_h` (`Papers/arxiv_2607_02377/EvasiveSubspaces.lean`) proves this explicitly over $\mathbb{F}_{16}/\mathbb{F}_2$ ($n = 4$, $m = 4$, $p = 1$, $h = 2 \in [0, m - 2]$), where $U = \mathbb{F}_2^4$ is vacuously $(2, 2)$-evasive in $\mathbb{F}_{16}^1$, yet $C$ is not $(2, 2)$-evasive, $\dim_{\mathbb{F}_2}(U) = 4 > \frac{4 \cdot 1}{3}$, and $A \neq \mathbb{F}_{16}^4$.
- **Formalized repair**: `scattered_bound_evasive_subspace` and `scattered_bound_evasive_subspace_finrank` (`Papers/arxiv_2607_02377/EvasiveSubspaces.lean`) include the explicit side condition `hhκ : h ≤ (Fintype.card κ : ℤ)` ($h \le p$), from which $h \le p - 1$ follows via `hev` and `h ∈ [0, m - 2]`.

### Notes on Internal Cross-References

- In Section 5.3, Remark 5.3 (`AB20150039________.tex:1609-1611`) refers to "Theorem 5.3", which is the numbering of the immediately preceding Wei-type duality theorem (`AB20150039________.tex:1578-1587`, the second theorem of Section 5). No mathematical statement is affected.
