# Formalization of `arXiv:2610.33506v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mandeep Kumar and Brij Kishore Tyagi, *On some bounds for cardinal invariants of the space of quasicontinuous functions with the topology of pointwise convergence* (`arXiv:2610.33506v1`, `On_some_bounds_for_cardinal_invariants.tex`, compiled lines 1–593).

## Source & Attribution

- **Title**: *On some bounds for cardinal invariants of the space of quasicontinuous functions with the topology of pointwise convergence*
- **Author(s)**: Mandeep Kumar, Brij Kishore Tyagi
- **Copyright**: Copyright © 2026 Mandeep Kumar, Brij Kishore Tyagi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.33506 (`arXiv:2610.33506v1`); arXiv math.GN (2026-10-24)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Canonical carriers**: All results are stated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
  - `IsQuasicontinuousAt`, `IsQuasicontinuous`, `IsSemiOpen`, `IsSemiContinuous`, `QuasicontinuousMap`, and `PointwiseQuasicontinuousMap X Y` ($Q_p(X, Y)$) from `PaperLib.Topology.ContinuousMap.Quasicontinuous`;
  - `PointwiseContinuousMap X Y` ($C_p(X, Y)$) from `PaperLib.Topology.ContinuousMap.PointwiseConvergence`;
  - `SorgenfreyLine` ($\mathbb{R}_\ell$) from `PaperLib.Topology.Order.SorgenfreyLine`;
  - `Sym.orderedConfigSet X n` ($\Omega_n(X)$) from `PaperLib.Topology.Sym.Configuration`;
  - Topological cardinal invariants (`pointCharacter`, `spaceCharacter`, `pointTightness`, `topologicalTightness`, `pointPseudocharacter`, `spacePseudocharacter`, `lindelofDegree`, `weakLindelofDegree`, `hereditaryLindelofDegree`, `topologicalDensity`, `hereditaryDensity`, `pointDensityTightness`, `densityTightness`, `cellularity`, `topologicalSpread`, `topologicalWeight`) from `PaperLib.Topology.Cardinal.*`, lifted via Tkachuk–Hodel's $\aleph_0$-floor convention $\aleph_0 + \kappa = \max(\aleph_0, \kappa)$ in `Papers.arxiv_2610_33506.FlooredInvariants`.
- **Namespace & exports**: Every paper-specific declaration lives in `namespace Papers.arxiv_2610_33506` and is re-exported by `Papers/arxiv_2610_33506.lean`.

## Module Overview & Source Correspondence

| Module | Paper Section & Items | Key Declarations in `Papers.arxiv_2610_33506` |
| :--- | :--- | :--- |
| `QuasicontinuousExamples.lean` | Section 1 (, lines 73–79): doubling map, extended $\sin(1/x)$, floor $\lfloor x \rfloor$, monotone left-/right-continuous maps | `doublingMap`, `isQuasicontinuous_doublingMap`, `not_continuous_doublingMap`, `sinInvExt`, `isQuasicontinuous_sinInvExt`, `not_continuous_sinInvExt`, `realFloorMap`, `isQuasicontinuous_realFloorMap`, `not_continuous_realFloorMap`, `IsLeftContinuous.isQuasicontinuous`, `IsRightContinuous.isQuasicontinuous`, `exists_monotone_isLeftContinuous_not_continuous`, `exists_monotone_isRightContinuous_not_continuous` |
| `PointwiseBasis.lean` | Section 2 (, lines 103–145): Definition 2.1, Lemmas 2.2–2.4, subbasis $\mathcal{S}'$, bases $\mathcal{B}, \mathcal{B}'$ | `continuous_isQuasicontinuous`, `sorgenfrey_ofReal_quasicontinuous_nowhere_continuous`, `quasicontinuous_iff_semiContinuous`, `sufficient_quasicontinuous`, `finite_point_separation`, `point_closed_separation`, `subbasisQp`, `instTopologicalSpace_eq_generateFrom_subbasisQp`, `subbaseSet_inter_mem_subbasisQp`, `posTupleBasisQp`, `isTopologicalBasis_posTupleBasisQp`, `isTopologicalBasis_posTupleBasisQp_opens` |
| `FlooredInvariants.lean` | Sections 3–4 (lines 178–180, 240–244, 332–336, 409–413, 445–449): $\aleph_0$-floored cardinal invariants, $w(Q_p(\mathbb{R}, \mathbb{R})) = \mathfrak{c}$, values on $\mathbb{R}$ | `char`, `tight`, `pseudochar`, `lindelofNum`, `weakLindelofNum`, `hereditaryLindelofNum`, `densityCard`, `hereditaryDensityCard`, `densityTight`, `cellularityCard`, `spreadCard`, `weightCard`, `weightCard_pointwiseQuasicontinuousMap_le`, `weightCard_pointwiseQuasicontinuousMap_real` |
| `CharacterPseudochar.lean` | Section 3: Lemma 3.1, Theorem 3.3, Corollary 3.4, Corollary 3.5, Theorem 3.8 | `compact_closed_separation`, `char_pointwiseQuasicontinuousMap_lift`, `char_pointwiseQuasicontinuousMap`, `firstCountableTopology_pointwiseQuasicontinuousMap_iff`, `tight_pointwiseQuasicontinuousMap_le_lift`, `tight_pointwiseQuasicontinuousMap_le`, `weakLindelofNum_le_pseudochar_pointwiseQuasicontinuousMap_lift`, `weakLindelofNum_le_pseudochar_pointwiseQuasicontinuousMap` |
| `TightnessLindelof.lean` | Section 3: Theorem 3.11, Corollary 3.12, Remark 1 | `lindelofNum_pi_fin_le_of_tight_pointwiseQuasicontinuousMap_le`, `lindelofNum_pi_fin_le_tight_pointwiseQuasicontinuousMap`, `lindelofSpace_of_tight_pointwiseQuasicontinuousMap_eq_aleph0`, `tight_pointwiseContinuousMap_le`, `t35Space_of_tight_pointwiseQuasicontinuousMap_real_eq_aleph0` |
| `HereditaryDensityLindelof.lean` | Section 4: Theorems 4.1, 4.3, 4.6, Corollaries 4.2, 4.4, 4.7, Remark 3, and $w(Q_p(X, Y)) = \|X\|$ | `hereditaryLindelofNum_le_hereditaryDensityCard_pointwiseQuasicontinuousMap`, `isHereditarilyLindelof_of_isHereditarilySeparable_pointwiseQuasicontinuousMap`, `hereditaryDensityCard_le_hereditaryLindelofNum_pointwiseQuasicontinuousMap`, `isHereditarilySeparable_of_isHereditarilyLindelof_pointwiseQuasicontinuousMap`, `hereditaryLindelofNum_pointwiseContinuousMap_le`, `hereditaryDensityCard_pointwiseContinuousMap_le`, `weightCard_pointwiseQuasicontinuousMap_eq`, `lindelofNum_pointwiseQuasicontinuousMap_le`, `lindelofSpace_pointwiseQuasicontinuousMap_of_countable` |
| `DensityTightnessSpread.lean` | Section 4: Theorems 4.9, 4.11, 4.14, 4.17, Corollary 4.12 | `densityTight_pi_fin_le_lindelofNum_pointwiseQuasicontinuousMap`, `cellularityCard_le_spreadCard_pointwiseQuasicontinuousMap`, `cellularityCard_le_hereditaryLindelofNum_pointwiseQuasicontinuousMap`, `spreadCard_pi_fin_le`, `spreadCard_orderedConfigSet_le` |
| `DiscreteSumExamples.lean` | Section 4: Example 4.5, Remark 2, Example 4.8, Example 4.13, Remark 4 | `intervalIndicatorQp`, `discreteTopology_range_intervalIndicatorQp`, `hereditaryLindelofNum_real_lt_hereditaryDensityCard_qp`, `hereditaryDensityCard_real_lt_hereditaryLindelofNum_qp`, `hereditaryDensityCard_pointwiseQuasicontinuousMap_real`, `hereditaryLindelofNum_pointwiseQuasicontinuousMap_real`, `convergentReciprocalSet`, `lindelofNum_pointwiseQuasicontinuousMap_sum_discrete_convergentReciprocalSet_lt`, `cellularityCard_real_lt_spreadCard_qp`, `spreadCard_pointwiseQuasicontinuousMap_real` |
| `CantorTightnessExamples.lean` | Section 3: Example 3.2, Example 3.6, unlabelled Remark (lines 236–238), Example 3.9 | `CocountableReal`, `CocountableReal.exm_qcts_compact_closed_sep_fail`, `cantorOscMap`, `cantorOscZero`, `cantorOscSet`, `continuum_le_tight_pointwiseQuasicontinuousMap_real`, `tight_pointwiseQuasicontinuousMap_real`, `pseudochar_pointwiseQuasicontinuousMap_real`, `weakLindelofNum_real_lt_pseudochar` |
| `CompactSorgenfreyExamples.lean` | Section 3: Example 3.10, Example 3.13 | `lindelofNum_fin_onePoint_discrete`, `aleph0_lt_tight_pointwiseQuasicontinuousMap_onePoint_discrete`, `onePoint_discrete_normal_compact_tight_gt_aleph0`, `lindelofNum_fin_le_tight_pointwiseContinuousMap`, `lindelofNum_sorgenfreyLine_lt_tight_pointwiseQuasicontinuousMap` |
| `SpreadGapExamples.lean` | Section 4: Example 4.10, Example 4.16 | `densityTight_fin_convergentReciprocalSet_lt_lindelofNum_qp`, `densityTight_fin_convergentReciprocalSet_lt_lindelofNum_qp_powerset`, `finPowerIndicatorFamily`, `spreadCard_fin_real_lt_spreadCard_fin_pointwiseQuasicontinuousMap_real`, `spreadCard_fin_pointwiseQuasicontinuousMap_real` |

## Formalization Notes

All formalizable statements in Mandeep Kumar and Brij Kishore Tyagi, *On some bounds for cardinal invariants of the space of quasicontinuous functions with the topology of pointwise convergence* (`arXiv:2610.33506v1`, `On_some_bounds_for_cardinal_invariants.tex`, compiled lines 1–593) hold as stated under the paper's standing general-topology conventions. The following minor boundary and typographical details were made explicit during formalization:

1. **Nonemptiness of $X$ in Theorem 3.3 (, lines 182–184)**:
   - *Source text*: "Let $X$ be a Hausdorff space and let $Y$ be a nontrivial $T_1$-space. Then $\chi(Q_p(X,Y))=|X|\cdot \chi(Y)$."
   - *Formalization note*: Under the paper's $\aleph_0$-floored character definition $\chi(Z) = \aleph_0 + \sup_{z \in Z} \chi(z, Z)$, if $X = \emptyset$ then $Q_p(\emptyset, Y)$ is a singleton space with $\chi(Q_p(\emptyset, Y)) = \aleph_0$, whereas $|\emptyset| \cdot \chi(Y) = 0 \cdot \chi(Y) = 0$. Following the standard general-topology convention that topological spaces are nonempty, `char_pointwiseQuasicontinuousMap` and `char_pointwiseQuasicontinuousMap_lift` take `[Nonempty X]`. Corollary 3.4 (`firstCountableTopology_pointwiseQuasicontinuousMap_iff`, lines 194–196) holds for all Hausdorff spaces $X$ including $X = \emptyset$ and is formalized without `[Nonempty X]`.

2. **Distinctness of interpolation nodes in Lemma 2.2 (, lines 116–118)**:
   - *Source text*: "For given $x_1,\dots,x_n\in X$ and (not necessarily distinct) $y_1,\dots,y_n\in Y$, there exists a quasicontinuous function $f:X\rightarrow Y$ such that $f(x_i)=y_i$ for each $i\in\{1,\dots,n\}$."
   - *Formalization note*: As indicated by the contrast "(not necessarily distinct) $y_1,\dots,y_n\in Y$", the domain nodes $x_1, \dots, x_n \in X$ are implicitly distinct; `finite_point_separation` makes this explicit via `(hx : Function.Injective x)`.

3. **Positive integer convention $\mathbb{N} = \{1, 2, \dots\}$ in Example 4.16 (, lines 506–509)**:
   - *Source text*: Line 99 defines "The set of positive integers is denoted by $\mathbb{N}$", and Example 4.16 states that for each $n \in \mathbb{N}$, $s((Q_p(\mathbb{R}, \mathbb{R}))^n) \ge \mathfrak{c} > \aleph_0 = s(\mathbb{R}^n)$.
   - *Formalization note*: Because Lean's `ℕ` starts at `0` (where $(Q_p(\mathbb{R}, \mathbb{R}))^0$ is a singleton with spread $\aleph_0$), `spreadCard_fin_real_lt_spreadCard_fin_pointwiseQuasicontinuousMap_real` and `spreadCard_fin_pointwiseQuasicontinuousMap_real` include `(hn : 0 < n)`.

4. **Proof typo in Theorem 4.14 (, line 498)**:
   - *Source text*: The theorem statement (line 488) correctly states $s(X^{n})\le s((Q_p(X,Y))^{n})$, while the closing sentence of the proof (line 498) writes $s(X^{n})\le s((Q_{p}(X))^{n})$ omitting `,Y`.
   - *Formalization note*: `spreadCard_pi_fin_lift_le` and `spreadCard_pi_fin_le` formalize the exact statement with codomain $Y$.
