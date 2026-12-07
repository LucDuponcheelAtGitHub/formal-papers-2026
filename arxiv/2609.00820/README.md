# Krasner Completions of Filtered Bands (`arXiv:2609.00820`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Toshiro Hiranouchi, *"Krasner Completions of Filtered Bands"* (`arXiv:2609.00820`).

## Formalization Notes

See `## Formalization Notes`.

## Source & Attribution

- **Title**: *Krasner Completions of Filtered Bands*
- **Author(s)**: Toshiro Hiranouchi
- **Copyright**: Copyright © 2026 Toshiro Hiranouchi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.00820 (`arXiv:2609.00820v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every compiled definition, lemma, proposition, theorem, corollary, and mathematical example in `band.tex` (`arXiv:2609.00820`), built on top of canonical band, subband, quotient band, projective limit, commutative-ring band, and Krasner hyperring/hyperfield foundations in `PaperLib/Algebra/Band/`. All proofs are complete (`sorry`-free) and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

### Paper Modules (`Papers/arxiv_2609_00820/`)

All declarations in `Papers/arxiv_2609_00820/` live inside `namespace Papers.arxiv_2609_00820` and are re-exported by `Papers/arxiv_2609_00820.lean`.

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2609_00820/NullLocus.lean` | $r$-th null locus $\mathcal{N}_r(B)$ (`dfn:null-locus`), subband restriction (`dfn:subband`), null-reflection isomorphism criterion (`eq:isom`), closedness of $\mathcal{N}_r(R)$ for topological commutative rings. |
| `Papers/arxiv_2609_00820/BandFiltration.lean` | Filtered bands $(B, \mathcal{U})$, projective Krasner completion $\widehat{B}_{\mathcal{U}} = \varprojlim_i B/U_i$, canonical morphism, functoriality, cofinal/order-iso reindexing, limit cone, and filtration/product topologies (`dfn:filtered-band`). |
| `Papers/arxiv_2609_00820/FilteredBand.lean` | Null-locus closure lemma (`lem:closure-null`), main reconstruction criterion (`thm:criterion`, `thm:intro-main`), idyll reconstruction criterion (`cor:idyll-criterion`), subband reconstruction (`cor:subband-reconstruction`), and non-vacuity witness on `Band.signSubbandRat`. |
| `Papers/arxiv_2609_00820/ValuedFieldBasic.lean` | Canonical additive value group $\Gamma = v(K^\times)$, nonnegative cone $\Gamma_{\ge 0}$, principal unit subgroups $U_v^\gamma$, comparison $K / U_v^\gamma \simeq B(K_\gamma)$ (`prop:field-quotient`), and ultrametric null-relation characterization. |
| `Papers/arxiv_2609_00820/ValuedField.lean` | Finite-level completion comparison $K / U_v^\gamma \simeq \widehat{K} / U_{\widehat{v}}^\gamma$ (`prop:finite-level-comparison`), Krasner--Linzi reconstruction $\widehat{K} \simeq \varprojlim_\gamma K / U_v^\gamma \simeq \varprojlim_\gamma K_\gamma$ (`thm:krasner`, `eq:kras`), and concrete witnesses on `LaurentSeries ℚ` and `RatFunc ℚ`. |
| `Papers/arxiv_2609_00820/ValuationRing.lean` | Valuation ring principal unit filtrations, ultrametric null-relation criterion (`lem:valuation-ring-null`), finite-level comparison (`prop:valuation-ring-finite-level-comparison`), and non-idyll valuation-ring Krasner reconstruction (`thm:valuation-ring-krasner`). |
| `Papers/arxiv_2609_00820/ValuationRingExample.lean` | Bridged Krasner reconstruction for the Section 3.2 example $k[t]_{(t)} \hookrightarrow k\llbracket t \rrbracket$ (`powerSeriesKrasnerEquiv`) via `k[t]_{(t)} ≃+* 𝒪[RatFunc k]`, `PowerSeries k ≃+* 𝒪[Completion (RatFunc k)]`, and $\mathbb{N}$-reindexing (`1 + t^{n+1} k[t]_{(t)}`), plus non-idyll proof and $\mathbb{Q}$-witness. |
| `Papers/arxiv_2609_00820/PartialField.lean` | Partial-field bands $B_G = G \cup \{0\}$, idyll property, abelian group filtrations, and partial-field reconstruction over Hausdorff topological fields (`cor:partial-field-reconstruction`). |
| `Papers/arxiv_2609_00820/PadicPartialField.lean` | The $p$-adic partial-field idyll $B_G \subset \mathbb{Q}_p$ for $G = p^{\mathbb{Z}} \cdot \{\pm 1\} \cdot (1 + p\mathbb{Z}_p)$ ($p > 3$), topological-group decomposition (`padicPartialGroupContinuousMulEquiv`), reconstruction as a Krasner completion, and proof that $B_G$ does not arise from any commutative Krasner hyperring or hyperfield (`ex:nonhyperfield`), with sharpness at $p = 2, 3$ and concrete witness at $p = 5$. |
| `Papers/arxiv_2609_00820/UnitBand.lean` | Unit bands $B^\times(R) = R^\times \cup \{0\}$ (`def:uband`), Jacobson-radical principal unit filtrations $U_n = 1 + I^n$, finite-level reduction isomorphisms (`prop:adic-finite-level`), and the adic comparison theorem $B^\times(\widehat{R}) \simeq \widehat{B^\times(R)}_{\mathcal{U}}$ (`thm:adic-comparison`). |
| `Papers/arxiv_2609_00820/UnitBandExamples.lean` | Adic completion identifications and non-hyperring/non-hyperfield proofs for $k[x_1, \dots, x_d]_{(x_1, \dots, x_d)} \hookrightarrow k\llbracket x_1, \dots, x_d \rrbracket$ and the nodal curve $k[x, y]_{(x, y)}/(xy) \hookrightarrow k\llbracket x, y \rrbracket/(xy)$. |

### Reusable Band Theory Modules (`PaperLib/Algebra/Band/`)

Paper-independent band-theoretic infrastructure extending `PaperLib.Algebra.Band.Defs` and `PaperLib.Algebra.Band.Examples`:

- `PaperLib/Algebra/Band/FormalSum.lean`: pointed formal sums `PointedFormalSum` and their semiring/multiset API.
- `PaperLib/Algebra/Band/Morphisms.lean`: null ideals (`Band.nullIdeal`, `Band.ofNullIdeal`), `BandHom`/`BandEquiv` fundamentals, null reflection, and band-isomorphism characterizations.
- `PaperLib/Algebra/Band/Subband.lean`: `SubmonoidWithZero`, `Subband`, induced band/idyll structures, complete lattice, and `Subband.comap`.
- `PaperLib/Algebra/Band/Quotient.lean`: quotient bands $B / U$, universal property, functoriality, transition morphisms (`lem:transition`), and unit-group identification.
- `PaperLib/Algebra/Band/Limits.lean`: category `BandCat`, sections, limit cones, `HasLimits`, and forgetful limit preservation.
- `PaperLib/Algebra/Band/Tower.lean`: projective band towers `BandTower`, limits, cofinal/order-iso reindexing, unit limits, and idyll stability.
- `PaperLib/Algebra/Band/Rings.lean`: commutative-ring null ideals, full faithfulness of `Band.ofCommRing`, and concrete subbands (`Band.pmOneSubband`, `Band.signSubbandRat`).
- `PaperLib/Algebra/Band/Hyperring.lean`: commutative Krasner hyperrings/hyperfields, unital inclusion morphisms, associated bands `HyperringBand`, and non-hyperring obstruction.
- `PaperLib/Algebra/Band/KrasnerQuotient.lean`: Krasner quotient hyperrings `KrasnerQuotient U` for any commutative ring $R$ and unit subgroup $U \le R^\times$, canonical isomorphism $B(R) / U \simeq B(R /_K U)$ (`Band.quotientBandEquivKrasnerQuotient`), and the Krasner hyperfield $K / K^\times \simeq \mathbb{K}$ for $|K| > 2$ (whereas the valued-field instance $K / U_v^\gamma \simeq B(K_\gamma)$ is proved in `Papers/arxiv_2609_00820/ValuedFieldBasic.lean`).

## Correspondence to Paper Statements

| Paper Statement (`band.tex`) | Lean Declaration |
|:--- |:--- |
| Definition `dfn:band` (Bands) | `Band` (`PaperLib.Algebra.Band.Defs`), `PointedFormalSum` (`PaperLib.Algebra.Band.FormalSum`), `Band.nullIdeal`, `Band.ofNullIdeal` (`PaperLib.Algebra.Band.Morphisms`) |
| Equation `eq:isom` (Null reflection) | `Papers.arxiv_2609_00820.reflectsNull_iff_forall_mem_nullLocus` |
| Definition `dfn:idyll` (Idylls) | `Band.IsIdyll` (`PaperLib.Algebra.Band.Defs`) |
| Definition `dfn:subband` (Subbands) | `Subband` (`PaperLib.Algebra.Band.Subband`), `Papers.arxiv_2609_00820.nullLocus_subband_eq_preimage` |
| Definition `dfn:quotient-band`, Lemma `lem:transition` | `QuotientBand`, `QuotientBand.transition` (`PaperLib.Algebra.Band.Quotient`) |
| Definition `dfn:filtered-band` | `Papers.arxiv_2609_00820.BandFiltration`, `BandFiltration.KrasnerCompletion`, `BandFiltration.topology` |
| Definition `dfn:null-locus` | `Papers.arxiv_2609_00820.nullLocus`, `isClosed_nullLocus_commRing` |
| Lemma `lem:closure-null` | `Papers.arxiv_2609_00820.BandFiltration.forall_isNullFamily_mk_iff_mem_closure_nullLocus` |
| Theorem `thm:criterion` / Theorem `thm:intro-main` | `Papers.arxiv_2609_00820.BandFiltration.exists_bandEquiv_canonicalHom_iff`, `krasnerCompletionEquivOfClosedNullLocus` |
| Corollary `cor:idyll-criterion` | `Papers.arxiv_2609_00820.BandFiltration.krasnerCompletionEquivOfUnitsBijective` |
| Corollary `cor:subband-reconstruction` | `Papers.arxiv_2609_00820.subbandKrasnerCompletionEquiv`, `subbandKrasnerCompletionEquivOfUnitsBijective` |
| Proposition `prop:field-quotient` | `Papers.arxiv_2609_00820.ValuedField.fieldQuotientBandEquiv` |
| Proposition `prop:finite-level-comparison` | `Papers.arxiv_2609_00820.ValuedField.finiteLevelBandEquiv`, `finiteLevelKrasnerEquiv` |
| Theorem `thm:krasner` / Equation `eq:kras` | `Papers.arxiv_2609_00820.ValuedField.krasnerCompletionEquiv`, `krasnerHyperfieldTowerEquiv` |
| Lemma `lem:valuation-ring-null` | `Papers.arxiv_2609_00820.ValuationRingBand.finset_sum_of_mk_integerBandFiltration_mem_nullIdeal_iff` |
| Proposition `prop:valuation-ring-finite-level-comparison` | `Papers.arxiv_2609_00820.ValuationRingBand.integerFiniteLevelEquiv` |
| Theorem `thm:valuation-ring-krasner` | `Papers.arxiv_2609_00820.ValuationRingBand.integerKrasnerEquiv`, `valuationRingKrasnerEquiv` |
| Example ($k[t]_{(t)} \hookrightarrow k\llbracket t \rrbracket$) | `Papers.arxiv_2609_00820.ValuationRingBand.powerSeriesKrasnerEquiv`, `powerSeriesKrasnerEquiv_apply_localPolyToPowerSeries`, `localPolyEquivIntegerRatFunc`, `powerSeriesEquivCompletionIntegerRatFunc`, `not_isIdyll_powerSeries` |
| Section 3.3 Definition ($B_G$) | `Papers.arxiv_2609_00820.partialFieldSubband`, `PartialFieldBand`, `instIsIdyllPartialFieldBand` |
| Corollary `cor:partial-field-reconstruction` | `Papers.arxiv_2609_00820.partialFieldKrasnerEquiv` |
| Example `ex:nonhyperfield` | `Papers.arxiv_2609_00820.padicPartialGroupContinuousMulEquiv`, `padicPartialBandKrasnerEquiv`, `padicPartialBand_reconstructible_and_not_hyperfield` |
| Equation `def:uband` ($B^\times(R)$) | `Papers.arxiv_2609_00820.unitSubband`, `UnitBand`, `UnitBand.instIsIdyll` |
| Proposition `prop:adic-finite-level` | `Papers.arxiv_2609_00820.unitBandFiniteLevelEquiv` |
| Theorem `thm:adic-comparison` | `Papers.arxiv_2609_00820.unitBandAdicComparisonEquiv` |
| Section 3.4 Examples (Power series & nodal curve) | `Papers.arxiv_2609_00820.unitBandMvPowerSeriesEquiv`, `unitBandFormalNodeEquiv`, `krasnerCompletionLocalMvPoly_isEmpty_bandEquiv_hyperfield`, `krasnerCompletionLocalNode_isEmpty_bandEquiv_hyperfield` |
