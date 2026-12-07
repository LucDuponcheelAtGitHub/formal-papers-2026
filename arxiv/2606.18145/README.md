# Formalization of *A polynomial-time approximation scheme for minimum-weight decoding of topological codes* (`arXiv:2606.18145`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Shouzhen Gu, Lily Wang, and Aleksander Kubica, *"A polynomial-time approximation scheme for minimum-weight decoding of topological codes"* (`arXiv:2606.18145`). All definitions and theorems live in `namespace Papers.arxiv_2606_18145` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom or megatheorem axioms.

## Source & Attribution

- **Title**: *A polynomial-time approximation scheme for minimum-weight decoding of topological codes*
- **Author(s)**: Shouzhen Gu, Lily Wang, Aleksander Kubica
- **Copyright**: Copyright © 2026 Shouzhen Gu, Lily Wang, Aleksander Kubica (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.18145 (`arXiv:2606.18145v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- `PaperLib.InformationTheory.Coding.StabilizerCode.Defs` (`InformationTheory.Coding.PauliOp`, `InformationTheory.Coding.StabilizerCode`, symplectic inner product, centralizer, `IsNontrivialLogical`, `minDist`).
- `PaperLib.InformationTheory.Coding.CSSCode.ToricCode` (`QuantumCoding.CSSCode.toricCode2D`, bridged 1:1 with `toricCode2DTTI` via `toricCode2DTTI_syndrome_eq_toricCode2D`).
- `CslibFrontier.Probability.PMF.Uniform` (`Cslib.Probability.PMF.uniformOfFintype`, `toOuterMeasure_uniformOfFintype_toReal`).

## Main Results

Every formal theorem, lemma, property, algorithm, equation, and corollary in `main.tex` (Sections 2–6 and 8) is formalized in `Papers/arxiv_2606_18145/` (Section 7 contains informal discussion sketches without numbered theorem statements):

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2606_18145.*`) | Module |
| :--- | :--- | :--- |
| Sec. 2 (`L125–153`): 2D TTI codes & 2D toric code model | `Code2DTTI`, `toricCode2DTTI`, `toricCode2DTTI_syndrome_eq_toricCode2D` | `Code2DTTI.lean` |
| Theorem 1 (`L158–161`, `L558–564`): Randomized & derandomized PTAS | `randomizedPTAS`, `derandomizedPTAS`, `ptas_2d_tti_randomized`, `ptas_2d_tti_derandomized`, `ptas_2d_tti_main`, `toricCode_ptas_nonvacuous` | `MainPTAS.lean` |
| Sec. 3 (`L166–191`): Shifted square dissection & hierarchical nested portals | `GridSpec`, `Shift`, `Square`, `Segment`, `PortalSpec`, `PortalSpec.squarePortals_subset_biUnion_subsquares` | `Dissection.lean`, `Portals.lean` |
| Definition 2 (`L197–200`): `r`-light errors | `PortalSpec.IsRLight` | `Portals.lean` |
| Algorithm 1 (`L225–281`): Dynamic program | `dpTable`, `dpSolve`, `dpTable_correct`, `dpSolve_correct` | `SquareGeometry.lean`, `DynamicProgram.lean` |
| Theorem 4 & Eqs. (2)–(5) (`L284–317`): DP optimality, time & space bounds | `card_rLightBoundaryConfigs_le`, `card_rLightLifts_le`, `dpTimeSteps_le`, `dpSpaceCells_le`, `dp_theorem` | `DPComplexity.lean` |
| Theorem 5 (Structure Theorem) & Eqs. (10), (13) (`L329–335`, `L453–474`) | `structure_patching_step`, `structure_rerouting_step`, `sum_totalPatchCost_le`, `sum_totalRerouteCost_le`, `structure_theorem` | `LineTree.lean`, `StructurePatching.lean`, `StructureTheorem.lean` |
| Lemma 6 (`L341–348`): Buffer disjointness & intersection count `≤ 4q` | `buffer_disjoint_of_level_ge`, `card_lowerLevel_buffers_inter_le` | `Dissection.lean` |
| Property 7 (`L373–382`): Patching property (sharp form) | `HasPatchingProperty`, `patching_disjoint_lowerLevel` | `PatchingRerouting.lean` |
| Property 7 proof for toric code (`L384–393`): Toric code patching (`g = 4`, `β = 4`) | `toric_patching_property` | `ToricPatching.lean` |
| Property 8 (`L396–404`): Rerouting property (sharp form) | `HasReroutingProperty` | `PatchingRerouting.lean` |
| Property 8 proof for toric code (`L405–414`): Toric code rerouting (`g' = 32`, `β' = 1`) | `toric_rerouting_property` | `ToricRerouting.lean` |
| Lemma 9 (`L419–424`): `∑_ℓ t(ℓ, e) ≤ 2 |e|` | `sum_lineCrossings_le_two_mul_weight` | `Dissection.lean` |
| Lemma 10 (`L482–511`): Moving boundary excitations off `(c, d)` grid lines | `shiftMoveOp`, `shiftMoveOp_noBoundaryExcitations`, `sum_cd_shiftMoveOp_weight_le`, `random_shift_move_syndrome` | `ShiftMove.lean` |
| Lemma 11 (`L513–527`): General 2D TTI patching (`g = 4q`, `β = 4q`) | `tti_patching_property` | `PatchingRerouting.lean` |
| Lemma 12 (`L542–554`): General 2D TTI rerouting (`g' = 24q²`, `β' = 4q`) | `tti_rerouting_property` | `PatchingRerouting.lean` |
| Section 8 discussion corollary (`L680`): Correcting errors up to `(1 - δ) d / 2` | `approx_decoder_corrects_below_half_distance`, `approx_decoder_corrects_up_to_one_minus_eps_half_dist` | `MainPTAS.lean` |

## Architecture and Proof Notes

The formalization is organized into 14 submodules exported by `Papers/arxiv_2606_18145.lean`.

- **Exact `s₀`-cancellation in Theorem 1**: In `MainPTAS.lean` (`ptasDecodeAtShift_good_prob`), the joint expectation over all `L²` shifts `(a, b, c, d)` combines the fine-shift crossing identity `∑_{c, d} ∑_ℓ t(ℓ, e₀) = 2 s₀ |e₀|` (`sum_cd_lineCrossings_eq` in `ShiftMove.lean`) with the crossing-parameterized patching and rerouting sums (`sum_totalPatchCost_le_crossings`, `sum_totalRerouteCost_le_crossings` in `StructureTheorem.lean`). The factor of `s₀` cancels identically against `s₀²` in the denominator, yielding lightness `r = O_{q,w}(1/ε)` and portal count `m = O_{q,w}((log L)/ε)` strictly linear in `1/ε` and matching the exact `L² (log L)^{O(1/ε)}` and `L⁴ (log L)^{O(1/ε)}` complexity bounds of Theorem 1 for all power-of-two lattice sizes `L = 2^k` (`k ≥ 1`, using `exactMinWeightDecode` when `L ≤ s₀`).
- **Joint non-vacuity**: `toricCode_ptas_nonvacuous` instantiates `ptas_2d_tti_main` on `toricCode2DTTI 16` (`q = 2`, `p₀ = 2`, `w = 4`, `ε = 1/2`) with the nonzero weight-1 error `singleXError (0, 0) 0` and nonzero syndrome `σ`.

## Formalization Notes

During formalization of `arXiv:2606.18145`, two local inequalities in the statements of Properties 7 and 8 required slight sharpening to hold in full generality; both are backed by compiled counterexample theorems under standard Lean axioms, and their sharp formulations match how the paper's own proofs use them downstream:

1. **Property 7 (Patching Property), item 3 (`main.tex:379`, `arXiv:2606.18145`)**: The literal phrasing states that the support of the replacement error `e'` does not intersect any line segment `T'` of level `j ≤ i` (`supp e' ∩ T' = ∅`). When `T` is a proper subsegment of a lower-level segment `T'` on the same grid line (`T ⊊ T'`), any equivalent error supported on `B_T` must still carry nontrivial support on `T` (hence on `T'`) to preserve the parity of excitations across `T`. This literal phrasing is refuted on the concrete `16 × 16` toric code by `Papers.arxiv_2606_18145.patching_literal_disjoint_subsegment_counterexample` (`ToricPatching.lean`). The sharp condition—matching Lemma 6 (1) (`main.tex:343`)—requires disjointness only outside `T`, i.e., `(supp e' \ T) ∩ T' = ∅`. This is formalized in `HasPatchingProperty`, proved for both 2D TTI codes (`tti_patching_property`) and the 2D toric code (`toric_patching_property`), and suffices directly for `structure_patching_step` and `structure_theorem`.
2. **Property 8 (Rerouting Property), item 3 (`main.tex:402`, `arXiv:2606.18145`)**: The literal multiplicative weight bound `|e'| ≤ (g' L / (2^i m)) |e|` fails on fine segments with `L / 2^i < m / g'`, where `g' L / (2^i m) < 1` forces `|e'| < |e|` even though a weight-1 error on a segment has no weight-0 equivalent replacement. For every constant `g' : ℕ`, this literal bound is refuted on the concrete `8 × 8` toric code by `Papers.arxiv_2606_18145.rerouting_literal_weight_bound_counterexample` (`ToricPatching.lean`). The sharp weight-increase bound `|e'| ≤ |e| + (g' L / (2^i m)) |supp e \ P_T|` matches the paper's own proof of Lemma 12 (`main.tex:553`: *"the error weight may be increased by a factor of at most..."*) and Eq. (13) (`main.tex:460–466`), and is proved in `tti_rerouting_property`, `toric_rerouting_property`, and `structure_theorem`.
