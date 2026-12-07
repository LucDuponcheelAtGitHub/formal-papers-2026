# On the combinatorics of the refined 1-leg DT/PT correspondence (`arXiv:2603.29435`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Davide Accadia, Danilo
Lewański, and Sergej Monavari's paper *On the combinatorics of the refined 1-leg DT/PT
correspondence* (`arXiv:2603.29435`, submitted 2026-04-03), formalized in Lean under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following compiled statement and formula discrepancies were identified in
`main.tex` (`arXiv:2603.29435`) during formalization. Each entry
has a compiling counterexample in Lean under all standing assumptions of the paper together with
its repaired counterpart.

1. **Remark 2.3 (`main.tex`, lines 319 and 323 — cocontent weight sign)**:
   - *Source text*: Remark 2.3 writes the per-hook cocontent statistical weight exponent in `f(n)`
     as `coc(hand(□)) - coc(foot(□)) - 1`, intending it to match `ℓ(□) - a(□) - 1`.
   - *Discrepancy*: For a cell `□ = (i, j) ∈ λ`, `hand(□) = (i, j + a(□))` and
     `foot(□) = (i + ℓ(□), j)`, so `coc(hand(□)) - coc(foot(□)) - 1 = a(□) - ℓ(□) - 1`.
   - *Lean counterexample & repair*: `remark23_cocontent_counterexample` in
     [`Papers/arxiv_2603_29435/HillmanGrassl.lean`](Papers/arxiv_2603_29435/HillmanGrassl.lean) shows that on `λ = (2)` at
     `□ = (0, 0)` (`a = 1, ℓ = 0`), `coc(hand(□)) - coc(foot(□)) - 1 = 0` whereas
     `ℓ(□) - a(□) - 1 = -2`. Swapping hand and foot gives
     `coc(foot(□)) - coc(hand(□)) - 1 = ℓ(□) - a(□) - 1`
     (`cellCocontent_intFoot_sub_intHand_sub_one`), used in `rppRefinedStat`.

2. **Equation `eq:Theta` (`main.tex`, line 418 — swapped tectonic shift coordinates)**:
   - *Source text*: Equation `eq:Theta` defines
     `Θ_λ(a, b) = (a - ∑_{k=1}^{K+1-j} y_k, b - ∑_{k=1}^{K+1-i} x_k)`.
   - *Discrepancy*: Horizontal widths `x_k` and vertical heights `y_k` are interchanged in the two
     coordinates, conflicting with Remark `rmk:Theta`, Figure `fig:Theta` (`tecmov.tex`), and the
     proof of Proposition `prop:123:stella`.
   - *Lean counterexample & repair*: `tectonicMoveLit_counterexample_tecmov` in
     [`Papers/arxiv_2603_29435/TectonicSubdivision.lean`](Papers/arxiv_2603_29435/TectonicSubdivision.lean) evaluates the
     literal formula on the diagram `(15^6, 10^4, 5^3, 3^3)` of Figure `fig:Theta` at
     `(15, 0) ∈ R_{5,1} ⊆ ℝ_{\ge 0}^2 \ Y_λ`, giving `(-1, 0) ∉ ℝ_{\ge 0}^2`. Subtracting
     horizontal widths from `a` and vertical heights from `b` (`tectonicMoveReal`,
     `tectonicMoveCells`) restores nonnegativity and matches Figure `fig:Theta`
     (`tectonicMoveReal_tecmov_R34`).

3. **Proof of Proposition 3.4 `prop:surj` (`main.tex`, lines 547–556 — omitted `(K + 1, K + 1)` antidiagonal)**:
   - *Source text*: The proof defines `AD'_k(λ)` (plates `(i, j)` with `i + j = K + 1 + k`) for
     `k = 1, ..., K` and asserts `ℝ_{\ge 0}^2 \ Y_λ = ⋃_{k=1}^K AD'_k(λ)`.
   - *Discrepancy*: Since `1 ≤ i, j ≤ K + 1`, the exterior infinite plate `R_{K+1, K+1}` satisfies
     `i + j = 2K + 2 = K + 1 + (K + 1)`, so it corresponds to `k = K + 1` and is omitted from
     `⋃_{k=1}^K AD'_k(λ)` for every partition `λ`.
   - *Lean counterexample & repair*: `prop_surj_antidiagonal_omission_counterexample` in
     [`Papers/arxiv_2603_29435/Tectonic.lean`](Papers/arxiv_2603_29435/Tectonic.lean) shows for every `μ` that
     `(μ.rowLen 0, μ.colLen 0)` lies in plate `(K + 1, K + 1)` of `ℝ_{\ge 0}^2 \ Y_μ` but in no
     `AD'_k` with `1 ≤ k ≤ K`. Including `k = K + 1` (0-based `0 ≤ k ≤ K` in
     `tectonicAntidiagonal`) yields the exact union `iUnion_tectonicAntidiagonal_plateSetReal`.

4. **Section 3.3 (`main.tex`, lines 625–631, 635, 766, and `fig:semithick` Drawing 5 lines 826–832 — strict `K = 2` trichotomy and TikZ overlap)**:
   - *Source text*: The `K = 2` case split lists Case I (`x_1 < x_2 ∧ y_1 < y_2`), Case II
     (`x_1 > x_2 ∧ y_1 > y_2`), and Case III (`x_1 > x_2 ∧ y_1 < y_2` up to symmetry), omitting
     equality cases; additionally, `fig:semithick` Drawing 5 places both `A` (`10 × 2`) and green
     `P_2` (`4 × 3`) at `{4, 0}`.
   - *Discrepancy*: Partitions with `K = 2` and `x_1 = x_2` or `y_1 = y_2` fall outside all strict
     cases; in `fig:semithick` Drawing 5, `A` and green `P_2` overlap on `[4, 8) × [0, 2)` and the
     six drawn boxes have total area `66 ≠ 58`.
   - *Lean counterexamples & repairs*: `twoParts_strict_case_boundary_counterexample` (witnessed by
     `μ = (4, 2)` with `x_0 = x_1 = 2, y_0 = y_1 = 1`) and `figSemithick_drawing5_lit_counterexample`
     in [`Papers/arxiv_2603_29435/TectonicTwoParts.lean`](Papers/arxiv_2603_29435/TectonicTwoParts.lean). Using weak
     inequalities (`≤`) in `bessenrodtEquivThick`, `bessenrodtEquivSemithick`, and
     `bessenrodtEquivTwoParts` covers all `K = 2` diagrams.

5. **Section 5, Definition 5.2 (`main.tex`, lines 1213–1215 — charge commutator sign)**:
   - *Source text*: With `[𝒪, ℱ_0] = c · 𝒪` defining charge `c`, the text states that `ψ_i` has
     charge `+1` and `ψ_j^*` has charge `-1`.
   - *Discrepancy*: Because `ℱ_0 v_S = charge(S) · v_S` and `ψ_i` increments `charge(S)` by `1`,
     `[ψ_i, ℱ_0] = ψ_i ℱ_0 - ℱ_0 ψ_i = -ψ_i` and `[ψ_j^*, ℱ_0] = +ψ_j^*` (equivalently,
     `[ℱ_0, ψ_i] = +ψ_i` and `[ℱ_0, ψ_j^*] = -ψ_j^*`).
   - *Lean counterexamples & repair*: `charge_commutator_sign_counterexample` (over `ℚ`) and
     `charge_commutator_sign_counterexample_complex` (over `ℂ`) in
     [`Papers/arxiv_2603_29435/FockSpace.lean`](Papers/arxiv_2603_29435/FockSpace.lean) verify on `v_∅` at `k = 1/2` that
     `[ψ_{1/2}, ℱ_0] v_∅ = -ψ_{1/2} v_∅ ≠ +ψ_{1/2} v_∅`; `lie_fermOpF_zero_psi`,
     `lie_fermOpF_zero_psiAdj`, `hasCharge_psi`, and `hasCharge_psiAdj` establish the exact signs.

6. **Section 5, Definition 5.3 and Proposition 5.4 (`main.tex`, lines 1236 and 1243–1259 — ordered product range for positive-energy twisted bosons)**:
   - *Source text*: Definition 5.3 writes
     `α_E^{𝐪} := ∑_{k ∈ ℤ + 1/2} (∏_{j = k + 1/2}^{k - E - 1/2} q_j) ⋮ ψ_{k - E} ψ_k^* ⋮`,
     and Proposition 5.4 asserts `∑ ⟨μ | α_ℓ^{𝐪} | λ⟩ = ∑ ⟨λ | α_{-ℓ}^{𝐪} | μ⟩` over
     `λ ∈ 𝒫_d, μ ∈ 𝒫_{d - ℓ}` for `ℓ > 0`.
   - *Discrepancy*: When `E = ℓ > 0`, `k - ℓ - 1/2 < k + 1/2`, so the literal ascending product
     `∏_{j = k + 1/2}^{k - ℓ - 1/2} q_j` is empty (`= 1`) and `α_ℓ^{𝐪}` collapses to the unweighted
     operator `α_ℓ^{1}`, under which Proposition 5.4 does not hold as written.
   - *Lean counterexample & repair*: `alphaTwistedLit_prop54_counterexample` in
     [`Papers/arxiv_2603_29435/FockSpace.lean`](Papers/arxiv_2603_29435/FockSpace.lean) shows that at `d = ℓ = 1` over
     `MvPolynomial ℤ ℤ`, the literal definition gives `1` on the left-hand side versus `X_0` on
     the right-hand side. Replacing the ordered bounds with the symmetric integer interval between
     `k + 1/2` and `k - E + 1/2` (`bosonContentInterval`) defines `alphaTwisted` and proves
     Proposition 5.4 (`prop_fock_hook_strip`).

## Source & Attribution

- **Title**: *On the combinatorics of the refined 1-leg DT/PT correspondence*
- **Author(s)**: Davide Accadia, Danilo Lewański, Sergej Monavari
- **Copyright**: Copyright © 2026 Davide Accadia, Danilo Lewański, Sergej Monavari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.29435 (`arXiv:2603.29435v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The formalization proves every definition, proposition, theorem, corollary, and worked diagram
example in Sections 1–5 of `main.tex` (`arXiv:2603.29435`) under
standard Lean axioms, including full constructive proofs of Bessenrodt's Theorem 1.1 and Gansner's
content-refined Hillman–Grassl correspondence (Proposition 2.2):

1. **Young diagrams, hooks, and plane partitions (§1–§2)**: internal and external hooks, hook types
   `(a_λ(□), ℓ_λ(□))`, contents/cocontents, reverse and skew plane partitions (`ReversePlanePartition`,
   `SkewPlanePartition`), explicit Hillman–Grassl peeling/insertion bijection `hillmanGrasslEquiv`,
   Gansner's cocontent statistical weight `rppRefinedStat`, box-duality inside `[0, N] × [0, N]`,
   and the multivariable, refined, and unrefined generating series identities for both reverse and
   skew plane partitions (via the `N → ∞` coefficientwise limit).
2. **Bessenrodt's bijection and tectonic movement (§1.2, §3)**: general hook-type-preserving
   bijection `bessenrodtEquiv` via corner-removal fiber counting (`Bessenrodt.lean`), together with
   the paper's tectonic subdivision `S_λ`, thin partitions (`IsThinPartition`), tectonic overlap
   analysis (`prop_stella_i`–`prop_stella_iii`), surjectivity (`tectonicMoveReal_surjOn`), the
   constructive thin bijection `bessenrodtEquivThin` (Theorem 3.5), and the explicit dissection
   and π-rotation proof for `K ≤ 2` distinct parts (`TectonicTwoParts.lean`).
3. **Hook-to-strip correspondence and wall-crossing identities (§1.3–§1.4, §4)**: explicit external
   rim-hook strip addition `addExternalRimHook` inverting `YoungDiagram.removeRimHook`, the
   hand/foot/content/hook-type-preserving bijection `hookToStripEquiv` (`S_{d, ℓ} ≃ S'_{d-ℓ, ℓ}`),
   plethystic-product uniqueness `prod_invOfUnit_gridMonomial_eq_iff`, the refined wall-crossing
   identity `thm_intro_wallcross`, Sagan's theorem `thm_sagan` deduced by specializing `x = y = q`
   (`refinedToUnrefined`), the MacMahon reformulation `tprod_bot_unrefinedHookFactor_eq_macMahon`,
   and the global wall-crossing identity `prop_ultimate_wall_refined`.
4. **Fock space formalism (§5)**: built directly on the canonical semi-infinite wedge / Maya-state
   Fock space `LaurentSeries.FermionFock` (`PaperLib.RingTheory.LaurentSeries.SatoGrassmannian.FermionFock`),
   establishing the half-integer dictionary `HalfInt ≃ ℤ`, Hermitian inner product `fockInner`,
   fermionic creation/annihilation adjointness and CAR (`psi`, `psiAdj`), normal ordering
   `normalOrder`, charge and energy operators `fermOpF`, free and `q`-twisted bosons (`freeBoson`,
   `absNormalOrder`, `alphaTwisted`), and Proposition 5.4 (`prop_fock_hook_strip`).

### Formalization Notes

- In Definition 3.1 (`def:thin`, `main.tex:361`), the upper bound `n = 1, ..., K` refers to
  `x_{n+1}, y_{n+1}`; for finite tile lengths `x_1, ..., x_K` and `y_1, ..., y_K`, `IsThinPartition`
  indexes the finite range `n = 1, ..., K - 1` (`n + 1 < numDistinctParts μ`).
- In Proposition 3.3(i) (`prop:123:stella`, `main.tex:443`), `prop_stella_i` makes explicit the
  tacit distinctness assumption `(i, j) ≠ (α, β)` (`prop_stella_self_counterexample`).
- Under box duality `(i, j) ↦ (N - i, N - j)` in Proposition 2.2 (`main.tex:283, 287`), cell
  contents are negated (`cellContent_dual`); `GeneratingSeries.lean` pairs box duality with the
  variable-negating involution `q_k ↦ q_{-k}` so that the un-negated multivariable identity of
  Proposition 2.2 holds as stated.
- Compiled statement discrepancies in `arXiv:2603.29435` repaired during formalization are recorded
  with compiling Lean counterexamples in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Result (`main.tex`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| §1.2–1.3 (`S_{d,ℓ}`, `S'_{d,ℓ}`), §2.1.1 (hooks, `fig:arm leg`) | [`Papers/arxiv_2603_29435/Basic.lean`](Papers/arxiv_2603_29435/Basic.lean) | `youngDiagramsOfSize`, `InternalCell`, `ExternalCell`, `internalHook`, `externalHook`, `extArmLength`, `extLegLength`, `extHookLength`, `cellContent`, `cellCocontent`, `contentSet`, `InternalHookPair`, `ExternalHookPair` |
| §2.1 (`def: spp`, `fig:my_label`), §2.2 (box duality) | [`Papers/arxiv_2603_29435/PlanePartitions.lean`](Papers/arxiv_2603_29435/PlanePartitions.lean) | `ReversePlanePartition`, `SkewPlanePartition`, `fig1Shape`, `example_fig1_witnesses`, `dualDiagram`, `sppInBoxEquivDualRpp`, `hookContentFactor`, `refinedHookFactor`, `unrefinedHookFactor` |
| §2.2 (`prop: gen series unrefined multiv`, walks) | [`Papers/arxiv_2603_29435/HillmanGrasslWalks.lean`](Papers/arxiv_2603_29435/HillmanGrasslWalks.lean) | `hgIterWalk`, `hgPeelWalk`, `hgPeelStep`, `hgPeelCounts`, `hgInsertWalk`, `hgInsertStep`, `hgOrderedCells`, `hgBuildCounts` |
| §2.2 (`prop: gen series unrefined multiv` Part 1, Remark 2.3) | [`Papers/arxiv_2603_29435/HillmanGrassl.lean`](Papers/arxiv_2603_29435/HillmanGrassl.lean) | `hillmanGrasslEquiv`, `rppContentExp_eq_sum_hillmanGrassl`, `rppRefinedStat`, `remark23_cocontent_counterexample`, `hasSum_rppContentExp_eq_prod_hookContentFactor`, `hasSum_rppRefined_X_pow_eq_prod_refinedHookFactor` |
| §1.2 (`thm: Bessen_original`) | [`Papers/arxiv_2603_29435/Bessenrodt.lean`](Papers/arxiv_2603_29435/Bessenrodt.lean) | `card_extHookType_eq_add_intHookType`, `bessenrodtEquiv`, `bessenrodtEquiv_hookType` |
| §1.3, §4.1 (`thm:hooks:strips`, Examples 4.2–4.3, `fig:hook:strip`) | [`Papers/arxiv_2603_29435/HookStrip.lean`](Papers/arxiv_2603_29435/HookStrip.lean) | `addExternalRimHook`, `hookToStripEquiv`, `hookToStripEquiv_boxHand`, `hookToStripEquiv_boxFoot`, `hookToStripEquiv_contentSet`, `hookToStripEquiv_hookType`, `lShape`, `internalHookPairDiagEquiv`, `example_fig_hook_strip` |
| §3.1 (`def:thin`, `fig:placeholder`), §3.2 (`eq:Theta`, `rmk:Theta`, `fig:Theta`) | [`Papers/arxiv_2603_29435/TectonicSubdivision.lean`](Papers/arxiv_2603_29435/TectonicSubdivision.lean) | `distinctParts`, `numDistinctParts`, `tileWidth`, `tileHeight`, `plateSetReal`, `IsThinPartition`, `isThinPartition_figThinExample`, `tectonicMoveReal`, `tectonicMoveCells`, `tectonicMoveLit_counterexample_tecmov` |
| §3.2 (`prop:123:stella`, `prop:surj`, `thm: Bessen_original_thin`) | [`Papers/arxiv_2603_29435/Tectonic.lean`](Papers/arxiv_2603_29435/Tectonic.lean) | `plateImageReal`, `prop_stella_i`, `prop_stella_ii`, `prop_stella_iii`, `tectonicMoveReal_surjOn`, `tectonicMoveCells_surjective`, `bessenrodtEquivThin`, `bessenrodtEquivThin_hookType` |
| §3.3 (`K ≤ 2`, `fig:thick`, `fig:semithick`) | [`Papers/arxiv_2603_29435/TectonicTwoParts.lean`](Papers/arxiv_2603_29435/TectonicTwoParts.lean) | `bessenrodtEquivZero`, `bessenrodtEquivOne`, `bessenrodtEquivThick`, `bessenrodtEquivSemithick`, `bessenrodtEquivOfNumDistinctPartsLeTwo`, `example_fig_thick`, `example_fig_semithick` |
| §2.2 Part 2, §1.4 (`thm:intro_wallcross`, `thm:sagan`), §4.1 (`cor:hook:strip`, `cor:hook:strip:refined`, `prop: ultimate wall refined`) | [`Papers/arxiv_2603_29435/GeneratingSeries.lean`](Papers/arxiv_2603_29435/GeneratingSeries.lean) | `hasSum_sppInBox_contentExp_eq_prod_hookContentFactor`, `hasSum_sppContentExp_eq_tprod_hookContentFactor`, `thm_intro_wallcross`, `refinedToUnrefined`, `thm_sagan`, `tprod_bot_unrefinedHookFactor_eq_macMahon`, `prod_invOfUnit_gridMonomial_eq_iff`, `cor_hook_strip`, `cor_hook_strip_refined`, `prop_ultimate_wall_refined` |
| §5 (Fock space, Definitions 5.1–5.3, Proposition 5.4) | [`Papers/arxiv_2603_29435/FockSpace.lean`](Papers/arxiv_2603_29435/FockSpace.lean) | `HalfInt`, `fockBasis`, `partitionKet`, `chargeZeroSubmodule`, `fockInner`, `psi`, `psiAdj`, `normalOrder`, `fermOpF`, `freeBoson`, `absNormalOrder`, `alphaTwisted`, `prop_fock_hook_strip` |
| Root umbrella module | [`Papers/arxiv_2603_29435.lean`](Papers/arxiv_2603_29435/) | Re-exports all formalization modules above |
