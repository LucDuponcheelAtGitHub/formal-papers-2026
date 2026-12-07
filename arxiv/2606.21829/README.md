# Formalization of `arXiv:2606.21829v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *Elementary solutions of ordinary tropical differential equations, and vanishing orders of solutions of algebraic differential equations*
- **Authors**: Cristhian Garay-López, Johana Luviano-Flores, Carla Valencia-Negrete
- **Source**: `arXiv:2606.21829v1` ([https://arxiv.org/abs/2606.21829](https://arxiv.org/abs/2606.21829), 2026-06-20, `arXiv math.AG (2026)`), compiled TeX source `GLV.tex`
- **Lean entry point**: [`Papers/arxiv-2606.21829.lean`](Papers/arxiv_2606_21829/) (`namespace Papers.arxiv_2606_21829`)

## Verification Scope

This formalization covers all definitions, constructions, lemmas, propositions, theorems, corollaries, examples, and diagrams (including commutative diagrams `eq:ord_comm_with_supp`, `diag:relevant`, `diag:factorization`, `diag:factorization:2`, and Table `tab:placeholder`) of `GLV.tex` strictly inside `namespace Papers.arxiv_2606_21829` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero conjecture assumptions.

Seven discrepancies in `arXiv:2606.21829v1` (`GLV.tex`) are logged in [Formalization Notes](#formalization-notes), each accompanied by an explicit compiling counterexample under standard Lean axioms (`Errata.lean`, `ErrataLoci.lean`, `ErrataOADE.lean`) and proved in sharp repaired form in the main development. Joint satisfiability of all main regularity predicates (`SupportSet.IsRegular`, `SupportSet.IsLaurentRegular`, `SupportSet.IsHahnHomRegular`, `SupportSet.IsHahnRegular`) is witnessed on non-degenerate nonlinear inhomogeneous (`{y₀, y₂, y₁²}`), sparse degree-`1` homogeneous (`{y₀, y₂}`), and nonlinear degree-`2` homogeneous (`{y₀², y₂²}`) support sets in `NonVacuity.lean` (`nonvacuity_nonlinear_inhom_regular`, `nonvacuity_hom_regular`, `nonvacuity_nonlinear_hom_regular`), alongside constructive witnesses confirming `GLV.tex:1216, 1224` (`branchLocus_nonhyperplane_and_noncontainment`).

## Module Map

| Module | Paper sections / labels | Main Lean declarations |
| :--- | :--- | :--- |
| [`BoolHahn.lean`](Papers/arxiv_2606_21829/BoolHahn.lean) | §2 (`rem:notation_trop_van`, `ex:BPS`, `eq:ord_comm_with_supp`, §2.1) | `support_hahnSeries_countable`, `boolHahnEquivWF`, `suppMap`, `orderTop_suppMap`, `natToIntBool`, `intToRealBool`, `natToRealBool`, `tropDeriv`, `diffOrder`, `diffDeg`, `diffMonomialEval`, `orderTop_diffMonomialEval`, `orderTop_diffMonomialEval_nat_eq_tropDiffMonomialEval` |
| [`Defs.lean`](Papers/arxiv_2606_21829/Defs.lean) | §2.1 (`prop:equaltozerosols`, `conv:shape_of_P`, `ex:lin_case`), §3.2 (`def:supsetk`) | `SupportSet`, `SupportSet.IsHomogeneous`, `SupportSet.IsLinear`, `IsBendPoint`, `IsTropVanishing`, `otdeTermOrd`, `otdeInfOrd`, `tropSolSet`, `natSolSet`, `laurentSolSet`, `hahnSolSet`, `minSolSet`, `add_mem_tropSolSet_of_deg_eq_one`, `otdeInfOrd_eq_top_iff`, `otdeInfOrd_eq_top_iff_nat` |
| [`Elementary.lean`](Papers/arxiv_2606_21829/Elementary.lean) | §3.1 (`def:eksN`, `lemma_computations`, `def:values_of_evaluations`, `lemma:explicit_computations`), §5.3 (`lemma:new_Hahn`) | `IsInitNat`, `piK`, `piK_piK`, `elemSeriesSet`, `elemSolSet`, `initFinset`, `tailSeries`, `orderTop_iterate_tropDeriv_piK`, `orderTop_diffMonomialEval_piK`, `otdeInfOrd_piK`, `piK_mem_elemSolSet`, `constPart`, `slopePart`, `evalAt`, `discEval`, `kWeight`, `evalAt_empty_add`, `orderTop_diffMonomialEval_piK_eq_evalAt` |
| [`Discriminants.lean`](Papers/arxiv_2606_21829/Discriminants.lean) | §3.1–§3.3 (`prop:ot_basis`, `prop:discs`, `eq:IVar`, `prop:poly`, `prop:hcase`, `ex:A_k`, `prop:nothcase`, `rem:coro`) | `ofFinset`, `exists_minimal_le_of_mem_tropSolSet`, `natSolSet_eq_iUnion_minSolSet`, `minSolSet_tropSolSet_subset_elemSolSet`, `natElemSolSet`, `elemInitPart`, `elemTailPart`, `zero_notMem_elemInitPart`, `zero_mem_elemTailPart_iff`, `pairToBoolHahn`, `discBendSet`, `mem_elemSolSet_iff_discBendSet`, `incidenceVar`, `natDeltaW`, `natElemSolSet_tail_eq_minSolSet`, `discSliceHom`, `minDegSingLocus`, `maxDegSingLocus`, `homSingLocus`, `natMinSolSetTail_homogeneous`, `natDeltaW_linear_eq`, `natMinSolSetTail_infinite_iff` |
| [`Regularity.lean`](Papers/arxiv_2606_21829/Regularity.lean) | §4.1–§4.2 (`eq:deg_sols`, `rem:prop:ud`, `def:ext_regular`, `coro:coro1`, `thm:crit_fin`, `Prop L822`, `Ex L831`, `eq:difference_between_k_and_min`) | `nonemptyInitSubsets`, `discInfBendLocus`, `singInitLocus`, `no_init_natSol_iff_notMem_singInitLocus`, `minSlope`, `asympInitDiscLocus`, `asympInitSingLocus`, `mem_asympInitDiscLocus_iff_eventually_sol`, `regSingLocus`, `SupportSet.IsRegular`, `finite_natElemSolSet_iff_isRegular`, `isRegular_iff_minSolSet_structure`, `maxPairSupportSum`, `card_support_natMinSolSetInit_le`, `natElemSolSet_sdiff_minSolSet` |
| [`LaurentSols.lean`](Papers/arxiv_2606_21829/LaurentSols.lean) | §5.2 (`def:Laurent_tropsols`, `prop_neg_ord_sols`, `prop:nothcase_laurent`, `thm:crit_fin_mero`, `rem:coro_2`, `cor:2`) | `laurentElemSolSet`, `natToIntBool_mem_laurentElemSolSet_iff`, `laurentElemSolSet_init_eq_image`, `mem_laurentElemSolSet_sdiff_nat_iff`, `laurentTailSdiffEquiv`, `laurentElemSolSet_tail_eq_minSolSet`, `laurentTailEquiv`, `laurentElemSolSet_sdiff_nat_infinite_iff`, `laurentSingLocus`, `SupportSet.IsLaurentRegular`, `finite_laurentElemSolSet_iff_isLaurentRegular`, `laurentMinSolSetTail_homogeneous`, `isLaurentRegular_iff_structure` |
| [`PartitionSums.lean`](Papers/arxiv_2606_21829/PartitionSums.lean) | §5.4 (`Prop L1280`, `TropPartitionSum`, `Prop L1361`, `Cor L1376`) | `realDeltaW`, `degMultiset`, `deltaAtEquiv`, `TropPartitionSum`, `TropPartitionSum.partMultiset`, `TropPartitionSum.polyEval_eq_eval`, `TropPartitionSum.IsOfPolynomialType`, `TropPartitionSum.isOfPolynomialType_iff_finite`, `TropPartitionSum.isOfPolynomialType_of_forall_not_degSliceVanishes`, `supportPartitionSum`, `supportPartitionSumEquiv`, `range_supportPartitionSum_eq`, `range_supportPartitionSum_eq_of_degMultiset_eq`, `range_inf_realDeltaW_eq_of_degMultiset_eq`, `range_bendLocus_realDeltaW_eq_of_degMultiset_eq`, `omegaLocus`, `hahnTailElemSol_finite_of_notMem_omegaLocus` |
| [`HahnSols.lean`](Papers/arxiv_2606_21829/HahnSols.lean) | §5.3 (`def:Hahn_tropsols`, `prop:ot_basis_Hahn`, `prop:discs_Hahn`, `thm:H(P)_finite`, `prop:Shom`) | `hahnElemSolSet`, `intToRealBool_mem_hahnElemSolSet_iff`, `orderTop_diffMonomialEval_hahn_init_split`, `hahnSolSet_eq_iUnion_minSolSet`, `hahnInterval`, `pairToBoolHahn_coe_mem_hahnElemSolSet_iff`, `hahnBranchLocus`, `hahnBranchLocus_subset_hyperplane_union`, `hyperplane_real_codim_one`, `hahnInitSingLocus`, `finite_hahnElemSolSet_init_iff`, `hahnTailEquiv`, `hahnHomSingLocus`, `SupportSet.IsHahnHomRegular`, `hahnMinSolSetTail_homogeneous`, `SupportSet.IsHahnRegular`, `finite_hahnElemSolSet_iff_isHahnRegular` |
| [`OADEAndGerms.lean`](Papers/arxiv_2606_21829/OADEAndGerms.lean) | §5.1 (`diag:relevant`, `ℋ_{ℂ,0}`) & §5.5 (`prop:trop_Hahn`, `thm:app_tropical_Painleve`, `diag:factorization`, `Prop L1467`, `ex_Grigoriev`, `tab:placeholder`) | `intToRealHahn`, `natToIntHahn`, `natToRealHahn`, `IsConvergentHahn`, `convergentHahnSubalgebra`, `meromorphicToConvergentHahn`, `laurentSeries_toMeromorphicGerms`, `laurent_regular_or_pole`, `realHahnDeriv`, `evalRealHahnMonomial`, `OADE`, `evalOADE`, `hahnAlgSolSet`, `oadeOrders`, `nondegOadeOrders`, `tropOADE`, `isTropVanishing_suppMap_of_mem_hahnAlgSolSet`, `suppMap_mem_hahnSolSet_of_mem_hahnAlgSolSet`, `suppMap_mem_hahnSolSet_of_minOrder_eq_zero`, `nondegOadeOrders_subset_elemSolSet_orders`, `oadeOrders_subset_elemSolSet_orders_of_minOrder_eq_zero`, `CoherentOrderProperty`, `coherentMinMap`, `grigoriev_table_monomials`, `grigoriev_minimal_sols`, `grigoriev_elem_not_minimal_not_coherent` |
| [`Errata.lean`](Papers/arxiv_2606_21829/Errata.lean) | Counterexamples (Part I) | `errata_equaltozerosols_nat`, `errata_equaltozerosols_real`, `errata_real_piK_split`, `errata_split_evalAt`, `errata_intersection_vs_union_init` |
| [`ErrataLoci.lean`](Papers/arxiv_2606_21829/ErrataLoci.lean) | Counterexamples (Part II) | `errata_omega_intersection`, `errata_rem_ud_and_crit_fin`, `errata_cardinality_bound_unminimal` |
| [`ErrataOADE.lean`](Papers/arxiv_2606_21829/ErrataOADE.lean) | Counterexample (Part III) | `errata_prop_trop_Hahn_and_painleve` |
| [`NonVacuity.lean`](Papers/arxiv_2606_21829/NonVacuity.lean) | Joint non-vacuity & §5.3 (`GLV.tex:1216, 1224`) | `nonvacuity_nonlinear_inhom_regular`, `nonvacuity_hom_regular`, `nonvacuity_nonlinear_hom_regular`, `branchLocus_nonhyperplane_and_noncontainment` |
| [`../arxiv-2606.21829.lean`](Papers/arxiv_2606_21829/) | Root export umbrella | Exports all 13 modules under `Papers.arxiv_2606_21829` |

## Upstream Carrier Reuse

- Boolean semifields and trivial valuation: `PaperLib.Algebra.Semimodule.Boolean` (`BoolSemifield`, `BoolSemifield.trivialVal`)
- Tropical differential ring bridge: `PaperLib.RingTheory.Derivation.Tropical` (`PowerSeries.tropDerivVal`, `MvPolynomial.tropDiffMonomialEval`)
- Tropical semirings and well-ordered countability: `PaperLib.Algebra.Tropical.Semiring`, `PaperLib.Topology.Order.WellOrderedSet` (`Set.IsWF.countable`)
- Formal Hahn/Laurent/Power series and derivations: `Mathlib.RingTheory.HahnSeries.*`, `TauCeti.RingTheory.LaurentSeries.Derivative`, `TauCeti.RingTheory.HahnSeries.Derivation` (`HahnSeries.weightDerivation`)
- Complex analytic and meromorphic germs: `PaperLib.Analysis.Analytic.GermRing` (`TauCeti.analyticGerms`), `PaperLib.Analysis.Meromorphic.GermValuation` (`TauCeti.meromorphicGerms`)

## Source & Attribution

- **Title**: *Elementary solutions of ordinary tropical differential equations, and vanishing orders of solutions of algebraic differential equations*
- **Creators / Authors**: Cristhian Garay-López, Johana Luviano-Flores, Carla Valencia-Negrete
- **Copyright**: Copyright © 2026 Cristhian Garay-López, Johana Luviano-Flores, and Carla Valencia-Negrete
- **Source**: [https://arxiv.org/abs/2606.21829](https://arxiv.org/abs/2606.21829) (`arXiv:2606.21829v1`, 2026-06-20, `arXiv math.AG (2026)`)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty disclaimer**: The original source work and this adaptation are provided without warranties as set forth in Section 5 of the CC BY 4.0 license ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation notice**: This Lean 4 formalization and accompanying documentation are AI-generated adapted works derived from `GLV.tex` (`arXiv:2606.21829v1`), translating definitions, statements, and proofs into Lean 4 and incorporating the sharp repairs documented in [Formalization Notes](#formalization-notes).
- **Non-endorsement**: No endorsement by the original authors or copyright holders is implied.

## Formalization Notes

This note documents seven discrepancies observed during the Lean 4 formalization of Cristhian Garay-López, Johana Luviano-Flores, and Carla Valencia-Negrete, *"Elementary solutions of ordinary tropical differential equations, and vanishing orders of solutions of algebraic differential equations"* (`arXiv:2606.21829v1`, `GLV.tex`). Each item is paired with an explicit counterexample theorem proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`Errata.lean`](Papers/arxiv_2606_21829/Errata.lean), [`ErrataLoci.lean`](Papers/arxiv_2606_21829/ErrataLoci.lean), and [`ErrataOADE.lean`](Papers/arxiv_2606_21829/ErrataOADE.lean), and a sharp repaired formulation proved in the main modules.

---

### 1. Zero-order tropical solutions (`prop:equaltozerosols`, `GLV.tex:312-318, 915, 1152`)

- **Source statement**: `prop:equaltozerosols` (`GLV.tex:312-318`) asserts that for an OTDE `P = ∑_{M ∈ S} t^{a_M} E_M` with no constant term, `ord_t(P(φ)) = ∞` if and only if `φ` is a polynomial of degree at most `min_ord(P) - 1`, where `min_ord(P) := min_{M ∈ S} min{i : m_i ≠ 0}` (`GLV.tex:310`), and later sections (`GLV.tex:915, 1152`) invoke the same characterization over `ℤ` and `ℝ`.
- **Discrepancy**:
  1. Over `ℕ`: `E_M(φ) = 0` holds iff `deg(φ) ≤ ord(M) - 1` (using the *maximum* derivative order `ord(M)` in `M`), not `min_ord(M) - 1`. Thus `P(φ) = 0` holds iff `φ.support ⊆ [0, S.minOrder - 1]`, where `S.minOrder := min_{M ∈ S} ord(M)`.
  2. Over `ℝ` (and `ℤ`): bounding `deg(φ)` or `ord(φ)` fails to rule out non-natural exponents (`t^{1/2}`) or negative exponents (`t⁻¹`), all of which have infinitely many nonzero derivatives.
- **Counterexamples**:
  - `Papers.arxiv_2606_21829.errata_equaltozerosols_nat` (`Errata.lean`): for `S = {y₀ y₂, y₁ y₂}` (`k = 2`), `min_{M ∈ S} min_ord(M) = 0` via `y₀ y₂`, yet `φ = 1 + t` has `1 ∈ φ.support` and `otdeInfOrd (Nat.castAddMonoidHom ℝ) P φ = ⊤`.
  - `Papers.arxiv_2606_21829.errata_equaltozerosols_real` (`Errata.lean`): for `S = {y₂, y₂²}` (`S.minOrder = 2`), `φ = t^{1/2}` has support strictly in `[0, 1)`, yet `otdeInfOrd (AddMonoidHom.id ℝ) P φ ≠ ⊤`.
- **Repaired formulation**: `Papers.arxiv_2606_21829.otdeInfOrd_eq_top_iff` and `Papers.arxiv_2606_21829.otdeInfOrd_eq_top_iff_nat` (`Defs.lean`): `otdeInfOrd toReal P φ = ⊤` if and only if `φ.support ⊆ { n • (1 : Γ) | n < S.minOrder }`.

---

### 2. Real-exponent `π_k` decomposition (`GLV.tex:1080-1091`)

- **Source statement**: `GLV.tex:1080-1091` splits a real Hahn series `φ ∈ 𝔹⟦t^ℝ⟧` with `ord_t(φ) ∈ [k - 1]` as `φ = φ_ℕ + φ_{ℝ \ ℕ}` (`GLV.tex:1080`), asserts `φ_{ℝ \ ℕ} ≠ 0` whenever `φ` is not a polynomial in `[k - 1]` (`GLV.tex:1082`), and defines `π_k(φ) = φ_ℕ + t^{ord_t(φ_{ℝ \ ℕ})}` (`GLV.tex:1088`).
- **Discrepancy**: `φ_ℕ` can retain integers `n ≥ k`, so `φ = 1 + t²` (`k = 2`) has `φ ∉ P([1])` despite `φ_{ℝ \ ℕ} = 0`, and `φ = 1 + t² + t^{5/2}` (`k = 2`) yields `π_2^{paper}(φ) = 1 + t^{5/2}` with `ord_t(d²/dt²(π_2^{paper}(φ))) = 1/2 ≠ 0 = ord_t(d²φ/dt²)`.
- **Counterexample**: `Papers.arxiv_2606_21829.errata_real_piK_split` (`Errata.lean`).
- **Repaired formulation**: `Papers.arxiv_2606_21829.piK` (`Elementary.lean`) uniformly splits `Γ` into `IsInitNat Γ k` (`{0 • 1, ..., (k - 1) • 1}`) and its complement `ℝ \ [k - 1]`, preserving all derivative orders up to `k` (`Papers.arxiv_2606_21829.orderTop_diffMonomialEval_piK`, `orderTop_diffMonomialEval_piK_eq_evalAt`, `HahnSols.lean`).

---

### 3. Split valuation `|M|_{R,a}(z)` (`GLV.tex:1167-1187`)

- **Source statement**: `GLV.tex:1167` defines `|M|_{R,a}(z) := |M_{\le a}|_R(\infty) + |M_{\ge a+1}|_\emptyset(z)` for `a ∈ [k - 1]` and `∅ ≠ R ⊆ [a]`, and `prop:discs_Hahn` (`GLV.tex:1174-1187`) claims `ord_t(E_M(φ)) = |M|_{R,a}(q)` for `φ = R ∪ {q}` with `q ∈ I_a = (a, a + 1)`.
- **Discrepancy**: `|M_{\le a}|_R(\infty) = \infty` whenever `M_{\le a}` contains any `y_j` with `j > max R`, even though `q > a ≥ j` makes `d^j(R ∪ {q})/dt^j` finite with order `q - j`.
- **Counterexample**: `Papers.arxiv_2606_21829.errata_split_evalAt` (`Errata.lean`): for `M = y₁`, `k = 2`, `a = 1`, `R = {0}`, `q = 3/2`, the split formula `paperSplitEvalAt` gives `⊤` while `ord_t(E_{y₁}(1 + t^{3/2})) = |y₁|_{\{0\}}(3/2) = 1/2`.
- **Repaired formulation**: `|M|_R(q)` (`Papers.arxiv_2606_21829.evalAt`, `Elementary.lean`) directly computes `ord_t(E_M(R ∪ {q}))` for all `q ∈ I_a` (`Papers.arxiv_2606_21829.pairToBoolHahn_coe_mem_hahnElemSolSet_iff`, `HahnSols.lean`).

---

### 4. Intersection `⋂` vs. union `⋃` in singularity loci (`GLV.tex:715, 735, 993, 1025-1030, 1033, 1197, 1239, 1378`)

- **Source statement**: Multiple locus definitions write finite intersections `⋂` (or joint prevarieties `V(f_1, ..., f_m) = ⋂_i V(f_i)` per `GLV.tex:207`) where regularity requires the *union* `⋃`:
  - `Y(S) = ⋂_{∅ ≠ R ⊆ [k - 1]} Y_R` (`GLV.tex:715`, `eq:deg_sols`) and `X(S) = Y(S) ∩ V(Δ_{S_0})` (`GLV.tex:735`);
  - `thm:crit_fin_mero` (`GLV.tex:993`) writes `V(Δ_{S_{min},∅}|_{w=0}, Δ_{S_{max},∅}|_{w=0}) ∩ Y(S)`, the 4-branch `LSing(S)` display (`GLV.tex:1025-1030`) uses `∩` in its fourth branch (`GLV.tex:1029`) and omits `Y(S)` across all four branches despite `GLV.tex:987`, and `GLV.tex:1033` defines `X_L(S) = X(S) ∩ V(Δ_{S_{max},∅}|_{w=0})`;
  - `Y_H(S) = ⋂_{a, R} Z_{R,a}` (`GLV.tex:1197`) and `X_H(S) = Y_H(S) ∩ V(Δ_{S_0})` (`GLV.tex:1239`);
  - `Ω(S) = V(Δ_{S_d, ∅}|_{w=0}, d ∈ deg(S))` (`GLV.tex:1378`, i.e., `⋂_d V(Δ_{S_d})`).
- **Discrepancy**: Avoiding infinite solution sets in `[k - 1]`, at `±∞`, or on bounded segments requires avoiding *every* component `Y_R`, `Z_{R,a}`, `V(Δ_{S_{min}})`, `V(Δ_{S_{max}})`, or `V(Δ_{S_d})`, so the singular loci are unions `⋃` rather than intersections `⋂`.
- **Counterexamples**:
  - `Papers.arxiv_2606_21829.errata_intersection_vs_union_init` (`Errata.lean`): `P = y₀ + y₁ + y₂` (`k = 2`) lies outside `Y_{{0}}`, `Z_{{0},0}`, and `V(Δ_S)` (hence outside the intersections), yet `1 + t ∈ Sol(P)` and `1 + t + t^q ∈ Sol₂(P)` for all `q ≥ 2`.
  - `Papers.arxiv_2606_21829.errata_omega_intersection` (`ErrataLoci.lean`): `P = y₀ + t y₁ + y₀² + t^{10} y₁²` (`k = 1`) avoids `V(Δ_{S_max})`, yet `t^{1 + w} ∈ μ(HSol(P), [0]^c)` for all `w ≥ 0` and `t^{1 + n} ∈ Sol₁(P)` for all `n ∈ ℕ`.
- **Repaired formulations**: `Papers.arxiv_2606_21829.singInitLocus`, `regSingLocus`, `laurentSingLocus`, `hahnInitSingLocus`, `hahnHomSingLocus`, and `omegaLocus` (`Regularity.lean`, `LaurentSols.lean`, `PartitionSums.lean`, `HahnSols.lean`) are defined as the respective unions `⋃`.

---

### 5. Tropicalization of OADE solutions (`prop:trop_Hahn` and `thm:app_tropical_Painleve`, `GLV.tex:53, 65, 140, 852, 1406-1464`)

- **Source statement**: `prop:trop_Hahn` (`GLV.tex:1406-1449`) claims `Supp(HSol(𝔓)) ⊆ HSol(trop(𝔓))` for any OADE `𝔓`, and `thm:app_tropical_Painleve` (`GLV.tex:1437-1450`, see also `GLV.tex:53, 65, 140, 852`) deduces `S(𝔓, 0) ⊆ ord_t(HSol_k(trop(𝔓)))`.
- **Discrepancy**: In the proof of `prop:trop_Hahn` (`GLV.tex:1425`), `𝔓(Φ) = 0` can occur via `trop_Φ(𝔓) = 0_𝕋 = ∞` when `E_M(Φ) = 0` for every `M ∈ S` (for instance, a polynomial `Φ` with `Supp(Φ) ⊆ [0, S.minOrder - 1]`). Such a `Φ` satisfies `Supp(Φ) ∉ HSol(trop(𝔓))` under `conv:shape_of_P` (which excludes `ord_t(P(φ)) = ∞`), and its order need not occur in `ord_t(HSol_k(trop(𝔓)))`.
- **Counterexample**: `Papers.arxiv_2606_21829.errata_prop_trop_Hahn_and_painleve` (`ErrataOADE.lean`): for `𝔓 = y₁ + t y₁²` (`S.minOrder = 1`) and the convergent constant solution `Φ = 1`, `𝔓(1) = 0` (`0 ∈ S(𝔓, 0)`), yet `Supp(1) ∉ HSol(trop(𝔓))` and no `φ ∈ HSol(trop(𝔓))` has `ord_t(φ) = 0`.
- **Repaired formulation**:
  - General form: `Papers.arxiv_2606_21829.isTropVanishing_suppMap_of_mem_hahnAlgSolSet` (`OADEAndGerms.lean`) establishes full tropical vanishing `IsTropVanishing` (`∞` or bend point) for all `Φ ∈ HSol(𝔓)`.
  - Nondegenerate form: excluding degenerate polynomial cancellations (`∃ M ∈ S, E_M(Φ) ≠ 0`, i.e., `nondegOadeOrders`), `suppMap_mem_hahnSolSet_of_mem_hahnAlgSolSet` and `nondegOadeOrders_subset_elemSolSet_orders` (and `nondegOadeOrders_subset_minSolSet_orders_of_coherent` under `CoherentOrderProperty`) recover the full inclusions.
  - Zero-order OADE form: when `𝔓.support.minOrder = 0` (no nonzero solution can annihilate all monomials), `suppMap_mem_hahnSolSet_of_minOrder_eq_zero`, `oadeOrders_subset_elemSolSet_orders_of_minOrder_eq_zero`, and `oadeOrders_subset_minSolSet_orders_of_coherent` establish the inclusions for all nonzero `Φ ∈ HSol(𝔓)`.

---

### 6. Asymptotic initial-segment locus in `rem:prop:ud`, `thm:crit_fin`, and `GLV.tex:1224` (`GLV.tex:726-733, 781-793, 1224`)

- **Source statement**: `rem:prop:ud` (`GLV.tex:726-733`) asserts `P ∈ Y_R ↔ ∀ᶠ q, R ∪ {q} ∈ Sol_k(P)`, `thm:crit_fin` (`GLV.tex:781-793`) asserts `#Sol_k(P) < ∞ ↔ P ∉ X(S) = Y(S) ∪ V(Δ_{S_0})` (using the repaired union; compare `GLV.tex:786`), and `GLV.tex:1224` asserts that `{P ∈ ℤ_S : V(Δ_{S,R}) ∩ I_{k-1} is infinite}` reduces to `Y_R` for integer points `q ∈ I_{k-1}`.
- **Discrepancy**: When every monomial `M ∈ S` has `d(M, R) > 0` (so `|M|_R(∞) = ∞` for every `M`, and hence `P ∉ Y_R`), two monomials `M₁, M₂` attaining the positive minimal slope `d(M₁, R) = d(M₂, R) = min_{M ∈ S} d(M, R) > 0` can tie in `c(M, R) + a_M` while dominating all steeper monomials for `q ≫ 0`. This places `P ∈ Y_R^{asymp} \ Y_R` and yields `R ∪ {q} ∈ Sol_k(P)` for all `q ≫ 0` (including infinitely many integer `q ∈ I_{k-1}`) despite `R ∉ Sol(P)` (`P ∉ Y_R`).
- **Counterexample**: `Papers.arxiv_2606_21829.errata_rem_ud_and_crit_fin` (`ErrataLoci.lean`): for `S = {y₀ y₁, y₁², y₂}` (`k = 2`) and `P = y₀ y₁ + t⁵ y₁² + t y₂`, `P ∉ Y_R` for all `R` and `P ∉ V(Δ_{S_min})`, yet `P ∈ Y_{{0}}^{asymp}` and `{0, q} ∈ Sol₂(P, [1])` for all integer `q ≥ 2` (in `I₁ = I_{k-1}`), making `Sol₂(P)` infinite.
- **Repaired formulation**: `asympInitDiscLocus` (`Y_R^{asymp}`), `asympInitSingLocus` (`⋃_R Y_R^{asymp}`), `mem_asympInitDiscLocus_iff_eventually_sol`, and `finite_natElemSolSet_iff_isRegular` (`Regularity.lean`, matching the linear-homogeneous mechanism of `[GG26]`).

---

### 7. Monomial cardinality bound on unminimal elementary solutions (`GLV.tex:822-829`)

- **Source statement**: The proposition at `GLV.tex:822-829` asserts that every elementary `k`-solution `φ ∈ Sol_k(P, [k - 1])` has at most `min(max_{M_i ≠ M_j} (#Supp(M_i) + #Supp(M_j)), ord(P) + 1)` monomials.
- **Discrepancy**: In the proof (`GLV.tex:828`), an arbitrary `φ ∈ Sol_k(P, [k - 1])` can include additional exponents `r ∈ [k - 1]` not forced by `r(j)` (for example, when `S = {y₀, y₂}` has no `y₁` dependence, inserting `t` into `1 + t²` leaves the tropical balance between `y₀` and `y₂` unchanged). Minimality (`φ ∈ μ(P, [k - 1])`) rules out such superfluous monomials.
- **Counterexample**: `Papers.arxiv_2606_21829.errata_cardinality_bound_unminimal` (`ErrataLoci.lean`): for `S = {y₀, y₂}` and `P = y₀ + y₂`, `φ = 1 + t + t² ∈ Sol₂(P, [1])` has 3 monomials, exceeding `min 2 3 = 2`.
- **Repaired formulation**: `Papers.arxiv_2606_21829.card_support_natMinSolSetInit_le` (`Regularity.lean`) proves the bound for all minimal solutions `φ ∈ μ(P, [k - 1])`.
