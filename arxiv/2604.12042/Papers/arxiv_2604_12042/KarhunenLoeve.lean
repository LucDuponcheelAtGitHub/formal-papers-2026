module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trajan Murphy, "Karhunen Loève Expansions
   of Hilbert Space-Valued Random Elements", arXiv:2604.12042 (v1),
   https://arxiv.org/abs/2604.12042. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12042.BochnerExpectation
public import Papers.arxiv_2604_12042.HilbertSchmidtIso
public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

/-!
# Existence, Isomorphisms, and Naturality of the Karhunen–Loève Expansion

Formalizes Section 2.4 (excluding optimal $M$-term truncation, formalized in
`OptimalTruncation.lean`) and the functoriality/naturality part of Section 2.6 of Trajan Murphy's
*Karhunen Loève Expansions of Hilbert Space-Valued Random Elements* (`arXiv:2604.12042v1`) under
standard Lean axioms.

## Main declarations & source correspondence

- `H-valued_functions/Properties_of_the_KL-Expansion.tex`:
  - Theorem 2.5 (Hille, lines 70–72): `hille_closed_integral_mem_graph`,
    `hille_closed_setIntegral_mem_domain`, `hille_closed_setIntegral_comm`,
    `hille_closed_bochner_setIntegral_comm`, `hille_closed_expectation_comm`, `isClosed_toPMap_top`,
    `hille_clm_setIntegral_comm`, `hille_clm_expectationLp_comm`
  - Theorem 2.4 (existence of KLE, lines 4–6): `summable_rankLp_of_orthonormal`,
    `hasSum_rankLp_of_orthonormal`, `exists_ordered_svd_of_isHilbertSchmidt`,
    `exists_kle_of_mem_L2`
  - Necessity & sequential KLE equivalence: `hasSum_kle_iff_tendsto_partialSum`, `kleFromData`,
    `kleFromData_necessity`, `expectationLp_kleFromData`, `kleOfData`
  - Corollary 2.3 and Corollary 2.4 ($L^2 \cong \mathrm{HS} \cong L^2 \widehat{\otimes} H$, lines
    25–31): `inducedEquiv`, `dense_span_rankLp`, `tensorToL2Equiv`, `tensorToHSEquiv`,
    `tensorToL2Equiv_trans_inducedEquiv`
- `H-valued_functions/Naturality_and_Finite_Dimensional_Computation.tex`:
  - Proposition 2.3 (naturality of $v \mapsto H_v$, lines 20–22), functoriality, and projections:
    `compLpL_id`, `compLpL_comp`, `hsFunctorMap`, `hsFunctorMap_id`, `hsFunctorMap_comp`,
    `inducedEquiv_naturality`, `inducedEquiv_naturality_clm`, `tensorToL2Equiv_naturality`,
    `inducedEquiv_orthogonalProjectionOnto`, `inducedEquiv_starProjection`
-/

public section

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace MeasureTheory Topology

namespace Papers.arxiv_2604_12042

/-! ### Hille's Theorem for Closed Linear Operators -/

section Hille

variable {Ω H G : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- **Hille's Theorem (graph form):** if $T : \mathcal{H} \to_{\ell.} \mathcal{G}$ is closed, $v, w$
are integrable, and $(v, w) \in \mathrm{graph}(T)$ a.e., then $(\int v, \int w) \in
\mathrm{graph}(T)$. -/
theorem hille_closed_integral_mem_graph {μ : Measure Ω} {T : H →ₗ.[ℝ] G} (hT : T.IsClosed)
    {v : Ω → H} {w : Ω → G} (hv : Integrable v μ) (hw : Integrable w μ)
    (hvw : ∀ᵐ ω ∂μ, (v ω, w ω) ∈ T.graph) : (∫ ω, v ω ∂μ, ∫ ω, w ω ∂μ) ∈ T.graph := by
  classical
  have : IsClosed (T.graph : Set (H × G)) := hT
  have : CompleteSpace T.graph := IsClosed.completeSpace_coe
  let u : Ω → T.graph := fun ω ↦ if h : (v ω, w ω) ∈ T.graph then ⟨(v ω, w ω), h⟩ else 0
  have hu_ae : (fun ω ↦ T.graph.subtypeₗᵢ (u ω)) =ᵐ[μ] fun ω ↦ (v ω, w ω) := by
    filter_upwards [hvw] with ω _; change (u ω : H × G) = (v ω, w ω); dsimp only [u]; split_ifs; rfl
  have hprod_int : Integrable (fun ω ↦ (v ω, w ω)) μ := hv.prodMk hw
  have hpair : (∫ ω, v ω ∂μ, ∫ ω, w ω ∂μ) = ∫ ω, (v ω, w ω) ∂μ :=
    Prod.ext ((ContinuousLinearMap.fst ℝ H G).integral_comp_comm hprod_int)
      ((ContinuousLinearMap.snd ℝ H G).integral_comp_comm hprod_int)
  rw [hpair, ← integral_congr_ae hu_ae, T.graph.subtypeₗᵢ.integral_comp_comm]
  exact SetLike.coe_mem _
/-- Under Hille's hypotheses, $\int_E v\,d\mathbb{P} \in \mathrm{dom}(T)$ for all $E \subseteq
\Omega$. -/
theorem hille_closed_setIntegral_mem_domain {P : Measure Ω} {T : H →ₗ.[ℝ] G} (hT : T.IsClosed)
    {v : Ω → H} (hv : Integrable v P) (hv_dom : ∀ ω, v ω ∈ T.domain)
    (hTv : Integrable (fun ω ↦ T ⟨v ω, hv_dom ω⟩) P) (E : Set Ω) :
    (∫ ω in E, v ω ∂P) ∈ T.domain := by
  have hmem := hille_closed_integral_mem_graph (μ := P.restrict E) hT
    hv.integrableOn hTv.integrableOn (Filter.Eventually.of_forall fun ω ↦ T.mem_graph ⟨v ω, _⟩)
  obtain ⟨y, hy, -⟩ := (LinearPMap.mem_graph_iff T).mp hmem; dsimp only at hy; exact hy ▸ y.2
/-- **Hille's Theorem (set-integral form):** $T(\int_E v\,d\mathbb{P}) = \int_E T v\,d\mathbb{P}$
for closed $T : \mathcal{H} \to_{\ell.} \mathcal{G}$ and integrable $v, T v$. -/
theorem hille_closed_setIntegral_comm {P : Measure Ω} {T : H →ₗ.[ℝ] G} (hT : T.IsClosed)
    {v : Ω → H} (hv : Integrable v P) (hv_dom : ∀ ω, v ω ∈ T.domain)
    (hTv : Integrable (fun ω ↦ T ⟨v ω, hv_dom ω⟩) P) (E : Set Ω) :
    T ⟨∫ ω in E, v ω ∂P, hille_closed_setIntegral_mem_domain hT hv hv_dom hTv E⟩ =
      ∫ ω in E, T ⟨v ω, hv_dom ω⟩ ∂P := by
  have hmem := hille_closed_integral_mem_graph (μ := P.restrict E) hT
    hv.integrableOn hTv.integrableOn (Filter.Eventually.of_forall fun ω ↦ T.mem_graph ⟨v ω, _⟩)
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff T).mp hmem
  rw [show (⟨∫ ω in E, v ω ∂P,
    hille_closed_setIntegral_mem_domain hT hv hv_dom hTv E⟩ : T.domain) = y from
      Subtype.ext hy1.symm, hy2]
/-- **Hille's Theorem (`IsBochnerIntegrable` form)** over any subset $E \subseteq \Omega$. -/
theorem hille_closed_bochner_setIntegral_comm {P : Measure Ω} {T : H →ₗ.[ℝ] G} (hT : T.IsClosed)
    {v : Ω → H} (hv : IsBochnerIntegrable v P) (hv_dom : ∀ ω, v ω ∈ T.domain)
    (hTv : IsBochnerIntegrable (fun ω ↦ T ⟨v ω, hv_dom ω⟩) P) (E : Set Ω) :
    ∃ hmem : (∫ ω in E, v ω ∂P) ∈ T.domain,
      T ⟨∫ ω in E, v ω ∂P, hmem⟩ = ∫ ω in E, T ⟨v ω, hv_dom ω⟩ ∂P :=
  ⟨hille_closed_setIntegral_mem_domain hT (isBochnerIntegrable_iff_integrable.mp hv) hv_dom
      (isBochnerIntegrable_iff_integrable.mp hTv) E,
    hille_closed_setIntegral_comm hT (isBochnerIntegrable_iff_integrable.mp hv) hv_dom
      (isBochnerIntegrable_iff_integrable.mp hTv) E⟩
/-- Global expectation corollary of Hille's theorem for closed linear operators. -/
theorem hille_closed_expectation_comm {P : Measure Ω} {T : H →ₗ.[ℝ] G} (hT : T.IsClosed)
    {v : Ω → H} (hv : Integrable v P) (hv_dom : ∀ ω, v ω ∈ T.domain)
    (hTv : Integrable (fun ω ↦ T ⟨v ω, hv_dom ω⟩) P) :
    ∃ hmem : expectation v P ∈ T.domain,
      T ⟨expectation v P, hmem⟩ = expectation (fun ω ↦ T ⟨v ω, hv_dom ω⟩) P := by
  have h1 := hille_closed_setIntegral_mem_domain hT hv hv_dom hTv Set.univ
  have h2 := hille_closed_setIntegral_comm hT hv hv_dom hTv Set.univ
  simp only [Measure.restrict_univ] at h1 h2; exact ⟨h1, h2⟩
omit [CompleteSpace H] [CompleteSpace G] in
/-- Every continuous linear map between normed spaces has a closed graph as a total `LinearPMap`. -/
theorem isClosed_toPMap_top (L : H →L[ℝ] G) : (L.toLinearMap.toPMap ⊤).IsClosed := by
  have hgraph : ((L.toLinearMap.toPMap ⊤).graph : Set (H × G)) = {p : H × G | L p.1 = p.2} := by
    ext ⟨x, y⟩; simp [LinearPMap.mem_graph_iff]
  change IsClosed ((L.toLinearMap.toPMap ⊤).graph : Set (H × G))
  rw [hgraph]; exact isClosed_eq (L.continuous.comp continuous_fst) continuous_snd
/-- Continuous-linear specialization of Hille's theorem on set integrals. -/
theorem hille_clm_setIntegral_comm {P : Measure Ω} (L : H →L[ℝ] G) {v : Ω → H}
    (hv : Integrable v P) (E : Set Ω) : L (∫ ω in E, v ω ∂P) = ∫ ω in E, L (v ω) ∂P :=
  hille_closed_setIntegral_comm (isClosed_toPMap_top L) hv (fun _ ↦ trivial)
    (L.integrable_comp hv) E
/-- Continuous-linear specialization of Hille's theorem on `expectationLp` for $v \in L^2$. -/
theorem hille_clm_expectationLp_comm {P : Measure Ω} [IsFiniteMeasure P] (L : H →L[ℝ] G)
    (v : Ω →₂[P] H) : L (expectationLp v) = expectationLp (L.compLp v) := by
  have hcomm := hille_clm_setIntegral_comm L ((Lp.memLp v).integrable one_le_two) Set.univ
  simp only [Measure.restrict_univ] at hcomm
  rw [expectationLp_def, expectationLp_def, hcomm]
  exact (integral_congr_ae (L.coeFn_compLp v)).symm

end Hille

/-! ### Orthogonal `rankLp` Series, Sequential KLE Equivalence, and Necessity -/

section OrthogonalRankLp

private lemma summable_of_pairwise_inner_eq_zero {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {u : ι → E}
    (horth : Pairwise fun i j ↦ ⟪u i, u j⟫_ℝ = 0) (hsq : Summable fun i ↦ ‖u i‖ ^ 2) :
    Summable u := by
  rw [summable_iff_vanishing_norm]; intro ε hε
  obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.mp hsq) (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s, fun t hts ↦ ?_⟩
  have hpyth : ∀ t' : Finset ι, ‖∑ i ∈ t', u i‖ ^ 2 = ∑ i ∈ t', ‖u i‖ ^ 2 := by
    classical
    intro t'
    induction t' using Finset.induction_on with
    | empty => simp
    | @insert a t' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      have hinner : ⟪u a, ∑ i ∈ t', u i⟫_ℝ = 0 := by
        rw [inner_sum]
        exact Finset.sum_eq_zero fun i hi ↦ horth (ne_of_mem_of_not_mem hi ha).symm
      rw [norm_add_sq_real, hinner]
      ring
  have hlt : ∑ i ∈ t, ‖u i‖ ^ 2 < ε ^ 2 := by
    simpa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using hs t hts
  rw [← hpyth t] at hlt; nlinarith [norm_nonneg (∑ i ∈ t, u i)]

private noncomputable def hsToCLM {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] :
    TauCeti.HilbertSchmidtOp ℝ E F →L[ℝ] (E →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := TauCeti.OperatorGauge.Carrier.toContinuousLinearMap
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun T ↦ by
      rw [one_mul, TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm]
      exact T.toContinuousLinearMap.norm_le_hilbertSchmidtNorm
        (exists_hilbertBasis ℝ E).choose_spec.choose
        (T.isHilbertSchmidt_toContinuousLinearMap.hilbertSchmidtEnergy_ne_top _)

variable {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The bounded operator `inducedCLM (rankLp Y φ)` is $x \mapsto \langle \varphi, x \rangle Y$. -/
@[simp] theorem inducedCLM_rankLp (Y : Ω →₂[P] ℝ) (φ : H) :
    inducedCLM (rankLp Y φ) = InnerProductSpace.rankOne ℝ Y φ := by
  ext x
  filter_upwards [coeFn_inducedCLM (rankLp Y φ) x, coeFn_rankLp Y φ,
    Lp.coeFn_smul ⟪φ, x⟫_ℝ Y] with ω h1 h2 h3
  rw [h1, h2, inner_smul_left, starRingEnd_apply, star_trivial,
    InnerProductSpace.rankOne_apply, h3, Pi.smul_apply, smul_eq_mul, mul_comm]
/-- Random element in $L^2(\Omega, \mathcal{H})$ synthesized from $\mu$ and KLE data. -/
noncomputable def kleFromData (P : Measure Ω) [IsProbabilityMeasure P] (μ : H) (R : ℕ∞)
    (eigval : {r : ℕ // (r : ℕ∞) < R} → ℝ) (stoch : {r : ℕ // (r : ℕ∞) < R} → (Ω →₂[P] ℝ))
    (basis : {r : ℕ // (r : ℕ∞) < R} → H) : Ω →₂[P] H :=
  constLp P μ + ∑' r, Real.sqrt (eigval r) • rankLp (stoch r) (basis r)
/-- Definitional formula for `kleFromData`. -/
theorem kleFromData_def (P : Measure Ω) [IsProbabilityMeasure P] (μ : H) (R : ℕ∞)
    (eigval : {r : ℕ // (r : ℕ∞) < R} → ℝ) (stoch : {r : ℕ // (r : ℕ∞) < R} → (Ω →₂[P] ℝ))
    (basis : {r : ℕ // (r : ℕ∞) < R} → H) :
    kleFromData P μ R eigval stoch basis =
      constLp P μ + ∑' r, Real.sqrt (eigval r) • rankLp (stoch r) (basis r) := by rfl

section CompleteOrthogonalRankLp

variable [CompleteSpace H]

/-- Under `inducedOp P H`, `rankLp Y φ` maps to `TauCeti.HilbertSchmidtOp.rankOne φ Y`. -/
@[simp] theorem inducedOp_rankLp (Y : Ω →₂[P] ℝ) (φ : H) :
    inducedOp P H (rankLp Y φ) = TauCeti.HilbertSchmidtOp.rankOne φ Y := by
  apply TauCeti.OperatorGauge.Carrier.ext; ext x; simp [InnerProductSpace.rankOne_apply]
/-- Summability of $\sum_r c_r Y_r \varphi_r$ when $\sum_r c_r^2 < \infty$, $\{Y_r\}$ is
orthonormal, and $\|\varphi_r\| \le 1$. -/
theorem summable_rankLp_of_orthonormal {ι : Type*} {c : ι → ℝ} (hc : Summable fun r ↦ c r ^ 2)
    {Y : ι → (Ω →₂[P] ℝ)} (hY : Orthonormal ℝ Y) {φ : ι → H} (hφ : ∀ r, ‖φ r‖ ≤ 1) :
    Summable fun r ↦ c r • rankLp (Y r) (φ r) := by
  refine summable_of_pairwise_inner_eq_zero (fun r s hrs ↦ ?_) ?_
  · change ⟪c r • rankLp (Y r) (φ r), c s • rankLp (Y s) (φ s)⟫_ℝ = 0
    rw [inner_smul_left, inner_smul_right, inner_rankLp, hY.inner_eq_zero hrs]; simp
  · refine .of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun r ↦ ?_) hc
    rw [norm_smul, norm_rankLp, hY.1 r, one_mul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [norm_nonneg (φ r), hφ r])
/-- Norm-square and induced Hilbert–Schmidt operator identities for an orthogonal `rankLp` series.
-/
theorem hasSum_rankLp_of_orthonormal {ι : Type*} {c : ι → ℝ} (hc : Summable fun r ↦ c r ^ 2)
    {Y : ι → (Ω →₂[P] ℝ)} (hY : Orthonormal ℝ Y) {φ : ι → H} (hφ : ∀ r, ‖φ r‖ ≤ 1) :
    let v : Ω →₂[P] H := ∑' r, c r • rankLp (Y r) (φ r)
    HasSum (fun r ↦ c r • rankLp (Y r) (φ r)) v ∧
      Summable (fun r ↦ (c r * ‖φ r‖) ^ 2) ∧ ‖v‖ ^ 2 = (∑' r, (c r * ‖φ r‖) ^ 2) ∧
      HasSum (fun r ↦ c r • InnerProductSpace.rankOne ℝ (Y r) (φ r)) (inducedCLM v) ∧
      inducedCLM v = ∑' r, c r • InnerProductSpace.rankOne ℝ (Y r) (φ r) := by
  have hv_sum := (summable_rankLp_of_orthonormal hc hY hφ).hasSum
  set v : Ω →₂[P] H := ∑' r, c r • rankLp (Y r) (φ r)
  have horth : Pairwise fun r s ↦
      ⟪c r • rankLp (Y r) (φ r), c s • rankLp (Y s) (φ s)⟫_ℝ = 0 := fun r s hrs ↦ by
    change ⟪c r • rankLp (Y r) (φ r), c s • rankLp (Y s) (φ s)⟫_ℝ = 0
    rw [inner_smul_left, inner_smul_right, inner_rankLp, hY.inner_eq_zero hrs]; simp
  have hpyth := TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero horth hv_sum
  have hterm : (fun r ↦ ‖c r • rankLp (Y r) (φ r)‖ ^ 2) = fun r ↦ (c r * ‖φ r‖) ^ 2 := by
    ext r; rw [norm_smul, norm_rankLp, hY.1 r, one_mul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
  let L : (Ω →₂[P] H) →L[ℝ] (H →L[ℝ] (Ω →₂[P] ℝ)) :=
    hsToCLM.comp (inducedOp P H).toContinuousLinearMap
  have hLv : L v = inducedCLM v := inducedOp_toContinuousLinearMap v
  have hclm_sum : HasSum (fun r ↦ c r • InnerProductSpace.rankOne ℝ (Y r) (φ r))
      (inducedCLM v) := by
    rw [← hLv]; refine (hv_sum.map L L.continuous).congr_fun fun r ↦ ?_
    ext x; simp [L, hsToCLM, InnerProductSpace.rankOne_apply]
  exact ⟨hv_sum, hterm ▸ hpyth.summable, by rw [← hpyth.tsum_eq, hterm], hclm_sum,
    hclm_sum.tsum_eq.symm⟩
/-- When both $\{Y_r\}$ and $\{\varphi_r\}$ are orthonormal, $\|v\|_{L^2}^2 = \sum_r c_r^2$. -/
theorem norm_sq_tsum_rankLp_of_orthonormal {ι : Type*} {c : ι → ℝ} (hc : Summable fun r ↦ c r ^ 2)
    {Y : ι → (Ω →₂[P] ℝ)} (hY : Orthonormal ℝ Y) {φ : ι → H} (hφ : Orthonormal ℝ φ) :
    Summable (fun r ↦ c r • rankLp (Y r) (φ r)) ∧
      ‖∑' r, c r • rankLp (Y r) (φ r)‖ ^ 2 = ∑' r, c r ^ 2 := by
  have hp := hasSum_rankLp_of_orthonormal hc hY fun r ↦ (hφ.1 r).le
  exact ⟨hp.1.summable, by simpa [hφ.1] using hp.2.2.1⟩
/-- **Sequential vs. unconditional KLE convergence** for positive summable eigenvalues and
orthonormal $\{Y_r\}, \{\phi_r\}$. -/
theorem hasSum_kle_iff_tendsto_partialSum {R : ℕ∞}
    {eigval : {r : ℕ // (r : ℕ∞) < R} → ℝ} (heig_pos : ∀ r, 0 < eigval r)
    (hsumm : Summable eigval) {stoch : {r : ℕ // (r : ℕ∞) < R} → (Ω →₂[P] ℝ)}
    (hstoch : Orthonormal ℝ stoch) {basis : {r : ℕ // (r : ℕ∞) < R} → H}
    (hbasis : Orthonormal ℝ basis) {w : Ω →₂[P] H} :
    HasSum (fun r ↦ Real.sqrt (eigval r) • rankLp (stoch r) (basis r)) w ↔
      Tendsto (fun N : ℕ ↦
        ∑ r ∈ (Finset.range N).subtype (fun r : ℕ ↦ (r : ℕ∞) < R),
          Real.sqrt (eigval r) • rankLp (stoch r) (basis r)) atTop (𝓝 w) := by
  classical
  have hc : Summable fun r ↦ Real.sqrt (eigval r) ^ 2 :=
    hsumm.congr fun r ↦ (Real.sq_sqrt (heig_pos r).le).symm
  have hf_summ := summable_rankLp_of_orthonormal hc hstoch fun r ↦ (hbasis.1 r).le
  have ht : Tendsto (fun N : ℕ ↦ (Finset.range N).subtype (fun r : ℕ ↦ (r : ℕ∞) < R))
      atTop atTop := by
    rw [tendsto_atTop_atTop]; refine fun s ↦ ⟨s.sup (fun r ↦ r.1 + 1), fun n hn r hr ↦ ?_⟩
    rw [Finset.mem_subtype, Finset.mem_range]
    exact lt_of_lt_of_le (Nat.lt_succ_self r.1)
      ((Finset.le_sup (f := fun x ↦ x.1 + 1) hr).trans hn)
  exact ⟨fun h ↦ h.comp ht,
    fun hseq ↦ tendsto_nhds_unique hseq (hf_summ.hasSum.comp ht) ▸ hf_summ.hasSum⟩
/-- **Necessity of $L^2(\Omega, \mathcal{H})$ membership:** any $\mathbb{P}$-a.e. representative of
an admissible KLE series is ESV, $\mathbb{P}$-a.e. weakly measurable, Bochner measurable, and in
`MemLp · 2 P`. -/
theorem kleFromData_necessity [IsProbabilityMeasure P]
    (μ : H) {R : ℕ∞} {eigval : {r : ℕ // (r : ℕ∞) < R} → ℝ}
    (heig_pos : ∀ r, 0 < eigval r) (hsumm : Summable eigval)
    {stoch : {r : ℕ // (r : ℕ∞) < R} → (Ω →₂[P] ℝ)} (hstoch : Orthonormal ℝ stoch)
    {basis : {r : ℕ // (r : ℕ∞) < R} → H} (hbasis : Orthonormal ℝ basis)
    {u : Ω → H} (hu : u =ᵐ[P] (kleFromData P μ R eigval stoch basis : Ω → H)) :
    Summable (fun r ↦ Real.sqrt (eigval r) • rankLp (stoch r) (basis r)) ∧
      IsAESeparablyValued u P ∧ IsAEWeaklyMeasurable u P ∧
      IsBochnerMeasurable u P ∧ MemLp u 2 P := by
  have hc : Summable fun r ↦ Real.sqrt (eigval r) ^ 2 :=
    hsumm.congr fun r ↦ (Real.sq_sqrt (heig_pos r).le).symm
  have hf_summ := summable_rankLp_of_orthonormal hc hstoch fun r ↦ (hbasis.1 r).le
  have hmem : MemLp u 2 P := (Lp.memLp (kleFromData P μ R eigval stoch basis)).ae_eq hu.symm
  obtain ⟨hwm, hesv⟩ := pettis_theorem_general.mp hmem.aestronglyMeasurable
  exact ⟨hf_summ, hesv, hwm,
    isBochnerMeasurable_iff_aestronglyMeasurable.mpr hmem.aestronglyMeasurable, hmem⟩
/-- Expectation of `kleFromData` when all stochastic modes have mean zero. -/
@[simp] theorem expectationLp_kleFromData [IsProbabilityMeasure P]
    (μ : H) {R : ℕ∞} {eigval : {r : ℕ // (r : ℕ∞) < R} → ℝ}
    (heig_pos : ∀ r, 0 < eigval r) (hsumm : Summable eigval)
    {stoch : {r : ℕ // (r : ℕ∞) < R} → (Ω →₂[P] ℝ)} (hstoch : Orthonormal ℝ stoch)
    (hmean : ∀ r, expectationLp (stoch r) = 0)
    {basis : {r : ℕ // (r : ℕ∞) < R} → H} (hbasis : Orthonormal ℝ basis) :
    expectationLp (kleFromData P μ R eigval stoch basis) = μ := by
  have hc : Summable fun r ↦ Real.sqrt (eigval r) ^ 2 :=
    hsumm.congr fun r ↦ (Real.sq_sqrt (heig_pos r).le).symm
  have hf_summ := summable_rankLp_of_orthonormal hc hstoch fun r ↦ (hbasis.1 r).le
  have hexp_zero :
      expectationLp (∑' r, Real.sqrt (eigval r) • rankLp (stoch r) (basis r)) = 0 := by
    have hmap := hf_summ.hasSum.map (expectationCLM P) (expectationCLM P).continuous
    exact (hmap.congr_fun fun r ↦ by simp [hmean r]).unique hasSum_zero
  rw [kleFromData_def, ← expectationCLM_apply, map_add, expectationCLM_apply,
    expectationCLM_apply, expectationLp_constLp, probReal_univ, one_smul, hexp_zero, add_zero]
/-- Constructing a genuine `KLE P (kleFromData P μ R eigval stoch basis)` from KLE data. -/
noncomputable def kleOfData [IsProbabilityMeasure P] (μ : H) (R : ℕ∞)
    (eigval : {r : ℕ // (r : ℕ∞) < R} → ℝ) (stoch : {r : ℕ // (r : ℕ∞) < R} → (Ω →₂[P] ℝ))
    (basis : {r : ℕ // (r : ℕ∞) < R} → H) (heig_pos : ∀ r, 0 < eigval r)
    (heig_anti : Antitone eigval) (hsumm : Summable eigval)
    (hmean : ∀ r, expectationLp (stoch r) = 0) (hstoch : Orthonormal ℝ stoch)
    (hbasis : Orthonormal ℝ basis) : KLE P (kleFromData P μ R eigval stoch basis) :=
  have hexp := expectationLp_kleFromData μ heig_pos hsumm hstoch hmean hbasis
  have hc : Summable fun r ↦ Real.sqrt (eigval r) ^ 2 :=
    hsumm.congr fun r ↦ (Real.sq_sqrt (heig_pos r).le).symm
  { rank := R, eigval := eigval, stoch := stoch, basis := basis
    eigval_pos := heig_pos, eigval_antitone := heig_anti, summable_eigval := hsumm
    tsum_eigval := by
      rw [hexp, kleFromData_def, add_sub_cancel_left,
        (norm_sq_tsum_rankLp_of_orthonormal hc hstoch hbasis).2]
      exact tsum_congr fun r ↦ (Real.sq_sqrt (heig_pos r).le).symm
    stoch_mean_zero := hmean, stoch_orthonormal := hstoch, basis_orthonormal := hbasis
    hasSum_expansion := by
      rw [hexp, kleFromData_def, add_sub_cancel_left]
      exact (summable_rankLp_of_orthonormal hc hstoch fun r ↦ (hbasis.1 r).le).hasSum }

end CompleteOrthogonalRankLp

end OrthogonalRankLp

/-! ### Ordered SVD and Existence of the KL-Expansion -/

section OrderedSVDAndKLE

private lemma exists_antitone_equiv_of_tendsto_zero {ι : Type*}
    {σ : ι → ℝ} (hσpos : ∀ i, 0 < σ i) (hσtend : Tendsto σ cofinite (𝓝 0)) :
    ∃ (R : ℕ∞) (perm : {r : ℕ // (r : ℕ∞) < R} ≃ ι), Antitone (fun r ↦ σ (perm r)) := by
  classical
  by_cases hfin : Finite ι
  · have := Fintype.ofFinite ι
    let N := Fintype.card ι
    let eFin : ι ≃ Fin N := Fintype.equivFin ι
    let p : Equiv.Perm (Fin N) := Tuple.sortDesc (fun k : Fin N ↦ σ (eFin.symm k))
    let subEquiv : {r : ℕ // (r : ℕ∞) < (N : ℕ∞)} ≃ Fin N :=
      { toFun := fun ⟨r, hr⟩ ↦ ⟨r, Nat.cast_lt.mp hr⟩
        invFun := fun ⟨k, hk⟩ ↦ ⟨k, Nat.cast_lt.mpr hk⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact ⟨(N : ℕ∞), subEquiv.trans (p.trans eFin.symm), fun r s hrs ↦
      Tuple.antitone_sortDesc (fun k : Fin N ↦ σ (eFin.symm k)) hrs⟩
  · have : Infinite ι := not_finite_iff_infinite.mp hfin
    have hsuper : ∀ c : ℝ, 0 < c → {j : ι | c ≤ σ j}.Finite := fun c hc ↦ by
      simpa only [eventually_cofinite, Set.mem_ofPred_eq, not_lt] using
        hσtend.eventually (Iio_mem_nhds hc)
    let superFin (c : ℝ) (hc : 0 < c) : Finset ι := (hsuper c hc).toFinset
    have mem_superFin (c : ℝ) (hc : 0 < c) (j : ι) : j ∈ superFin c hc ↔ c ≤ σ j := by
      simp [superFin]
    let idx (S : Finset ι) : ι := (Infinite.exists_notMem_finset S).choose
    let cand (S : Finset ι) : Finset ι := superFin (σ (idx S)) (hσpos (idx S)) \ S
    have idx_mem_cand (S : Finset ι) : idx S ∈ cand S :=
      Finset.mem_sdiff.mpr ⟨(mem_superFin (σ (idx S)) (hσpos (idx S)) (idx S)).mpr le_rfl,
        (Infinite.exists_notMem_finset S).choose_spec⟩
    have cand_ne (S : Finset ι) : ((cand S).image σ).Nonempty :=
      ⟨σ (idx S), Finset.mem_image_of_mem σ (idx_mem_cand S)⟩
    let next (S : Finset ι) : ι :=
      (Finset.mem_image.mp (Finset.max'_mem ((cand S).image σ) (cand_ne S))).choose
    have next_spec (S : Finset ι) :
        next S ∈ cand S ∧ σ (next S) = ((cand S).image σ).max' (cand_ne S) :=
      (Finset.mem_image.mp (Finset.max'_mem ((cand S).image σ) (cand_ne S))).choose_spec
    have next_notMem (S : Finset ι) : next S ∉ S := (Finset.mem_sdiff.mp (next_spec S).1).2
    have le_sigma_next (S : Finset ι) {j : ι} (hj : j ∉ S) : σ j ≤ σ (next S) := by
      rw [(next_spec S).2]
      by_cases hij : σ (idx S) ≤ σ j
      · exact Finset.le_max' _ _ (Finset.mem_image_of_mem σ
          (Finset.mem_sdiff.mpr ⟨(mem_superFin (σ (idx S)) (hσpos (idx S)) j).mpr hij, hj⟩))
      · exact (lt_of_not_ge hij).le.trans
          (Finset.le_max' _ _ (Finset.mem_image_of_mem σ (idx_mem_cand S)))
    let S : ℕ → Finset ι := fun n ↦ Nat.rec ∅ (fun _ s ↦ insert (next s) s) n
    let a (n : ℕ) : ι := next (S n)
    have mem_S (n : ℕ) (x : ι) : x ∈ S n ↔ ∃ k < n, a k = x := by
      induction n with
      | zero => simp [S]
      | succ m ih =>
        change x ∈ insert (a m) (S m) ↔ _
        rw [Finset.mem_insert, ih]
        exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨m, Nat.lt_succ_self m, hx.symm⟩)
            fun ⟨k, hk, hkx⟩ ↦ ⟨k, Nat.lt_succ_of_lt hk, hkx⟩,
          fun ⟨k, hk, hkx⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
            (fun hlt ↦ Or.inr ⟨k, hlt, hkx⟩) (fun heq ↦ Or.inl (heq ▸ hkx.symm))⟩
    have hinj : Function.Injective a := fun m n hmn ↦ by
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exact False.elim (next_notMem (S n) ((mem_S n (a n)).mpr ⟨m, hlt, hmn⟩))
      · rfl
      · exact False.elim (next_notMem (S m) ((mem_S m (a m)).mpr ⟨n, hgt, hmn.symm⟩))
    have hanti : Antitone (σ ∘ a) := antitone_nat_of_succ_le fun n ↦ le_sigma_next (S n)
      fun hmem ↦ by
        obtain ⟨k, hk, hka⟩ := (mem_S n (a (n + 1))).mp hmem
        exact next_notMem (S (n + 1))
          ((mem_S (n + 1) (a (n + 1))).mpr ⟨k, Nat.lt_succ_of_lt hk, hka⟩)
    have hsurj : Function.Surjective a := fun j ↦ by
      by_contra hj_not
      let F := superFin (σ j) (hσpos j)
      have hsub : (Finset.range (F.card + 1)).image a ⊆ F := fun x hx ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        rw [mem_superFin (σ j) (hσpos j)]
        exact le_sigma_next (S k) fun hmem ↦ hj_not ⟨_, ((mem_S k j).mp hmem).choose_spec.2⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard; omega
    refine ⟨⊤, ({ toFun := Subtype.val, invFun := fun r ↦ ⟨r, ENat.natCast_lt_top r⟩
                  left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl } :
        {r : ℕ // (r : ℕ∞) < ⊤} ≃ ℕ).trans (Equiv.ofBijective a ⟨hinj, hsurj⟩),
      fun r s hrs ↦ hanti hrs⟩
/-- **Ordered SVD of a Hilbert–Schmidt operator:** nonincreasing positive singular values indexed
by $\{r : \mathbb{N} \mid r < R\}$ whose squares sum to $\|T\|_{\mathrm{HS}}^2$. -/
theorem exists_ordered_svd_of_isHilbertSchmidt {H G : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {T : H →L[ℝ] G} (hT : T.IsHilbertSchmidt) :
    ∃ (R : ℕ∞) (e : {r : ℕ // (r : ℕ∞) < R} → H) (f : {r : ℕ // (r : ℕ∞) < R} → G)
        (σ : {r : ℕ // (r : ℕ∞) < R} → ℝ),
      Orthonormal ℝ e ∧ Orthonormal ℝ f ∧ (∀ r, 0 < σ r) ∧ Antitone σ ∧
        HasSum (fun r ↦ σ r • InnerProductSpace.rankOne ℝ (f r) (e r)) T ∧
        Summable (fun r ↦ σ r ^ 2) ∧ T.hilbertSchmidtNorm ^ 2 = ∑' r, σ r ^ 2 := by
  obtain ⟨ι, e₀, f₀, σ₀, _, he₀, hf₀, hσpos, hσtend, hsvd, _, hsumm_σ, hbasis_eq⟩ :=
    exists_svd_tsum_norm_sq_eq hT
  obtain ⟨R, perm, hanti⟩ := exists_antitone_equiv_of_tendsto_zero hσpos hσtend
  obtain ⟨_, b₀, -⟩ := exists_hilbertBasis ℝ H
  refine ⟨R, e₀ ∘ perm, f₀ ∘ perm, σ₀ ∘ perm, he₀.comp perm perm.injective,
    hf₀.comp perm perm.injective, fun r ↦ hσpos (perm r), hanti, perm.hasSum_iff.mpr hsvd,
    perm.summable_iff.mpr hsumm_σ, ?_⟩
  rw [← hT.tsum_norm_sq_apply b₀, hbasis_eq b₀, ← perm.tsum_eq (fun i ↦ σ₀ i ^ 2)]; rfl
/-- **Existence of the KL-Expansion:** every $v \in L^2(\Omega, \mathcal{H})$ on a probability
space admits a `KLE P v`, with zero-mean stochastic modes verified via Hille's theorem. -/
theorem exists_kle_of_mem_L2 {Ω H : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (v : Ω →₂[P] H) : Nonempty (KLE P v) := by
  let v₀ : Ω →₂[P] H := v - constLp P (expectationLp v)
  obtain ⟨R, e, f, σ, he, hf, hσpos, hσanti, hsvd, hsumm_σ, hnorm_sq⟩ :=
    exists_ordered_svd_of_isHilbertSchmidt (inducedCLM_isHilbertSchmidt v₀)
  have hpack := hasSum_rankLp_of_orthonormal hsumm_σ hf fun r ↦ (he.1 r).le
  set v' : Ω →₂[P] H := ∑' r, σ r • rankLp (f r) (e r)
  have hop_eq : inducedOp P H v' = inducedOp P H v₀ :=
    TauCeti.OperatorGauge.Carrier.ext (by
      simpa only [inducedOp_toContinuousLinearMap] using hpack.2.2.2.1.unique hsvd)
  have hv'_eq : v' = v₀ := (inducedOp P H).injective hop_eq
  have hmean : ∀ r, expectationLp (f r) = 0 := fun r ↦ by
    have happly : HasSum (fun s ↦ (σ s • InnerProductSpace.rankOne ℝ (f s) (e s)) (e r))
        (inducedCLM v₀ (e r)) :=
      hsvd.map (ContinuousLinearMap.apply ℝ (Ω →₂[P] ℝ) (e r))
        (ContinuousLinearMap.apply ℝ (Ω →₂[P] ℝ) (e r)).continuous
    have hterm : ∀ s, (σ s • InnerProductSpace.rankOne ℝ (f s) (e s)) (e r) =
        if s = r then σ r • f r else 0 := fun s ↦ by
      rw [smul_apply, InnerProductSpace.rankOne_apply, (orthonormal_iff_ite.mp he) s r]
      split_ifs with hsr <;> simp [hsr]
    simp_rw [hterm] at happly
    have hfr_eq : inducedCLM v₀ (e r) = σ r • f r := happly.unique (hasSum_ite_eq r (σ r • f r))
    have hfr : f r = (innerSL ℝ ((σ r)⁻¹ • e r)).compLp v₀ := by
      calc f r = (σ r)⁻¹ • (σ r • f r) := by rw [inv_smul_smul₀ (hσpos r).ne']
        _ = (σ r)⁻¹ • inducedCLM v₀ (e r) := by rw [hfr_eq]
        _ = (innerSL ℝ ((σ r)⁻¹ • e r)).compLp v₀ := by
          rw [map_smulₛₗ, starRingEnd_apply, star_trivial, ContinuousLinearMap.smul_compLp,
            inducedCLM_apply]
    rw [hfr, ← hille_clm_expectationLp_comm (innerSL ℝ ((σ r)⁻¹ • e r)) v₀,
      expectationLp_centered v, map_zero]
  exact ⟨{
    rank := R, eigval := fun r ↦ σ r ^ 2, stoch := f, basis := e
    eigval_pos := fun r ↦ sq_pos_of_pos (hσpos r)
    eigval_antitone := fun r s hrs ↦ by nlinarith [hσpos r, hσpos s, hσanti hrs]
    summable_eigval := hsumm_σ
    tsum_eigval := by rw [← hnorm_sq, hilbertSchmidtNorm_inducedCLM v₀]
    stoch_mean_zero := hmean, stoch_orthonormal := hf, basis_orthonormal := he
    hasSum_expansion := (hv'_eq ▸ hpack.1).congr_fun fun r ↦ by rw [Real.sqrt_sq (hσpos r).le] }⟩

end OrderedSVDAndKLE

/-! ### Isometric Isomorphisms of $L^2(\Omega, \mathcal{H})$, $\mathrm{HS}(\mathcal{H},
L^2(\Omega))$, and $L^2(\Omega) \mathbin{\widehat{\otimes}} \mathcal{H}$ -/

section IsometricIsomorphisms

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma exists_orth_rankLp_hasSum {P : Measure Ω} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (v : Ω →₂[P] H) :
    ∃ (R : ℕ∞) (e : {r : ℕ // (r : ℕ∞) < R} → H)
      (f : {r : ℕ // (r : ℕ∞) < R} → (Ω →₂[P] ℝ)) (σ : {r : ℕ // (r : ℕ∞) < R} → ℝ),
      Orthonormal ℝ e ∧ Orthonormal ℝ f ∧ Summable (fun r ↦ σ r ^ 2) ∧
        HasSum (fun r ↦ σ r • rankLp (f r) (e r)) v := by
  obtain ⟨R, e, f, σ, he, hf, _, _, hsvd, hsumm_σ, _⟩ :=
    exists_ordered_svd_of_isHilbertSchmidt (inducedCLM_isHilbertSchmidt v)
  have hpack := hasSum_rankLp_of_orthonormal hsumm_σ hf fun r ↦ (he.1 r).le
  have hop : inducedOp P H (∑' r, σ r • rankLp (f r) (e r)) = inducedOp P H v :=
    TauCeti.OperatorGauge.Carrier.ext (by
      simpa only [inducedOp_toContinuousLinearMap] using hpack.2.2.2.1.unique hsvd)
  exact ⟨R, e, f, σ, he, hf, hsumm_σ, (inducedOp P H).injective hop ▸ hpack.1⟩
/-- Linear isometric isomorphism $v \mapsto H_v$ between $L^2(\Omega, \mathcal{H})$ and
`TauCeti.HilbertSchmidtOp ℝ H (Ω →₂[P] ℝ)` for any measure $P$. -/
noncomputable def inducedEquiv (P : Measure Ω) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    (Ω →₂[P] H) ≃ₗᵢ[ℝ] TauCeti.HilbertSchmidtOp ℝ H (Ω →₂[P] ℝ) :=
  LinearIsometryEquiv.ofSurjective (inducedOp P H) fun T ↦ by
    obtain ⟨_, e, f, σ, he, hf, _, _, hsvd, hsumm_σ, _⟩ :=
      exists_ordered_svd_of_isHilbertSchmidt T.isHilbertSchmidt_toContinuousLinearMap
    have hpack := hasSum_rankLp_of_orthonormal hsumm_σ hf fun r ↦ (he.1 r).le
    refine ⟨∑' r, σ r • rankLp (f r) (e r), TauCeti.OperatorGauge.Carrier.ext ?_⟩
    rw [inducedOp_toContinuousLinearMap]; exact hpack.2.2.2.1.unique hsvd

section InducedEquivLemmas

variable {P : Measure Ω} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Evaluation of `inducedEquiv P H` agrees with `inducedOp P H`. -/
theorem inducedEquiv_apply (v : Ω →₂[P] H) : inducedEquiv P H v = inducedOp P H v :=
  congrFun (LinearIsometryEquiv.coe_ofSurjective (inducedOp P H) _) v
/-- Underlying continuous linear map of `inducedEquiv P H v`. -/
@[simp, grind =] theorem inducedEquiv_toContinuousLinearMap (v : Ω →₂[P] H) :
    (inducedEquiv P H v).toContinuousLinearMap = inducedCLM v := by
  rw [inducedEquiv_apply, inducedOp_toContinuousLinearMap]
/-- Action of `inducedEquiv P H` on a rank-one element `rankLp Y φ`. -/
@[simp] theorem inducedEquiv_rankLp (Y : Ω →₂[P] ℝ) (φ : H) :
    inducedEquiv P H (rankLp Y φ) = TauCeti.HilbertSchmidtOp.rankOne φ Y := by
  rw [inducedEquiv_apply, inducedOp_rankLp]
/-- Action of `(inducedEquiv P H).symm` on `TauCeti.HilbertSchmidtOp.rankOne φ Y`. -/
@[simp] theorem inducedEquiv_symm_rankOne (φ : H) (Y : Ω →₂[P] ℝ) :
    (inducedEquiv P H).symm (TauCeti.HilbertSchmidtOp.rankOne φ Y) = rankLp Y φ := by
  apply (inducedEquiv P H).injective; simp
/-- Totality of rank-one products `rankLp X e` in $L^2(\Omega, \mathcal{H})$. -/
theorem dense_span_rankLp :
    Dense (Submodule.span ℝ {v : Ω →₂[P] H | ∃ (X : Ω →₂[P] ℝ) (e : H), v = rankLp X e} :
      Set (Ω →₂[P] H)) := fun v ↦ by
  obtain ⟨_, e, f, σ, _, _, _, hv_sum⟩ := exists_orth_rankLp_hasSum v
  exact mem_closure_of_tendsto hv_sum <| Filter.Eventually.of_forall fun s ↦
    Submodule.sum_mem _ fun r _ ↦
      Submodule.smul_mem _ (σ r) (Submodule.subset_span ⟨f r, e r, rfl⟩)

end InducedEquivLemmas

private noncomputable def algTensorToL2 (P : Measure Ω) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    TensorProduct ℝ (Ω →₂[P] ℝ) H →ₗ[ℝ] (Ω →₂[P] H) :=
  TensorProduct.lift
    { toFun := fun X ↦
        { toFun := fun e ↦ rankLp X e
          map_add' := rankLp_add_right X, map_smul' := fun c e ↦ by simp }
      map_add' := fun X₁ X₂ ↦ by ext e : 1; exact rankLp_add_left X₁ X₂ e
      map_smul' := fun c X ↦ by ext e : 1; simp }

private lemma inner_algTensorToL2 {P : Measure Ω} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (t₁ t₂ : TensorProduct ℝ (Ω →₂[P] ℝ) H) :
    ⟪algTensorToL2 P H t₁, algTensorToL2 P H t₂⟫_ℝ = ⟪t₁, t₂⟫_ℝ := by
  refine TensorProduct.inductionOn t₁ (fun X₁ e₁ ↦ ?_) fun a b ha hb ↦ ?_
  · refine TensorProduct.inductionOn t₂ (fun X₂ e₂ ↦ ?_) fun a b ha hb ↦ ?_
    · simp [algTensorToL2, inner_rankLp]
    · rw [map_add, inner_add_right, inner_add_right, ha, hb]
  · rw [map_add, inner_add_left, inner_add_left, ha, hb]

private noncomputable def tensorToL2Isometry (P : Measure Ω) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    HilbertTensor ℝ (Ω →₂[P] ℝ) H →ₗᵢ[ℝ] (Ω →₂[P] H) :=
  (algTensorToL2 P H).extendOfIsometry
    (e := UniformSpace.Completion.toComplₗᵢ.toLinearMap)
    UniformSpace.Completion.denseRange_coe fun t ↦ by
      change ‖algTensorToL2 P H t‖ = ‖(t : HilbertTensor ℝ (Ω →₂[P] ℝ) H)‖
      rw [UniformSpace.Completion.norm_coe, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_algTensorToL2]

private lemma tensorToL2Isometry_tmul {P : Measure Ω} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (X : Ω →₂[P] ℝ) (e : H) :
    tensorToL2Isometry P H (HilbertTensor.tmul ℝ X e) = rankLp X e := by
  rw [HilbertTensor.tmul_def]; dsimp only [tensorToL2Isometry]
  exact LinearMap.extendOfIsometry_eq (algTensorToL2 P H)
    (e := UniformSpace.Completion.toComplₗᵢ.toLinearMap)
    UniformSpace.Completion.denseRange_coe _ (X ⊗ₜ[ℝ] e)
/-- Linear isometric isomorphism $L^2(\Omega) \mathbin{\widehat{\otimes}} \mathcal{H}
\simeq_{\ell i} L^2(\Omega, \mathcal{H})$ sending $X \mathbin{\widehat{\otimes}} e$ to $X e$. -/
noncomputable def tensorToL2Equiv (P : Measure Ω) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    HilbertTensor ℝ (Ω →₂[P] ℝ) H ≃ₗᵢ[ℝ] (Ω →₂[P] H) :=
  LinearIsometryEquiv.ofSurjective (tensorToL2Isometry P H) fun v ↦ by
    obtain ⟨_, e, f, σ, he, hf, hsumm_σ, hv_sum⟩ := exists_orth_rankLp_hasSum v
    have hz_summ : Summable fun r ↦ σ r • HilbertTensor.tmul ℝ (f r) (e r) := by
      refine summable_of_pairwise_inner_eq_zero (fun r s hrs ↦ ?_) ?_
      · change ⟪σ r • HilbertTensor.tmul ℝ (f r) (e r),
          σ s • HilbertTensor.tmul ℝ (f s) (e s)⟫_ℝ = 0
        rw [inner_smul_left, inner_smul_right, HilbertTensor.inner_tmul, hf.inner_eq_zero hrs]
        simp
      · refine hsumm_σ.congr fun r ↦ ?_
        rw [norm_smul, HilbertTensor.norm_tmul, hf.1 r, he.1 r, mul_one, mul_one,
          Real.norm_eq_abs, sq_abs]
    refine ⟨∑' r, σ r • HilbertTensor.tmul ℝ (f r) (e r), ?_⟩
    have hmap := hz_summ.hasSum.map (tensorToL2Isometry P H).toLinearMap
      (tensorToL2Isometry P H).continuous
    have hcongr : HasSum (fun r ↦ σ r • rankLp (f r) (e r))
        (tensorToL2Isometry P H (∑' r, σ r • HilbertTensor.tmul ℝ (f r) (e r))) := by
      refine hmap.congr_fun fun r ↦ ?_
      dsimp only [Function.comp_def]
      rw [LinearIsometry.coe_toLinearMap, map_smul, tensorToL2Isometry_tmul]
    exact hcongr.unique hv_sum
/-- Linear isometric isomorphism $L^2(\Omega) \mathbin{\widehat{\otimes}} \mathcal{H}
\simeq_{\ell i} \mathrm{HS}(\mathcal{H}, L^2(\Omega))$ sending $X \mathbin{\widehat{\otimes}} e$
to `TauCeti.HilbertSchmidtOp.rankOne e X`. -/
noncomputable def tensorToHSEquiv (P : Measure Ω) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    HilbertTensor ℝ (Ω →₂[P] ℝ) H ≃ₗᵢ[ℝ] TauCeti.HilbertSchmidtOp ℝ H (Ω →₂[P] ℝ) :=
  (tensorToL2Equiv P H).trans (inducedEquiv P H)

section TensorEquivLemmas

variable {P : Measure Ω} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Action of `tensorToL2Equiv P H` on a completed pure tensor $X \mathbin{\widehat{\otimes}} e$. -/
@[simp, grind =] theorem tensorToL2Equiv_tmul (X : Ω →₂[P] ℝ) (e : H) :
    tensorToL2Equiv P H (HilbertTensor.tmul ℝ X e) = rankLp X e :=
  (congrFun (LinearIsometryEquiv.coe_ofSurjective (tensorToL2Isometry P H) _)
    (HilbertTensor.tmul ℝ X e)).trans (tensorToL2Isometry_tmul X e)
/-- Action of `(tensorToL2Equiv P H).symm` on `rankLp X e`. -/
@[simp] theorem tensorToL2Equiv_symm_rankLp (X : Ω →₂[P] ℝ) (e : H) :
    (tensorToL2Equiv P H).symm (rankLp X e) = HilbertTensor.tmul ℝ X e := by
  apply (tensorToL2Equiv P H).injective; simp
/-- Action of `tensorToHSEquiv P H` on a completed pure tensor $X \mathbin{\widehat{\otimes}} e$. -/
@[simp, grind =] theorem tensorToHSEquiv_tmul (X : Ω →₂[P] ℝ) (e : H) :
    tensorToHSEquiv P H (HilbertTensor.tmul ℝ X e) = TauCeti.HilbertSchmidtOp.rankOne e X := by
  simp [tensorToHSEquiv]
/-- Action of `(tensorToHSEquiv P H).symm` on `TauCeti.HilbertSchmidtOp.rankOne e X`. -/
@[simp] theorem tensorToHSEquiv_symm_rankOne (e : H) (X : Ω →₂[P] ℝ) :
    (tensorToHSEquiv P H).symm (TauCeti.HilbertSchmidtOp.rankOne e X) =
      HilbertTensor.tmul ℝ X e := by
  apply (tensorToHSEquiv P H).injective; simp
/-- Commutation of the canonical isometric isomorphism triangle. -/
theorem tensorToL2Equiv_trans_inducedEquiv :
    (tensorToL2Equiv P H).trans (inducedEquiv P H) = tensorToHSEquiv P H := by rfl

end TensorEquivLemmas

end IsometricIsomorphisms

/-! ### Functoriality, Naturality, and Subspace Projections -/

section Naturality

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Identity law for the $L^2(\Omega, -)$ functor (`ContinuousLinearMap.compLpL 2 P`). -/
@[scoped simp]
theorem compLpL_id (P : Measure Ω) (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    (ContinuousLinearMap.id ℝ H).compLpL 2 P = ContinuousLinearMap.id ℝ (Ω →₂[P] H) := by
  ext v; filter_upwards [(ContinuousLinearMap.id ℝ H).coeFn_compLpL v] with ω hω; simpa using hω
/-- Covariant composition law for the $L^2(\Omega, -)$ functor (`ContinuousLinearMap.compLpL 2 P`).
-/
theorem compLpL_comp (P : Measure Ω) {G H K : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K] (T : H →L[ℝ] K) (S : G →L[ℝ] H) :
    (T.comp S).compLpL 2 P = (T.compLpL 2 P).comp (S.compLpL 2 P) := by
  ext v
  filter_upwards [(T.comp S).coeFn_compLpL v,
    T.coeFn_compLpL (S.compLpL 2 P v), S.coeFn_compLpL v] with ω hTS hT hS
  rw [ContinuousLinearMap.comp_apply, hTS, hT, hS, ContinuousLinearMap.comp_apply]
/-- Action of `compLpL 2 P` on a rank-one product `rankLp X e`. -/
@[simp] theorem compLpL_rankLp {P : Measure Ω} {H K : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]
    (T : H →L[ℝ] K) (X : Ω →₂[P] ℝ) (e : H) :
    T.compLpL 2 P (rankLp X e) = rankLp X (T e) := by
  ext1
  filter_upwards [T.coeFn_compLpL (rankLp X e), coeFn_rankLp X e, coeFn_rankLp X (T e)]
    with ω hT h1 h2
  rw [hT, h1, h2, map_smul]

section HSFunctorAndSquares

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Covariant functorial action $(-\circ T^*) : \mathrm{HS}(\mathcal{H}, L^2(\Omega)) \to_L
\mathrm{HS}(\mathcal{K}, L^2(\Omega))$ induced by $T : \mathcal{H} \to_L \mathcal{K}$. -/
noncomputable def hsFunctorMap (P : Measure Ω) (T : H →L[ℝ] K) :
    TauCeti.HilbertSchmidtOp ℝ H (Ω →₂[P] ℝ) →L[ℝ]
      TauCeti.HilbertSchmidtOp ℝ K (Ω →₂[P] ℝ) :=
  TauCeti.HilbertSchmidtOp.preComp T.adjoint
/-- Definitional formula for `hsFunctorMap`. -/
theorem hsFunctorMap_def (P : Measure Ω) (T : H →L[ℝ] K) :
    hsFunctorMap P T = TauCeti.HilbertSchmidtOp.preComp T.adjoint := by rfl
/-- Underlying continuous linear map of `hsFunctorMap P T A`. -/
@[simp, grind =] theorem toContinuousLinearMap_hsFunctorMap {P : Measure Ω} (T : H →L[ℝ] K)
    (A : TauCeti.HilbertSchmidtOp ℝ H (Ω →₂[P] ℝ)) :
    (hsFunctorMap P T A).toContinuousLinearMap = A.toContinuousLinearMap.comp T.adjoint := by
  rw [hsFunctorMap_def, TauCeti.HilbertSchmidtOp.toContinuousLinearMap_preComp]
/-- Action of `hsFunctorMap P T` on a rank-one Hilbert–Schmidt operator. -/
@[simp] theorem hsFunctorMap_rankOne {P : Measure Ω} (T : H →L[ℝ] K) (h : H) (Y : Ω →₂[P] ℝ) :
    hsFunctorMap P T (TauCeti.HilbertSchmidtOp.rankOne h Y) =
      TauCeti.HilbertSchmidtOp.rankOne (T h) Y := by
  apply TauCeti.OperatorGauge.Carrier.ext; ext k : 1; simp [ContinuousLinearMap.adjoint_inner_right]
/-- Diagram-chase identity $H_{Tv} = H_v \circ T^*$ for $T : \mathcal{H} \to_L \mathcal{K}$. -/
theorem inducedCLM_compLpL {P : Measure Ω} (T : H →L[ℝ] K) (v : Ω →₂[P] H) :
    inducedCLM (T.compLpL 2 P v) = (inducedCLM v).comp T.adjoint := by
  ext k
  filter_upwards [coeFn_inducedCLM (T.compLpL 2 P v) k, T.coeFn_compLpL v,
    coeFn_inducedCLM v (T.adjoint k)] with ω h1 h2 h3
  rw [ContinuousLinearMap.comp_apply, h1, h2, ← ContinuousLinearMap.adjoint_inner_right, ← h3]
/-- **Naturality of $v \mapsto H_v$:** $\iota(Tv) = (-\circ T^*)\iota(v)$. -/
theorem inducedEquiv_naturality (P : Measure Ω) (T : H →L[ℝ] K) (v : Ω →₂[P] H) :
    inducedEquiv P K (T.compLpL 2 P v) = hsFunctorMap P T (inducedEquiv P H v) := by
  apply TauCeti.OperatorGauge.Carrier.ext
  simpa only [inducedEquiv_toContinuousLinearMap, toContinuousLinearMap_hsFunctorMap] using
    inducedCLM_compLpL T v
/-- Operator-level commutative square for the natural isomorphism $v \mapsto H_v$. -/
theorem inducedEquiv_naturality_clm (P : Measure Ω) (T : H →L[ℝ] K) :
    (inducedEquiv P K).toLinearIsometry.toContinuousLinearMap ∘L T.compLpL 2 P =
      hsFunctorMap P T ∘L (inducedEquiv P H).toLinearIsometry.toContinuousLinearMap := by
  ext v : 1; exact inducedEquiv_naturality P T v
/-- Operator-level naturality of $L^2(\Omega) \mathbin{\widehat{\otimes}} - \simeq L^2(\Omega, -)$.
-/
theorem tensorToL2Equiv_naturality_clm (P : Measure Ω) (T : H →L[ℝ] K) :
    (tensorToL2Equiv P K).toLinearIsometry.toContinuousLinearMap ∘L
        HilbertTensor.mapL (.id ℝ (Ω →₂[P] ℝ)) T =
      T.compLpL 2 P ∘L (tensorToL2Equiv P H).toLinearIsometry.toContinuousLinearMap :=
  HilbertTensor.hom_ext fun X e ↦ by simp
/-- **Naturality of `tensorToL2Equiv`:** applying $\mathrm{id} \mathbin{\widehat{\otimes}} T$
commutes with `tensorToL2Equiv` and `T.compLpL 2 P`. -/
theorem tensorToL2Equiv_naturality (P : Measure Ω) (T : H →L[ℝ] K)
    (z : HilbertTensor ℝ (Ω →₂[P] ℝ) H) :
    tensorToL2Equiv P K (HilbertTensor.mapL (.id ℝ (Ω →₂[P] ℝ)) T z) =
      T.compLpL 2 P (tensorToL2Equiv P H z) :=
  DFunLike.congr_fun (tensorToL2Equiv_naturality_clm P T) z
/-- Inverse naturality of `tensorToL2Equiv`. -/
theorem tensorToL2Equiv_symm_naturality (P : Measure Ω) (T : H →L[ℝ] K) (v : Ω →₂[P] H) :
    (tensorToL2Equiv P K).symm (T.compLpL 2 P v) =
      HilbertTensor.mapL (.id ℝ (Ω →₂[P] ℝ)) T ((tensorToL2Equiv P H).symm v) := by
  apply (tensorToL2Equiv P K).injective
  rw [(tensorToL2Equiv P K).apply_symm_apply, tensorToL2Equiv_naturality,
    (tensorToL2Equiv P H).apply_symm_apply]
/-- Naturality of `tensorToHSEquiv` with respect to $T : \mathcal{H} \to_L \mathcal{K}$. -/
theorem tensorToHSEquiv_naturality (P : Measure Ω) (T : H →L[ℝ] K)
    (z : HilbertTensor ℝ (Ω →₂[P] ℝ) H) :
    tensorToHSEquiv P K (HilbertTensor.mapL (.id ℝ (Ω →₂[P] ℝ)) T z) =
      hsFunctorMap P T (tensorToHSEquiv P H z) := by
  simp only [tensorToHSEquiv, LinearIsometryEquiv.trans_apply]
  rw [tensorToL2Equiv_naturality, inducedEquiv_naturality]

end HSFunctorAndSquares

/-- Identity law for the $\mathrm{HS}(-, L^2(\Omega))$ functor. -/
@[simp] theorem hsFunctorMap_id (P : Measure Ω) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    hsFunctorMap P (ContinuousLinearMap.id ℝ H) =
      ContinuousLinearMap.id ℝ (TauCeti.HilbertSchmidtOp ℝ H (Ω →₂[P] ℝ)) := by
  ext A : 1; apply TauCeti.OperatorGauge.Carrier.ext; simp [ContinuousLinearMap.adjoint_id]
/-- Covariant composition law for the $\mathrm{HS}(-, L^2(\Omega))$ functor. -/
theorem hsFunctorMap_comp (P : Measure Ω) {G H K : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (T : H →L[ℝ] K) (S : G →L[ℝ] H) :
    hsFunctorMap P (T.comp S) = (hsFunctorMap P T).comp (hsFunctorMap P S) := by
  ext A : 1; apply TauCeti.OperatorGauge.Carrier.ext
  ext k : 1; simp [ContinuousLinearMap.adjoint_comp]

section SubspaceProjections

variable (P : Measure Ω) {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Subspace projection naturality:** projecting onto $L^2(\Omega, S)$ via
`S.orthogonalProjectionOnto` restricts $H_v$ to $\mathrm{HS}(S, L^2(\Omega))$. -/
theorem inducedEquiv_orthogonalProjectionOnto (S : Submodule ℝ H) [CompleteSpace S]
    (v : Ω →₂[P] H) :
    inducedEquiv P S (S.orthogonalProjectionOnto.compLpL 2 P v) =
      TauCeti.HilbertSchmidtOp.preComp S.subtypeL (inducedEquiv P H v) := by
  rw [inducedEquiv_naturality P S.orthogonalProjectionOnto v, hsFunctorMap_def,
    S.adjoint_orthogonalProjectionOnto]
/-- Embedding $L^2(\Omega, S)$ into $L^2(\Omega, \mathcal{H})$ via `S.subtypeL` corresponds under
`inducedEquiv` to pre-composing with `S.orthogonalProjectionOnto`. -/
theorem inducedEquiv_subtypeL (S : Submodule ℝ H) [CompleteSpace S] (w : Ω →₂[P] S) :
    inducedEquiv P H (S.subtypeL.compLpL 2 P w) =
      TauCeti.HilbertSchmidtOp.preComp S.orthogonalProjectionOnto (inducedEquiv P S w) := by
  rw [inducedEquiv_naturality P S.subtypeL w, hsFunctorMap_def, S.adjoint_subtypeL]
/-- **Finite-dimensional subspace specialization** of `inducedEquiv_orthogonalProjectionOnto`. -/
theorem inducedEquiv_orthogonalProjectionOnto_of_finiteDimensional
    (S : Submodule ℝ H) [FiniteDimensional ℝ S] (v : Ω →₂[P] H) :
    have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
    inducedEquiv P S (S.orthogonalProjectionOnto.compLpL 2 P v) =
      TauCeti.HilbertSchmidtOp.preComp S.subtypeL (inducedEquiv P H v) := by
  have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  exact inducedEquiv_orthogonalProjectionOnto P S v
/-- **Endomorphism orthogonal projection naturality:** `S.starProjection` commutes with
`inducedEquiv`. -/
theorem inducedEquiv_starProjection (S : Submodule ℝ H) [S.HasOrthogonalProjection]
    (v : Ω →₂[P] H) :
    inducedEquiv P H (S.starProjection.compLpL 2 P v) =
      TauCeti.HilbertSchmidtOp.preComp S.starProjection (inducedEquiv P H v) := by
  have hadj : S.starProjection.adjoint = S.starProjection :=
    S.isSymmetricProjection_starProjection.isSymmetric.clm_adjoint_eq
  rw [inducedEquiv_naturality P S.starProjection v, hsFunctorMap_def, hadj]
/-- Naturality of `tensorToL2Equiv` with respect to `S.starProjection`. -/
theorem tensorToL2Equiv_starProjection (S : Submodule ℝ H) [S.HasOrthogonalProjection]
    (z : HilbertTensor ℝ (Ω →₂[P] ℝ) H) :
    tensorToL2Equiv P H (HilbertTensor.mapL (.id ℝ (Ω →₂[P] ℝ)) S.starProjection z) =
      S.starProjection.compLpL 2 P (tensorToL2Equiv P H z) :=
  tensorToL2Equiv_naturality P S.starProjection z

end SubspaceProjections

end Naturality

end Papers.arxiv_2604_12042
