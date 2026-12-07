module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Leproult, Maria Eulália Vares,
   "Critical oriented percolation enhanced along random supercritical horizontal lines",
   arXiv:2610.18312, https://arxiv.org/abs/2610.18312. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18312.BasicLemmas
public import PaperLib.Probability.Ergodic.LiggettSubadditive

/-!
# Edge Increment Array, Subadditivity, and Existence of Edge Speeds

Existence and characterization of the asymptotic right and left edge speeds of layered oriented
site percolation in a random horizontal-line environment, formalized in Lean with standard axioms:

1. **Edge increment array and expected right edge**:
   - Real-valued increment array `edgeIncrementArray` representing
     $X_{m, n} = \max \zeta_{m, n}(H_m^{r_m}) - r_m$ for $m \le n$ (and $0$ for $n < m$), with
     origin-row identification $X_{0, n} = r_n$, cone upper bound $X_{m, n} \le n - m$, and
     `heightFiltration`-adapted measurability;
   - Annealed expected right edge `expectedRightEdge` ($a_n = \mathbb{E}[r_n]$) with initial value
     $a_0 = 0$ and deterministic upper bound $a_n \le n$.
2. **Block independence and Liggett subadditive structure**:
   - Independence of each future increment $X_{m, n}$ from $\mathcal{F}_m$, mutual independence of
     diagonal blocks $(X_{jk, (j + 1)k})_{j \in \mathbb{N}}$ for $k \ge 1$, row distributional
     stationarity, almost-sure subadditivity $r_n \le r_m + X_{m, n}$, and verification of
     `ProbabilityTheory.IsLiggettSubadditiveArray`.
3. **Asymptotic edge speeds and reflection duality**:
   - Extended-real edge speed `edgeSpeedEReal` ($\alpha(\delta) \in [-\infty, 1]$) and real
     projection `edgeSpeed`, Fekete infimum and expectation-limit formulas, almost-sure convergence
     of $r_n / n \to \alpha(\delta)$ and $\ell_n / n \to -\alpha(\delta)$ in both `EReal` and
     (when $\alpha(\delta) \ne -\infty$) `ℝ` (plus $L^1$), together with critical-bad-line
     specializations (`critEdgeSpeedEReal`, `critEdgeSpeed`, `critExpectedRightEdge`).

## Main declarations

- `Papers.arxiv_2610_18312.edgeIncrementArray`,
  `Papers.arxiv_2610_18312.edgeIncrementArray_zero_left`,
  `Papers.arxiv_2610_18312.edgeIncrementArray_le`,
  `Papers.arxiv_2610_18312.expectedRightEdge`,
  `Papers.arxiv_2610_18312.expectedRightEdge_zero`,
  `Papers.arxiv_2610_18312.expectedRightEdge_le`.
- `Papers.arxiv_2610_18312.indep_heightFiltration_edgeIncrementArray`,
  `Papers.arxiv_2610_18312.iIndepFun_blocks_edgeIncrementArray`,
  `Papers.arxiv_2610_18312.isLiggettSubadditiveArray_edgeIncrementArray`.
- `Papers.arxiv_2610_18312.edgeSpeedEReal`, `Papers.arxiv_2610_18312.edgeSpeed`,
  `Papers.arxiv_2610_18312.edgeSpeedEReal_ne_top`,
  `Papers.arxiv_2610_18312.edgeSpeedEReal_le_one`,
  `Papers.arxiv_2610_18312.edgeSpeedEReal_eq_iInf`,
  `Papers.arxiv_2610_18312.tendsto_expectedRightEdge_div_edgeSpeedEReal`,
  `Papers.arxiv_2610_18312.ae_tendsto_rightEdgeEReal_div`,
  `Papers.arxiv_2610_18312.ae_tendsto_rightEdgeInt_div_ereal`,
  `Papers.arxiv_2610_18312.ae_tendsto_leftEdgeEReal_div`,
  `Papers.arxiv_2610_18312.ae_tendsto_leftEdgeInt_div_ereal`,
  `Papers.arxiv_2610_18312.coe_edgeSpeed_eq`,
  `Papers.arxiv_2610_18312.edgeSpeed_le_one`,
  `Papers.arxiv_2610_18312.edgeSpeed_eq_ciInf`,
  `Papers.arxiv_2610_18312.tendsto_expectedRightEdge_div`,
  `Papers.arxiv_2610_18312.ae_tendsto_rightEdgeInt_div`,
  `Papers.arxiv_2610_18312.ae_tendsto_leftEdgeInt_div`,
  `Papers.arxiv_2610_18312.critEdgeSpeedEReal`,
  `Papers.arxiv_2610_18312.critEdgeSpeed`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.18312`):
- Section 2 (lines 256–261): `expectedRightEdge`, `expectedRightEdge_zero`,
  `expectedRightEdge_le`.
- Equation (5) (lines 281–296): `edgeIncrementArray`, `edgeIncrementArray_zero_left`,
  `edgeIncrementArray_le`, `ae_edgeIncrementArray_subadditive`.
- Proposition 2.1 (lines 262–325): `iIndepFun_blocks_edgeIncrementArray`,
  `isLiggettSubadditiveArray_edgeIncrementArray`, `edgeSpeedEReal`, `edgeSpeed`,
  `edgeSpeedEReal_ne_top`, `edgeSpeedEReal_le_one`, `edgeSpeedEReal_eq_iInf`,
  `tendsto_expectedRightEdge_div_edgeSpeedEReal`, `ae_tendsto_rightEdgeEReal_div`,
  `ae_tendsto_rightEdgeInt_div_ereal`, `ae_tendsto_leftEdgeEReal_div`,
  `ae_tendsto_leftEdgeInt_div_ereal`, `coe_edgeSpeed_eq`, `edgeSpeed_le_one`, `edgeSpeed_eq_ciInf`,
  `tendsto_expectedRightEdge_div`, `ae_tendsto_rightEdgeInt_div`, `ae_tendsto_leftEdgeInt_div`,
  `critEdgeSpeedEReal`, `critEdgeSpeed`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_18312

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology unitInterval

/-! ### Section 1: Edge Increment Array and Expected Right Edge -/

section EdgeIncrementAndExpectation

/-- Real-valued edge-increment array $X_{m, n}(\omega) := \max \zeta_{m, n}(H_m^{r_m}) - r_m$ for
$m \le n$ (and $0$ for $n < m$) on `CouplingSpace`. -/
noncomputable def edgeIncrementArray (pG pB : unitInterval) (m n : ℕ) (ω : CouplingSpace) : ℝ :=
  if m ≤ n then
    (maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m n
        (rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) m) : ℝ) -
      (rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) m : ℝ)
  else 0

/-- Definitional expansion of `edgeIncrementArray`. -/
theorem edgeIncrementArray_def (pG pB : unitInterval) (m n : ℕ) (ω : CouplingSpace) :
    edgeIncrementArray pG pB m n ω =
      if m ≤ n then
        (maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m n
            (rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) m) : ℝ) -
          (rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) m : ℝ)
      else 0 := by rfl

/-- Evaluation of `edgeIncrementArray` for $m \le n$. -/
theorem edgeIncrementArray_of_le (pG pB : unitInterval) {m n : ℕ} (hmn : m ≤ n)
    (ω : CouplingSpace) :
    edgeIncrementArray pG pB m n ω =
      (maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m n
          (rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) m) : ℝ) -
        (rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) m : ℝ) := by
  simp only [edgeIncrementArray_def, hmn, ↓reduceIte]

/-- Below the diagonal ($n < m$), `edgeIncrementArray pG pB m n ω = 0`. -/
@[simp]
theorem edgeIncrementArray_of_gt (pG pB : unitInterval) {m n : ℕ} (hnm : n < m)
    (ω : CouplingSpace) :
    edgeIncrementArray pG pB m n ω = 0 := by
  have hnot : ¬ m ≤ n := not_le_of_gt hnm
  simp only [edgeIncrementArray_def, hnot, ↓reduceIte]

/-- On the diagonal ($m = n$), `edgeIncrementArray pG pB m m ω = 0`. -/
@[simp, grind =]
theorem edgeIncrementArray_self (pG pB : unitInterval) (m : ℕ) (ω : CouplingSpace) :
    edgeIncrementArray pG pB m m ω = 0 := by
  rw [edgeIncrementArray_of_le pG pB le_rfl,
    maxReachInt_self_of_mem _ m (rightEdgeInt_mem_lineCoords _ m), sub_self]

/-- Origin-row identity $X_{0, n}(\omega) = r_n(\omega)$. -/
@[simp, grind =]
theorem edgeIncrementArray_zero_left (pG pB : unitInterval) (n : ℕ) (ω : CouplingSpace) :
    edgeIncrementArray pG pB 0 n ω =
      (rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) n : ℝ) := by
  rw [edgeIncrementArray_of_le pG pB (Nat.zero_le n), rightEdgeInt_zero, Int.cast_zero, sub_zero,
    ← rightEdgeInt_def]

/-- Shifted-index representation of `edgeIncrementArray pG pB m (m + j)` via
`rightEdgeShiftCoord`. -/
theorem edgeIncrementArray_add_eq (pG pB : unitInterval) (m j : ℕ) (ω : CouplingSpace) :
    edgeIncrementArray pG pB m (m + j) ω =
      ((maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m (m + j) (rightEdgeShiftCoord pG pB m ω).1 -
          (rightEdgeShiftCoord pG pB m ω).1 : ℤ) : ℝ) := by
  rw [edgeIncrementArray_of_le pG pB (Nat.le_add_right m j), Int.cast_sub]
  rfl

/-- Deterministic cone upper bound $X_{m, n}(\omega) \le n - m$ for $m \le n$. -/
theorem edgeIncrementArray_le (pG pB : unitInterval) {m n : ℕ} (hmn : m ≤ n)
    (ω : CouplingSpace) :
    edgeIncrementArray pG pB m n ω ≤ (n : ℝ) - (m : ℝ) := by
  rw [edgeIncrementArray_of_le pG pB hmn]
  have hle := maxReachInt_le (coupledConfig pG pB ω.1 ω.2.1) hmn
    (rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) m)
  have hsub : maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m n
      (rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) m) -
      rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) m ≤ (n : ℤ) - (m : ℤ) := by omega
  have hreal : ((maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m n
      (rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) m) -
      rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) m : ℤ) : ℝ) ≤
      (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) := by exact_mod_cast hsub
  simpa only [Int.cast_sub, Int.cast_natCast] using hreal

/-- Unit-step upper bound $X_{0, 1}(\omega) \le 1$. -/
theorem edgeIncrementArray_zero_one_le_one (pG pB : unitInterval) (ω : CouplingSpace) :
    edgeIncrementArray pG pB 0 1 ω ≤ 1 := by
  simpa using edgeIncrementArray_le pG pB (Nat.zero_le 1) ω

/-- Annealed expected right edge $a_n = \mathbb{E}[r_n]$ under `couplingMeasure δ`. -/
noncomputable def expectedRightEdge (pG pB δ : unitInterval) (n : ℕ) : ℝ :=
  ∫ ω, (rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) n : ℝ) ∂couplingMeasure δ

/-- Definitional expansion of `expectedRightEdge`. -/
theorem expectedRightEdge_def (pG pB δ : unitInterval) (n : ℕ) :
    expectedRightEdge pG pB δ n =
      ∫ ω, (rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) n : ℝ) ∂couplingMeasure δ := by rfl

/-- Initial value $a_0 = 0$ of `expectedRightEdge`. -/
@[simp, grind =]
theorem expectedRightEdge_zero (pG pB δ : unitInterval) :
    expectedRightEdge pG pB δ 0 = 0 := by
  simp [expectedRightEdge_def]

/-- Deterministic upper bound $a_n \le n$ on `expectedRightEdge` for all $n \in \mathbb{N}$. -/
theorem expectedRightEdge_le (pG pB δ : unitInterval) (n : ℕ) :
    expectedRightEdge pG pB δ n ≤ (n : ℝ) := by
  rw [expectedRightEdge_def]
  by_cases hint : Integrable
      (fun ω : CouplingSpace ↦ (rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) n : ℝ))
      (couplingMeasure δ)
  · calc
      (∫ ω, (rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) n : ℝ) ∂couplingMeasure δ)
        ≤ ∫ _ω, (n : ℝ) ∂couplingMeasure δ :=
          integral_mono hint (integrable_const (n : ℝ)) fun ω ↦ by
            exact_mod_cast rightEdgeInt_le (coupledConfig pG pB ω.1 ω.2.1) n
      _ = (n : ℝ) := by rw [integral_const, probReal_univ, one_smul]
  · rw [integral_undef hint]
    exact Nat.cast_nonneg n

/-- Integral of `edgeIncrementArray pG pB 0 n` equals `expectedRightEdge pG pB δ n`. -/
theorem integral_edgeIncrementArray_zero_left (pG pB δ : unitInterval) (n : ℕ) :
    (∫ ω, edgeIncrementArray pG pB 0 n ω ∂couplingMeasure δ) = expectedRightEdge pG pB δ n := by
  simp_rw [edgeIncrementArray_zero_left, expectedRightEdge_def]

/-- Fubini representation of `expectedRightEdge` as the environment expectation of the quenched
expected right edge when $0 < p_B \le p_G$. -/
theorem expectedRightEdge_eq_integral_quenched {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (δ : unitInterval) (n : ℕ) :
    expectedRightEdge pG pB δ n =
      ∫ ξ, (∫ η, (rightEdgeInt η n : ℝ) ∂quenchedMeasure pG pB ξ) ∂envMeasure δ :=
  integral_rightEdgeInt_couplingMeasure_eq_integral_quenched hpB hle δ n

end EdgeIncrementAndExpectation

/-! ### Section 2: Adapted Measurability, Block Independence, and Liggett Subadditivity -/

section SubadditiveStructure

/-- Every increment `edgeIncrementArray pG pB m n` is measurable with respect to
`heightFiltration n`. -/
theorem measurable_edgeIncrementArray_heightFiltration (pG pB : unitInterval) (m n : ℕ) :
    Measurable[heightFiltration n] (edgeIncrementArray pG pB m n) := by
  by_cases hmn : m ≤ n
  · have hB_n : Measurable[heightFiltration n] (rightEdgeShiftCoord pG pB m) :=
      (measurable_rightEdgeShiftCoord pG pB m).mono (heightFiltration_mono hmn) le_rfl
    let Zint : CouplingSpace → ℤ := fun ω ↦
      maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m n (rightEdgeShiftCoord pG pB m ω).1 -
        (rightEdgeShiftCoord pG pB m ω).1
    have hZint_meas : Measurable[heightFiltration n] Zint := by
      intro s _
      have hs : Zint ⁻¹' s = ⋃ y ∈ s, {ω | Zint ω = y} := by ext ω; simp
      rw [hs]
      refine @MeasurableSet.biUnion _ _ (heightFiltration n) _ _ (Set.to_countable s) fun y _ ↦ ?_
      have hy : {ω : CouplingSpace | Zint ω = y} =
          ⋃ b₀ : {b : ℤ // b ∈ lineCoords m},
            {ω | rightEdgeShiftCoord pG pB m ω = b₀} ∩
              {ω | maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m n b₀.1 - b₀.1 = y} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Zint]
        exact ⟨fun h ↦ ⟨rightEdgeShiftCoord pG pB m ω, rfl, h⟩,
          fun ⟨b₀, hb₀, h⟩ ↦ by simpa [hb₀] using h⟩
      rw [hy]
      refine @MeasurableSet.iUnion _ _ (heightFiltration n) _ _ fun b₀ ↦
        @MeasurableSet.inter _ (heightFiltration n) _ _
          (hB_n (measurableSet_singleton b₀)) ?_
      exact ((measurable_of_countable (fun x : ℤ ↦ x - b₀.1)).comp
        (measurable_maxReachInt_heightFiltration pG pB m n b₀.1)) (measurableSet_singleton y)
    have heq : edgeIncrementArray pG pB m n = (fun x : ℤ ↦ (x : ℝ)) ∘ Zint := by
      ext ω
      simp only [Function.comp_apply, Zint, edgeIncrementArray_of_le pG pB hmn, Int.cast_sub]
      rfl
    rw [heq]
    exact (measurable_of_countable (Int.cast : ℤ → ℝ)).comp hZint_meas
  · have hgt : n < m := lt_of_not_ge hmn
    have heq : edgeIncrementArray pG pB m n = fun _ ↦ 0 := by ext ω; simp [hgt]
    rw [heq]
    exact @measurable_const _ _ _ (heightFiltration n) _

/-- Ambient measurability of `edgeIncrementArray pG pB m n` on `CouplingSpace`. -/
theorem measurable_edgeIncrementArray (pG pB : unitInterval) (m n : ℕ) :
    Measurable (edgeIncrementArray pG pB m n) :=
  (measurable_edgeIncrementArray_heightFiltration pG pB m n).mono (heightFiltration_le n) le_rfl

/-- Integrability of the positive part $\max(X_{0, 1}, 0)$ under `couplingMeasure δ`. -/
theorem integrable_posPart_edgeIncrementArray_zero_one (pG pB δ : unitInterval) :
    Integrable (fun ω ↦ max (edgeIncrementArray pG pB 0 1 ω) 0) (couplingMeasure δ) := by
  refine Integrable.of_bound
    ((measurable_edgeIncrementArray pG pB 0 1).max measurable_const).aestronglyMeasurable
    1 (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (edgeIncrementArray_zero_one_le_one pG pB ω) zero_le_one

/-- Annealed integrability of `edgeIncrementArray pG pB 0 n` for $0 < p_B \le p_G$. -/
theorem integrable_edgeIncrementArray_zero_left {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (δ : unitInterval) (n : ℕ) :
    Integrable (edgeIncrementArray pG pB 0 n) (couplingMeasure δ) := by
  have heq : edgeIncrementArray pG pB 0 n =
      fun ω ↦ (rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) n : ℝ) := by
    ext ω; exact edgeIncrementArray_zero_left pG pB n ω
  rw [heq]
  exact integrable_rightEdgeInt_couplingMeasure hpB hle δ n

/-- Independence of `heightFiltration m` and `edgeIncrementArray pG pB m n` under
`couplingMeasure δ`. -/
theorem indep_heightFiltration_edgeIncrementArray (pG pB δ : unitInterval) (m n : ℕ) :
    Indep (heightFiltration m)
      (MeasurableSpace.comap (edgeIncrementArray pG pB m n) inferInstance)
      (couplingMeasure δ) := by
  by_cases hmn : m ≤ n
  · have hind := indep_heightFiltration_edgeIncrement pG pB δ m
      (measurable_rightEdgeShiftCoord pG pB m)
    let φ : (ℕ → ℤ) → ℝ := fun u ↦ (u (n - m) : ℝ)
    have hφ : Measurable φ :=
      (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (measurable_pi_apply (n - m))
    have hcomp : edgeIncrementArray pG pB m n =
        φ ∘ fun ω (j : ℕ) ↦
          maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m (m + j)
            (rightEdgeShiftCoord pG pB m ω).1 - (rightEdgeShiftCoord pG pB m ω).1 := by
      ext ω
      have hn : m + (n - m) = n := Nat.add_sub_of_le hmn
      simpa only [Function.comp_apply, φ, hn] using
        edgeIncrementArray_add_eq pG pB m (n - m) ω
    refine indep_of_indep_of_le_right hind ?_
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hφ.comap_le
  · have hgt : n < m := lt_of_not_ge hmn
    rw [Indep_iff]
    intro s t _ ⟨E, _, ht⟩
    have heq : edgeIncrementArray pG pB m n = fun _ ↦ (0 : ℝ) := by ext ω; simp [hgt]
    rw [heq] at ht
    subst ht
    by_cases h0 : (0 : ℝ) ∈ E
    · have huniv : (fun _ : CouplingSpace ↦ (0 : ℝ)) ⁻¹' E = Set.univ := by ext ω; simp [h0]
      rw [huniv, Set.inter_univ, measure_univ, mul_one]
    · have hempty : (fun _ : CouplingSpace ↦ (0 : ℝ)) ⁻¹' E = ∅ := by ext ω; simp [h0]
      rw [hempty, Set.inter_empty, measure_empty, mul_zero]

/-- Mutual independence of the diagonal increment blocks
$(X_{jk, (j + 1)k})_{j \in \mathbb{N}}$ under `couplingMeasure δ` for every $k \ge 1$. -/
theorem iIndepFun_blocks_edgeIncrementArray (pG pB δ : unitInterval) {k : ℕ} (hk : 1 ≤ k) :
    iIndepFun (fun j ω ↦ edgeIncrementArray pG pB (j * k) ((j + 1) * k) ω)
      (couplingMeasure δ) := by
  classical
  let _ := hk
  let Z : ℕ → CouplingSpace → ℝ := fun j ω ↦ edgeIncrementArray pG pB (j * k) ((j + 1) * k) ω
  change iIndepFun Z (couplingMeasure δ)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S E hE
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S haS ih =>
    have hpast : MeasurableSet[heightFiltration (a * k)] (⋂ j ∈ S, Z j ⁻¹' E j) := by
      refine @MeasurableSet.biInter _ _ (heightFiltration (a * k)) _ _ (Set.to_countable _)
        fun j hj ↦ ?_
      have hjk_le : (j + 1) * k ≤ a * k := Nat.mul_le_mul_right k (haS j hj)
      have hZj : Measurable[heightFiltration (a * k)] (Z j) :=
        (measurable_edgeIncrementArray_heightFiltration pG pB (j * k) ((j + 1) * k)).mono
          (heightFiltration_mono hjk_le) le_rfl
      exact hZj (hE j (Finset.mem_insert_of_mem hj))
    have hpres : MeasurableSet[MeasurableSpace.comap (Z a) inferInstance] (Z a ⁻¹' E a) :=
      ⟨E a, hE a (Finset.mem_insert_self a S), rfl⟩
    have hind := (indep_heightFiltration_edgeIncrementArray pG pB δ (a * k) ((a + 1) * k)).symm
    rw [Finset.set_biInter_insert, Finset.prod_insert (fun h ↦ lt_irrefl a (haS a h)),
      ((Indep_iff _ _ _).mp hind) _ _ hpres hpast,
      ih (fun j hj ↦ hE j (Finset.mem_insert_of_mem hj))]

/-- Full row distributional stationarity of `edgeIncrementArray`: for every $m \in \mathbb{N}$,
$(X_{m, m + j})_{j \in \mathbb{N}}$ has the same pushforward law under `couplingMeasure δ` as
$(X_{0, j})_{j \in \mathbb{N}}$. -/
theorem map_edgeIncrementArray_row_eq_zero (pG pB δ : unitInterval) (m : ℕ) :
    (couplingMeasure δ).map (fun ω (j : ℕ) ↦ edgeIncrementArray pG pB m (m + j) ω) =
      (couplingMeasure δ).map (fun ω (j : ℕ) ↦ edgeIncrementArray pG pB 0 j ω) := by
  let Ψ : (ℕ → ℤ) → (ℕ → ℝ) := fun u j ↦ (u j : ℝ)
  have hΨ : Measurable Ψ :=
    Measurable.of_eval fun j ↦
      (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (measurable_pi_apply j)
  have hm_inc := measurable_edgeIncrement_of_measurable pG pB m
    (measurable_rightEdgeShiftCoord pG pB m)
  have hm_r : Measurable (fun ω : CouplingSpace ↦ fun j : ℕ ↦
      rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) j) :=
    Measurable.of_eval fun j ↦
      (measurable_rightEdgeInt j).comp (measurable_coupledConfig_coupling pG pB)
  have hlaw := congrArg (fun μ : Measure (ℕ → ℤ) ↦ μ.map Ψ)
    (map_edgeIncrement_eq_map_rightEdgeInt pG pB δ m (measurable_rightEdgeShiftCoord pG pB m))
  rw [Measure.map_map hΨ hm_inc, Measure.map_map hΨ hm_r] at hlaw
  have h1 : (Ψ ∘ fun ω (j : ℕ) ↦
      maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m (m + j)
        (rightEdgeShiftCoord pG pB m ω).1 - (rightEdgeShiftCoord pG pB m ω).1) =
      fun ω (j : ℕ) ↦ edgeIncrementArray pG pB m (m + j) ω := by
    ext ω j
    exact (edgeIncrementArray_add_eq pG pB m j ω).symm
  have h2 : (Ψ ∘ fun ω (j : ℕ) ↦ rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) j) =
      fun ω (j : ℕ) ↦ edgeIncrementArray pG pB 0 j ω := by
    ext ω j
    exact (edgeIncrementArray_zero_left pG pB j ω).symm
  rwa [h1, h2] at hlaw

/-- Positive-step row distributional stationarity of `edgeIncrementArray` matching Liggett's row
condition. -/
theorem map_edgeIncrementArray_succ_row_eq (pG pB δ : unitInterval) (m : ℕ) :
    (couplingMeasure δ).map (fun ω (k : ℕ) ↦ edgeIncrementArray pG pB m (m + (k + 1)) ω) =
      (couplingMeasure δ).map (fun ω (k : ℕ) ↦ edgeIncrementArray pG pB 0 (k + 1) ω) := by
  let S : (ℕ → ℝ) → (ℕ → ℝ) := fun u k ↦ u (k + 1)
  have hS : Measurable S := Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1)
  have hm1 : Measurable (fun ω (j : ℕ) ↦ edgeIncrementArray pG pB m (m + j) ω) :=
    Measurable.of_eval fun j ↦ measurable_edgeIncrementArray pG pB m (m + j)
  have hm0 : Measurable (fun ω (j : ℕ) ↦ edgeIncrementArray pG pB 0 j ω) :=
    Measurable.of_eval fun j ↦ measurable_edgeIncrementArray pG pB 0 j
  have h := congrArg (fun μ : Measure (ℕ → ℝ) ↦ μ.map S)
    (map_edgeIncrementArray_row_eq_zero pG pB δ m)
  rw [Measure.map_map hS hm1, Measure.map_map hS hm0] at h
  exact h

/-- Origin-anchored almost-sure subadditivity $X_{0, n} \le X_{0, m} + X_{m, n}$ under
`couplingMeasure δ` when $0 < p_B \le p_G$ and $m \le n$. -/
theorem ae_edgeIncrementArray_subadditive {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (δ : unitInterval) {m n : ℕ} (hmn : m ≤ n) :
    ∀ᵐ ω ∂couplingMeasure δ,
      edgeIncrementArray pG pB 0 n ω ≤
        edgeIncrementArray pG pB 0 m ω + edgeIncrementArray pG pB m n ω := by
  filter_upwards [ae_reachSet_nonempty_couplingMeasure hpB hle δ (Nat.zero_le n)
    (halfLineLe_subset_lineCoords 0 0) (infinite_halfLineLe 0 0) (not_bddBelow_halfLineLe 0 0)]
    with ω hne
  rw [edgeIncrementArray_zero_left, edgeIncrementArray_zero_left,
    edgeIncrementArray_of_le pG pB hmn]
  have hle_int := rightEdgeInt_le_maxReachInt_of_nonempty (m := m) hmn hne
  have hle_real : (rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) n : ℝ) ≤
      (maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m n
        (rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) m) : ℝ) := by exact_mod_cast hle_int
  linarith

/-- Whenever $0 < p_B \le p_G$, `edgeIncrementArray pG pB` satisfies
`IsLiggettSubadditiveArray` under `couplingMeasure δ`. -/
theorem isLiggettSubadditiveArray_edgeIncrementArray {pG pB : unitInterval}
    (hpB : 0 < (pB : ℝ)) (hle : pB ≤ pG) (δ : unitInterval) :
    IsLiggettSubadditiveArray (edgeIncrementArray pG pB) (couplingMeasure δ) :=
  IsLiggettSubadditiveArray.of_iIndepFun_blocks
    (fun {m n} _ ↦ measurable_edgeIncrementArray pG pB m n)
    (integrable_posPart_edgeIncrementArray_zero_one pG pB δ)
    (fun {_m _n} _ hmn ↦ ae_edgeIncrementArray_subadditive hpB hle δ hmn.le)
    (map_edgeIncrementArray_succ_row_eq pG pB δ)
    (fun _k hk ↦ iIndepFun_blocks_edgeIncrementArray pG pB δ hk)

end SubadditiveStructure

/-! ### Section 3: Asymptotic Edge Speeds and Reflection Convergence -/

section EdgeSpeeds

/-- Extended-real asymptotic edge speed $\alpha(\delta) \in [-\infty, 1]$, defined as the Liggett
asymptotic time constant of `edgeIncrementArray pG pB` under `couplingMeasure δ`. -/
noncomputable def edgeSpeedEReal (pG pB δ : unitInterval) : EReal :=
  liggettTimeConstant (edgeIncrementArray pG pB) (couplingMeasure δ)

/-- Definitional expansion of `edgeSpeedEReal`. -/
theorem edgeSpeedEReal_def (pG pB δ : unitInterval) :
    edgeSpeedEReal pG pB δ =
      liggettTimeConstant (edgeIncrementArray pG pB) (couplingMeasure δ) := by rfl

/-- Real-valued asymptotic edge speed `(edgeSpeedEReal pG pB δ).toReal`. -/
noncomputable def edgeSpeed (pG pB δ : unitInterval) : ℝ :=
  (edgeSpeedEReal pG pB δ).toReal

/-- Definitional expansion of `edgeSpeed`. -/
theorem edgeSpeed_def (pG pB δ : unitInterval) :
    edgeSpeed pG pB δ = (edgeSpeedEReal pG pB δ).toReal := by rfl

/-- `edgeSpeed` coincides with `liggettRealConstant` of `edgeIncrementArray`. -/
theorem edgeSpeed_eq_liggettRealConstant (pG pB δ : unitInterval) :
    edgeSpeed pG pB δ =
      liggettRealConstant (edgeIncrementArray pG pB) (couplingMeasure δ) := by
  rw [edgeSpeed_def, edgeSpeedEReal_def, liggettRealConstant_def]

/-- `edgeSpeedEReal pG pB δ` never equals `⊤`. -/
theorem edgeSpeedEReal_ne_top (pG pB δ : unitInterval) :
    edgeSpeedEReal pG pB δ ≠ ⊤ := by
  rw [edgeSpeedEReal_def]
  exact liggettTimeConstant_ne_top _ _

/-- Upper bound $\alpha(\delta) \le 1$ on `edgeSpeedEReal`. -/
theorem edgeSpeedEReal_le_one (pG pB δ : unitInterval) :
    edgeSpeedEReal pG pB δ ≤ 1 := by
  rw [edgeSpeedEReal_def]
  refine (liggettTimeConstant_le_integral_posPart_one _ _).trans ?_
  have hint_le : (∫ ω, max (edgeIncrementArray pG pB 0 1 ω) 0 ∂couplingMeasure δ) ≤ 1 := by
    calc
      (∫ ω, max (edgeIncrementArray pG pB 0 1 ω) 0 ∂couplingMeasure δ)
        ≤ ∫ _ω, (1 : ℝ) ∂couplingMeasure δ :=
          integral_mono (integrable_posPart_edgeIncrementArray_zero_one pG pB δ)
            (integrable_const 1) fun ω ↦
              max_le (edgeIncrementArray_zero_one_le_one pG pB ω) zero_le_one
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  exact EReal.coe_one ▸ EReal.coe_le_coe_iff.mpr hint_le

/-- Infimum representation $\alpha(\delta) = \inf_{n \ge 1} a_n / n$ in `EReal` indexed by
`n : ℕ` (`n + 1`). -/
theorem edgeSpeedEReal_eq_iInf_nat {pG pB : unitInterval} (hpB : 0 < (pB : ℝ)) (hle : pB ≤ pG)
    (δ : unitInterval) :
    edgeSpeedEReal pG pB δ =
      ⨅ n : ℕ, ((expectedRightEdge pG pB δ (n + 1) / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal) := by
  have h := isLiggettSubadditiveArray_edgeIncrementArray hpB hle δ
  rw [edgeSpeedEReal_def,
    PaperLib.ProbabilityTheory.IsLiggettSubadditiveArray.liggettTimeConstant_eq_iInf_integral_div h
      (fun n ↦ integrable_edgeIncrementArray_zero_left hpB hle δ (n + 1))]
  simp only [integral_edgeIncrementArray_zero_left]

/-- Infimum representation $\alpha(\delta) = \inf_{n \ge 1} a_n / n$ in `EReal` indexed by
`{n : ℕ // 1 ≤ n}`. -/
theorem edgeSpeedEReal_eq_iInf {pG pB : unitInterval} (hpB : 0 < (pB : ℝ)) (hle : pB ≤ pG)
    (δ : unitInterval) :
    edgeSpeedEReal pG pB δ =
      ⨅ n : {n : ℕ // 1 ≤ n}, ((expectedRightEdge pG pB δ n.1 / (n.1 : ℝ) : ℝ) : EReal) := by
  rw [edgeSpeedEReal_eq_iInf_nat hpB hle δ]
  let e : ℕ ≃ {n : ℕ // 1 ≤ n} :=
    { toFun := fun m ↦ ⟨m + 1, by omega⟩
      invFun := fun n ↦ n.1 - 1
      left_inv := fun m ↦ by simp
      right_inv := fun ⟨n, hn⟩ ↦ Subtype.ext (Nat.sub_add_cancel hn) }
  exact Equiv.iInf_congr (α := EReal) e fun _ ↦ rfl

/-- Fekete expectation limit $a_n / n \to \alpha(\delta)$ in `EReal` as $n \to \infty$ when
$0 < p_B \le p_G$. -/
theorem tendsto_expectedRightEdge_div_edgeSpeedEReal {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (δ : unitInterval) :
    Tendsto (fun n : ℕ ↦ ((expectedRightEdge pG pB δ n / (n : ℝ) : ℝ) : EReal)) atTop
      (𝓝 (edgeSpeedEReal pG pB δ)) := by
  rw [edgeSpeedEReal_def]
  have ht :=
    PaperLib.ProbabilityTheory.IsLiggettSubadditiveArray.tendsto_integral_div_liggettTimeConstant
      (isLiggettSubadditiveArray_edgeIncrementArray hpB hle δ)
      (fun {_n} _ ↦ integrable_edgeIncrementArray_zero_left hpB hle δ _)
  simpa only [integral_edgeIncrementArray_zero_left] using ht

/-- Almost-sure convergence in `EReal` of the normalized integer right edge
$(r_n / n : \mathrm{EReal}) \to \alpha(\delta)$ under `couplingMeasure δ` when
$0 < p_B \le p_G$. -/
theorem ae_tendsto_rightEdgeInt_div_ereal {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (δ : unitInterval) :
    ∀ᵐ ω ∂couplingMeasure δ,
      Tendsto
        (fun n : ℕ ↦
          (((rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) n : ℝ) / (n : ℝ) : ℝ) : EReal))
        atTop (𝓝 (edgeSpeedEReal pG pB δ)) := by
  rw [edgeSpeedEReal_def]
  filter_upwards [
    (isLiggettSubadditiveArray_edgeIncrementArray hpB hle δ).ae_tendsto_div_liggettTimeConstant]
    with ω hω
  simpa only [edgeIncrementArray_zero_left] using hω

/-- Almost-sure convergence in `EReal` of the normalized extended-real right edge
$r_n / n \to \alpha(\delta)$ under `couplingMeasure δ` when $0 < p_B \le p_G$. -/
theorem ae_tendsto_rightEdgeEReal_div {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (δ : unitInterval) :
    ∀ᵐ ω ∂couplingMeasure δ,
      Tendsto
        (fun n : ℕ ↦ rightEdgeEReal (coupledConfig pG pB ω.1 ω.2.1) n / (n : EReal))
        atTop (𝓝 (edgeSpeedEReal pG pB δ)) := by
  filter_upwards [ae_tendsto_rightEdgeInt_div_ereal hpB hle δ,
    ae_all_iff.mpr (ae_rightEdgeEReal_eq_coe_rightEdgeInt_couplingMeasure hpB hle δ)]
    with ω hlim heq
  refine hlim.congr fun n ↦ ?_
  rw [heq n, ← EReal.coe_natCast, EReal.coe_div]

private lemma measurable_ereal_div_natCast (n : ℕ) :
    Measurable (fun x : EReal ↦ x / (n : EReal)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [Nat.cast_zero, EReal.div_zero]
    exact measurable_const
  · have hcont : Continuous (fun x : EReal ↦ x * (((n : ℝ)⁻¹ : ℝ) : EReal)) := by
      refine continuous_iff_continuousAt.mpr fun x ↦ ?_
      have hinv_ne_zero : (((n : ℝ)⁻¹ : ℝ) : EReal) ≠ 0 := by
        rw [ne_eq, EReal.coe_eq_zero, inv_eq_zero, Nat.cast_eq_zero]
        exact hn0
      have hmul : ContinuousAt (fun p : EReal × EReal ↦ p.1 * p.2)
          (x, (((n : ℝ)⁻¹ : ℝ) : EReal)) :=
        EReal.continuousAt_mul (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
          (.inr hinv_ne_zero) (.inr hinv_ne_zero)
      exact hmul.comp (f := fun y : EReal ↦ (y, (((n : ℝ)⁻¹ : ℝ) : EReal)))
        (continuousAt_id.prodMk continuousAt_const)
    have heq : (fun x : EReal ↦ x / (n : EReal)) =
        fun x ↦ x * (((n : ℝ)⁻¹ : ℝ) : EReal) := by
      ext x
      rw [div_eq_mul_inv, ← EReal.coe_natCast, ← EReal.coe_inv]
    rw [heq]
    exact hcont.measurable

private lemma measurableSet_tendsto_ereal_div (c : EReal) :
    MeasurableSet {u : ℕ → EReal | Tendsto (fun n : ℕ ↦ u n / (n : EReal)) atTop (𝓝 c)} := by
  have hfn : ∀ n : ℕ, Measurable (fun u : ℕ → EReal ↦ u n / (n : EReal)) :=
    fun n ↦ (measurable_ereal_div_natCast n).comp (measurable_pi_apply n)
  have hinf : Measurable (fun u : ℕ → EReal ↦ liminf (fun n : ℕ ↦ u n / (n : EReal)) atTop) :=
    Measurable.liminf hfn
  have hsup : Measurable (fun u : ℕ → EReal ↦ limsup (fun n : ℕ ↦ u n / (n : EReal)) atTop) :=
    Measurable.limsup hfn
  have heq : {u : ℕ → EReal | Tendsto (fun n : ℕ ↦ u n / (n : EReal)) atTop (𝓝 c)} =
      {u | liminf (fun n : ℕ ↦ u n / (n : EReal)) atTop = c} ∩
        {u | limsup (fun n : ℕ ↦ u n / (n : EReal)) atTop = c} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun ht ↦ ⟨ht.liminf_eq, ht.limsup_eq⟩,
      fun ⟨hi, hs⟩ ↦ tendsto_of_liminf_eq_limsup hi hs⟩
  rw [heq]
  exact ((measurableSet_singleton c).preimage hinf).inter
    ((measurableSet_singleton c).preimage hsup)

private lemma measurableSet_tendsto_int_div_ereal (c : EReal) :
    MeasurableSet
      {u : ℕ → ℤ | Tendsto (fun n : ℕ ↦ (((u n : ℝ) / (n : ℝ) : ℝ) : EReal)) atTop (𝓝 c)} := by
  have hfn : ∀ n : ℕ, Measurable (fun u : ℕ → ℤ ↦ (((u n : ℝ) / (n : ℝ) : ℝ) : EReal)) :=
    fun n ↦ (measurable_of_countable (fun x : ℤ ↦ (((x : ℝ) / (n : ℝ) : ℝ) : EReal))).comp
      (measurable_pi_apply n)
  have hinf : Measurable
      (fun u : ℕ → ℤ ↦ liminf (fun n : ℕ ↦ (((u n : ℝ) / (n : ℝ) : ℝ) : EReal)) atTop) :=
    Measurable.liminf hfn
  have hsup : Measurable
      (fun u : ℕ → ℤ ↦ limsup (fun n : ℕ ↦ (((u n : ℝ) / (n : ℝ) : ℝ) : EReal)) atTop) :=
    Measurable.limsup hfn
  have heq :
      {u : ℕ → ℤ | Tendsto (fun n : ℕ ↦ (((u n : ℝ) / (n : ℝ) : ℝ) : EReal)) atTop (𝓝 c)} =
        {u | liminf (fun n : ℕ ↦ (((u n : ℝ) / (n : ℝ) : ℝ) : EReal)) atTop = c} ∩
          {u | limsup (fun n : ℕ ↦ (((u n : ℝ) / (n : ℝ) : ℝ) : EReal)) atTop = c} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun ht ↦ ⟨ht.liminf_eq, ht.limsup_eq⟩,
      fun ⟨hi, hs⟩ ↦ tendsto_of_liminf_eq_limsup hi hs⟩
  rw [heq]
  exact ((measurableSet_singleton c).preimage hinf).inter
    ((measurableSet_singleton c).preimage hsup)

private lemma ereal_neg_div (x y : EReal) : (-x) / y = -(x / y) := by
  change (-x) * y⁻¹ = -(x * y⁻¹)
  exact neg_mul x y⁻¹

/-- Almost-sure convergence in `EReal` of the normalized extended-real left edge
$\ell_n / n \to -\alpha(\delta)$ under `couplingMeasure δ` when $0 < p_B \le p_G$. -/
theorem ae_tendsto_leftEdgeEReal_div {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (δ : unitInterval) :
    ∀ᵐ ω ∂couplingMeasure δ,
      Tendsto
        (fun n : ℕ ↦ leftEdgeEReal (coupledConfig pG pB ω.1 ω.2.1) n / (n : EReal))
        atTop (𝓝 (-edgeSpeedEReal pG pB δ)) := by
  let S : Set (ℕ → EReal) :=
    {u | Tendsto (fun n : ℕ ↦ u n / (n : EReal)) atTop (𝓝 (-edgeSpeedEReal pG pB δ))}
  have hS : MeasurableSet S := measurableSet_tendsto_ereal_div (-edgeSpeedEReal pG pB δ)
  let L : CouplingSpace → (ℕ → EReal) :=
    fun ω n ↦ leftEdgeEReal (coupledConfig pG pB ω.1 ω.2.1) n
  let NR : CouplingSpace → (ℕ → EReal) :=
    fun ω n ↦ -rightEdgeEReal (coupledConfig pG pB ω.1 ω.2.1) n
  have hmL : Measurable L :=
    Measurable.of_eval fun n ↦
      (measurable_leftEdgeEReal n).comp (measurable_coupledConfig_coupling pG pB)
  have hmNR : Measurable NR :=
    Measurable.of_eval fun n ↦
      continuous_neg.measurable.comp
        ((measurable_rightEdgeEReal n).comp (measurable_coupledConfig_coupling pG pB))
  have hae_NR : ∀ᵐ ω ∂couplingMeasure δ, NR ω ∈ S := by
    filter_upwards [ae_tendsto_rightEdgeEReal_div hpB hle δ] with ω hω
    change Tendsto (fun n : ℕ ↦ (-rightEdgeEReal (coupledConfig pG pB ω.1 ω.2.1) n) / (n : EReal))
      atTop (𝓝 (-edgeSpeedEReal pG pB δ))
    simp_rw [ereal_neg_div]
    exact continuous_neg.continuousAt.tendsto.comp hω
  rw [ae_iff] at hae_NR ⊢
  change couplingMeasure δ (L ⁻¹' Sᶜ) = 0
  rw [← Measure.map_apply hmL hS.compl,
    map_leftEdgeEReal_couplingMeasure_eq_map_neg_rightEdgeEReal pG pB δ,
    Measure.map_apply hmNR hS.compl]
  exact hae_NR

/-- Almost-sure convergence in `EReal` of the normalized integer left edge
$(\ell_n / n : \mathrm{EReal}) \to -\alpha(\delta)$ under `couplingMeasure δ` when
$0 < p_B \le p_G$. -/
theorem ae_tendsto_leftEdgeInt_div_ereal {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (δ : unitInterval) :
    ∀ᵐ ω ∂couplingMeasure δ,
      Tendsto
        (fun n : ℕ ↦
          (((leftEdgeInt (coupledConfig pG pB ω.1 ω.2.1) n : ℝ) / (n : ℝ) : ℝ) : EReal))
        atTop (𝓝 (-edgeSpeedEReal pG pB δ)) := by
  let S : Set (ℕ → ℤ) :=
    {u | Tendsto (fun n : ℕ ↦ (((u n : ℝ) / (n : ℝ) : ℝ) : EReal))
      atTop (𝓝 (-edgeSpeedEReal pG pB δ))}
  have hS : MeasurableSet S := measurableSet_tendsto_int_div_ereal (-edgeSpeedEReal pG pB δ)
  let L : CouplingSpace → (ℕ → ℤ) :=
    fun ω n ↦ leftEdgeInt (coupledConfig pG pB ω.1 ω.2.1) n
  let NR : CouplingSpace → (ℕ → ℤ) :=
    fun ω n ↦ -rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) n
  have hmL : Measurable L :=
    Measurable.of_eval fun n ↦
      (measurable_leftEdgeInt n).comp (measurable_coupledConfig_coupling pG pB)
  have hmNR : Measurable NR :=
    Measurable.of_eval fun n ↦
      (measurable_of_countable (fun x : ℤ ↦ -x)).comp
        ((measurable_rightEdgeInt n).comp (measurable_coupledConfig_coupling pG pB))
  have hae_NR : ∀ᵐ ω ∂couplingMeasure δ, NR ω ∈ S := by
    filter_upwards [ae_tendsto_rightEdgeInt_div_ereal hpB hle δ] with ω hω
    change Tendsto
      (fun n : ℕ ↦
        ((((-rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) n : ℤ) : ℝ) / (n : ℝ) : ℝ) : EReal))
      atTop (𝓝 (-edgeSpeedEReal pG pB δ))
    have hneg_eq : (fun n : ℕ ↦
        ((((-rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) n : ℤ) : ℝ) / (n : ℝ) : ℝ) : EReal)) =
        fun n : ℕ ↦
          -((((rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) n : ℝ) / (n : ℝ) : ℝ) : EReal)) := by
      ext n
      rw [Int.cast_neg, neg_div, EReal.coe_neg]
    rw [hneg_eq]
    exact continuous_neg.continuousAt.tendsto.comp hω
  rw [ae_iff] at hae_NR ⊢
  change couplingMeasure δ (L ⁻¹' Sᶜ) = 0
  rw [← Measure.map_apply hmL hS.compl,
    map_leftEdgeInt_couplingMeasure_eq_map_neg_rightEdgeInt pG pB δ,
    Measure.map_apply hmNR hS.compl]
  exact hae_NR

/-! #### Real-Valued Upgrades when `edgeSpeedEReal ≠ ⊥` -/

/-- Coercion of `edgeSpeed pG pB δ` back to `EReal` equals `edgeSpeedEReal pG pB δ` whenever
`edgeSpeedEReal pG pB δ ≠ ⊥`. -/
theorem coe_edgeSpeed_eq {pG pB δ : unitInterval} (hbot : edgeSpeedEReal pG pB δ ≠ ⊥) :
    (edgeSpeed pG pB δ : EReal) = edgeSpeedEReal pG pB δ := by
  rw [edgeSpeed_def]
  exact EReal.coe_toReal (edgeSpeedEReal_ne_top pG pB δ) hbot

/-- Upper bound `edgeSpeed pG pB δ ≤ 1` in `ℝ`. -/
theorem edgeSpeed_le_one (pG pB δ : unitInterval) :
    edgeSpeed pG pB δ ≤ 1 := by
  rcases eq_or_ne (edgeSpeedEReal pG pB δ) ⊥ with hbot | hnbot
  · rw [edgeSpeed_def, hbot, EReal.toReal_bot]
    exact zero_le_one
  · rw [← EReal.coe_le_coe_iff, coe_edgeSpeed_eq hnbot, EReal.coe_one]
    exact edgeSpeedEReal_le_one pG pB δ

/-- Characterization of `edgeSpeedEReal pG pB δ ≠ ⊥` by lower-boundedness of $(a_{n + 1} / (n + 1))$
when $0 < p_B \le p_G$. -/
theorem edgeSpeedEReal_ne_bot_iff_bddBelow {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (δ : unitInterval) :
    edgeSpeedEReal pG pB δ ≠ ⊥ ↔
      BddBelow (Set.range fun n : ℕ ↦ expectedRightEdge pG pB δ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
  have h := isLiggettSubadditiveArray_edgeIncrementArray hpB hle δ
  rw [edgeSpeedEReal_def,
    PaperLib.ProbabilityTheory.IsLiggettSubadditiveArray.liggettTimeConstant_ne_bot_iff_bddBelow h
      (fun {_n} _ ↦ integrable_edgeIncrementArray_zero_left hpB hle δ _)]
  simp only [integral_edgeIncrementArray_zero_left]

/-- Real infimum representation of `edgeSpeed` indexed by `n : ℕ` (`n + 1`) when
`edgeSpeedEReal pG pB δ ≠ ⊥`. -/
theorem edgeSpeed_eq_ciInf_nat {pG pB : unitInterval} (hpB : 0 < (pB : ℝ)) (hle : pB ≤ pG)
    {δ : unitInterval} (hbot : edgeSpeedEReal pG pB δ ≠ ⊥) :
    edgeSpeed pG pB δ = ⨅ n : ℕ, expectedRightEdge pG pB δ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have h := isLiggettSubadditiveArray_edgeIncrementArray hpB hle δ
  rw [edgeSpeed_eq_liggettRealConstant,
    PaperLib.ProbabilityTheory.IsLiggettSubadditiveArray.liggettRealConstant_eq_ciInf h
      (fun {_n} _ ↦ integrable_edgeIncrementArray_zero_left hpB hle δ _) hbot]
  simp only [integral_edgeIncrementArray_zero_left]

/-- Real infimum representation $\alpha(\delta) = \inf_{n \ge 1} a_n / n$ indexed by
`{n : ℕ // 1 ≤ n}` when `edgeSpeedEReal pG pB δ ≠ ⊥`. -/
theorem edgeSpeed_eq_ciInf {pG pB : unitInterval} (hpB : 0 < (pB : ℝ)) (hle : pB ≤ pG)
    {δ : unitInterval} (hbot : edgeSpeedEReal pG pB δ ≠ ⊥) :
    edgeSpeed pG pB δ =
      ⨅ n : {n : ℕ // 1 ≤ n}, expectedRightEdge pG pB δ n.1 / (n.1 : ℝ) := by
  rw [edgeSpeed_eq_ciInf_nat hpB hle hbot]
  let e : ℕ ≃ {n : ℕ // 1 ≤ n} :=
    { toFun := fun m ↦ ⟨m + 1, by omega⟩
      invFun := fun n ↦ n.1 - 1
      left_inv := fun m ↦ by simp
      right_inv := fun ⟨n, hn⟩ ↦ Subtype.ext (Nat.sub_add_cancel hn) }
  exact Equiv.iInf_congr (α := ℝ) e fun _ ↦ rfl

/-- Real Fekete expectation limit $a_n / n \to \alpha(\delta)$ in `ℝ` when
`edgeSpeedEReal pG pB δ ≠ ⊥`. -/
theorem tendsto_expectedRightEdge_div {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) {δ : unitInterval} (hbot : edgeSpeedEReal pG pB δ ≠ ⊥) :
    Tendsto (fun n : ℕ ↦ expectedRightEdge pG pB δ n / (n : ℝ)) atTop
      (𝓝 (edgeSpeed pG pB δ)) := by
  have ht := tendsto_expectedRightEdge_div_edgeSpeedEReal hpB hle δ
  rwa [← coe_edgeSpeed_eq hbot, EReal.tendsto_coe] at ht

/-- Real almost-sure convergence $r_n / n \to \alpha(\delta)$ in `ℝ` under `couplingMeasure δ` when
$0 < p_B \le p_G$ and `edgeSpeedEReal pG pB δ ≠ ⊥`. -/
theorem ae_tendsto_rightEdgeInt_div {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) {δ : unitInterval} (hbot : edgeSpeedEReal pG pB δ ≠ ⊥) :
    ∀ᵐ ω ∂couplingMeasure δ,
      Tendsto (fun n : ℕ ↦ (rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) n : ℝ) / (n : ℝ))
        atTop (𝓝 (edgeSpeed pG pB δ)) := by
  filter_upwards [ae_tendsto_rightEdgeInt_div_ereal hpB hle δ] with ω hω
  rwa [← coe_edgeSpeed_eq hbot, EReal.tendsto_coe] at hω

/-- Real almost-sure convergence $\ell_n / n \to -\alpha(\delta)$ in `ℝ` under `couplingMeasure δ`
when $0 < p_B \le p_G$ and `edgeSpeedEReal pG pB δ ≠ ⊥`. -/
theorem ae_tendsto_leftEdgeInt_div {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) {δ : unitInterval} (hbot : edgeSpeedEReal pG pB δ ≠ ⊥) :
    ∀ᵐ ω ∂couplingMeasure δ,
      Tendsto (fun n : ℕ ↦ (leftEdgeInt (coupledConfig pG pB ω.1 ω.2.1) n : ℝ) / (n : ℝ))
        atTop (𝓝 (-edgeSpeed pG pB δ)) := by
  filter_upwards [ae_tendsto_leftEdgeInt_div_ereal hpB hle δ] with ω hω
  rwa [← coe_edgeSpeed_eq hbot, ← EReal.coe_neg, EReal.tendsto_coe] at hω

/-- $L^1$ convergence $\mathbb{E}|r_n / n - \alpha(\delta)| \to 0$ under `couplingMeasure δ` when
$0 < p_B \le p_G$ and `edgeSpeedEReal pG pB δ ≠ ⊥`. -/
theorem tendsto_l1_rightEdgeInt_div {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) {δ : unitInterval} (hbot : edgeSpeedEReal pG pB δ ≠ ⊥) :
    Tendsto
      (fun n : ℕ ↦
        ∫ ω, |(rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) n : ℝ) / (n : ℝ) -
          edgeSpeed pG pB δ| ∂couplingMeasure δ)
      atTop (𝓝 0) := by
  rw [edgeSpeed_eq_liggettRealConstant]
  have ht :=
    PaperLib.ProbabilityTheory.IsLiggettSubadditiveArray.tendsto_l1_div_liggettRealConstant
      (isLiggettSubadditiveArray_edgeIncrementArray hpB hle δ)
      (fun {_n} _ ↦ integrable_edgeIncrementArray_zero_left hpB hle δ _) hbot
  simpa only [edgeIncrementArray_zero_left] using ht

/-! #### Specializations to Critical Bad Lines ($p_B = \widetilde{p}_c^{\mathrm{site}}$) -/

/-- Extended-real asymptotic edge speed $\alpha(\delta)$ in the critical-bad-line model
$p_B = \widetilde{p}_c^{\mathrm{site}}$. -/
@[expose]
noncomputable def critEdgeSpeedEReal (pG δ : unitInterval) : EReal :=
  edgeSpeedEReal pG orientedSiteCritUnit δ

/-- Definitional expansion of `critEdgeSpeedEReal`. -/
theorem critEdgeSpeedEReal_def (pG δ : unitInterval) :
    critEdgeSpeedEReal pG δ = edgeSpeedEReal pG orientedSiteCritUnit δ := by rfl

/-- Real-valued asymptotic edge speed $\alpha(\delta)$ in the critical-bad-line model
$p_B = \widetilde{p}_c^{\mathrm{site}}$. -/
noncomputable def critEdgeSpeed (pG δ : unitInterval) : ℝ :=
  edgeSpeed pG orientedSiteCritUnit δ

/-- Definitional expansion of `critEdgeSpeed`. -/
theorem critEdgeSpeed_def (pG δ : unitInterval) :
    critEdgeSpeed pG δ = edgeSpeed pG orientedSiteCritUnit δ := by rfl

/-- `critEdgeSpeed` equals `(critEdgeSpeedEReal pG δ).toReal`. -/
theorem critEdgeSpeed_eq_toReal (pG δ : unitInterval) :
    critEdgeSpeed pG δ = (critEdgeSpeedEReal pG δ).toReal := by rfl

/-- Annealed expected right edge $a_n = \mathbb{E}[r_n]$ in the critical-bad-line model
$p_B = \widetilde{p}_c^{\mathrm{site}}$. -/
noncomputable def critExpectedRightEdge (pG δ : unitInterval) (n : ℕ) : ℝ :=
  expectedRightEdge pG orientedSiteCritUnit δ n

/-- Definitional expansion of `critExpectedRightEdge`. -/
theorem critExpectedRightEdge_def (pG δ : unitInterval) (n : ℕ) :
    critExpectedRightEdge pG δ n = expectedRightEdge pG orientedSiteCritUnit δ n := by rfl

/-- `critEdgeSpeedEReal pG δ` never equals `⊤`. -/
theorem critEdgeSpeedEReal_ne_top (pG δ : unitInterval) :
    critEdgeSpeedEReal pG δ ≠ ⊤ :=
  edgeSpeedEReal_ne_top pG orientedSiteCritUnit δ

/-- Upper bound `critEdgeSpeedEReal pG δ ≤ 1`. -/
theorem critEdgeSpeedEReal_le_one (pG δ : unitInterval) :
    critEdgeSpeedEReal pG δ ≤ 1 :=
  edgeSpeedEReal_le_one pG orientedSiteCritUnit δ

/-- Upper bound `critEdgeSpeed pG δ ≤ 1` in `ℝ`. -/
theorem critEdgeSpeed_le_one (pG δ : unitInterval) :
    critEdgeSpeed pG δ ≤ 1 :=
  edgeSpeed_le_one pG orientedSiteCritUnit δ

/-- Infimum representation of `critEdgeSpeedEReal` for $\widetilde{p}_c^{\mathrm{site}} \le p_G$. -/
theorem critEdgeSpeedEReal_eq_iInf {pG : unitInterval} (hle : orientedSiteCritUnit ≤ pG)
    (δ : unitInterval) :
    critEdgeSpeedEReal pG δ =
      ⨅ n : {n : ℕ // 1 ≤ n}, ((critExpectedRightEdge pG δ n.1 / (n.1 : ℝ) : ℝ) : EReal) :=
  edgeSpeedEReal_eq_iInf orientedSiteCritProb_pos hle δ

/-- Fekete expectation limit in `EReal` for the critical-bad-line model when
$\widetilde{p}_c^{\mathrm{site}} \le p_G$. -/
theorem tendsto_critExpectedRightEdge_div_critEdgeSpeedEReal {pG : unitInterval}
    (hle : orientedSiteCritUnit ≤ pG) (δ : unitInterval) :
    Tendsto (fun n : ℕ ↦ ((critExpectedRightEdge pG δ n / (n : ℝ) : ℝ) : EReal)) atTop
      (𝓝 (critEdgeSpeedEReal pG δ)) :=
  tendsto_expectedRightEdge_div_edgeSpeedEReal orientedSiteCritProb_pos hle δ

/-- Almost-sure convergence $r_n / n \to \alpha(\delta)$ in `EReal` for the critical-bad-line model
when $\widetilde{p}_c^{\mathrm{site}} \le p_G$. -/
theorem ae_tendsto_crit_rightEdgeEReal_div {pG : unitInterval} (hle : orientedSiteCritUnit ≤ pG)
    (δ : unitInterval) :
    ∀ᵐ ω ∂couplingMeasure δ,
      Tendsto
        (fun n : ℕ ↦
          rightEdgeEReal (coupledConfig pG orientedSiteCritUnit ω.1 ω.2.1) n / (n : EReal))
        atTop (𝓝 (critEdgeSpeedEReal pG δ)) :=
  ae_tendsto_rightEdgeEReal_div orientedSiteCritProb_pos hle δ

/-- Almost-sure convergence $\ell_n / n \to -\alpha(\delta)$ in `EReal` for the critical-bad-line
model when $\widetilde{p}_c^{\mathrm{site}} \le p_G$. -/
theorem ae_tendsto_crit_leftEdgeEReal_div {pG : unitInterval} (hle : orientedSiteCritUnit ≤ pG)
    (δ : unitInterval) :
    ∀ᵐ ω ∂couplingMeasure δ,
      Tendsto
        (fun n : ℕ ↦
          leftEdgeEReal (coupledConfig pG orientedSiteCritUnit ω.1 ω.2.1) n / (n : EReal))
        atTop (𝓝 (-critEdgeSpeedEReal pG δ)) :=
  ae_tendsto_leftEdgeEReal_div orientedSiteCritProb_pos hle δ

/-- Coercion `(critEdgeSpeed pG δ : EReal) = critEdgeSpeedEReal pG δ` when
`critEdgeSpeedEReal pG δ ≠ ⊥`. -/
theorem coe_critEdgeSpeed_eq {pG δ : unitInterval} (hbot : critEdgeSpeedEReal pG δ ≠ ⊥) :
    (critEdgeSpeed pG δ : EReal) = critEdgeSpeedEReal pG δ :=
  coe_edgeSpeed_eq hbot

/-- Real infimum representation of `critEdgeSpeed` when $\widetilde{p}_c^{\mathrm{site}} \le p_G$
and `critEdgeSpeedEReal pG δ ≠ ⊥`. -/
theorem critEdgeSpeed_eq_ciInf {pG : unitInterval} (hle : orientedSiteCritUnit ≤ pG)
    {δ : unitInterval} (hbot : critEdgeSpeedEReal pG δ ≠ ⊥) :
    critEdgeSpeed pG δ =
      ⨅ n : {n : ℕ // 1 ≤ n}, critExpectedRightEdge pG δ n.1 / (n.1 : ℝ) :=
  edgeSpeed_eq_ciInf orientedSiteCritProb_pos hle hbot

/-- Real Fekete expectation limit $a_n / n \to \alpha(\delta)$ for the critical-bad-line model when
$\widetilde{p}_c^{\mathrm{site}} \le p_G$ and `critEdgeSpeedEReal pG δ ≠ ⊥`. -/
theorem tendsto_critExpectedRightEdge_div {pG : unitInterval} (hle : orientedSiteCritUnit ≤ pG)
    {δ : unitInterval} (hbot : critEdgeSpeedEReal pG δ ≠ ⊥) :
    Tendsto (fun n : ℕ ↦ critExpectedRightEdge pG δ n / (n : ℝ)) atTop
      (𝓝 (critEdgeSpeed pG δ)) :=
  tendsto_expectedRightEdge_div orientedSiteCritProb_pos hle hbot

/-- Real almost-sure convergence $r_n / n \to \alpha(\delta)$ for the critical-bad-line model when
$\widetilde{p}_c^{\mathrm{site}} \le p_G$ and `critEdgeSpeedEReal pG δ ≠ ⊥`. -/
theorem ae_tendsto_crit_rightEdgeInt_div {pG : unitInterval} (hle : orientedSiteCritUnit ≤ pG)
    {δ : unitInterval} (hbot : critEdgeSpeedEReal pG δ ≠ ⊥) :
    ∀ᵐ ω ∂couplingMeasure δ,
      Tendsto
        (fun n : ℕ ↦
          (rightEdgeInt (coupledConfig pG orientedSiteCritUnit ω.1 ω.2.1) n : ℝ) / (n : ℝ))
        atTop (𝓝 (critEdgeSpeed pG δ)) :=
  ae_tendsto_rightEdgeInt_div orientedSiteCritProb_pos hle hbot

/-- Real almost-sure convergence $\ell_n / n \to -\alpha(\delta)$ for the critical-bad-line model
when $\widetilde{p}_c^{\mathrm{site}} \le p_G$ and `critEdgeSpeedEReal pG δ ≠ ⊥`. -/
theorem ae_tendsto_crit_leftEdgeInt_div {pG : unitInterval} (hle : orientedSiteCritUnit ≤ pG)
    {δ : unitInterval} (hbot : critEdgeSpeedEReal pG δ ≠ ⊥) :
    ∀ᵐ ω ∂couplingMeasure δ,
      Tendsto
        (fun n : ℕ ↦
          (leftEdgeInt (coupledConfig pG orientedSiteCritUnit ω.1 ω.2.1) n : ℝ) / (n : ℝ))
        atTop (𝓝 (-critEdgeSpeed pG δ)) :=
  ae_tendsto_leftEdgeInt_div orientedSiteCritProb_pos hle hbot

end EdgeSpeeds

end Papers.arxiv_2610_18312
