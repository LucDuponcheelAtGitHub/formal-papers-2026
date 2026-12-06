module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine El Gantouh, Jun Zheng, Guchuan Zhu,
   Dingshi Li, "A Spectral-based ISS small-gain theorem for boundary control systems with
   infinite couplings", arXiv:2604.11031v1, https://arxiv.org/abs/2604.11031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11031.AdmissibilityTheory
public import Papers.arxiv_2604_11031.GreinerBoundaryControl
public import Papers.arxiv_2604_11031.PositiveAdmissibility

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Exponential $L^p$-ISS Equivalences and Positive $L^p$ Gain Bounds

This module re-exports the extrapolated input-map, admissibility, Greiner boundary control, and
positive $L^1$-admissibility modules, and proves the exponential $L^p$-ISS characterizations
(`IsExpLpISS`, `IsExpISS`) together with the explicit $L^p$-gain estimate for positive systems on
Banach lattices under standard Lean axioms.

## Main declarations

- **Exponential $L^p$-ISS**: `IsExpLpISS`, `IsExpISS`, `isExpLpISS_iff_of_lt_top`,
  `isExpLpISS_iff_of_zeroClass`, `isExpISS_iff_of_zeroClass`, `isExpLpISS_iff_of_lpAdmissible_one`.
- **Positive $L^p$ admissibility and gain bound**: `checkCp`, `checkCp_one`, `checkCp_top`,
  `checkCp_of_one_lt_of_lt_top`, `checkCp_pos`,
  `isInfiniteTimeLpAdmissible_of_resolvent_lower_bound`.

## Source correspondence

Reference: `Yassine_ISS.tex`, Definition 2.3, Remark 2.3, and Lemma 4.6.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory TauCeti.Semigroups
open scoped NNReal ENNReal

namespace Papers.arxiv_2604_11031

/-! ### 4. Exponential $L^p$-ISS and Jacob–Nabiullin–Partington–Schwenninger Equivalences -/

section ISS

variable {X Y U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

/-- **Definition 2.3**: Exponential $L^p$-input-to-state stability with linear
gain for the boundary control system $(T, B, K)$: existence of $M, \omega, \varrho > 0$ such that
for every $z_0 \in X$ and $u \in L^p(\mathbb{R}_+; U)$, the mild trajectory in $X_{-1, A}$ lifts to
a continuous $X$-valued curve $z \in C(\mathbb{R}_+; X)$ satisfying
$\|z(t)\|_X \le M e^{-\omega t} \|z_0\|_X + \varrho \|u\|_{L^p(\mathbb{R}_+; U)}$ for all $t \ge 0$.
-/
@[expose] def IsExpLpISS (T : StronglyContinuousSemigroup X) (B : Y →L[ℝ] ExtrapolationSpace T)
    (K : U →L[ℝ] Y) (p : ℝ≥0∞) : Prop :=
  ∃ (M ω ϱ : ℝ), 0 < M ∧ 0 < ω ∧ 0 < ϱ ∧
    ∀ (z₀ : X) (u : Lp U p posRayMeasure),
      ∃ z : ℝ → X, ContinuousOn z (Set.Ici 0) ∧
        (∀ t : ℝ, 0 ≤ t →
          ExtrapolationSpace.embed T (z t) = mildTrajectoryExtrapolated T B K z₀ u t) ∧
        (∀ t : ℝ, 0 ≤ t → ‖z t‖ ≤ M * Real.exp (-ω * t) * ‖z₀‖ + ϱ * ‖u‖)

omit [CompleteSpace Y] [CompleteSpace U] in
theorem isExpLpISS_def (T : StronglyContinuousSemigroup X) (B : Y →L[ℝ] ExtrapolationSpace T)
    (K : U →L[ℝ] Y) (p : ℝ≥0∞) :
    IsExpLpISS T B K p =
      (∃ (M ω ϱ : ℝ), 0 < M ∧ 0 < ω ∧ 0 < ϱ ∧
        ∀ (z₀ : X) (u : Lp U p posRayMeasure),
          ∃ z : ℝ → X, ContinuousOn z (Set.Ici 0) ∧
            (∀ t : ℝ, 0 ≤ t →
              ExtrapolationSpace.embed T (z t) = mildTrajectoryExtrapolated T B K z₀ u t) ∧
            (∀ t : ℝ, 0 ≤ t → ‖z t‖ ≤ M * Real.exp (-ω * t) * ‖z₀‖ + ϱ * ‖u‖)) := by rfl

omit [CompleteSpace Y] [CompleteSpace U] in
@[simp, grind =]
theorem isExpLpISS_iff (T : StronglyContinuousSemigroup X) (B : Y →L[ℝ] ExtrapolationSpace T)
    (K : U →L[ℝ] Y) (p : ℝ≥0∞) :
    IsExpLpISS T B K p ↔
      (∃ (M ω ϱ : ℝ), 0 < M ∧ 0 < ω ∧ 0 < ϱ ∧
        ∀ (z₀ : X) (u : Lp U p posRayMeasure),
          ∃ z : ℝ → X, ContinuousOn z (Set.Ici 0) ∧
            (∀ t : ℝ, 0 ≤ t →
              ExtrapolationSpace.embed T (z t) = mildTrajectoryExtrapolated T B K z₀ u t) ∧
            (∀ t : ℝ, 0 ≤ t → ‖z t‖ ≤ M * Real.exp (-ω * t) * ‖z₀‖ + ϱ * ‖u‖)) := Iff.rfl

/-- Exponential ISS (`p = ∞` case of Definition 2.3). -/
abbrev IsExpISS (T : StronglyContinuousSemigroup X) (B : Y →L[ℝ] ExtrapolationSpace T)
    (K : U →L[ℝ] Y) : Prop := IsExpLpISS T B K ⊤

omit [CompleteSpace Y] [CompleteSpace U] in
/-- Necessity of uniform exponential stability and Weiss $L^p$-admissibility from `IsExpLpISS`. -/
theorem IsExpLpISS.growthBound_lt_zero_and_isLpAdmissible
    {T : StronglyContinuousSemigroup X} {B : Y →L[ℝ] ExtrapolationSpace T}
    {K : U →L[ℝ] Y} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hiss : IsExpLpISS T B K p) :
    T.growthBound < 0 ∧ IsLpAdmissible T (B.comp K) p := by
  obtain ⟨M, ω, ϱ, _, hω, _, htraj⟩ := hiss
  refine ⟨?_, ?_⟩
  · have hb : T.HasGrowthBound (-ω) (max M 1) := by
      refine T.hasGrowthBound_of_bound (le_max_right M 1) fun t ht ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z₀ ↦ ?_
      obtain ⟨z, _, hz_emb, hz_bd⟩ := htraj z₀ 0
      have hz_eq : z t = T.realOperator t z₀ := by
        apply ExtrapolationSpace.embed_injective T
        have h := hz_emb t ht
        rw [mildTrajectoryExtrapolated_def] at h
        have h0 : inputMap T (B.comp K) t ((0 : Lp U p posRayMeasure) : ℝ → U) = 0 :=
          (inputMap_congr_ae_posRay T (B.comp K) t (Lp.coeFn_zero U p posRayMeasure)).trans
            (inputMap_zero_fun T (B.comp K) t)
        rw [h0, add_zero] at h
        exact h
      have hbd := hz_bd t ht
      rw [hz_eq, norm_zero, mul_zero, add_zero] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left M 1) (Real.exp_nonneg _)) (norm_nonneg z₀))
    exact T.isUniformlyExponentiallyStable_iff_growthBound_lt_zero.mp
      (T.isUniformlyExponentiallyStable_iff.mpr ⟨ω, hω, max M 1, hb⟩)
  · intro t ht u
    obtain ⟨z, _, hz_emb, _⟩ := htraj 0 u
    refine ⟨z t, ?_⟩
    have h := hz_emb t ht.le
    rw [mildTrajectoryExtrapolated_def, map_zero, map_zero, zero_add] at h
    exact h

omit [CompleteSpace Y] in
/-- **Remark 2.3 (Jacob et al. Proposition 2.10 for $1 \le p < \infty$)**:
For $1 \le p < \infty$, `IsExpLpISS T B K p` holds if and only if $\omega_0(T) < 0$ and
$(T, B \circ K)$ is Weiss $L^p$-admissible. -/
theorem isExpLpISS_iff_of_lt_top (T : StronglyContinuousSemigroup X)
    (B : Y →L[ℝ] ExtrapolationSpace T) (K : U →L[ℝ] Y)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    IsExpLpISS T B K p ↔ T.growthBound < 0 ∧ IsLpAdmissible T (B.comp K) p := by
  refine ⟨fun h ↦ h.growthBound_lt_zero_and_isLpAdmissible, ?_⟩
  rintro ⟨hω, hadm⟩
  have hinf := hadm.isInfiniteTimeLpAdmissible_of_growthBound_lt_zero hω
  have hstab := T.isUniformlyExponentiallyStable_iff_growthBound_lt_zero.mpr hω
  obtain ⟨ω, hω_pos, M, hb⟩ := T.isUniformlyExponentiallyStable_iff.mp hstab
  refine ⟨M, ω, infiniteTimeConst hinf + 1, lt_of_lt_of_le zero_lt_one hb.one_le, hω_pos,
    by linarith [infiniteTimeConst_nonneg hinf], fun z₀ u ↦ ?_⟩
  refine ⟨mildSolution hinf.isLpAdmissible z₀ (lp_memLpLoc u),
    hinf.isLpAdmissible.continuousOn_mildSolution hp z₀ (lp_memLpLoc u),
    fun t _ ↦ embed_mildSolution hinf.isLpAdmissible z₀ (lp_memLpLoc u) t, fun t ht ↦ ?_⟩
  rw [mildSolution_def]
  calc ‖T.realOperator t z₀ + liftedInputMap hinf.isLpAdmissible t (lp_memLpLoc u)‖
      ≤ ‖T.realOperator t z₀‖ + ‖liftedInputMap hinf.isLpAdmissible t (lp_memLpLoc u)‖ :=
        norm_add_le _ _
    _ ≤ M * Real.exp (-ω * t) * ‖z₀‖ + (infiniteTimeConst hinf + 1) * ‖u‖ := by
        gcongr
        · exact ((T.realOperator t).le_opNorm z₀).trans
            (mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg z₀))
        · calc ‖liftedInputMap hinf.isLpAdmissible t (lp_memLpLoc u)‖
              ≤ infiniteTimeConst hinf * lpNormOn p t u :=
                norm_liftedInputMap_le_infiniteTimeConst hinf t (lp_memLpLoc u)
            _ ≤ infiniteTimeConst hinf * ‖u‖ :=
                mul_le_mul_of_nonneg_left (lpNormOn_coe_lp_le t u) (infiniteTimeConst_nonneg hinf)
            _ ≤ (infiniteTimeConst hinf + 1) * ‖u‖ := by nlinarith [norm_nonneg u]

omit [CompleteSpace Y] in
/-- **Remark 2.3 (zero-class $L^p$ case for all $1 \le p \le \infty$)**:
Under zero-class $L^p$-admissibility of $(T, B \circ K)$, `IsExpLpISS T B K p ↔ T.growthBound < 0`.
-/
theorem isExpLpISS_iff_of_zeroClass (T : StronglyContinuousSemigroup X)
    (B : Y →L[ℝ] ExtrapolationSpace T) (K : U →L[ℝ] Y)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hzc : IsZeroClassLpAdmissible T (B.comp K) p) :
    IsExpLpISS T B K p ↔ T.growthBound < 0 := by
  refine ⟨fun h ↦ h.growthBound_lt_zero_and_isLpAdmissible.1, fun hω ↦ ?_⟩
  have hinf := hzc.isLpAdmissible.isInfiniteTimeLpAdmissible_of_growthBound_lt_zero hω
  have hstab := T.isUniformlyExponentiallyStable_iff_growthBound_lt_zero.mpr hω
  obtain ⟨ω, hω_pos, M, hb⟩ := T.isUniformlyExponentiallyStable_iff.mp hstab
  refine ⟨M, ω, infiniteTimeConst hinf + 1, lt_of_lt_of_le zero_lt_one hb.one_le, hω_pos,
    by linarith [infiniteTimeConst_nonneg hinf], fun z₀ u ↦ ?_⟩
  refine ⟨mildSolution hzc.isLpAdmissible z₀ (lp_memLpLoc u),
    hzc.continuousOn_mildSolution z₀ (lp_memLpLoc u),
    fun t _ ↦ embed_mildSolution hzc.isLpAdmissible z₀ (lp_memLpLoc u) t, fun t ht ↦ ?_⟩
  rw [mildSolution_def]
  have heq_lifted : liftedInputMap hzc.isLpAdmissible t (lp_memLpLoc u) =
      liftedInputMap hinf.isLpAdmissible t (lp_memLpLoc u) :=
    ExtrapolationSpace.embed_injective T <|
      (embed_liftedInputMap _ t _).trans (embed_liftedInputMap _ t _).symm
  rw [heq_lifted]
  calc ‖T.realOperator t z₀ + liftedInputMap hinf.isLpAdmissible t (lp_memLpLoc u)‖
      ≤ ‖T.realOperator t z₀‖ + ‖liftedInputMap hinf.isLpAdmissible t (lp_memLpLoc u)‖ :=
        norm_add_le _ _
    _ ≤ M * Real.exp (-ω * t) * ‖z₀‖ + (infiniteTimeConst hinf + 1) * ‖u‖ := by
        gcongr
        · exact ((T.realOperator t).le_opNorm z₀).trans
            (mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg z₀))
        · calc ‖liftedInputMap hinf.isLpAdmissible t (lp_memLpLoc u)‖
              ≤ infiniteTimeConst hinf * lpNormOn p t u :=
                norm_liftedInputMap_le_infiniteTimeConst hinf t (lp_memLpLoc u)
            _ ≤ infiniteTimeConst hinf * ‖u‖ :=
                mul_le_mul_of_nonneg_left (lpNormOn_coe_lp_le t u) (infiniteTimeConst_nonneg hinf)
            _ ≤ (infiniteTimeConst hinf + 1) * ‖u‖ := by nlinarith [norm_nonneg u]

omit [CompleteSpace Y] in
/-- $p = \infty$ specialization of `isExpLpISS_iff_of_zeroClass`. -/
theorem isExpISS_iff_of_zeroClass (T : StronglyContinuousSemigroup X)
    (B : Y →L[ℝ] ExtrapolationSpace T) (K : U →L[ℝ] Y)
    (hzc : IsZeroClassLpAdmissible T (B.comp K) ⊤) :
    IsExpISS T B K ↔ T.growthBound < 0 :=
  isExpLpISS_iff_of_zeroClass T B K hzc

omit [CompleteSpace Y] in
/-- Unified characterization across the full range $1 \le p \le \infty$ when $(T, B)$ is Weiss
$L^1$-admissible: for every $p \in [1, \infty]$, `IsExpLpISS T B K p ↔ T.growthBound < 0`. -/
theorem isExpLpISS_iff_of_lpAdmissible_one (T : StronglyContinuousSemigroup X)
    (B : Y →L[ℝ] ExtrapolationSpace T) (K : U →L[ℝ] Y)
    (hadm₁ : IsLpAdmissible T B 1) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsExpLpISS T B K p ↔ T.growthBound < 0 := by
  have hadmK₁ : IsLpAdmissible T (B.comp K) 1 := by
    intro t ht u
    have hK_mem : MemLp (fun s ↦ K (u s)) 1 posRayMeasure := by
      rw [memLp_one_iff_integrable]
      exact K.integrable_comp (memLp_one_iff_integrable.mp (Lp.memLp u))
    let v : Lp Y 1 posRayMeasure := hK_mem.toLp (fun s ↦ K (u s))
    have hcongr : inputMap T (B.comp K) t u = inputMap T B t v :=
      (inputMap_congr_ae_posRay T B t (MemLp.coeFn_toLp hK_mem)).symm
    exact hcongr ▸ hadm₁ t ht v
  rcases eq_or_lt_of_le (Fact.out : (1 : ℝ≥0∞) ≤ p) with rfl | hgt
  · exact (isExpLpISS_iff_of_lt_top T B K ENNReal.one_ne_top).trans
      (and_iff_left hadmK₁)
  · exact isExpLpISS_iff_of_zeroClass T B K (hadmK₁.isZeroClassLpAdmissible_of_lt hgt)

end ISS

section PositiveAdmissibility

/-- Explicit gain constant $\check{C}_p(N, a, c)$ from Lemma 4.6 and
Theorem 3.2:
- $N / c$ for $p = 1$,
- $(N / c) ((p - 1) / (p a))^{(p - 1)/p}$ for $1 < p < \infty$,
- $N / (a c)$ for $p = \infty$. -/
def checkCp (N a c : ℝ) (p : ℝ≥0∞) : ℝ :=
  if p = 1 then N / c
  else if p = ⊤ then N / (a * c)
  else (N / c) * ((p.toReal - 1) / (p.toReal * a)) ^ ((p.toReal - 1) / p.toReal)

theorem checkCp_def (N a c : ℝ) (p : ℝ≥0∞) :
    checkCp N a c p =
      if p = 1 then N / c
      else if p = ⊤ then N / (a * c)
      else (N / c) * ((p.toReal - 1) / (p.toReal * a)) ^ ((p.toReal - 1) / p.toReal) := by rfl

@[simp]
theorem checkCp_one (N a c : ℝ) : checkCp N a c 1 = N / c := by simp [checkCp]

@[simp]
theorem checkCp_top (N a c : ℝ) : checkCp N a c ⊤ = N / (a * c) := by simp [checkCp]

theorem checkCp_of_one_lt_of_lt_top (N a c : ℝ) {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p < ⊤) :
    checkCp N a c p =
      (N / c) * ((p.toReal - 1) / (p.toReal * a)) ^ ((p.toReal - 1) / p.toReal) := by
  rw [checkCp, ite_eq_right (ne_of_gt hp1), ite_eq_right hptop.ne]

theorem checkCp_pos {N a c : ℝ} (hN : 0 < N) (ha : 0 < a) (hc : 0 < c)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] : 0 < checkCp N a c p := by
  rcases eq_or_lt_of_le (Fact.out : (1 : ℝ≥0∞) ≤ p) with rfl | hp1
  · rw [checkCp_one]; positivity
  · rcases eq_or_lt_of_le (le_top : p ≤ ⊤) with rfl | hptop
    · rw [checkCp_top]; positivity
    · rw [checkCp_of_one_lt_of_lt_top N a c hp1 hptop]
      have hp_real : 1 < p.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop.ne).mpr hp1
      have hbase : 0 < (p.toReal - 1) / (p.toReal * a) :=
        div_pos (sub_pos.mpr hp_real) (by positivity)
      exact mul_pos (div_pos hN hc) (Real.rpow_pos_of_pos hbase _)

/-- **Lemma 4.6**: On Banach lattices $X, Y$, suppose $T \ge 0$ satisfies
$\|T(t)\| \le N e^{-a t}$ ($a > 0$, $N \ge 1$), $B \ge 0$, and $R(\mu_0, A)$ satisfies
$\|R(\mu_0, A) x\|_X \ge c \|x\|_X$ on $X_+$. Then for every $p \in [1, \infty]$, $(T, B)$ is
infinite-time $L^p$-admissible with explicit gain bound
$\|\Phi_t^A v\|_X \le \check{C}_p(N, a, c) \|R(\mu_0, A_{-1}) B\| \|v\|_{L^p(\mathbb{R}_+; Y)}$
for all $t \ge 0$ and $v \in L^p(\mathbb{R}_+; Y)$. -/
theorem isInfiniteTimeLpAdmissible_of_resolvent_lower_bound
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [IsOrderedModule ℝ X] [HasSolidNorm X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [HasSolidNorm Y]
    (T : StronglyContinuousSemigroup X) (hpos : T.IsPositive)
    (B : Y →L[ℝ] ExtrapolationSpace T)
    (hB_pos : ∀ ⦃y : Y⦄, 0 ≤ y → B y ∈ ExtrapolationSpace.nonnegCone T)
    {μ₀ c a N : ℝ} (hμ₀ : μ₀ ∈ T.generator.resolventSet) (hc : 0 < c)
    (hres_lb : ∀ x : X, 0 ≤ x → c * ‖x‖ ≤ ‖T.generator.resolvent μ₀ x‖)
    (ha : 0 < a) (hb : T.HasGrowthBound (-a) N) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ hinf : IsInfiniteTimeLpAdmissible T B p,
      ∀ (t : ℝ) (v : Lp Y p posRayMeasure),
        ‖liftedInputMap hinf.isLpAdmissible t (lp_memLpLoc v)‖ ≤
          checkCp N a c p *
            ‖(ExtrapolationSpace.resolventEquiv T μ₀ hμ₀).toContinuousLinearMap.comp B‖ *
              ‖v‖ := by
  have : Fact T.IsPositive := ⟨hpos⟩
  have : OrderClosedTopology X := inferInstance
  have hadm₁ : IsLpAdmissible T B 1 :=
    isLpAdmissible_one_of_resolvent_lower_bound T hpos B hB_pos hμ₀ hc hres_lb
  have hadm_p : IsLpAdmissible T B p := by
    rcases eq_or_lt_of_le (Fact.out : (1 : ℝ≥0∞) ≤ p) with rfl | hgt
    · exact hadm₁
    · exact (hadm₁.isZeroClassLpAdmissible_of_lt hgt).isLpAdmissible
  have hω_neg : T.growthBound < 0 :=
    T.isUniformlyExponentiallyStable_iff_growthBound_lt_zero.mp
      (T.isUniformlyExponentiallyStable_iff.mpr ⟨a, ha, N, hb⟩)
  have hinf : IsInfiniteTimeLpAdmissible T B p :=
    hadm_p.isInfiniteTimeLpAdmissible_of_growthBound_lt_zero hω_neg
  let R₀B : Y →L[ℝ] X :=
    (ExtrapolationSpace.resolventEquiv T μ₀ hμ₀).toContinuousLinearMap.comp B
  refine ⟨hinf, fun t v ↦ ?_⟩
  rcases le_or_gt t 0 with ht | ht
  · rw [liftedInputMap_of_nonpos hinf.isLpAdmissible ht, norm_zero]
    have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hb.one_le
    have hC_pos : 0 < checkCp N a c p := checkCp_pos hN_pos ha hc
    positivity
  let absV_fun : ℝ → Y := fun s ↦ |(v : ℝ → Y) s|
  have habsV_mem : MemLp absV_fun p posRayMeasure := by
    have h_ae : AEStronglyMeasurable absV_fun posRayMeasure :=
      ((Lp.aestronglyMeasurable v).sup (Lp.aestronglyMeasurable v).neg)
    refine (Lp.memLp v).of_le h_ae ?_
    exact Eventually.of_forall fun s ↦ by dsimp [absV_fun]; rw [norm_abs_eq_norm]
  let absV : Lp Y p posRayMeasure := habsV_mem.toLp absV_fun
  have habsV_ae : (absV : ℝ → Y) =ᵐ[posRayMeasure] absV_fun := habsV_mem.coeFn_toLp
  have hnorm_absV : ‖absV‖ = ‖v‖ := by
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable absV) (Lp.aestronglyMeasurable v)]
    filter_upwards [habsV_ae] with s hs
    rw [hs]; dsimp [absV_fun]; exact norm_abs_eq_norm _
  let x := liftedInputMap hinf.isLpAdmissible t (lp_memLpLoc v)
  let y := liftedInputMap hinf.isLpAdmissible t (lp_memLpLoc absV)
  have h_sub_nn : 0 ≤ y - x := by
    rw [← ExtrapolationSpace.embed_nonneg_iff T, map_sub, embed_liftedInputMap,
      embed_liftedInputMap]
    have hadd := inputMap_add T B t ((lp_memLpLoc absV).sub (lp_memLpLoc v)) (lp_memLpLoc v)
    rw [sub_add_cancel] at hadd
    have hsub_eq : inputMap T B t (absV : ℝ → Y) - inputMap T B t (v : ℝ → Y) =
        inputMap T B t (fun s ↦ (absV : ℝ → Y) s - (v : ℝ → Y) s) := by
      rw [hadd]; abel
    rw [hsub_eq, ExtrapolationSpace.nonneg_iff_mem_nonnegCone]
    exact inputMap_mem_nonnegCone_of_ae_nonneg T hpos B hB_pos t (by
      rw [intervalMeasure_eq_posRayMeasure_restrict]
      filter_upwards [ae_restrict_of_ae habsV_ae] with s hs
      exact sub_nonneg.mpr (by rw [hs]; exact le_abs_self _))
  have h_add_nn : 0 ≤ y + x := by
    rw [← ExtrapolationSpace.embed_nonneg_iff T, map_add, embed_liftedInputMap,
      embed_liftedInputMap, ← inputMap_add T B t (lp_memLpLoc absV) (lp_memLpLoc v),
      ExtrapolationSpace.nonneg_iff_mem_nonnegCone]
    exact inputMap_mem_nonnegCone_of_ae_nonneg T hpos B hB_pos t (by
      rw [intervalMeasure_eq_posRayMeasure_restrict]
      filter_upwards [ae_restrict_of_ae habsV_ae] with s hs
      have hsum : ((absV : ℝ → Y) + (v : ℝ → Y)) s = (absV : ℝ → Y) s + (v : ℝ → Y) s := rfl
      rw [hsum, hs]; dsimp [absV_fun]
      rw [← sub_neg_eq_add, sub_nonneg]
      exact neg_le_abs _)
  have hy_nn : 0 ≤ y := by
    rw [← ExtrapolationSpace.embed_nonneg_iff T, embed_liftedInputMap,
      ExtrapolationSpace.nonneg_iff_mem_nonnegCone]
    exact inputMap_mem_nonnegCone_of_ae_nonneg T hpos B hB_pos t (by
      rw [intervalMeasure_eq_posRayMeasure_restrict]
      filter_upwards [ae_restrict_of_ae habsV_ae] with s hs
      rw [hs]; exact abs_nonneg _)
  have h_abs_le : |x| ≤ y := by
    rw [abs_le']
    refine ⟨?_, ?_⟩
    · rw [← sub_nonneg]; exact h_sub_nn
    · rw [← sub_neg_eq_add] at h_add_nn; exact sub_nonneg.mp h_add_nn
  have hnorm_x_le_y : ‖x‖ ≤ ‖y‖ := by
    calc ‖x‖ = ‖|x|‖ := (norm_abs_eq_norm x).symm
      _ ≤ ‖y‖ := HasSolidNorm.solid (by rw [abs_of_nonneg hy_nn, abs_abs]; exact h_abs_le)
  have hy_res : T.generator.resolvent μ₀ y =
      ∫ s in Set.Ioc 0 t, T.realOperator (t - s) (R₀B (absV s)) := by
    calc T.generator.resolvent μ₀ y
        = ExtrapolationSpace.resolventEquiv T μ₀ hμ₀ (ExtrapolationSpace.embed T y) :=
          (ExtrapolationSpace.resolventEquiv_embed T μ₀ hμ₀ y).symm
      _ = ExtrapolationSpace.resolventEquiv T μ₀ hμ₀ (inputMap T B t absV) := by
          rw [embed_liftedInputMap]
      _ = ∫ s in Set.Ioc 0 t, T.realOperator (t - s) (R₀B (absV s)) :=
          resolventEquiv_inputMap T B μ₀ hμ₀ t absV
  have hres_norm : ‖T.generator.resolvent μ₀ y‖ ≤
      N * ‖R₀B‖ * ∫ s in Set.Ioc 0 t, Real.exp (-a * (t - s)) * ‖(absV : ℝ → Y) s‖ := by
    rw [hy_res, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.norm_integral_le_of_norm_le ?_ ?_
    · have habs_int : IntegrableOn (fun s ↦ ‖(absV : ℝ → Y) s‖) (Set.Ioc 0 t) volume :=
        ((lp_memLpLoc absV).integrableOn_Ioc t).norm
      have hN_nn : 0 ≤ N := le_trans zero_le_one hb.one_le
      refine (habs_int.const_mul (N * ‖R₀B‖)).mono' ?_ ?_
      · exact (continuous_const.aestronglyMeasurable.mul ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
          habs_int.aestronglyMeasurable))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hle0 : -a * (t - s) ≤ 0 := by nlinarith [hs.2, ha]
        have hexp1 : Real.exp (-a * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr hle0
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hN_nn (norm_nonneg R₀B))
          (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))]
        calc N * ‖R₀B‖ * (Real.exp (-a * (t - s)) * ‖(absV : ℝ → Y) s‖)
            ≤ N * ‖R₀B‖ * (1 * ‖(absV : ℝ → Y) s‖) := by gcongr
          _ = N * ‖R₀B‖ * ‖(absV : ℝ → Y) s‖ := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hN_nn : 0 ≤ N := le_trans zero_le_one hb.one_le
      calc ‖T.realOperator (t - s) (R₀B (absV s))‖
          ≤ ‖T.realOperator (t - s)‖ * ‖R₀B (absV s)‖ := (T.realOperator (t - s)).le_opNorm _
        _ ≤ N * Real.exp (-a * (t - s)) * (‖R₀B‖ * ‖(absV : ℝ → Y) s‖) :=
            mul_le_mul (hb.bound (t - s) (sub_nonneg.mpr hs.2)) (R₀B.le_opNorm _)
              (norm_nonneg _) (mul_nonneg hN_nn (Real.exp_pos _).le)
        _ = N * ‖R₀B‖ * (Real.exp (-a * (t - s)) * ‖(absV : ℝ → Y) s‖) := by ring
  have hholder : N * ∫ s in Set.Ioc 0 t, Real.exp (-a * (t - s)) * ‖(absV : ℝ → Y) s‖ ≤
      (c * checkCp N a c p) * ‖absV‖ := by
    have hc_ne : c ≠ 0 := hc.ne'
    have hN_nn : 0 ≤ N := le_trans zero_le_one hb.one_le
    rcases eq_or_lt_of_le (Fact.out : (1 : ℝ≥0∞) ≤ p) with rfl | hp1
    · rw [checkCp_one, show c * (N / c) = N by field_simp [hc_ne]]
      refine mul_le_mul_of_nonneg_left ?_ hN_nn
      have habs_int : IntegrableOn (fun s ↦ ‖(absV : ℝ → Y) s‖) (Set.Ioc 0 t) volume :=
        ((lp_memLpLoc absV).integrableOn_Ioc t).norm
      have hexp_le : ∫ s in Set.Ioc 0 t, Real.exp (-a * (t - s)) * ‖(absV : ℝ → Y) s‖ ≤
          ∫ s in Set.Ioc 0 t, ‖(absV : ℝ → Y) s‖ := by
        refine MeasureTheory.setIntegral_mono_on ?_ habs_int measurableSet_Ioc fun s hs ↦ ?_
        · refine habs_int.mono' ((Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
            habs_int.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
          have hle0 : -a * (t - s) ≤ 0 := by nlinarith [hs.2, ha]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr hle0)
        · have hle0 : -a * (t - s) ≤ 0 := by nlinarith [hs.2, ha]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr hle0)
      exact hexp_le.trans <| by
        have hnorm1 : ∫ s in Set.Ioc 0 t, ‖(absV : ℝ → Y) s‖ = lpNormOn 1 t absV := by
          have hint1 : Integrable (fun s ↦ (absV : ℝ → Y) s) (intervalMeasure t) :=
            memLp_one_iff_integrable.mp ((lp_memLpLoc absV).memLp_intervalMeasure t)
          have he1 : eLpNorm (absV : ℝ → Y) 1 (intervalMeasure t) =
              ENNReal.ofReal (∫ s in Set.Ioc 0 t, ‖(absV : ℝ → Y) s‖) := by
            rw [eLpNorm_one_eq_lintegral_eNorm hint1.aestronglyMeasurable,
              ← ofReal_integral_norm_eq_lintegral_eNorm hint1, intervalMeasure_def]
          rw [lpNormOn_def, he1,
            ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)]
        rw [hnorm1]; exact lpNormOn_coe_lp_le t absV
    · rcases eq_or_lt_of_le (le_top : p ≤ ⊤) with rfl | hptop
      · rw [checkCp_top, show c * (N / (a * c)) = N / a by field_simp [hc_ne, ha.ne']]
        have hae_bd : ∀ᵐ s ∂(intervalMeasure t), ‖(absV : ℝ → Y) s‖ ≤ ‖absV‖ := by
          rw [intervalMeasure_eq_posRayMeasure_restrict]
          have h_ae : ∀ᵐ s ∂posRayMeasure, ‖(absV : ℝ → Y) s‖ ≤ ‖absV‖ := by
            have hle := ae_le_eLpNormEssSup (f := (absV : ℝ → Y)) (μ := posRayMeasure)
            filter_upwards [hle] with s hs
            have hnorm_top : ‖absV‖ = (eLpNormEssSup (absV : ℝ → Y) posRayMeasure).toReal := by
              rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable absV)]
            rw [hnorm_top]
            have hfin : eLpNormEssSup (absV : ℝ → Y) posRayMeasure ≠ ⊤ := by
              have hlt := (Lp.memLp absV).eLpNorm_lt_top
              rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable absV)] at hlt
              exact hlt.ne
            rw [← ofReal_norm] at hs
            have h1 := ENNReal.toReal_mono hfin hs
            rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at h1
          exact ae_restrict_of_ae h_ae
        have hint_exp : ∫ s in Set.Ioc 0 t, Real.exp (-a * (t - s)) =
            (1 - Real.exp (-a * t)) / a := by
          rw [← intervalIntegral.integral_of_le ht.le]
          have hderiv : ∀ s ∈ Set.uIcc 0 t,
              HasDerivAt (fun s ↦ a⁻¹ * Real.exp (-a * (t - s))) (Real.exp (-a * (t - s))) s := by
            intro s _
            have h1 : HasDerivAt (fun s ↦ -a * (t - s)) a s := by
              have := ((hasDerivAt_id s).const_sub t).const_mul (-a)
              simpa [neg_mul, neg_neg] using this
            have h2 := (h1.exp).const_mul a⁻¹
            have h2' : HasDerivAt (fun s ↦ a⁻¹ * Real.exp (-a * (t - s)))
                (a⁻¹ * (Real.exp (-a * (t - s)) * a)) s := by
              simpa only [mul_comm a⁻¹ _] using h2
            convert h2' using 1
            field_simp [ha.ne']
          have hc_int : IntervalIntegrable (fun s ↦ Real.exp (-a * (t - s))) volume 0 t :=
            (Real.continuous_exp.comp
              (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 t
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc_int]
          simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
          field_simp [ha.ne']
        have hexp_bd : ∫ s in Set.Ioc 0 t, Real.exp (-a * (t - s)) * ‖(absV : ℝ → Y) s‖ ≤
            ((1 - Real.exp (-a * t)) / a) * ‖absV‖ := by
          rw [← hint_exp, ← MeasureTheory.integral_mul_const]
          refine MeasureTheory.setIntegral_mono_ae_restrict ?_ ?_ ?_
          · have habs_int : IntegrableOn (fun s ↦ ‖(absV : ℝ → Y) s‖) (Set.Ioc 0 t) volume :=
              ((lp_memLpLoc absV).integrableOn_Ioc t).norm
            refine habs_int.mono' ((Real.continuous_exp.comp
              (continuous_const.mul (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
              habs_int.aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
            have hle0 : -a * (t - s) ≤ 0 := by nlinarith [hs.2, ha]
            exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr hle0)
          · exact ((Real.continuous_exp.comp
              (continuous_const.mul
                (continuous_const.sub continuous_id))).integrableOn_Ioc).mul_const _
          · rw [← intervalMeasure_def]
            filter_upwards [hae_bd] with s hs
            exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
        have h1_le : (1 - Real.exp (-a * t)) / a ≤ 1 / a := by
          gcongr; linarith [Real.exp_pos (-a * t)]
        calc N * ∫ s in Set.Ioc 0 t, Real.exp (-a * (t - s)) * ‖(absV : ℝ → Y) s‖
            ≤ N * (((1 - Real.exp (-a * t)) / a) * ‖absV‖) :=
              mul_le_mul_of_nonneg_left hexp_bd hN_nn
          _ ≤ N * ((1 / a) * ‖absV‖) := by gcongr
          _ = (N / a) * ‖absV‖ := by ring
      · rw [checkCp_of_one_lt_of_lt_top N a c hp1 hptop,
          show c * ((N / c) * ((p.toReal - 1) / (p.toReal * a)) ^ ((p.toReal - 1) / p.toReal)) =
            N * ((p.toReal - 1) / (p.toReal * a)) ^ ((p.toReal - 1) / p.toReal) by
              field_simp [hc_ne], mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hN_nn
        let p₀ : ℝ := p.toReal
        have hp₀_gt : 1 < p₀ := by
          dsimp [p₀]; simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop.ne).mpr hp1
        have hp₀_pos : 0 < p₀ := by linarith
        let q₀ : ℝ := p₀ / (p₀ - 1)
        have hq₀_pos : 0 < q₀ := div_pos hp₀_pos (sub_pos.mpr hp₀_gt)
        have hpq : q₀.HolderConjugate p₀ := by
          rw [Real.holderConjugate_iff]
          refine ⟨by dsimp [q₀]; rw [lt_div_iff₀ (sub_pos.mpr hp₀_gt)]; linarith, ?_⟩
          dsimp [q₀]; field_simp [(sub_pos.mpr hp₀_gt).ne']; ring
        let f_exp : ℝ → ℝ := (Set.Ioc 0 t).indicator fun s ↦ Real.exp (-a * (t - s))
        have hmem_exp : MemLp f_exp (ENNReal.ofReal q₀) (intervalMeasure t) := by
          rw [intervalMeasure_def]
          refine MemLp.of_bound ?_ 1 ?_
          · exact ((Real.continuous_exp.comp (continuous_const.mul
              (continuous_const.sub continuous_id))).aestronglyMeasurable.indicator
              measurableSet_Ioc)
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            dsimp [f_exp]; rw [Set.indicator_of_mem hs]
            exact Real.norm_of_nonneg (Real.exp_pos _).le |>.trans_le
              (Real.exp_le_one_iff.mpr (by nlinarith [hs.2, ha]))
        have hmem_normV : MemLp (fun s ↦ ‖(absV : ℝ → Y) s‖) (ENNReal.ofReal p₀)
            (intervalMeasure t) := by
          have hp_eq : ENNReal.ofReal p₀ = p := ENNReal.ofReal_toReal hptop.ne
          rw [hp_eq]
          exact ((lp_memLpLoc absV).memLp_intervalMeasure t).norm
        have hholder_real := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
          (Eventually.of_forall fun s ↦ by
            by_cases hs : s ∈ Set.Ioc 0 t
            · dsimp [f_exp]; rw [Set.indicator_of_mem hs]; exact (Real.exp_pos _).le
            · dsimp [f_exp]; rw [Set.indicator_of_notMem hs])
          (Eventually.of_forall fun s ↦ norm_nonneg _)
          hmem_exp hmem_normV
        have h_lhs_eq : ∫ s in Set.Ioc 0 t, Real.exp (-a * (t - s)) * ‖(absV : ℝ → Y) s‖ =
            ∫ s, f_exp s * ‖(absV : ℝ → Y) s‖ ∂(intervalMeasure t) := by
          rw [intervalMeasure_def]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          dsimp [f_exp]; rw [Set.indicator_of_mem hs]
        have h_exp_int_eq : ∫ s, (f_exp s) ^ q₀ ∂(intervalMeasure t) =
            (1 - Real.exp (-q₀ * a * t)) / (q₀ * a) := by
          rw [intervalMeasure_def]
          have hcongr : ∫ s in Set.Ioc 0 t, (f_exp s) ^ q₀ =
              ∫ s in Set.Ioc 0 t, Real.exp (-q₀ * a * (t - s)) := by
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
            dsimp [f_exp]; rw [Set.indicator_of_mem hs, ← Real.exp_mul]; ring_nf
          rw [hcongr, ← intervalIntegral.integral_of_le ht.le]
          have hqa_pos : 0 < q₀ * a := mul_pos hq₀_pos ha
          have hderiv : ∀ s ∈ Set.uIcc 0 t,
              HasDerivAt (fun s ↦ (q₀ * a)⁻¹ * Real.exp (-q₀ * a * (t - s)))
                (Real.exp (-q₀ * a * (t - s))) s := by
            intro s _
            have h1 : HasDerivAt (fun s ↦ -q₀ * a * (t - s)) (q₀ * a) s := by
              have := ((hasDerivAt_id s).const_sub t).const_mul (-q₀ * a)
              simpa [neg_mul, neg_neg] using this
            have h2 := (h1.exp).const_mul (q₀ * a)⁻¹
            have h2' : HasDerivAt (fun s ↦ (q₀ * a)⁻¹ * Real.exp (-q₀ * a * (t - s)))
                ((q₀ * a)⁻¹ * (Real.exp (-q₀ * a * (t - s)) * (q₀ * a))) s := by
              simpa only [mul_comm (q₀ * a)⁻¹ _] using h2
            convert h2' using 1
            field_simp [hqa_pos.ne']
          have hc_int : IntervalIntegrable (fun s ↦ Real.exp (-q₀ * a * (t - s))) volume 0 t :=
            (Real.continuous_exp.comp
              (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 t
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc_int]
          simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
          field_simp [hqa_pos.ne']
        have h_exp_rpow_le : (∫ s, (f_exp s) ^ q₀ ∂(intervalMeasure t)) ^ (1 / q₀) ≤
            ((p₀ - 1) / (p₀ * a)) ^ ((p₀ - 1) / p₀) := by
          rw [h_exp_int_eq]
          have hqa_eq : (q₀ * a)⁻¹ = (p₀ - 1) / (p₀ * a) := by
            dsimp [q₀]; field_simp [hp₀_pos.ne', ha.ne', (sub_pos.mpr hp₀_gt).ne']
          have hexp_eq : 1 / q₀ = (p₀ - 1) / p₀ := by
            dsimp [q₀]; field_simp [hp₀_pos.ne', (sub_pos.mpr hp₀_gt).ne']
          have hbase_le : (1 - Real.exp (-q₀ * a * t)) / (q₀ * a) ≤ (p₀ - 1) / (p₀ * a) := by
            rw [← hqa_eq, div_eq_mul_inv]
            refine mul_le_of_le_one_left (inv_nonneg.mpr (mul_pos hq₀_pos ha).le) ?_
            linarith [Real.exp_pos (-q₀ * a * t)]
          rw [← hexp_eq]
          refine Real.rpow_le_rpow ?_ hbase_le (by positivity)
          have hneg : -q₀ * a * t ≤ 0 := by nlinarith [mul_pos hq₀_pos ha, ht]
          exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hneg)) (mul_pos hq₀_pos ha).le
        have h_v_int_eq : (∫ s, ‖(absV : ℝ → Y) s‖ ^ p₀ ∂(intervalMeasure t)) ^ (1 / p₀) =
            lpNormOn p t absV := by
          have hp_ne0 : p ≠ 0 := by positivity
          have hmem_v : MemLp (absV : ℝ → Y) p (intervalMeasure t) :=
            (lp_memLpLoc absV).memLp_intervalMeasure t
          have he := hmem_v.eLpNorm_eq_integral_rpow_norm hp_ne0 hptop.ne
          rw [lpNormOn_def, he, ENNReal.toReal_ofReal (Real.rpow_nonneg
            (MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _),
            one_div]
        rw [h_lhs_eq]
        calc ∫ s, f_exp s * ‖(absV : ℝ → Y) s‖ ∂(intervalMeasure t)
            ≤ (∫ s, (f_exp s) ^ q₀ ∂(intervalMeasure t)) ^ (1 / q₀) *
                (∫ s, ‖(absV : ℝ → Y) s‖ ^ p₀ ∂(intervalMeasure t)) ^ (1 / p₀) := hholder_real
          _ ≤ ((p₀ - 1) / (p₀ * a)) ^ ((p₀ - 1) / p₀) * lpNormOn p t absV := by
              rw [h_v_int_eq]
              exact mul_le_mul_of_nonneg_right h_exp_rpow_le (lpNormOn_nonneg p t absV)
          _ ≤ ((p₀ - 1) / (p₀ * a)) ^ ((p₀ - 1) / p₀) * ‖absV‖ := by
              refine mul_le_mul_of_nonneg_left (lpNormOn_coe_lp_le t absV) ?_
              exact Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hp₀_gt.le) (by positivity)) _
  calc ‖x‖ ≤ ‖y‖ := hnorm_x_le_y
    _ ≤ c⁻¹ * ‖T.generator.resolvent μ₀ y‖ := by
        rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]; exact hres_lb y hy_nn
    _ ≤ c⁻¹ * (N * ‖R₀B‖ * ∫ s in Set.Ioc 0 t, Real.exp (-a * (t - s)) * ‖(absV : ℝ → Y) s‖) :=
        mul_le_mul_of_nonneg_left hres_norm (inv_nonneg.mpr hc.le)
    _ = c⁻¹ * ‖R₀B‖ * (N * ∫ s in Set.Ioc 0 t, Real.exp (-a * (t - s)) * ‖(absV : ℝ → Y) s‖) := by
        ring
    _ ≤ c⁻¹ * ‖R₀B‖ * ((c * checkCp N a c p) * ‖absV‖) :=
        mul_le_mul_of_nonneg_left hholder (by positivity)
    _ = checkCp N a c p * ‖R₀B‖ * ‖v‖ := by
        rw [hnorm_absV]; field_simp [hc.ne']

end PositiveAdmissibility

end Papers.arxiv_2604_11031

end
