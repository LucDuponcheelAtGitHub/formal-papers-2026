module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Pflug, Michael Stingl, Max Zetzmann,
   "On the Convergence of the Mesh-Free Discretization of a Non-Linear Bond-Based Peridynamic
   Model with a Bond-Breakage Criterion", arXiv:2610.13355, https://arxiv.org/abs/2610.13355.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13355.LinftyPtw
public import Papers.arxiv_2610_13355.BondKinematics
public import Papers.arxiv_2610_13355.TimeSpaces
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Jointly Measurable Representatives, Bochner-Product Isomorphism, and History Stretch

This module constructs the jointly measurable space-time representative operator
$\Gamma : C^0([-T, 0], L^\infty(\Omega)^d) \to L^\infty([-T, 0] \times \Omega)^d$, the isometric
isomorphism $\Phi : L^2([-T, 0], L^2(\Omega)^d) \simeq L^2([-T, 0] \times \Omega)^d$ together with
its commutative inclusion diagram and iterated essential-supremum norm identities, and the
historical maximum bond-stretch functional $\mathrm{ess\,sup}_{-T \le s \le 0}
\mathcal{S}([\Gamma u](s), x', x)$ from Lukas Pflug, Michael Stingl, and Max Zetzmann, *On the
Convergence of the Mesh-Free Discretization of a Non-Linear Bond-Based Peridynamic Model with a
Bond-Breakage Criterion* (`arXiv:2610.13355`), verified under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.13355».μTime`, `Papers.«arxiv-2610.13355».μTime_def`,
  `Papers.«arxiv-2610.13355».JointSpaceLp`, `Papers.«arxiv-2610.13355».SpatialL2`,
  `Papers.«arxiv-2610.13355».BochnerL2`, `Papers.«arxiv-2610.13355».JointSpaceL2`: restricted
  Lebesgue time measure on $[-T, 0]$ and spatial, Bochner, and joint space-time Lebesgue spaces.
- `Papers.«arxiv-2610.13355».jointRepPtw`, `Papers.«arxiv-2610.13355».jointRepCLM`,
  `Papers.«arxiv-2610.13355».norm_jointRepCLM`: concrete pointwise bounded jointly strongly
  measurable representative, continuous linear isometric operator $\Gamma$, slice agreement, and
  the six iterated essential-supremum norm identities.
- `Papers.«arxiv-2610.13355».bochnerL2EquivJointL2`,
  `Papers.«arxiv-2610.13355».bochnerL2EquivJointL2_comp_incl_eq`: linear isometric equivalence
  $\Phi$ between Bochner and joint $L^2$ spaces and commutativity with the $C^0$/$L^\infty$/$L^2$
  canonical inclusions.
- `Papers.«arxiv-2610.13355».jointHistStretch`,
  `Papers.«arxiv-2610.13355».aemeasurable_jointHistStretch`,
  `Papers.«arxiv-2610.13355».abs_min_jointHistStretch_sub_le`,
  `Papers.«arxiv-2610.13355».jointHistStretch_of_continuous_ptw`: historical essential-supremum
  bond stretch, measurability, Lipschitz difference estimates, and evaluation on pointwise
  continuous trajectories.

## Source correspondence

- Jointly measurable space-time representative $\Gamma$, $L^2$ isomorphism $\Phi$, commutative
  diagram, and iterated essential-supremum norm identities: Section 2 (`cnt/justrepr.tex`,
  `\label{rm:jointmesrepr}`).
- Historical essential-supremum bond stretch in the non-local force density: Section 2
  (`cnt/contmod.tex`, `\label{eqn:defcontfinteg}`).

## Formalization notes

None.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2610_13355

local instance instFactOneLeTwoENNReal : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
attribute [local instance] MeasureTheory.Lp.simpleFunc.module
  MeasureTheory.Lp.simpleFunc.normedSpace MeasureTheory.Lp.simpleFunc.isBoundedSMul

/-! ### 1. Time measure and space-time function spaces -/

/-- Lebesgue measure restricted to the memory time interval $[-T, 0]$. -/
noncomputable def μTime (T : ℝ) : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc (-T) (0 : ℝ))

/-- Explicit unfolding formula for `μTime`. -/
theorem μTime_def (T : ℝ) :
    μTime T = MeasureTheory.volume.restrict (Set.Icc (-T) (0 : ℝ)) := by rfl

/-- The restricted time measure `μTime T` on $[-T, 0]$ is finite for every $T \in \mathbb{R}$. -/
instance instIsFiniteMeasureμTime (T : ℝ) : IsFiniteMeasure (μTime T) := by
  have : Fact (MeasureTheory.volume (Set.Icc (-T) (0 : ℝ)) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  rw [μTime_def]; infer_instance

/-- When $0 < T$, the restricted time measure `μTime T` is non-zero. -/
theorem neZero_μTime {T : ℝ} (hT : 0 < T) : NeZero (μTime T) := ⟨fun h0 ↦ by
  have huniv : μTime T Set.univ = ENNReal.ofReal T := by simp [μTime_def, Real.volume_Icc]
  rw [h0, FunLike.coe_zero, Pi.zero_apply] at huniv
  exact (ENNReal.ofReal_pos.mpr hT).ne huniv⟩

private theorem μTime_ball_ne_zero {T : ℝ} (hT : 0 < T) (t₀ : Set.Icc (-T) (0 : ℝ))
    {r : ℝ} (hr : 0 < r) : μTime T (Metric.ball t₀.1 r) ≠ 0 := by
  let a : ℝ := max (-T) (t₀.1 - r / 2)
  let b : ℝ := min 0 (t₀.1 + r / 2)
  have hab : a < b := max_lt (lt_min (by linarith) (by linarith [t₀.2.1]))
    (lt_min (by linarith [t₀.2.2]) (by linarith))
  have hsubB : Set.Icc a b ⊆ Metric.ball t₀.1 r := fun s hs ↦ Metric.mem_ball.mpr <|
    (Real.dist_eq s t₀.1).trans_lt <| abs_lt.mpr
      ⟨by linarith [hs.1, le_max_right (-T) (t₀.1 - r / 2)],
        by linarith [hs.2, min_le_right 0 (t₀.1 + r / 2)]⟩
  have hpos : 0 < μTime T (Set.Icc a b) := by
    rw [μTime_def, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)),
      Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact (hpos.trans_le (measure_mono hsubB)).ne'

/-- Joint space-time displacement space $L^\infty([-T, 0] \times \Omega; \mathbb{R}^d)$. -/
abbrev JointSpaceLp (T : ℝ) (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Type :=
  MeasureTheory.Lp (Fin d → ℝ) ⊤ ((μTime T).prod (MeasureTheory.volume.restrict Ω))

/-- Spatial square-integrable displacement space $L^2(\Omega; \mathbb{R}^d)$. -/
abbrev SpatialL2 (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Type :=
  MeasureTheory.Lp (Fin d → ℝ) 2 (MeasureTheory.volume.restrict Ω)

/-- Bochner square-integrable space $L^2([-T, 0]; L^2(\Omega; \mathbb{R}^d))$. -/
abbrev BochnerL2 (T : ℝ) (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Type :=
  MeasureTheory.Lp (SpatialL2 d Ω) 2 (μTime T)

/-- Joint space-time square-integrable space $L^2([-T, 0] \times \Omega; \mathbb{R}^d)$. -/
abbrev JointSpaceL2 (T : ℝ) (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Type :=
  MeasureTheory.Lp (Fin d → ℝ) 2 ((μTime T).prod (MeasureTheory.volume.restrict Ω))

/-! ### 2. Slice uniqueness and jointly measurable representative $\Gamma$ -/

/-- Two jointly a.e. strongly measurable functions on a product space whose $t$-slices agree
$\nu$-a.e. for $\mu$-a.e. $t$ agree $(\mu \times \nu)$-a.e. -/
theorem ae_eq_of_slice_ae_eq {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} [SFinite ν]
    {G₁ G₂ : α × β → E} (hG₁ : AEStronglyMeasurable G₁ (μ.prod ν))
    (hG₂ : AEStronglyMeasurable G₂ (μ.prod ν))
    (hslice : ∀ᵐ t ∂μ, (fun x ↦ G₁ (t, x)) =ᵐ[ν] (fun x ↦ G₂ (t, x))) :
    G₁ =ᵐ[μ.prod ν] G₂ := by
  have hsub := hG₁.sub hG₂
  have hnorm0 : eLpNormEssSup (G₁ - G₂) (μ.prod ν) = 0 := by
    rw [← eLpNorm_exponent_top hsub, TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hsub]
    refine eLpNorm_eq_zero_of_ae_zero (hslice.mono fun t ht ↦ ?_)
    exact (eLpNorm_congr_ae (ht.mono fun x hx ↦ by simp [hx])).trans eLpNorm_zero
  exact (eLpNormEssSup_eq_zero_iff.mp hnorm0).mono fun _ hp ↦ sub_eq_zero.mp hp

private theorem stronglyMeasurable_coe_lp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {p : ℝ≥0∞} {m : Measure α} (w : MeasureTheory.Lp E p m) :
    StronglyMeasurable (w : α → E) :=
  AEEqFun.stronglyMeasurable (w : α →ₘ[m] E)

private noncomputable def spatialRepFun {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (w : SpatialLp d Ω) (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  if ‖w‖ < ‖(w : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) x‖ then 0 else w x

private theorem stronglyMeasurable_spatialRepFun {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (w : SpatialLp d Ω) : StronglyMeasurable (spatialRepFun w) := by
  classical
  have hw₀ := stronglyMeasurable_coe_lp w
  exact StronglyMeasurable.piecewise (measurableSet_lt measurable_const hw₀.norm.measurable)
    stronglyMeasurable_const hw₀

private theorem norm_spatialRepFun_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (w : SpatialLp d Ω) (x : EuclideanSpace ℝ (Fin d)) : ‖spatialRepFun w x‖ ≤ ‖w‖ := by
  dsimp [spatialRepFun]; split_ifs with hx; exacts [by simp [norm_nonneg w], not_lt.mp hx]

private theorem spatialRepFun_ae_eq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (w : SpatialLp d Ω) : spatialRepFun w =ᵐ[MeasureTheory.volume.restrict Ω] w :=
  (Lp.ae_norm_le_norm_top w).mono fun x hle ↦ by simp [spatialRepFun, not_lt.mpr hle]

private noncomputable def timeBinIdx (T : ℝ) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) : Fin N :=
  ⟨min (N - 1) ⌊(t + T) / (T / N)⌋₊,
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hN zero_lt_one)⟩

private theorem measurable_timeBinIdx (T : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    Measurable (timeBinIdx T hN) :=
  (measurable_of_countable fun n : ℕ ↦
    (⟨min (N - 1) n, Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hN zero_lt_one)⟩ :
      Fin N)).comp (((measurable_id.add_const T).div_const (T / N)).nat_floor)

private noncomputable def timeSamplePt {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (k : Fin N) :
    Set.Icc (-T) (0 : ℝ) :=
  ⟨-T + (k.1 : ℝ) * (T / N), ⟨by have : 0 ≤ (k.1 : ℝ) * (T / N) := by positivity
                                 linarith, by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt k.2
    linarith [(mul_le_mul_of_nonneg_right (show (k.1 : ℝ) ≤ N by exact_mod_cast k.2.le)
      (div_nonneg hT hNpos.le)).trans_eq (mul_div_cancel₀ T hNpos.ne')]⟩⟩

private theorem abs_sub_timeSamplePt_le {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N)
    (t : Set.Icc (-T) (0 : ℝ)) :
    |t.1 - (timeSamplePt hT (timeBinIdx T hN t.1)).1| ≤ T / N := by
  have hpt : (timeSamplePt hT (timeBinIdx T hN t.1)).1 =
      -T + ((timeBinIdx T hN t.1).1 : ℝ) * (T / N) := rfl
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · rw [hpt, show t.1 = 0 by linarith [t.2.1, t.2.2]]; simp
  · have hstep : 0 < T / N := div_pos hTpos hNpos
    let q : ℝ := (t.1 + T) / (T / N)
    have hq0 : 0 ≤ q := div_nonneg (by linarith [t.2.1]) hstep.le
    have hqN : q ≤ N := by rw [div_le_iff₀ hstep, mul_div_cancel₀ T hNpos.ne']; linarith [t.2.2]
    by_cases hfl : ⌊q⌋₊ ≤ N - 1
    · rw [hpt, show (timeBinIdx T hN t.1).1 = ⌊q⌋₊ from min_eq_right hfl]
      have hlo : (⌊q⌋₊ : ℝ) * (T / N) ≤ t.1 + T := (le_div_iff₀ hstep).mp (Nat.floor_le hq0)
      have hhi : t.1 + T < ((⌊q⌋₊ : ℝ) + 1) * (T / N) :=
        (div_lt_iff₀ hstep).mp (Nat.lt_floor_add_one q)
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hflN : ⌊q⌋₊ = N := le_antisymm (Nat.floor_le_of_le hqN) (by omega)
      have ht0 : t.1 = 0 := by
        have := (div_eq_iff hstep.ne').mp
          (le_antisymm hqN (by simpa only [hflN] using (Nat.floor_le hq0 : (⌊q⌋₊ : ℝ) ≤ q)))
        rw [mul_div_cancel₀ T hNpos.ne'] at this; linarith
      have hleft : -T + ((N - 1 : ℕ) : ℝ) * (T / N) = -(T / N) := by
        rw [Nat.cast_sub hN, Nat.cast_one]; field_simp [hNpos.ne']; ring
      rw [hpt, show (timeBinIdx T hN t.1).1 = N - 1 from min_eq_left (le_of_not_ge hfl), ht0, hleft,
        zero_sub, neg_neg, abs_of_pos hstep]

private theorem exists_uniform_step {T : ℝ} (hT : 0 ≤ T) {E : Type*} [NormedAddCommGroup E]
    (u : C(Set.Icc (-T) (0 : ℝ), E)) (m : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ s s' : Set.Icc (-T) (0 : ℝ),
      |s.1 - s'.1| ≤ T / N → ‖u s - u s'‖ ≤ (1 / 2 : ℝ) ^ m := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · exact ⟨1, le_rfl, fun s s' _ ↦ by
      simp [show s = s' from Subtype.ext (by linarith [s.2.1, s.2.2, s'.2.1, s'.2.2])]⟩
  · obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous u.continuous) ((1 / 2 : ℝ) ^ m) (by positivity)
    let N : ℕ := ⌊T / δ⌋₊ + 1
    have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
    have hTN : T / N < δ := by
      rw [div_lt_iff₀ (by exact_mod_cast hN1 : (0 : ℝ) < N)]
      linarith [(div_lt_iff₀ hδpos).mp
        (show T / δ < (N : ℝ) by dsimp [N]; push_cast; exact Nat.lt_floor_add_one (T / δ))]
    exact ⟨N, hN1, fun s s' hss' ↦ by simpa [dist_eq_norm] using (hδ (hss'.trans_lt hTN)).le⟩

private theorem measurableSet_cauchySeq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {g : ℕ → α → E} (hg : ∀ m, StronglyMeasurable (g m)) :
    MeasurableSet {p : α | CauchySeq (fun m ↦ g m p)} := by
  rw [show {p : α | CauchySeq (fun m ↦ g m p)} =
      ⋂ k : ℕ, ⋃ M : ℕ, ⋂ m : ℕ, ⋂ (_ : M ≤ m), ⋂ n : ℕ, ⋂ (_ : M ≤ n),
        {p : α | ‖g m p - g n p‖ ≤ 1 / ((k : ℝ) + 1)} by
    ext p; simp only [mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.cauchySeq_iff,
      dist_eq_norm]
    exact ⟨fun hc k ↦ let ⟨M, hM⟩ := hc _ (by positivity); ⟨M, fun m hm n hn ↦ (hM m hm n hn).le⟩,
      fun hc ε hε ↦ let ⟨k, hk⟩ := exists_nat_one_div_lt hε
        let ⟨M, hM⟩ := hc k; ⟨M, fun m hm n hn ↦ (hM m hm n hn).trans_lt hk⟩⟩]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le ((hg m).sub (hg n)).norm.measurable measurable_const

private noncomputable def stepMesh {T : ℝ} (hT : 0 ≤ T) {E : Type*} [NormedAddCommGroup E]
    (u : C(Set.Icc (-T) (0 : ℝ), E)) (m : ℕ) : ℕ :=
  Classical.choose (exists_uniform_step hT u m)

private theorem stepMesh_spec {T : ℝ} (hT : 0 ≤ T) {E : Type*} [NormedAddCommGroup E]
    (u : C(Set.Icc (-T) (0 : ℝ), E)) (m : ℕ) :
    1 ≤ stepMesh hT u m ∧ ∀ s s' : Set.Icc (-T) (0 : ℝ),
      |s.1 - s'.1| ≤ T / stepMesh hT u m → ‖u s - u s'‖ ≤ (1 / 2 : ℝ) ^ m :=
  Classical.choose_spec (exists_uniform_step hT u m)

private noncomputable def timeBinStep (T : ℝ) {N : ℕ} (hN : 1 ≤ N)
    {A B : Type*} [NormedAddCommGroup B] (fn : Fin N → A → B) (p : ℝ × A) : B :=
  (Set.Icc (-T) (0 : ℝ)).indicator (fun t ↦ fn (timeBinIdx T hN t) p.2) p.1

private theorem stronglyMeasurable_timeBinStep (T : ℝ) {N : ℕ} (hN : 1 ≤ N)
    {A B : Type*} [MeasurableSpace A] [NormedAddCommGroup B]
    {fn : Fin N → A → B} (hfn : ∀ k, StronglyMeasurable (fn k)) :
    StronglyMeasurable (timeBinStep T hN fn) := by
  rw [show timeBinStep T hN fn = ∑ k : Fin N,
      ((Set.Icc (-T) (0 : ℝ) ∩ timeBinIdx T hN ⁻¹' {k}) ×ˢ Set.univ).indicator
        (fun p : ℝ × A ↦ fn k p.2) by
    ext p; rw [Finset.sum_apply]; dsimp [timeBinStep]
    by_cases hp : p.1 ∈ Set.Icc (-T) (0 : ℝ)
    · rw [Finset.sum_eq_single (timeBinIdx T hN p.1)]
      exacts [by simp [hp], fun _ _ hne ↦ by simp [hp, hne.symm],
        fun h ↦ absurd (Finset.mem_univ _) h]
    · simp [hp]]
  exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
    StronglyMeasurable.indicator ((hfn k).comp_measurable measurable_snd)
      ((measurableSet_Icc.inter ((measurable_timeBinIdx T hN) (measurableSet_singleton k))).prod
        MeasurableSet.univ)

private noncomputable def jointRepStep {T : ℝ} (hT : 0 ≤ T) {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) (m : ℕ) :
    ℝ × EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) :=
  timeBinStep T (stepMesh_spec hT u m).1
    (fun k : Fin (stepMesh hT u m) ↦ spatialRepFun (u (timeSamplePt hT k)))

private noncomputable def jointRepLim {T : ℝ} (hT : 0 ≤ T) {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    ℝ × EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) :=
  {q | CauchySeq (fun m ↦ jointRepStep hT u m q)}.indicator
    fun p ↦ limUnder atTop (fun m ↦ jointRepStep hT u m p)

private theorem tendsto_indicator_jointRepStep {T : ℝ} (hT : 0 ≤ T) {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    Tendsto
      (fun m ↦ ({q | CauchySeq (fun n ↦ jointRepStep hT u n q)}).indicator (jointRepStep hT u m) p)
      atTop (𝓝 (jointRepLim hT u p)) := by
  by_cases hp : p ∈ {q | CauchySeq (fun n ↦ jointRepStep hT u n q)}
  · obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hp
    simpa only [jointRepLim, Set.indicator_of_mem hp, hy.limUnder_eq] using hy
  · simp [jointRepLim, Set.indicator_of_notMem hp]

private theorem stronglyMeasurable_jointRepLim {T : ℝ} (hT : 0 ≤ T) {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    StronglyMeasurable (jointRepLim hT u) := by
  have hsm (m : ℕ) : StronglyMeasurable (jointRepStep hT u m) :=
    stronglyMeasurable_timeBinStep T (stepMesh_spec hT u m).1
      (fun _ ↦ stronglyMeasurable_spatialRepFun _)
  exact stronglyMeasurable_of_tendsto atTop
    (fun m ↦ (hsm m).indicator (measurableSet_cauchySeq hsm))
    (tendsto_pi_nhds.mpr (tendsto_indicator_jointRepStep hT u))

private theorem norm_jointRepLim_le {T : ℝ} (hT : 0 ≤ T) {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : ‖jointRepLim hT u p‖ ≤ ‖u‖ := by
  refine le_of_tendsto (tendsto_indicator_jointRepStep hT u p).norm
    (Eventually.of_forall fun m ↦ ?_)
  by_cases hp : p ∈ {q | CauchySeq (fun n ↦ jointRepStep hT u n q)}
  · rw [Set.indicator_of_mem hp]; dsimp [jointRepStep, timeBinStep]
    by_cases ht : p.1 ∈ Set.Icc (-T) (0 : ℝ)
    · rw [Set.indicator_of_mem ht]; exact (norm_spatialRepFun_le _ p.2).trans (u.norm_coe_le_norm _)
    · simp [Set.indicator_of_notMem ht, norm_nonneg u]
  · simp [Set.indicator_of_notMem hp, norm_nonneg u]

/-- Pointwise bounded jointly strongly measurable space-time representative of
$u \in C^0([-T, 0], L^\infty(\Omega)^d)$, vanishing for $T < 0$ and bounded everywhere in norm by
$\|u\|_{C^0}$. -/
noncomputable def jointRepPtw (T : ℝ) {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    LinftyPtw (ℝ × EuclideanSpace ℝ (Fin d)) (Fin d → ℝ) :=
  if hT : 0 ≤ T then
    ⟨jointRepLim hT u, stronglyMeasurable_jointRepLim hT u,
      ⟨‖u‖₊, by rintro _ ⟨p, rfl⟩; exact NNReal.coe_le_coe.mp (norm_jointRepLim_le hT u p)⟩⟩
  else 0

/-- Pointwise supremum norm bound $\|`jointRepPtw`\, u\|_{\sup} \le \|u\|_{C^0}$. -/
theorem norm_jointRepPtw_le (T : ℝ) {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) : ‖jointRepPtw T u‖ ≤ ‖u‖ :=
  LinftyPtw.norm_le (norm_nonneg u) fun p ↦ by
    dsimp [jointRepPtw]; split_ifs with hT
    exacts [norm_jointRepLim_le hT u p, by simp [norm_nonneg u]]

/-- Pointwise evaluation bound $\|`jointRepPtw`\, u\,(p)\|_\infty \le \|u\|_{C^0}$ everywhere on
$\mathbb{R} \times \mathbb{R}^d$. -/
theorem norm_jointRepPtw_apply_le (T : ℝ) {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    ‖jointRepPtw T u p‖ ≤ ‖u‖ :=
  (LinftyPtw.norm_apply_le _ p).trans (norm_jointRepPtw_le T u)

/-- For every time $t \in [-T, 0]$, the $t$-slice of `jointRepPtw T u` agrees a.e. on $\Omega$
with $u(t)$. -/
theorem jointRepPtw_slice_ae (T : ℝ) {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) (t : Set.Icc (-T) (0 : ℝ)) :
    (fun x ↦ jointRepPtw T u (t.1, x)) =ᵐ[MeasureTheory.volume.restrict Ω] u t := by
  have hT : 0 ≤ T := by linarith [t.2.1, t.2.2]
  have hall : ∀ᵐ x ∂MeasureTheory.volume.restrict Ω, ∀ m : ℕ,
      ‖jointRepStep hT u m (t.1, x) - (u t : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) x‖ ≤
        (1 / 2 : ℝ) ^ m := by
    rw [ae_all_iff]; intro m
    obtain ⟨hN1, hstep⟩ := stepMesh_spec hT u m
    let s₀ := timeSamplePt hT (timeBinIdx T hN1 t.1)
    have hnorm : ‖u s₀ - u t‖ ≤ (1 / 2 : ℝ) ^ m :=
      norm_sub_rev (u s₀) (u t) ▸ hstep t s₀ (abs_sub_timeSamplePt_le hT hN1 t)
    filter_upwards [spatialRepFun_ae_eq (u s₀), Lp.coeFn_sub (u s₀) (u t),
      Lp.ae_norm_le_norm_top (u s₀ - u t)] with x hrep hsub hle
    have hval : jointRepStep hT u m (t.1, x) = spatialRepFun (u s₀) x := by
      simp [jointRepStep, timeBinStep, t.2, s₀]
    rw [hval, hrep, ← Pi.sub_apply, ← hsub]; exact hle.trans hnorm
  filter_upwards [hall] with x hx
  have htend : Tendsto (fun m ↦ jointRepStep hT u m (t.1, x)) atTop (𝓝 ((u t) x)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) hx
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
  have hc : (t.1, x) ∈ {q | CauchySeq (fun m ↦ jointRepStep hT u m q)} := htend.cauchySeq
  have hptw : jointRepPtw T u (t.1, x) = jointRepLim hT u (t.1, x) := by
    rw [jointRepPtw, dite_eq_left_of_eq_true (eq_true hT)]; rfl
  rw [hptw, jointRepLim, Set.indicator_of_mem hc, htend.limUnder_eq]

/-- Continuous linear operator $\Gamma : C^0([-T, 0], L^\infty(\Omega)^d) \to
L^\infty([-T, 0] \times \Omega)^d$ sending each continuous trajectory to its jointly measurable
space-time representative class. -/
noncomputable def jointRepCLM (T : ℝ) (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω) →L[ℝ] JointSpaceLp T d Ω :=
  let μProd := (μTime T).prod (MeasureTheory.volume.restrict Ω)
  LinearMap.mkContinuous
    { toFun := fun u ↦ LinftyPtw.iotaCLM μProd (jointRepPtw T u)
      map_add' := fun u v ↦ Lp.ext <|
        (LinftyPtw.iotaCLM_ae_eq μProd _).trans <|
          (ae_eq_of_slice_ae_eq ((jointRepPtw T (u + v)).aestronglyMeasurable _)
            (((jointRepPtw T u).aestronglyMeasurable _).add
              ((jointRepPtw T v).aestronglyMeasurable _)) <| by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            let s : Set.Icc (-T) (0 : ℝ) := ⟨t, ht⟩
            filter_upwards [jointRepPtw_slice_ae T (u + v) s, jointRepPtw_slice_ae T u s,
              jointRepPtw_slice_ae T v s, Lp.coeFn_add (u s) (v s)] with x huv hu hv hadd
            rw [huv, ContinuousMap.add_apply, hadd, Pi.add_apply, Pi.add_apply, hu, hv]).trans <|
            ((LinftyPtw.iotaCLM_ae_eq μProd _).add
              (LinftyPtw.iotaCLM_ae_eq μProd _)).symm.trans (Lp.coeFn_add _ _).symm
      map_smul' := fun c u ↦ Lp.ext <| by
        simp only [RingHom.id_apply]
        refine (LinftyPtw.iotaCLM_ae_eq μProd _).trans <|
          (ae_eq_of_slice_ae_eq ((jointRepPtw T (c • u)).aestronglyMeasurable _)
            (((jointRepPtw T u).aestronglyMeasurable _).const_smul c) ?_).trans <|
            ((LinftyPtw.iotaCLM_ae_eq μProd _).const_smul c).symm.trans
              (Lp.coeFn_smul c _).symm
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        let s : Set.Icc (-T) (0 : ℝ) := ⟨t, ht⟩
        filter_upwards [jointRepPtw_slice_ae T (c • u) s, jointRepPtw_slice_ae T u s,
          Lp.coeFn_smul c (u s)] with x hcu hu hsmul
        rw [hcu, ContinuousMap.smul_apply, hsmul, Pi.smul_apply, Pi.smul_apply, hu] }
    1 (fun u ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
        (LinftyPtw.norm_iotaCLM_apply_le _ _).trans (norm_jointRepPtw_le T u))

/-- `jointRepCLM T d Ω u` agrees a.e. on $[-T, 0] \times \Omega$ with `jointRepPtw T u`. -/
theorem jointRepCLM_ae_eq_jointRepPtw (T : ℝ) {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    (jointRepCLM T d Ω u : ℝ × EuclideanSpace ℝ (Fin d) → Fin d → ℝ) =ᵐ[
      (μTime T).prod (MeasureTheory.volume.restrict Ω)] jointRepPtw T u :=
  LinftyPtw.iotaCLM_ae_eq _ (jointRepPtw T u)

/-- Norm bound $\|\Gamma u\|_{L^\infty([-T, 0] \times \Omega)^d} \le \|u\|_{C^0}$. -/
theorem norm_jointRepCLM_apply_le (T : ℝ) {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) : ‖jointRepCLM T d Ω u‖ ≤ ‖u‖ :=
  (LinftyPtw.norm_iotaCLM_apply_le _ _).trans (norm_jointRepPtw_le T u)

/-- The operator norm of `jointRepCLM T d Ω` is at most $1$. -/
theorem norm_jointRepCLM_le (T : ℝ) (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    ‖jointRepCLM T d Ω‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using norm_jointRepCLM_apply_le T u

/-- For a.e. $t \in [-T, 0]$, the $t$-slice of $\Gamma u$ belongs to $L^\infty(\Omega)^d$, agrees
a.e. on $\Omega$ with $u(t)$, and equals $u(t)$ in `SpatialLp d Ω`. -/
theorem jointRepCLM_slice_ae (T : ℝ) {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    ∀ᵐ t ∂μTime T, ∀ ht : t ∈ Set.Icc (-T) (0 : ℝ),
      (fun x ↦ (jointRepCLM T d Ω u) (t, x)) =ᵐ[MeasureTheory.volume.restrict Ω] u ⟨t, ht⟩ ∧
        ∃ h : MemLp (fun x ↦ (jointRepCLM T d Ω u) (t, x)) ⊤ (MeasureTheory.volume.restrict Ω),
          h.toLp _ = u ⟨t, ht⟩ := by
  filter_upwards [Measure.ae_ae_of_ae_prod (jointRepCLM_ae_eq_jointRepPtw T u),
    ae_restrict_mem measurableSet_Icc] with t ht _ ht'
  have hae := EventuallyEq.trans ht (jointRepPtw_slice_ae T u ⟨t, ht'⟩)
  have hmlp := (Lp.memLp (u ⟨t, ht'⟩)).ae_eq hae.symm
  exact ⟨hae, hmlp, Lp.ext (hmlp.coeFn_toLp.trans hae)⟩

/-- Any jointly a.e. strongly measurable function $G$ whose $t$-slices agree a.e. on $\Omega$ with
$u(t)$ for a.e. $t \in [-T, 0]$ agrees a.e. on $[-T, 0] \times \Omega$ with $\Gamma u$. -/
theorem jointRepCLM_ae_eq_of_slice_ae (T : ℝ) {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))
    {G : ℝ × EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)}
    (hG : AEStronglyMeasurable G ((μTime T).prod (MeasureTheory.volume.restrict Ω)))
    (hslice : ∀ᵐ t ∂μTime T, ∀ ht : t ∈ Set.Icc (-T) (0 : ℝ),
      (fun x ↦ G (t, x)) =ᵐ[MeasureTheory.volume.restrict Ω] u ⟨t, ht⟩) :
    (jointRepCLM T d Ω u : ℝ × EuclideanSpace ℝ (Fin d) → Fin d → ℝ) =ᵐ[
      (μTime T).prod (MeasureTheory.volume.restrict Ω)] G := by
  refine ae_eq_of_slice_ae_eq (Lp.aestronglyMeasurable _) hG ?_
  filter_upwards [jointRepCLM_slice_ae T u, hslice, ae_restrict_mem measurableSet_Icc] with
    t ht₁ ht₂ ht using (ht₁ ht).1.trans (ht₂ ht).symm

/-- First essential-supremum identity: $\|\Gamma u\|_{L^\infty([-T, 0] \times \Omega)^d}$ equals
the joint space-time essential supremum of $\|[\Gamma u](t, x)\|_\infty$. -/
theorem norm_jointRepCLM_eq_essSup (T : ℝ) {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    ‖jointRepCLM T d Ω u‖ =
      (essSup (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖(jointRepCLM T d Ω u) p‖ₑ)
        ((μTime T).prod (MeasureTheory.volume.restrict Ω))).toReal := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _), eLpNormEssSup]

/-- Second essential-supremum identity: the iterated essential supremum
$\mathrm{ess\,sup}_x\,\mathrm{ess\,sup}_t\,\|[\Gamma u](t, x)\|_\infty$ equals the joint
essential supremum. -/
theorem essSup_x_essSup_t_jointRepCLM (T : ℝ) {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    essSup (fun x : EuclideanSpace ℝ (Fin d) ↦
        essSup (fun t : ℝ ↦ ‖(jointRepCLM T d Ω u) (t, x)‖ₑ) (μTime T))
      (MeasureTheory.volume.restrict Ω) =
      essSup (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖(jointRepCLM T d Ω u) p‖ₑ)
        ((μTime T).prod (MeasureTheory.volume.restrict Ω)) := by
  let μ := μTime T; let ν := MeasureTheory.volume.restrict Ω
  have hsm := stronglyMeasurable_coe_lp (jointRepCLM T d Ω u)
  have hf : AEStronglyMeasurable (jointRepCLM T d Ω u) (μ.prod ν) := hsm.aestronglyMeasurable
  calc essSup (fun x ↦ essSup (fun t ↦ ‖(jointRepCLM T d Ω u) (t, x)‖ₑ) μ) ν
      = eLpNorm (fun x ↦ eLpNorm (fun y ↦ (jointRepCLM T d Ω u) (x, y).swap) ⊤ μ) ⊤ ν := by
        rw [eLpNorm_exponent_top hf.prod_swap.eLpNorm_prod_right, eLpNormEssSup]
        congr 1; ext x; rw [eNorm_eq_self]
        have hx : AEStronglyMeasurable (fun y ↦ (jointRepCLM T d Ω u) (y, x)) μ :=
          (hsm.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        change _ = eLpNorm (fun y ↦ (jointRepCLM T d Ω u) (y, x)) ⊤ μ
        rw [eLpNorm_exponent_top hx, eLpNormEssSup]
    _ = eLpNorm (fun z ↦ (jointRepCLM T d Ω u) z.swap) ⊤ (ν.prod μ) :=
        (TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (p := ⊤) hf.prod_swap).symm
    _ = eLpNorm (jointRepCLM T d Ω u) ⊤ (μ.prod ν) :=
        eLpNorm_comp_measurePreserving hf Measure.measurePreserving_swap
    _ = essSup (fun p ↦ ‖(jointRepCLM T d Ω u) p‖ₑ) (μ.prod ν) := by
        rw [eLpNorm_exponent_top hf, eLpNormEssSup]

/-- Third essential-supremum identity: the iterated essential supremum
$\mathrm{ess\,sup}_t\,\mathrm{ess\,sup}_x\,\|[\Gamma u](t, x)\|_\infty$ equals the joint
essential supremum. -/
theorem essSup_t_essSup_x_jointRepCLM (T : ℝ) {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    essSup (fun t : ℝ ↦
        essSup (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖(jointRepCLM T d Ω u) (t, x)‖ₑ)
          (MeasureTheory.volume.restrict Ω)) (μTime T) =
      essSup (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖(jointRepCLM T d Ω u) p‖ₑ)
        ((μTime T).prod (MeasureTheory.volume.restrict Ω)) := by
  let μ := μTime T; let ν := MeasureTheory.volume.restrict Ω
  have hsm := stronglyMeasurable_coe_lp (jointRepCLM T d Ω u)
  have hf : AEStronglyMeasurable (jointRepCLM T d Ω u) (μ.prod ν) := hsm.aestronglyMeasurable
  calc essSup (fun t ↦ essSup (fun x ↦ ‖(jointRepCLM T d Ω u) (t, x)‖ₑ) ν) μ
      = eLpNorm (fun t ↦ eLpNorm (fun x ↦ (jointRepCLM T d Ω u) (t, x)) ⊤ ν) ⊤ μ := by
        rw [eLpNorm_exponent_top hf.eLpNorm_prod_right, eLpNormEssSup]
        congr 1; ext t; rw [eNorm_eq_self]
        have ht : AEStronglyMeasurable (fun x ↦ (jointRepCLM T d Ω u) (t, x)) ν :=
          (hsm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        rw [eLpNorm_exponent_top ht, eLpNormEssSup]
    _ = eLpNorm (jointRepCLM T d Ω u) ⊤ (μ.prod ν) :=
        (TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (p := ⊤) hf).symm
    _ = essSup (fun p ↦ ‖(jointRepCLM T d Ω u) p‖ₑ) (μ.prod ν) := by
        rw [eLpNorm_exponent_top hf, eLpNormEssSup]

/-- Fourth essential-supremum identity: $\|\Gamma u\|_{L^\infty([-T, 0] \times \Omega)^d}$ equals
the temporal essential supremum of the spatial $L^\infty(\Omega)^d$ slice norm. -/
theorem norm_jointRepCLM_eq_essSup_lpNorm (T : ℝ) {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    ‖jointRepCLM T d Ω u‖ =
      (essSup (fun t : ℝ ↦
          ‖lpNorm (fun x ↦ (jointRepCLM T d Ω u) (t, x)) ⊤
            (MeasureTheory.volume.restrict Ω)‖ₑ) (μTime T)).toReal := by
  rw [norm_jointRepCLM_eq_essSup, ← essSup_t_essSup_x_jointRepCLM]; congr 1
  refine essSup_congr_ae ?_
  filter_upwards [jointRepCLM_slice_ae T u, ae_restrict_mem measurableSet_Icc] with t ht hmemt
  obtain ⟨_, hmlp, _⟩ := ht hmemt
  rw [lpNorm, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hmlp.eLpNorm_lt_top.ne, eLpNorm_exponent_top hmlp.aestronglyMeasurable,
    eLpNormEssSup]

/-- Fifth essential-supremum identity: $\|\Gamma u\|_{L^\infty([-T, 0] \times \Omega)^d}$ equals
the temporal essential supremum of $\|u(t)\|_{L^\infty(\Omega)^d}$. -/
theorem norm_jointRepCLM_eq_essSup_slice_norm (T : ℝ) {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    ‖jointRepCLM T d Ω u‖ =
      (essSup (fun t : ℝ ↦
          if ht : t ∈ Set.Icc (-T) (0 : ℝ) then ‖u ⟨t, ht⟩‖ₑ else 0) (μTime T)).toReal := by
  rw [norm_jointRepCLM_eq_essSup, ← essSup_t_essSup_x_jointRepCLM]; congr 1
  refine essSup_congr_ae ?_
  filter_upwards [jointRepCLM_slice_ae T u, ae_restrict_mem measurableSet_Icc] with t ht hmemt
  obtain ⟨hae, hmlp, _⟩ := ht hmemt; simp only [hmemt, ↓reduceDIte]
  rw [← eLpNormEssSup, ← eLpNorm_exponent_top hmlp.aestronglyMeasurable, eLpNorm_congr_ae hae,
    ← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]

/-- Subtype-measure form of the fifth essential-supremum identity over $[-T, 0]$. -/
theorem norm_jointRepCLM_eq_essSup_subtype {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    ‖jointRepCLM T d Ω u‖ =
      (essSup (fun t : Set.Icc (-T) (0 : ℝ) ↦ ‖u t‖ₑ)
        (Measure.comap Subtype.val MeasureTheory.volume)).toReal := by
  rw [norm_jointRepCLM_eq_essSup_slice_norm]; congr 1
  have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (-T) (0 : ℝ) → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hmap : Measure.map Subtype.val
      (Measure.comap (Subtype.val : Set.Icc (-T) (0 : ℝ) → ℝ) MeasureTheory.volume) = μTime T := by
    rw [hemb.map_comap, Subtype.range_coe, μTime_def]
  rw [← hmap, hemb.essSup_map_measure]
  exact essSup_congr_ae (Eventually.of_forall fun t ↦ by
    simp only [Function.comp_apply, dite_eq_left_of_eq_true (eq_true t.2)])

/-- Sixth identity (isometry of $\Gamma$): for $0 < T$,
$\|\Gamma u\|_{L^\infty([-T, 0] \times \Omega)^d} = \|u\|_{C^0([-T, 0], L^\infty(\Omega)^d)}$. -/
theorem norm_jointRepCLM {T : ℝ} (hT : 0 < T) (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    ‖jointRepCLM T d Ω u‖ = ‖u‖ := by
  refine le_antisymm (norm_jointRepCLM_apply_le T u) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have hne : (Set.univ : Set (Set.Icc (-T) (0 : ℝ))).Nonempty := ⟨⟨0, by linarith, le_rfl⟩, trivial⟩
  obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMaxOn hne u.continuous.norm.continuousOn
  have ht₀_eq : ‖u t₀‖ = ‖u‖ :=
    le_antisymm (u.norm_coe_le_norm t₀) ((u.norm_le (norm_nonneg (u t₀))).mpr fun _ ↦ ht₀ trivial)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp u.continuous.norm.continuousAt ε hε
  let f : ℝ → ℝ≥0∞ := fun t ↦ if ht : t ∈ Set.Icc (-T) (0 : ℝ) then ‖u ⟨t, ht⟩‖ₑ else 0
  have hex : ∃ t ∈ Metric.ball t₀.1 δ, f t ≤ essSup f (μTime T) ∧ t ∈ Set.Icc (-T) (0 : ℝ) := by
    by_contra hnot; push Not at hnot
    exact μTime_ball_ne_zero hT t₀ hδpos (measure_mono_null (fun t htball ↦ by
      simp only [mem_ofPred_eq, not_and]; exact hnot t htball)
      (ae_iff.mp ((ae_le_essSup (f := f)).and (ae_restrict_mem measurableSet_Icc))))
  obtain ⟨t, htball, hft, htIcc⟩ := hex
  have hd : dist (⟨t, htIcc⟩ : Set.Icc (-T) (0 : ℝ)) t₀ < δ := htball
  have := abs_lt.mp (Real.dist_eq (‖u ⟨t, htIcc⟩‖) (‖u t₀‖) ▸ hδ hd)
  have hfin : essSup f (μTime T) ≠ ⊤ :=
    ((essSup_le_of_ae_le (ENNReal.ofReal ‖u‖) (Eventually.of_forall fun s ↦ by
      dsimp [f]; split_ifs with hs
      exacts [ofReal_norm (u ⟨s, hs⟩) ▸ ENNReal.ofReal_le_ofReal (u.norm_coe_le_norm _),
        zero_le])).trans_lt ENNReal.ofReal_lt_top).ne
  have hle_ess := ENNReal.toReal_mono hfin (show ENNReal.ofReal ‖u ⟨t, htIcc⟩‖ ≤ essSup f (μTime T)
    by rw [ofReal_norm]; simpa only [f, dite_eq_left_of_eq_true (eq_true htIcc)] using hft)
  rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hle_ess
  rw [norm_jointRepCLM_eq_essSup_slice_norm]; linarith [ht₀_eq]

/-! ### 3. Bochner-product $L^2$ isometric isomorphism $\Phi$ and commutative diagram -/

/-- Bounded spatial domain implies finiteness of the restricted Lebesgue measure on $\Omega$. -/
theorem isFiniteMeasure_restrict_of_isBounded {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded Ω) :
    IsFiniteMeasure (MeasureTheory.volume.restrict Ω) := by
  have : Fact (MeasureTheory.volume Ω < ⊤) := ⟨hΩ.measure_lt_top⟩
  infer_instance

private noncomputable def lpTopToLpTwoCLM {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (m : Measure α) [IsFiniteMeasure m] :
    MeasureTheory.Lp E ⊤ m →L[ℝ] MeasureTheory.Lp E 2 m :=
  let toL2 (g : MeasureTheory.Lp E ⊤ m) : MeasureTheory.Lp E 2 m :=
    ((Lp.memLp g).mono_exponent (p := 2) le_top).toLp g
  have hcoe (g : MeasureTheory.Lp E ⊤ m) : (toL2 g : α → E) =ᵐ[m] g :=
    ((Lp.memLp g).mono_exponent (p := 2) le_top).coeFn_toLp
  LinearMap.mkContinuous
    { toFun := toL2
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [hcoe (f + g), Lp.coeFn_add f g, Lp.coeFn_add (toL2 f) (toL2 g),
          hcoe f, hcoe g] with _ hfg hadd₁ hadd₂ hf hg
        rw [hfg, hadd₁, hadd₂, Pi.add_apply, Pi.add_apply, hf, hg]
      map_smul' := fun c f ↦ Lp.ext <| by
        simp only [RingHom.id_apply]
        filter_upwards [hcoe (c • f), Lp.coeFn_smul c f, Lp.coeFn_smul c (toL2 f), hcoe f] with
          _ hcf hsm₁ hsm₂ hf
        rw [hcf, hsm₁, hsm₂, Pi.smul_apply, Pi.smul_apply, hf] }
    (Real.sqrt (m.real Set.univ)) fun g ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖toL2 g‖ ^ 2 ≤ (Real.sqrt (m.real Set.univ) * ‖g‖) ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq (toL2 g), mul_pow, Real.sq_sqrt measureReal_nonneg]
        refine (integral_mono_ae (((Lp.memLp (toL2 g)).integrable_norm_rpow two_ne_zero
          ENNReal.ofNat_ne_top).congr (Eventually.of_forall fun _ ↦ by simp))
          (integrable_const (‖g‖ ^ 2)) ?_).trans_eq (by simp [smul_eq_mul])
        filter_upwards [hcoe g, Lp.ae_norm_le_norm_top g] with x hx hle
        exact sq_le_sq' (by linarith [norm_nonneg (toL2 g x), norm_nonneg g]) (hx ▸ hle)
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (norm_nonneg (toL2 g)), abs_of_nonneg (by positivity)] at habs

private theorem lpTopToLpTwoCLM_ae_eq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (m : Measure α) [IsFiniteMeasure m]
    (g : MeasureTheory.Lp E ⊤ m) : (lpTopToLpTwoCLM m g : α → E) =ᵐ[m] g :=
  ((Lp.memLp g).mono_exponent (p := 2) le_top).coeFn_toLp

/-- Canonical continuous linear inclusion $L^\infty(\Omega)^d \hookrightarrow L^2(\Omega)^d$ on a
finite-measure domain $\Omega$. -/
noncomputable def inclSpatialLinftyToL2 (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (MeasureTheory.volume.restrict Ω)] :
    SpatialLp d Ω →L[ℝ] SpatialL2 d Ω :=
  lpTopToLpTwoCLM (MeasureTheory.volume.restrict Ω)

/-- Canonical continuous linear inclusion $C^0([-T, 0], L^\infty(\Omega)^d) \hookrightarrow
C^0([-T, 0], L^2(\Omega)^d)$ on a finite-measure domain $\Omega$. -/
noncomputable def inclC0LinftyToC0L2 (T : ℝ) (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (MeasureTheory.volume.restrict Ω)] :
    C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω) →L[ℝ] C(Set.Icc (-T) (0 : ℝ), SpatialL2 d Ω) :=
  let L := inclSpatialLinftyToL2 d Ω
  LinearMap.mkContinuous
    { toFun := fun u ↦ (⟨L, L.continuous⟩ : C(SpatialLp d Ω, SpatialL2 d Ω)).comp u
      map_add' := fun _ _ ↦ by ext t; simp
      map_smul' := fun _ _ ↦ by ext t; simp }
    ‖L‖ fun u ↦ (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦
      (L.le_opNorm (u t)).trans (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm t) (norm_nonneg L))

/-- Canonical continuous linear inclusion $C^0([-T, 0], L^2(\Omega)^d) \hookrightarrow
L^2([-T, 0], L^2(\Omega)^d)$. -/
noncomputable def inclC0L2ToBochnerL2 (T : ℝ) (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    C(Set.Icc (-T) (0 : ℝ), SpatialL2 d Ω) →L[ℝ] BochnerL2 T d Ω :=
  (lpTopToLpTwoCLM (μTime T)).comp
    ((LinftyPtw.iotaRestrictCLM measurableSet_Icc MeasureTheory.volume).comp
      LinftyPtw.ofContinuousMapCLM)

/-- Canonical continuous linear inclusion $L^\infty([-T, 0] \times \Omega)^d \hookrightarrow
L^2([-T, 0] \times \Omega)^d$ on a finite-measure domain $\Omega$. -/
noncomputable def inclJointLinftyToJointL2 (T : ℝ) (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (MeasureTheory.volume.restrict Ω)] :
    JointSpaceLp T d Ω →L[ℝ] JointSpaceL2 T d Ω :=
  lpTopToLpTwoCLM ((μTime T).prod (MeasureTheory.volume.restrict Ω))

private noncomputable def unfoldSimpleFun {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (sf : SimpleFunc ℝ (SpatialL2 d Ω)) (p : ℝ × EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  (sf p.1 : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) p.2

private theorem stronglyMeasurable_unfoldSimpleFun {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (sf : SimpleFunc ℝ (SpatialL2 d Ω)) : StronglyMeasurable (unfoldSimpleFun sf) := by
  have heq : unfoldSimpleFun sf = ∑ w ∈ sf.range, ((sf ⁻¹' {w}) ×ˢ Set.univ).indicator
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (w : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) q.2) := by
    ext p; rw [Finset.sum_apply, Finset.sum_eq_single (sf p.1)]
    · simp [unfoldSimpleFun]
    · intro w _ hne; simp [hne.symm]
    · exact fun hnot ↦ absurd (sf.mem_range_self p.1) hnot
  rw [heq]
  exact Finset.stronglyMeasurable_sum sf.range fun w _ ↦
    StronglyMeasurable.indicator ((stronglyMeasurable_coe_lp w).comp_measurable measurable_snd)
      ((sf.measurableSet_preimage {w}).prod MeasurableSet.univ)

private theorem eLpNorm_unfoldSimpleFun {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (sf : SimpleFunc ℝ (SpatialL2 d Ω)) :
    eLpNorm (unfoldSimpleFun sf) 2 ((μTime T).prod (MeasureTheory.volume.restrict Ω)) =
      eLpNorm sf 2 (μTime T) := by
  rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm
    (stronglyMeasurable_unfoldSimpleFun sf).aestronglyMeasurable,
    ← eLpNorm_eNorm sf sf.stronglyMeasurable.aestronglyMeasurable]
  have hfun : (fun t ↦ eLpNorm (fun y ↦ unfoldSimpleFun sf (t, y)) 2
      (MeasureTheory.volume.restrict Ω)) = fun t ↦ ‖sf t‖ₑ := funext fun t ↦ by
    change eLpNorm (sf t) 2 (MeasureTheory.volume.restrict Ω) = ‖sf t‖ₑ
    rw [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (sf t))]
  rw [hfun]

private theorem memLp_unfoldSimpleFun {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (s : MeasureTheory.Lp.simpleFunc (SpatialL2 d Ω) 2 (μTime T)) :
    MemLp (unfoldSimpleFun (MeasureTheory.Lp.simpleFunc.toSimpleFunc s)) 2
      ((μTime T).prod (MeasureTheory.volume.restrict Ω)) := by
  rw [memLp_iff, eLpNorm_unfoldSimpleFun]; exact (Lp.simpleFunc.memLp s).eLpNorm_lt_top

private theorem norm_toLp_unfoldSimpleFun {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (s : MeasureTheory.Lp.simpleFunc (SpatialL2 d Ω) 2 (μTime T)) :
    ‖(memLp_unfoldSimpleFun s).toLp _‖ = ‖s‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (memLp_unfoldSimpleFun s).coeFn_toLp, eLpNorm_unfoldSimpleFun,
    ← MeasureTheory.Lp.simpleFunc.norm_toSimpleFunc]

private noncomputable def bochnerSimpleToJointCLM (T : ℝ) (d : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    MeasureTheory.Lp.simpleFunc (SpatialL2 d Ω) 2 (μTime T) →L[ℝ] JointSpaceL2 T d Ω :=
  LinearMap.mkContinuous
    { toFun := fun s ↦ (memLp_unfoldSimpleFun s).toLp _
      map_add' := fun s₁ s₂ ↦ Lp.ext <| (memLp_unfoldSimpleFun (s₁ + s₂)).coeFn_toLp.trans <|
        (ae_eq_of_slice_ae_eq (stronglyMeasurable_unfoldSimpleFun _).aestronglyMeasurable
          ((stronglyMeasurable_unfoldSimpleFun _).add
            (stronglyMeasurable_unfoldSimpleFun _)).aestronglyMeasurable <|
          (MeasureTheory.Lp.simpleFunc.add_toSimpleFunc s₁ s₂).mono fun _ ht ↦ by
            dsimp [unfoldSimpleFun]; rw [ht, Pi.add_apply]; exact Lp.coeFn_add _ _).trans <|
        (((memLp_unfoldSimpleFun s₁).coeFn_toLp.add
          (memLp_unfoldSimpleFun s₂).coeFn_toLp).symm.trans (Lp.coeFn_add _ _).symm)
      map_smul' := fun c s ↦ Lp.ext <| by
        simp only [RingHom.id_apply]
        exact (memLp_unfoldSimpleFun (c • s)).coeFn_toLp.trans <|
          (ae_eq_of_slice_ae_eq (stronglyMeasurable_unfoldSimpleFun _).aestronglyMeasurable
            ((stronglyMeasurable_unfoldSimpleFun _).const_smul c).aestronglyMeasurable <|
            (MeasureTheory.Lp.simpleFunc.smul_toSimpleFunc c s).mono fun _ ht ↦ by
              dsimp [unfoldSimpleFun]; rw [ht, Pi.smul_apply]; exact Lp.coeFn_smul c _).trans <|
          (((memLp_unfoldSimpleFun s).coeFn_toLp.const_smul c).symm.trans
            (Lp.coeFn_smul c _).symm) }
    1 fun s ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using (norm_toLp_unfoldSimpleFun s).le

private noncomputable def bochnerToJointCLM (T : ℝ) (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    BochnerL2 T d Ω →L[ℝ] JointSpaceL2 T d Ω :=
  (bochnerSimpleToJointCLM T d Ω).extend
    (MeasureTheory.Lp.simpleFunc.coeToLp ℝ (SpatialL2 d Ω) ℝ)

private theorem bochnerToJointCLM_coe_simpleFunc {T : ℝ} {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (s : MeasureTheory.Lp.simpleFunc (SpatialL2 d Ω) 2 (μTime T)) :
    bochnerToJointCLM T d Ω (s : BochnerL2 T d Ω) = bochnerSimpleToJointCLM T d Ω s :=
  (bochnerSimpleToJointCLM T d Ω).extend_eq
    (MeasureTheory.Lp.simpleFunc.denseRange (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top)
    MeasureTheory.Lp.simpleFunc.isUniformInducing s

private noncomputable def bochnerToJointLI (T : ℝ) (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    BochnerL2 T d Ω →ₗᵢ[ℝ] JointSpaceL2 T d Ω where
  toLinearMap := (bochnerToJointCLM T d Ω).toLinearMap
  norm_map' v := by
    have hd := MeasureTheory.Lp.simpleFunc.denseRange
      (E := SpatialL2 d Ω) (p := (2 : ℝ≥0∞)) (μ := μTime T) ENNReal.ofNat_ne_top
    refine congrFun (hd.equalizer (bochnerToJointCLM T d Ω).continuous.norm continuous_norm ?_) v
    ext s; simp only [Function.comp_apply, bochnerToJointCLM_coe_simpleFunc]
    exact norm_toLp_unfoldSimpleFun s

private theorem bochnerToJointCLM_indicator_rect {T : ℝ} {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {A : Set ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hνB : MeasureTheory.volume.restrict Ω B < ⊤) (c : Fin d → ℝ) :
    indicatorConstLp 2 (hA.prod hB)
        (by rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top (measure_lt_top _ A) hνB).ne) c ∈
      (bochnerToJointCLM T d Ω).range := by
  classical
  let w : SpatialL2 d Ω := indicatorConstLp 2 hB hνB.ne c
  let s : MeasureTheory.Lp.simpleFunc (SpatialL2 d Ω) 2 (μTime T) :=
    MeasureTheory.Lp.simpleFunc.indicatorConst 2 hA (measure_ne_top (μTime T) A) w
  refine ⟨(s : BochnerL2 T d Ω), ?_⟩
  change bochnerToJointCLM T d Ω (s : BochnerL2 T d Ω) = _
  rw [bochnerToJointCLM_coe_simpleFunc]
  refine Lp.ext ((memLp_unfoldSimpleFun s).coeFn_toLp.trans <|
    (ae_eq_of_slice_ae_eq (stronglyMeasurable_unfoldSimpleFun _).aestronglyMeasurable
      (stronglyMeasurable_const.indicator (hA.prod hB)).aestronglyMeasurable ?_).trans
      indicatorConstLp_coeFn.symm)
  have hind_ae : ((s : BochnerL2 T d Ω) : ℝ → SpatialL2 d Ω) =ᵐ[μTime T] A.indicator (fun _ ↦ w) :=
    (MeasureTheory.Lp.simpleFunc.coe_indicatorConst hA (measure_ne_top (μTime T) A) w) ▸
      indicatorConstLp_coeFn
  filter_upwards [MeasureTheory.Lp.simpleFunc.toSimpleFunc_eq_toFun s, hind_ae] with t hsf hind
  by_cases ht : t ∈ A
  · rw [Set.indicator_of_mem ht] at hind
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hB) (hμs := hνB.ne) (c := c)] with x hx
    dsimp [unfoldSimpleFun]; rw [hsf.trans hind, hx, Set.indicator_apply, Set.indicator_apply]
    simp [ht]
  · rw [Set.indicator_of_notMem ht] at hind
    filter_upwards [Lp.coeFn_zero (Fin d → ℝ) 2 (MeasureTheory.volume.restrict Ω)] with x hx
    dsimp [unfoldSimpleFun]; rw [hsf.trans hind, hx, Pi.zero_apply, Set.indicator_of_notMem]
    simp [ht]

private theorem surjective_bochnerToJointLI (T : ℝ) (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Function.Surjective (bochnerToJointLI T d Ω) := by
  let μ := μTime T; let ν := MeasureTheory.volume.restrict Ω
  let mR : MeasurableSpace ℝ := inferInstance
  let mE : MeasurableSpace (EuclideanSpace ℝ (Fin d)) := inferInstance
  let C : Set (Set ℝ) := {A | MeasurableSet A}
  let D : Set (Set (EuclideanSpace ℝ (Fin d))) := {B | MeasurableSet B ∧ ν B < ⊤}
  let S : Set (Set (ℝ × EuclideanSpace ℝ (Fin d))) := Set.image2 (· ×ˢ ·) C D
  have hC_span : IsCountablySpanning C := isCountablySpanning_measurableSet
  have hD_span : IsCountablySpanning D :=
    ⟨spanningSets ν, fun n ↦ ⟨measurableSet_spanningSets ν n, measure_spanningSets_lt_top ν n⟩,
      iUnion_spanningSets ν⟩
  have hgenD : mE = MeasurableSpace.generateFrom D := by
    refine le_antisymm (fun E hE ↦ ?_) (MeasurableSpace.generateFrom_le fun B hB ↦ hB.1)
    rw [show E = ⋃ n, E ∩ spanningSets ν n by
      rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]]
    exact MeasurableSet.iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom
      ⟨hE.inter (measurableSet_spanningSets ν n),
        (measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top ν n)⟩
  have hgen : @Prod.instMeasurableSpace ℝ (EuclideanSpace ℝ (Fin d)) mR mE =
      MeasurableSpace.generateFrom S := by
    rw [show mR = MeasurableSpace.generateFrom C from
      MeasurableSpace.generateFrom_measurableSet.symm, hgenD]
    exact generateFrom_prod_eq hC_span hD_span
  have hpi : IsPiSystem S := by
    rintro s₁ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ s₂ ⟨A₂, hA₂, B₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, show MeasurableSet (A₁ ∩ A₂) from MeasurableSet.inter hA₁ hA₂, B₁ ∩ B₂,
      ⟨MeasurableSet.inter hB₁.1 hB₂.1, (measure_mono Set.inter_subset_left).trans_lt hB₁.2⟩,
      Set.prod_inter_prod.symm⟩
  have hdense := TauCeti.topologicalClosure_span_indicatorConstLp_eq_top_of_isPiSystem
    (X := ℝ × EuclideanSpace ℝ (Fin d))
    (m := @Prod.instMeasurableSpace ℝ (EuclideanSpace ℝ (Fin d)) mR mE) (μ := μ.prod ν)
    hgen hpi (hC_span.prod hD_span) (by
      rintro _ ⟨A, _, B, hB, rfl⟩; rw [Measure.prod_prod]
      exact (ENNReal.mul_lt_top (measure_lt_top μ A) hB.2).ne)
  let R : Submodule ℝ (JointSpaceL2 T d Ω) := (bochnerToJointCLM T d Ω).range
  have hR_closed : IsClosed (R : Set (JointSpaceL2 T d Ω)) :=
    (bochnerToJointLI T d Ω).isometry.isUniformInducing.isComplete_range.isClosed
  let sglCLM (i : Fin d) := ContinuousLinearMap.single ℝ (fun _ : Fin d ↦ ℝ) i
  have hcoord (i : Fin d) (g : MeasureTheory.Lp ℝ 2 (μ.prod ν)) :
      (sglCLM i).compLpL 2 (μ.prod ν) g ∈ R := by
    let Lᵢ := (sglCLM i).compLpL 2 (μ.prod ν)
    let K : Submodule ℝ (MeasureTheory.Lp ℝ 2 (μ.prod ν)) := R.comap Lᵢ.toLinearMap
    have hK_top : K = ⊤ := top_unique <| by
      rw [← hdense]
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (hR_closed.preimage Lᵢ.continuous)
      rintro g ⟨_, ⟨A, hA, B, hB, rfl⟩, hgeq⟩
      let eᵢ : Fin d → ℝ := Pi.single i 1
      have hμAB : (μ.prod ν) (A ×ˢ B) ≠ ⊤ := by
        rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top (measure_lt_top μ A) hB.2).ne
      have heq : Lᵢ g = indicatorConstLp 2 (hA.prod hB.1) hμAB eᵢ := Lp.ext <| by
        filter_upwards [(sglCLM i).coeFn_compLpL g,
          hgeq ▸ indicatorConstLp_coeFn (p := 2) (hs := hA.prod hB.1) (hμs := hμAB) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (p := 2) (hs := hA.prod hB.1) (hμs := hμAB) (c := eᵢ)] with
          p hp h1 h2
        rw [hp, h1, h2]; by_cases hmem : p ∈ A ×ˢ B <;> simp [hmem, sglCLM, eᵢ]
      exact Submodule.mem_comap.mpr (heq.symm ▸ bochnerToJointCLM_indicator_rect hA hB.1 hB.2 eᵢ)
    exact Submodule.mem_comap.mp (hK_top ▸ Submodule.mem_top : g ∈ K)
  intro F
  let projCLM (i : Fin d) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i
  have hF_sum : F = ∑ i : Fin d,
      (sglCLM i).compLpL 2 (μ.prod ν) ((projCLM i).compLpL 2 (μ.prod ν) F) := Lp.ext <| by
    have hsum_ae (i : Fin d) :
        ((sglCLM i).compLpL 2 (μ.prod ν) ((projCLM i).compLpL 2 (μ.prod ν) F) :
          ℝ × EuclideanSpace ℝ (Fin d) → Fin d → ℝ) =ᵐ[μ.prod ν] fun p ↦ Pi.single i (F p i) := by
      filter_upwards [(sglCLM i).coeFn_compLpL ((projCLM i).compLpL 2 (μ.prod ν) F),
        (projCLM i).coeFn_compLpL F] with p hp₁ hp₂
      rw [hp₁, hp₂]; rfl
    have hall : (∑ i : Fin d, (sglCLM i).compLpL 2 (μ.prod ν)
        ((projCLM i).compLpL 2 (μ.prod ν) F) : JointSpaceL2 T d Ω) =ᵐ[μ.prod ν]
        ∑ i : Fin d, fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Pi.single i (F p i) := by
      clear hcoord hR_closed hdense
      induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
      | empty => simpa using Lp.coeFn_zero (Fin d → ℝ) 2 (μ.prod ν)
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (Lp.coeFn_add _ _).trans ((hsum_ae a).add ih)
    filter_upwards [hall] with p hp; rw [hp, Finset.sum_apply]; ext j; simp [Pi.single_apply]
  rw [hF_sum]; exact R.sum_mem fun i _ ↦ hcoord i _

/-- Linear isometric equivalence $\Phi : L^2([-T, 0], L^2(\Omega)^d) \simeq
L^2([-T, 0] \times \Omega)^d$ identifying Bochner and joint space-time $L^2$ spaces. -/
noncomputable def bochnerL2EquivJointL2 (T : ℝ) (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    BochnerL2 T d Ω ≃ₗᵢ[ℝ] JointSpaceL2 T d Ω :=
  LinearIsometryEquiv.ofSurjective (bochnerToJointLI T d Ω) (surjective_bochnerToJointLI T d Ω)

private theorem ae_tsum_ne_top_of_lintegral_le {μ : Measure ℝ} {f : ℕ → ℝ → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (hle : ∀ n, (∫⁻ t, f n t ∂μ) ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ n)) :
    ∀ᵐ t ∂μ, (∑' n, f n t) ≠ ⊤ := by
  have hm : Measurable (fun t ↦ ∑' n, f n t) := by
    rw [show (fun t ↦ ∑' n, f n t) = fun t ↦ ⨆ N : ℕ, ∑ n ∈ Finset.range N, f n t from
      funext fun _ ↦ ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup fun N ↦ Finset.measurable_sum (Finset.range N) fun n _ ↦ hf n
  refine (ae_lt_top hm (ne_of_lt ?_)).mono fun _ ht ↦ ht.ne
  rw [lintegral_tsum fun n ↦ (hf n).aemeasurable]
  refine (tsum_le_tsum hle).trans_lt ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    (summable_geometric_of_lt_one (by positivity) (by norm_num))]
  exact ENNReal.ofReal_lt_top

private theorem tendsto_of_tsum_ne_top_sq {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} {u₀ : E} {f : ℕ → ℝ≥0∞} (hfin : (∑' n, f n) ≠ ⊤)
    (heq : ∀ n, (f n).toReal = ‖u n - u₀‖ ^ 2) : Tendsto u atTop (𝓝 u₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun n ↦ ‖u n - u₀‖ ^ 2) atTop (𝓝 0) :=
    (ENNReal.toReal_zero ▸ (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin)).congr heq
  exact (Real.sqrt_zero ▸ Real.continuous_sqrt.continuousAt.tendsto.comp h0).congr
    fun _ ↦ Real.sqrt_sq (norm_nonneg _)

/-- Slice characterization of $\Phi$: for any $v \in L^2([-T, 0], L^2(\Omega)^d)$, for a.e.
$t \in [-T, 0]$, the $t$-slice of $\Phi v$ belongs to $L^2(\Omega)^d$ and equals $v(t)$. -/
theorem bochnerL2EquivJointL2_slice_ae {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (v : BochnerL2 T d Ω) :
    ∀ᵐ t ∂μTime T,
      ∃ h : MemLp (fun x ↦ bochnerL2EquivJointL2 T d Ω v (t, x)) 2
        (MeasureTheory.volume.restrict Ω), h.toLp _ = v t := by
  let μ := μTime T; let ν := MeasureTheory.volume.restrict Ω
  let F : JointSpaceL2 T d Ω := bochnerL2EquivJointL2 T d Ω v
  have hd := MeasureTheory.Lp.simpleFunc.denseRange
    (E := SpatialL2 d Ω) (p := (2 : ℝ≥0∞)) (μ := μ) ENNReal.ofNat_ne_top
  have hex (n : ℕ) : ∃ s : MeasureTheory.Lp.simpleFunc (SpatialL2 d Ω) 2 μ,
      ‖(s : BochnerL2 T d Ω) - v‖ < (1 / 2 : ℝ) ^ n := by
    obtain ⟨_, ⟨s', rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp (hd v) ((1 / 2 : ℝ) ^ n) (by positivity)
    rw [dist_eq_norm, norm_sub_rev] at hdist; exact ⟨s', hdist⟩
  choose s hs using hex
  have hsq_le (n : ℕ) : ‖(s n : BochnerL2 T d Ω) - v‖ ^ 2 ≤ (1 / 4 : ℝ) ^ n :=
    (sq_le_sq' (by linarith [norm_nonneg ((s n : BochnerL2 T d Ω) - v), (hs n).le])
      (hs n).le).trans_eq (by rw [← pow_mul, mul_comm, pow_mul]; norm_num)
  have hfin₁ := ae_tsum_ne_top_of_lintegral_le (μ := μ)
    (f := fun n t ↦ ‖((s n : BochnerL2 T d Ω) - v) t‖ₑ ^ 2)
    (fun n ↦ ((stronglyMeasurable_coe_lp ((s n : BochnerL2 T d Ω) - v)).eNorm).pow_const 2)
    fun n ↦ by
      let Dₙ : BochnerL2 T d Ω := (s n : BochnerL2 T d Ω) - v
      have hlint : (∫⁻ t, ‖Dₙ t‖ₑ ^ 2 ∂μ) = eLpNorm Dₙ 2 μ ^ 2 := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable Dₙ)]
        simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast, Nat.cast_ofNat,
          ← ENNReal.rpow_mul, inv_mul_cancel₀ (two_ne_zero' ℝ), ENNReal.rpow_one]; rfl
      rw [hlint, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top Dₙ), ← Lp.norm_def,
        ← ENNReal.ofReal_pow (norm_nonneg Dₙ)]
      exact ENNReal.ofReal_le_ofReal (hsq_le n)
  have hG_slice_sm (n : ℕ) (t : ℝ) : AEStronglyMeasurable
      (fun x ↦ (bochnerL2EquivJointL2 T d Ω (s n) - F) (t, x)) ν :=
    ((stronglyMeasurable_coe_lp _).comp_measurable
      ((measurable_const (a := t)).prodMk measurable_id)).aestronglyMeasurable
  have hfin₂ := ae_tsum_ne_top_of_lintegral_le (μ := μ)
    (f := fun n t ↦ eLpNorm (fun x ↦ ‖(bochnerL2EquivJointL2 T d Ω (s n) - F) (t, x)‖ₑ) 2 ν ^ 2)
    (fun n ↦ (Measurable.eLpNorm_prod_right (p := 2) (ν := ν)
      (stronglyMeasurable_coe_lp (bochnerL2EquivJointL2 T d Ω (s n) - F)).eNorm).pow_const 2)
    fun n ↦ by
      let Gₙ : JointSpaceL2 T d Ω := bochnerL2EquivJointL2 T d Ω (s n) - F
      have heq_norm : ‖Gₙ‖ = ‖(s n : BochnerL2 T d Ω) - v‖ := by
        simpa [Gₙ, F, map_sub] using
          (bochnerL2EquivJointL2 T d Ω).norm_map ((s n : BochnerL2 T d Ω) - v)
      have hlint : (∫⁻ t, eLpNorm (fun x ↦ ‖Gₙ (t, x)‖ₑ) 2 ν ^ 2 ∂μ) =
          eLpNorm Gₙ 2 (μ.prod ν) ^ 2 := by
        simp_rw [show ∀ t, eLpNorm (fun x ↦ ‖Gₙ (t, x)‖ₑ) 2 ν = eLpNorm (fun x ↦ Gₙ (t, x)) 2 ν
          from fun t ↦ eLpNorm_eNorm _ (hG_slice_sm n t)]
        rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (p := 2) (Lp.aestronglyMeasurable Gₙ),
          eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
            (Lp.aestronglyMeasurable Gₙ).eLpNorm_prod_right]
        simp only [eNorm_eq_self, ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast,
          Nat.cast_ofNat, ← ENNReal.rpow_mul, inv_mul_cancel₀ (two_ne_zero' ℝ), ENNReal.rpow_one]
        rfl
      rw [hlint, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top Gₙ), ← Lp.norm_def, heq_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hsq_le n)
  have hsimple_ae : ∀ᵐ t ∂μ, ∀ n : ℕ,
      (fun x ↦ bochnerL2EquivJointL2 T d Ω (s n) (t, x)) =ᵐ[ν] (s n : BochnerL2 T d Ω) t := by
    rw [ae_all_iff]; intro n
    have hcoe_fn : (bochnerL2EquivJointL2 T d Ω (s n) :
        ℝ × EuclideanSpace ℝ (Fin d) → Fin d → ℝ) =ᵐ[μ.prod ν]
        unfoldSimpleFun (MeasureTheory.Lp.simpleFunc.toSimpleFunc (s n)) := by
      rw [show (bochnerL2EquivJointL2 T d Ω (s n) : JointSpaceL2 T d Ω) =
        bochnerSimpleToJointCLM T d Ω (s n) from bochnerToJointCLM_coe_simpleFunc (s n)]
      exact (memLp_unfoldSimpleFun (s n)).coeFn_toLp
    filter_upwards [Measure.ae_ae_of_ae_prod hcoe_fn,
      MeasureTheory.Lp.simpleFunc.toSimpleFunc_eq_toFun (s n)] with t ht hsf
    exact EventuallyEq.trans ht (Eventually.of_forall fun _ ↦ by dsimp [unfoldSimpleFun]; rw [hsf])
  have hsub_ae : ∀ᵐ t ∂μ, ∀ n : ℕ,
      ((s n : BochnerL2 T d Ω) - v) t = (s n : BochnerL2 T d Ω) t - v t ∧
      (fun x ↦ (bochnerL2EquivJointL2 T d Ω (s n) - F) (t, x)) =ᵐ[ν]
        fun x ↦ bochnerL2EquivJointL2 T d Ω (s n) (t, x) - F (t, x) := by
    rw [ae_all_iff]; exact fun n ↦ (Lp.coeFn_sub (s n : BochnerL2 T d Ω) v).and
      (Measure.ae_ae_of_ae_prod (Lp.coeFn_sub (bochnerL2EquivJointL2 T d Ω (s n)) F))
  filter_upwards [(Lp.memLp F).ae_memLp_prod_right, hsimple_ae, hsub_ae, hfin₁, hfin₂] with
    t hF_mlp hsimp hsub ht₁ ht₂
  refine ⟨hF_mlp, tendsto_nhds_unique (tendsto_of_tsum_ne_top_sq ht₂ fun n ↦ ?_)
    (tendsto_of_tsum_ne_top_sq ht₁ fun n ↦ by
      rw [(hsub n).1, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ENNReal.toReal_ofReal (sq_nonneg _)])⟩
  rw [eLpNorm_eNorm _ (hG_slice_sm n t),
    eLpNorm_congr_ae ((hsub n).2.trans (((hsimp n).sub hF_mlp.coeFn_toLp.symm).trans
      (Lp.coeFn_sub _ _).symm)),
    ENNReal.toReal_pow, ← Lp.norm_def]

/-- Commutativity of the $C^0$/$L^\infty$/$L^2$ diagram: for every
$u \in C^0([-T, 0], L^\infty(\Omega)^d)$ on a finite-measure domain $\Omega$, mapping $u$ down to
$L^2([-T, 0], L^2(\Omega)^d)$ and applying $\Phi$ agrees with $\Gamma u$ included into
$L^2([-T, 0] \times \Omega)^d$. -/
theorem bochnerL2EquivJointL2_comp_incl_eq {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (MeasureTheory.volume.restrict Ω)]
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    bochnerL2EquivJointL2 T d Ω (inclC0L2ToBochnerL2 T d Ω (inclC0LinftyToC0L2 T d Ω u)) =
      inclJointLinftyToJointL2 T d Ω (jointRepCLM T d Ω u) := by
  let v : BochnerL2 T d Ω := inclC0L2ToBochnerL2 T d Ω (inclC0LinftyToC0L2 T d Ω u)
  refine Lp.ext (ae_eq_of_slice_ae_eq (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_)
  have hv_ae : ∀ᵐ t ∂μTime T, ∀ ht : t ∈ Set.Icc (-T) (0 : ℝ),
      v t = inclSpatialLinftyToL2 d Ω (u ⟨t, ht⟩) := by
    filter_upwards [lpTopToLpTwoCLM_ae_eq (μTime T)
        (LinftyPtw.iotaRestrictCLM measurableSet_Icc MeasureTheory.volume
          (LinftyPtw.ofContinuousMapCLM (inclC0LinftyToC0L2 T d Ω u))),
      LinftyPtw.iotaRestrictCLM_ae_mem_eq measurableSet_Icc MeasureTheory.volume
        (LinftyPtw.ofContinuousMapCLM (inclC0LinftyToC0L2 T d Ω u))] with t ht₁ ht₂ ht
    exact ht₁.trans ((ht₂ ht).trans (LinftyPtw.ofContinuousMapCLM_apply _ _))
  have hrhs_ae := Measure.ae_ae_of_ae_prod
    ((lpTopToLpTwoCLM_ae_eq _ (jointRepCLM T d Ω u)).trans (jointRepCLM_ae_eq_jointRepPtw T u))
  filter_upwards [bochnerL2EquivJointL2_slice_ae v, hv_ae, hrhs_ae,
    ae_restrict_mem measurableSet_Icc] with t ⟨hmlp, htoLp⟩ hvt hrhs ht
  exact (hmlp.coeFn_toLp.symm.trans ((htoLp.trans (hvt ht)) ▸
    lpTopToLpTwoCLM_ae_eq (MeasureTheory.volume.restrict Ω) (u ⟨t, ht⟩))).trans
    (EventuallyEq.trans hrhs (jointRepPtw_slice_ae T u ⟨t, ht⟩)).symm

/-! ### 4. Historical essential-supremum bond stretch API -/

/-- Historical essential-supremum bond stretch
$\mathrm{ess\,sup}_{-T \le s \le 0}\,\mathcal{S}([\Gamma u](s), x', x)$ over the memory interval
$[-T, 0]$. -/
noncomputable def jointHistStretch {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))
    (x' x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  essSup (fun s : ℝ ↦
    bondStretch (fun y ↦ (jointRepCLM T d Ω u : ℝ × EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (s, y))
      x' x) (μTime T)

/-- Explicit unfolding formula for `jointHistStretch`. -/
theorem jointHistStretch_def {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) (x' x : EuclideanSpace ℝ (Fin d)) :
    jointHistStretch u x' x =
      essSup (fun s : ℝ ↦
        bondStretch
          (fun y ↦ (jointRepCLM T d Ω u : ℝ × EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (s, y))
          x' x) (μTime T) := by rfl

private theorem bondStretch_congr_pts {d : ℕ}
    {w₁ w₂ : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)} {x' x : EuclideanSpace ℝ (Fin d)}
    (hx' : w₁ x' = w₂ x') (hx : w₁ x = w₂ x) :
    bondStretch w₁ x' x = bondStretch w₂ x' x := by
  rw [bondStretch_def, bondStretch_def, hx', hx]

private theorem neg_one_le_bondStretch_all {d : ℕ} (w : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    (x' x : EuclideanSpace ℝ (Fin d)) : -1 ≤ bondStretch w x' x := by
  by_cases hne : x' = x
  · subst hne; rw [bondStretch_def, vecStretch_def]; simp
  · exact neg_one_le_bondStretch w hne

private theorem bondStretch_le_of_norm_le {d : ℕ} {w : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)}
    {C : ℝ} (hw : ∀ y, ‖w y‖ ≤ C) (x' x : EuclideanSpace ℝ (Fin d)) :
    bondStretch w x' x ≤ 2 * Real.sqrt d / ‖x' - x‖ * C := by
  by_cases hne : x' = x
  · subst hne; rw [bondStretch_def, vecStretch_def]; simp
  · have h := abs_vecStretch_sub_le (du₁ := 0) (du₂ := w x' - w x)
      (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hne)
    rw [vecStretch_zero_left (sub_ne_zero.mpr hne), zero_sub, abs_neg, sub_self, WithLp.ofLp_zero,
      norm_zero, mul_zero, add_zero, zero_sub, norm_neg, ← bondStretch_def] at h
    refine (le_abs_self _).trans (h.trans ?_)
    calc Real.sqrt d / ‖x' - x‖ * ‖w x' - w x‖
        ≤ Real.sqrt d / ‖x' - x‖ * (2 * C) := mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (by linarith [hw x', hw x])) (by positivity)
      _ = 2 * Real.sqrt d / ‖x' - x‖ * C := by ring

private theorem isCoboundedUnder_of_ae_ge {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} {c : ℝ}
    (hlo : ∀ᵐ s ∂μTime T, c ≤ g s) : IsCoboundedUnder (· ≤ ·) (ae (μTime T)) g := by
  have := neZero_μTime hT; have : (ae (μTime T)).NeBot := ae_neBot.mpr (NeZero.ne _)
  exact isCoboundedUnder_le_of_eventually_le (ae (μTime T)) hlo

private theorem isBoundedUnder_of_ae_le {T : ℝ} {g : ℝ → ℝ} {C : ℝ}
    (hhi : ∀ᵐ s ∂μTime T, g s ≤ C) : IsBoundedUnder (· ≤ ·) (ae (μTime T)) g :=
  ⟨C, eventually_map.mpr hhi⟩

private theorem essSup_real_eq_toReal_essSup_add_one {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} {C : ℝ}
    (hlo : ∀ᵐ s ∂μTime T, -1 ≤ g s) (hhi : ∀ᵐ s ∂μTime T, g s ≤ C) :
    -1 ≤ essSup g (μTime T) ∧
      essSup g (μTime T) = (essSup (fun s ↦ ENNReal.ofReal (g s + 1)) (μTime T)).toReal - 1 := by
  have := neZero_μTime hT; have : (ae (μTime T)).NeBot := ae_neBot.mpr (NeZero.ne _)
  have hco := isCoboundedUnder_of_ae_ge hT hlo
  have hbdd := isBoundedUnder_of_ae_le hhi
  have hge : -1 ≤ essSup g (μTime T) := by
    have h := essSup_mono_ae hlo
      (isCoboundedUnder_of_ae_ge hT (Eventually.of_forall fun _ ↦ le_rfl)) hbdd
    rwa [essSup_const (-1) (NeZero.ne _)] at h
  let G : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (g s + 1)
  have hG_fin : essSup G (μTime T) ≠ ⊤ :=
    ((essSup_le_of_ae_le (f := G) (ENNReal.ofReal (max 0 (C + 1))) (hhi.mono fun s hs ↦
      ENNReal.ofReal_le_ofReal ((by linarith : g s + 1 ≤ C + 1).trans (le_max_right _ _)))).trans_lt
      ENNReal.ofReal_lt_top).ne
  refine ⟨hge, le_antisymm ?_ ?_⟩
  · refine essSup_le_of_ae_le _ ?_ hco
    filter_upwards [hlo, ae_le_essSup (f := G)] with s hs₁ hs₂
    have htr := ENNReal.toReal_mono hG_fin hs₂
    rw [ENNReal.toReal_ofReal (by linarith)] at htr; linarith
  · have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (essSup_le_of_ae_le (f := G) (ENNReal.ofReal (essSup g (μTime T) + 1))
        ((ae_le_essSup hbdd).mono fun s hs ↦ ENNReal.ofReal_le_ofReal (by linarith)))
    rw [ENNReal.toReal_ofReal (by linarith)] at htr; linarith

private theorem ae_ae_swap {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {F G : ℝ × EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)}
    (h : F =ᵐ[(μTime T).prod (MeasureTheory.volume.restrict Ω)] G) :
    ∀ᵐ y ∂MeasureTheory.volume.restrict Ω, ∀ᵐ s ∂μTime T, F (s, y) = G (s, y) :=
  (Measure.ae_ae_of_ae_prod (QuasiMeasurePreserving.ae_eq_comp
    Measure.measurePreserving_swap.quasiMeasurePreserving h)).mono fun _ hy ↦ hy.mono fun _ hs ↦ hs

private theorem ae_ae_jointRepCLM_eq_jointRepPtw (T : ℝ) {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    ∀ᵐ y ∂MeasureTheory.volume.restrict Ω, ∀ᵐ s ∂μTime T,
      (jointRepCLM T d Ω u : ℝ × EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (s, y) =
        jointRepPtw T u (s, y) :=
  ae_ae_swap (jointRepCLM_ae_eq_jointRepPtw T u)

private theorem measurable_bondStretch_uncurry {d : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)} (hf : StronglyMeasurable f) :
    Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ ↦
      bondStretch (fun y ↦ f (q.2, y)) q.1.1 q.1.2) := by
  let Q := (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ
  have hf₁ : Measurable (fun q : Q ↦ f (q.2, q.1.1)) :=
    (hf.comp_measurable (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).measurable
  have hf₂ : Measurable (fun q : Q ↦ f (q.2, q.1.2)) :=
    (hf.comp_measurable (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).measurable
  have hdx : Measurable (fun q : Q ↦ q.1.1 - q.1.2) :=
    (measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)
  have hbs : (fun q : Q ↦ bondStretch (fun y ↦ f (q.2, y)) q.1.1 q.1.2) =
      fun q ↦ ‖WithLp.toLp 2 (f (q.2, q.1.1) - f (q.2, q.1.2)) + (q.1.1 - q.1.2)‖ /
        ‖q.1.1 - q.1.2‖ - 1 := by ext q; rw [bondStretch_def, vecStretch_def]
  rw [hbs]
  exact (((((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
    (hf₁.sub hf₂)).add hdx).norm).div hdx.norm).sub_const 1

/-- Joint Borel measurability of $(x', x) \mapsto (\|s \mapsto (\mathcal{S}(f(s, \cdot), x', x) +
1)_+\|_{L^\infty([-T, 0])}) - 1$ for any jointly strongly measurable $f$. -/
theorem measurable_essSup_bondStretch_ptw {T : ℝ} {d : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)} (hf : StronglyMeasurable f) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (eLpNorm (fun s : ℝ ↦ ENNReal.ofReal (bondStretch (fun y ↦ f (s, y)) p.1 p.2 + 1))
        ⊤ (μTime T)).toReal - 1) :=
  (Measurable.eLpNorm_prod_right (p := ⊤) (ν := μTime T)
    (ENNReal.measurable_ofReal.comp
      ((measurable_bondStretch_uncurry hf).add_const 1))).ennreal_toReal.sub_const 1

private theorem essSup_bondStretch_ptw_eq_eLpNorm {T : ℝ} (hT : 0 < T) {d : ℕ}
    (f : LinftyPtw (ℝ × EuclideanSpace ℝ (Fin d)) (Fin d → ℝ))
    (x' x : EuclideanSpace ℝ (Fin d)) :
    essSup (fun s : ℝ ↦ bondStretch (fun y ↦ f (s, y)) x' x) (μTime T) =
      (eLpNorm (fun s : ℝ ↦ ENNReal.ofReal (bondStretch (fun y ↦ f (s, y)) x' x + 1))
        ⊤ (μTime T)).toReal - 1 ∧
    -1 ≤ essSup (fun s : ℝ ↦ bondStretch (fun y ↦ f (s, y)) x' x) (μTime T) := by
  let g : ℝ → ℝ := fun s ↦ bondStretch (fun y ↦ f (s, y)) x' x
  obtain ⟨hge, heq⟩ := essSup_real_eq_toReal_essSup_add_one hT
    (Eventually.of_forall fun s ↦ neg_one_le_bondStretch_all (fun y ↦ f (s, y)) x' x)
    (Eventually.of_forall fun s ↦
      bondStretch_le_of_norm_le (fun y ↦ LinftyPtw.norm_apply_le f (s, y)) x' x)
  have hg_meas : Measurable (fun s : ℝ ↦ ENNReal.ofReal (g s + 1)) :=
    ENNReal.measurable_ofReal.comp (((measurable_bondStretch_uncurry f.stronglyMeasurable).comp
      ((measurable_const (a := (x', x))).prodMk measurable_id)).add_const 1)
  rw [eLpNorm_exponent_top hg_meas.aestronglyMeasurable, eLpNormEssSup]
  simpa only [eNorm_eq_self] using And.intro heq hge

private theorem jointHistStretch_congr_ptw {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)} {x' x : EuclideanSpace ℝ (Fin d)}
    (hx' : ∀ᵐ s ∂μTime T, (jointRepCLM T d Ω u) (s, x') = jointRepPtw T u (s, x'))
    (hx : ∀ᵐ s ∂μTime T, (jointRepCLM T d Ω u) (s, x) = jointRepPtw T u (s, x)) :
    jointHistStretch u x' x =
      essSup (fun s : ℝ ↦ bondStretch (fun y ↦ jointRepPtw T u (s, y)) x' x) (μTime T) :=
  essSup_congr_ae ((hx'.and hx).mono fun _ h ↦ bondStretch_congr_pts h.1 h.2)

/-- For $0 < T$, a.e. $x \in \Omega$, and a.e. $x' \in \Omega$ with $x' \ne x$, `jointHistStretch`
agrees with the shifted $L^\infty([-T, 0])$ norm of `jointRepPtw T u` and is bounded below by
$-1$. -/
theorem jointHistStretch_eq_toReal_eLpNorm {T : ℝ} (hT : 0 < T) {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    ∀ᵐ x ∂MeasureTheory.volume.restrict Ω, ∀ᵐ x' ∂MeasureTheory.volume.restrict Ω, x' ≠ x →
      jointHistStretch u x' x =
        (eLpNorm (fun s : ℝ ↦
            ENNReal.ofReal (bondStretch (fun y ↦ jointRepPtw T u (s, y)) x' x + 1))
          ⊤ (μTime T)).toReal - 1 ∧
      -1 ≤ jointHistStretch u x' x := by
  have hae := ae_ae_jointRepCLM_eq_jointRepPtw T u
  filter_upwards [hae] with x hx; filter_upwards [hae] with x' hx' _
  rw [jointHistStretch_congr_ptw hx' hx]
  exact essSup_bondStretch_ptw_eq_eLpNorm hT (jointRepPtw T u) x' x

private theorem jointHistStretch_of_nonpos {T : ℝ} (hT : T ≤ 0) {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))
    (x' x : EuclideanSpace ℝ (Fin d)) : jointHistStretch u x' x = sInf (∅ : Set ℝ) := by
  have h0 : μTime T = 0 := by
    rw [← Measure.measure_univ_eq_zero, μTime_def, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_eq_zero.mpr (by linarith)
  simp [jointHistStretch, h0, essSup, limsup, limsSup]

private theorem ae_prod_of_ae_both {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
    {P : α → Prop} (hP : ∀ᵐ x ∂ν, P x) : ∀ᵐ p : α × α ∂ν.prod ν, P p.1 ∧ P p.2 := by
  rw [ae_iff] at hP ⊢
  refine measure_mono_null (fun p hp ↦ ?_) (measure_union_null
    (s := {x | ¬ P x} ×ˢ Set.univ) (t := Set.univ ×ˢ {x | ¬ P x})
    (by rw [Measure.prod_prod, hP, zero_mul]) (by rw [Measure.prod_prod, hP, mul_zero]))
  simp only [mem_ofPred_eq, not_and_or] at hp
  exact hp.elim (fun h1 ↦ Or.inl ⟨h1, trivial⟩) (fun h2 ↦ Or.inr ⟨trivial, h2⟩)

/-- Joint a.e. measurability of $(x', x) \mapsto `jointHistStretch`\, u\, x'\, x$ on
$\Omega \times \Omega$. -/
theorem aemeasurable_jointHistStretch {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    AEMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      jointHistStretch u p.1 p.2)
      ((MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω)) := by
  by_cases hT : 0 < T
  · refine (measurable_essSup_bondStretch_ptw (T := T)
      (jointRepPtw T u).stronglyMeasurable).aemeasurable.congr ?_
    filter_upwards [ae_prod_of_ae_both (ae_ae_jointRepCLM_eq_jointRepPtw T u)] with p ⟨hp₁, hp₂⟩
    rw [jointHistStretch_congr_ptw hp₁ hp₂]
    exact (essSup_bondStretch_ptw_eq_eLpNorm hT (jointRepPtw T u) p.1 p.2).1.symm
  · simp_rw [jointHistStretch_of_nonpos (le_of_not_gt hT)]; exact measurable_const.aemeasurable

/-- For a.e. $x \in \Omega$, the interaction-point map $x' \mapsto `jointHistStretch`\, u\, x'\, x$
is a.e. measurable on $\Omega$. -/
theorem aemeasurable_jointHistStretch_left {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    ∀ᵐ x ∂MeasureTheory.volume.restrict Ω,
      AEMeasurable (fun x' : EuclideanSpace ℝ (Fin d) ↦ jointHistStretch u x' x)
        (MeasureTheory.volume.restrict Ω) := by
  by_cases hT : 0 < T
  · have hae := ae_ae_jointRepCLM_eq_jointRepPtw T u
    have hm := measurable_essSup_bondStretch_ptw (T := T) (jointRepPtw T u).stronglyMeasurable
    filter_upwards [hae] with x hx
    refine (hm.comp (measurable_id.prodMk (measurable_const (a := x)))).aemeasurable.congr ?_
    filter_upwards [hae] with x' hx'
    rw [jointHistStretch_congr_ptw hx' hx]
    exact (essSup_bondStretch_ptw_eq_eLpNorm hT (jointRepPtw T u) x' x).1.symm
  · refine Eventually.of_forall fun x ↦ ?_
    simp_rw [jointHistStretch_of_nonpos (le_of_not_gt hT)]; exact measurable_const.aemeasurable

private theorem min_essSup_eq_essSup_min {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} {C M : ℝ}
    (hlo : ∀ᵐ s ∂μTime T, -1 ≤ g s) (hhi : ∀ᵐ s ∂μTime T, g s ≤ C) (hM : -1 ≤ M) :
    min (essSup g (μTime T)) M = essSup (fun s ↦ min (g s) M) (μTime T) := by
  have hmin_lo : ∀ᵐ s ∂μTime T, -1 ≤ min (g s) M := hlo.mono fun _ hs ↦ le_min hs hM
  have hmin_hi : ∀ᵐ s ∂μTime T, min (g s) M ≤ M := Eventually.of_forall fun _ ↦ min_le_right _ _
  have hco_min := isCoboundedUnder_of_ae_ge hT hmin_lo
  refine le_antisymm ?_ (essSup_le_of_ae_le _
    ((ae_le_essSup (isBoundedUnder_of_ae_le hhi)).mono fun _ hs ↦ min_le_min_right M hs) hco_min)
  rcases eq_or_lt_of_le (essSup_le_of_ae_le M hmin_hi hco_min) with hEq | hLt
  · exact (min_le_right _ _).trans_eq hEq.symm
  · refine (min_le_left _ _).trans (essSup_le_of_ae_le _
      ((ae_le_essSup (isBoundedUnder_of_ae_le hmin_hi)).mono fun s hs ↦ ?_)
      (isCoboundedUnder_of_ae_ge hT hlo))
    by_cases hgm : g s ≤ M
    exacts [min_eq_left hgm ▸ hs, by linarith [min_eq_right (le_of_not_ge hgm) ▸ hs]]

private theorem abs_essSup_sub_le_of_ae {T : ℝ} (hT : 0 < T) {a b : ℝ → ℝ} {c C₁ C₂ B : ℝ}
    (ha_lo : ∀ᵐ s ∂μTime T, c ≤ a s) (ha_hi : ∀ᵐ s ∂μTime T, a s ≤ C₁)
    (hb_lo : ∀ᵐ s ∂μTime T, c ≤ b s) (hb_hi : ∀ᵐ s ∂μTime T, b s ≤ C₂)
    (hdiff : ∀ᵐ s ∂μTime T, |a s - b s| ≤ B) :
    |essSup a (μTime T) - essSup b (μTime T)| ≤ B := by
  rw [abs_sub_le_iff]; refine ⟨?_, ?_⟩
  · linarith [essSup_le_of_ae_le (essSup b (μTime T) + B)
      (((ae_le_essSup (isBoundedUnder_of_ae_le hb_hi)).and hdiff).mono
        fun s ⟨hbs, hds⟩ ↦ by linarith [le_abs_self (a s - b s)])
      (isCoboundedUnder_of_ae_ge hT ha_lo)]
  · linarith [essSup_le_of_ae_le (essSup a (μTime T) + B)
      (((ae_le_essSup (isBoundedUnder_of_ae_le ha_hi)).and hdiff).mono
        fun s ⟨has, hds⟩ ↦ by linarith [neg_abs_le (a s - b s)])
      (isCoboundedUnder_of_ae_ge hT hb_lo)]

/-- General truncated essential-supremum difference bound on `μTime T` for $0 < T$ and cap
$M \ge -1$. -/
theorem abs_min_essSup_sub_le {T : ℝ} (hT : 0 < T) {g₁ g₂ : ℝ → ℝ} {C₁ C₂ M : ℝ}
    (hlo₁ : ∀ᵐ s ∂μTime T, -1 ≤ g₁ s) (hhi₁ : ∀ᵐ s ∂μTime T, g₁ s ≤ C₁)
    (hlo₂ : ∀ᵐ s ∂μTime T, -1 ≤ g₂ s) (hhi₂ : ∀ᵐ s ∂μTime T, g₂ s ≤ C₂) (hM : -1 ≤ M) :
    |min (essSup g₁ (μTime T)) M - min (essSup g₂ (μTime T)) M| ≤
      essSup (fun s : ℝ ↦ |min (g₁ s) M - min (g₂ s) M|) (μTime T) := by
  rw [min_essSup_eq_essSup_min hT hlo₁ hhi₁ hM, min_essSup_eq_essSup_min hT hlo₂ hhi₂ hM]
  have ha_lo : ∀ᵐ s ∂μTime T, -1 ≤ min (g₁ s) M := hlo₁.mono fun _ hs ↦ le_min hs hM
  have hb_lo : ∀ᵐ s ∂μTime T, -1 ≤ min (g₂ s) M := hlo₂.mono fun _ hs ↦ le_min hs hM
  have ha_hi : ∀ᵐ s ∂μTime T, min (g₁ s) M ≤ M := Eventually.of_forall fun _ ↦ min_le_right _ _
  have hb_hi : ∀ᵐ s ∂μTime T, min (g₂ s) M ≤ M := Eventually.of_forall fun _ ↦ min_le_right _ _
  exact abs_essSup_sub_le_of_ae hT ha_lo ha_hi hb_lo hb_hi <| ae_le_essSup <|
    isBoundedUnder_of_ae_le (C := M + 1) <| by
      filter_upwards [ha_lo, hb_lo, ha_hi, hb_hi] with _ _ _ _ _
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Truncated and untruncated historical bond-stretch difference bounds for $0 < T$, cap
$M \ge -1$, and distinct points $x' \ne x$. -/
theorem abs_min_jointHistStretch_sub_le {T : ℝ} (hT : 0 < T) {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u v : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) {M : ℝ} (hM : -1 ≤ M) :
    ∀ᵐ x ∂MeasureTheory.volume.restrict Ω, ∀ᵐ x' ∂MeasureTheory.volume.restrict Ω, x' ≠ x →
      |min (jointHistStretch u x' x) M - min (jointHistStretch v x' x) M| ≤
        essSup (fun s : ℝ ↦
          |min (bondStretch (fun y ↦ jointRepPtw T u (s, y)) x' x) M -
            min (bondStretch (fun y ↦ jointRepPtw T v (s, y)) x' x) M|) (μTime T) ∧
      |jointHistStretch u x' x - jointHistStretch v x' x| ≤
        2 * Real.sqrt d / ‖x' - x‖ * ‖u - v‖ := by
  have hu := ae_ae_jointRepCLM_eq_jointRepPtw T u; have hv := ae_ae_jointRepCLM_eq_jointRepPtw T v
  have huv := ae_ae_swap <|
    ((jointRepCLM_ae_eq_jointRepPtw T u).sub (jointRepCLM_ae_eq_jointRepPtw T v)).symm.trans <|
      (Lp.coeFn_sub (jointRepCLM T d Ω u) (jointRepCLM T d Ω v)).symm.trans <|
        (map_sub (jointRepCLM T d Ω) u v) ▸ jointRepCLM_ae_eq_jointRepPtw T (u - v)
  filter_upwards [hu, hv, huv] with x hxu hxv hxuv
  filter_upwards [hu, hv, huv] with x' hx'u hx'v hx'uv hne
  have hlo (w : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
      ∀ᵐ s ∂μTime T, -1 ≤ bondStretch (fun y ↦ jointRepPtw T w (s, y)) x' x :=
    Eventually.of_forall fun _ ↦ neg_one_le_bondStretch_all _ x' x
  have hhi (w : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) : ∀ᵐ s ∂μTime T,
      bondStretch (fun y ↦ jointRepPtw T w (s, y)) x' x ≤
        2 * Real.sqrt d / ‖x' - x‖ * ‖jointRepPtw T w‖ :=
    Eventually.of_forall fun s ↦
      bondStretch_le_of_norm_le (fun y ↦ LinftyPtw.norm_apply_le _ (s, y)) x' x
  rw [jointHistStretch_congr_ptw hx'u hxu, jointHistStretch_congr_ptw hx'v hxv]
  refine ⟨abs_min_essSup_sub_le hT (hlo u) (hhi u) (hlo v) (hhi v) hM,
    abs_essSup_sub_le_of_ae hT (hlo u) (hhi u) (hlo v) (hhi v) ?_⟩
  filter_upwards [hx'uv, hxuv] with s hs' hs
  rw [bondStretch_def, bondStretch_def]
  have hdu := abs_vecStretch_sub_le (du₁ := jointRepPtw T u (s, x') - jointRepPtw T u (s, x))
    (du₂ := jointRepPtw T v (s, x') - jointRepPtw T v (s, x))
    (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hne)
  rw [sub_self, WithLp.ofLp_zero, norm_zero, mul_zero, add_zero] at hdu
  have hrew : (jointRepPtw T u (s, x') - jointRepPtw T u (s, x)) -
      (jointRepPtw T v (s, x') - jointRepPtw T v (s, x)) =
      jointRepPtw T (u - v) (s, x') - jointRepPtw T (u - v) (s, x) := by
    rw [← hs', ← hs, Pi.sub_apply, Pi.sub_apply]; abel
  refine hdu.trans ?_; rw [hrew]
  calc Real.sqrt d / ‖x' - x‖ * ‖jointRepPtw T (u - v) (s, x') - jointRepPtw T (u - v) (s, x)‖
      ≤ Real.sqrt d / ‖x' - x‖ * (2 * ‖u - v‖) := mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (by
          linarith [norm_jointRepPtw_apply_le T (u - v) (s, x'),
            norm_jointRepPtw_apply_le T (u - v) (s, x)])) (by positivity)
    _ = 2 * Real.sqrt d / ‖x' - x‖ * ‖u - v‖ := by ring

/-- Two-basepoint truncated historical bond-stretch difference bound for a single trajectory $u$
comparing $(x', x)$ and $(x', \hat{x})$ at cap $M \ge -1$. -/
theorem abs_min_jointHistStretch_sub_basepoint_le {T : ℝ} (hT : 0 < T) {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) {M : ℝ} (hM : -1 ≤ M) :
    ∀ᵐ x ∂MeasureTheory.volume.restrict Ω, ∀ᵐ xHat ∂MeasureTheory.volume.restrict Ω,
      ∀ᵐ x' ∂MeasureTheory.volume.restrict Ω, x' ≠ x → x' ≠ xHat →
        |min (jointHistStretch u x' x) M - min (jointHistStretch u x' xHat) M| ≤
          essSup (fun s : ℝ ↦
            Real.sqrt d / ‖x' - x‖ *
              (‖jointRepPtw T u (s, x) - jointRepPtw T u (s, xHat)‖ +
                (M + 2) * ‖WithLp.ofLp (x - xHat)‖)) (μTime T) := by
  have hu := ae_ae_jointRepCLM_eq_jointRepPtw T u
  filter_upwards [hu] with x hx; filter_upwards [hu] with xHat hxHat
  filter_upwards [hu] with x' hx' hne hneHat
  rw [jointHistStretch_congr_ptw hx' hx, jointHistStretch_congr_ptw hx' hxHat]
  refine (abs_min_essSup_sub_le hT
    (Eventually.of_forall fun _ ↦ neg_one_le_bondStretch_all _ x' x)
    (Eventually.of_forall fun s ↦
      bondStretch_le_of_norm_le (fun y ↦ LinftyPtw.norm_apply_le _ (s, y)) x' x)
    (Eventually.of_forall fun _ ↦ neg_one_le_bondStretch_all _ x' xHat)
    (Eventually.of_forall fun s ↦
      bondStretch_le_of_norm_le (fun y ↦ LinftyPtw.norm_apply_le _ (s, y)) x' xHat) hM).trans ?_
  exact essSup_mono_ae
    (Eventually.of_forall fun s ↦ abs_min_bondStretch_sub_basepoint_le
      (fun y ↦ jointRepPtw T u (s, y)) hne hneHat hM)
    (isCoboundedUnder_of_ae_ge hT (Eventually.of_forall fun _ ↦ abs_nonneg _))
    (isBoundedUnder_of_ae_le (C := Real.sqrt d / ‖x' - x‖ *
        (2 * ‖u‖ + (M + 2) * ‖WithLp.ofLp (x - xHat)‖))
      (Eventually.of_forall fun s ↦ mul_le_mul_of_nonneg_left
        (add_le_add ((norm_sub_le _ _).trans (by
          linarith [norm_jointRepPtw_apply_le T u (s, x), norm_jointRepPtw_apply_le T u (s, xHat)]))
          le_rfl) (by positivity)))

/-- For $0 < T$, the essential supremum on $[-T, 0]$ of any continuous real function $g$ agrees
with its pointwise supremum $\sup_{s \in [-T, 0]} g(s)$. -/
theorem essSup_eq_sSup_of_continuous_Icc {T : ℝ} (hT : 0 < T)
    (g : C(Set.Icc (-T) (0 : ℝ), ℝ)) :
    essSup (fun s : ℝ ↦ if hs : s ∈ Set.Icc (-T) (0 : ℝ) then g ⟨s, hs⟩ else 0) (μTime T) =
      sSup (Set.range g) := by
  let gExt : ℝ → ℝ := fun s ↦ if hs : s ∈ Set.Icc (-T) (0 : ℝ) then g ⟨s, hs⟩ else 0
  have : Nonempty (Set.Icc (-T) (0 : ℝ)) := ⟨⟨0, by linarith, le_rfl⟩⟩
  obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty g.continuous.continuousOn
  obtain ⟨t₁, _, ht₁⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty g.continuous.continuousOn
  have hmem : ∀ᵐ s ∂μTime T, s ∈ Set.Icc (-T) (0 : ℝ) := ae_restrict_mem measurableSet_Icc
  have hlo : ∀ᵐ s ∂μTime T, g t₁ ≤ gExt s := hmem.mono fun s hs ↦ by
    simp only [gExt, dite_eq_left_of_eq_true (eq_true hs)]; exact ht₁ trivial
  have hhi : ∀ᵐ s ∂μTime T, gExt s ≤ g t₀ := hmem.mono fun s hs ↦ by
    simp only [gExt, dite_eq_left_of_eq_true (eq_true hs)]; exact ht₀ trivial
  rw [le_antisymm (csSup_le (Set.range_nonempty g) (by rintro _ ⟨s, rfl⟩; exact ht₀ trivial))
    (le_csSup (isCompact_range g.continuous).bddAbove ⟨t₀, rfl⟩)]
  refine le_antisymm (essSup_le_of_ae_le (g t₀) hhi (isCoboundedUnder_of_ae_ge hT hlo))
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp g.continuous.continuousAt ε hε
  have hex : ∃ s ∈ Metric.ball t₀.1 δ,
      gExt s ≤ essSup gExt (μTime T) ∧ s ∈ Set.Icc (-T) (0 : ℝ) := by
    by_contra hnot; push Not at hnot
    exact μTime_ball_ne_zero hT t₀ hδpos (measure_mono_null (fun s hsball ↦ by
      simp only [mem_ofPred_eq, not_and]; exact hnot s hsball)
      (ae_iff.mp ((ae_le_essSup (isBoundedUnder_of_ae_le hhi)).and hmem)))
  obtain ⟨s, hsball, hsle, hsIcc⟩ := hex
  have hd : dist (⟨s, hsIcc⟩ : Set.Icc (-T) (0 : ℝ)) t₀ < δ := hsball
  have := abs_lt.mp (Real.dist_eq (g ⟨s, hsIcc⟩) (g t₀) ▸ hδ hd)
  linarith [show g ⟨s, hsIcc⟩ ≤ essSup gExt (μTime T) by
    simpa only [gExt, dite_eq_left_of_eq_true (eq_true hsIcc)] using hsle]

/-- When $u$ arises from a pointwise bounded trajectory $u_{\mathrm{ptw}} \in
C^0([-T, 0], L^\infty_{\mathrm{ptw}}(\Omega)^d)$ with $0 < T$ and measurable $\Omega$,
`jointHistStretch` agrees a.e. with the pointwise supremum over $s \in [-T, 0]$. -/
theorem jointHistStretch_of_continuous_ptw {T : ℝ} (hT : 0 < T) {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (u_ptw : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ)))
    {u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)}
    (hu : u = (⟨LinftyPtw.iotaRestrictCLM hΩ MeasureTheory.volume,
      (LinftyPtw.iotaRestrictCLM hΩ MeasureTheory.volume).continuous⟩ :
        C(LinftyPtw Ω (Fin d → ℝ), SpatialLp d Ω)).comp u_ptw) :
    ∀ᵐ x ∂MeasureTheory.volume.restrict Ω, ∀ᵐ x' ∂MeasureTheory.volume.restrict Ω, x' ≠ x →
      jointHistStretch u x' x =
        sSup (Set.range fun s : Set.Icc (-T) (0 : ℝ) ↦
          bondStretch (LinftyPtw.extZeroCLM hΩ (u_ptw s)) x' x) := by
  let wMap : C(Set.Icc (-T) (0 : ℝ), LinftyPtw (EuclideanSpace ℝ (Fin d)) (Fin d → ℝ)) :=
    (⟨LinftyPtw.extZeroCLM hΩ, (LinftyPtw.extZeroCLM hΩ).continuous⟩ : C(_, _)).comp u_ptw
  let G : ℝ × EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) := fun p ↦
    if hs : p.1 ∈ Set.Icc (-T) (0 : ℝ) then wMap ⟨p.1, hs⟩ p.2 else 0
  have hG_sm : StronglyMeasurable G := by
    let gStep (m : ℕ) := timeBinStep T (stepMesh_spec hT.le wMap m).1
      (fun k : Fin (stepMesh hT.le wMap m) ↦ (wMap (timeSamplePt hT.le k) : _ → _))
    refine stronglyMeasurable_of_tendsto atTop (f := gStep)
      (fun m ↦ stronglyMeasurable_timeBinStep T (stepMesh_spec hT.le wMap m).1
        (fun k : Fin (stepMesh hT.le wMap m) ↦ (wMap (timeSamplePt hT.le k)).stronglyMeasurable))
      (tendsto_pi_nhds.mpr fun p ↦ ?_)
    by_cases hp : p.1 ∈ Set.Icc (-T) (0 : ℝ)
    · simp only [G, dite_eq_left_of_eq_true (eq_true hp)]
      refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun m ↦ ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2)
          (by positivity) (by norm_num))
      obtain ⟨hN1, hstep⟩ := stepMesh_spec hT.le wMap m
      have hval : gStep m p = wMap (timeSamplePt hT.le (timeBinIdx T hN1 p.1)) p.2 := by
        simp [gStep, timeBinStep, hp]
      rw [hval, ← LinftyPtw.sub_apply]
      exact (LinftyPtw.norm_apply_le _ p.2).trans
        (norm_sub_rev (wMap (timeSamplePt hT.le (timeBinIdx T hN1 p.1))) (wMap ⟨p.1, hp⟩) ▸
          hstep ⟨p.1, hp⟩ _ (abs_sub_timeSamplePt_le hT.le hN1 ⟨p.1, hp⟩))
    · simp only [show ∀ m, gStep m p = 0 from fun _ ↦ Set.indicator_of_notMem hp _,
        show G p = 0 from dite_eq_right_of_eq_false (eq_false hp), tendsto_const_nhds]
  have hae := ae_ae_swap <| jointRepCLM_ae_eq_of_slice_ae T u hG_sm.aestronglyMeasurable <|
    Eventually.of_forall fun t ht ↦ by
      have hsliceG : (fun x ↦ G (t, x)) = LinftyPtw.extZeroCLM hΩ (u_ptw ⟨t, ht⟩) :=
        funext fun _ ↦ dite_eq_left_of_eq_true (eq_true ht)
      rw [hsliceG, hu]; exact (LinftyPtw.iotaRestrictCLM_ae_eq hΩ MeasureTheory.volume _).symm
  filter_upwards [hae] with x hx; filter_upwards [hae] with x' hx' _
  let gCont : C(Set.Icc (-T) (0 : ℝ), ℝ) :=
    { toFun := fun s ↦ bondStretch (LinftyPtw.extZeroCLM hΩ (u_ptw s)) x' x
      continuous_toFun := by
        have heval (y : EuclideanSpace ℝ (Fin d)) :
            Continuous (fun f : LinftyPtw (EuclideanSpace ℝ (Fin d)) (Fin d → ℝ) ↦ f y) :=
          (LipschitzWith.of_dist_le_mul (K := 1) fun f₁ f₂ ↦ by
            simpa [dist_eq_norm] using LinftyPtw.norm_apply_le (f₁ - f₂) y).continuous
        have hbs : (fun s : Set.Icc (-T) (0 : ℝ) ↦
            bondStretch (LinftyPtw.extZeroCLM hΩ (u_ptw s)) x' x) =
            fun s ↦ ‖WithLp.toLp 2 (wMap s x' - wMap s x) + (x' - x)‖ / ‖x' - x‖ - 1 := by
          ext s; rw [bondStretch_def, vecStretch_def]; rfl
        rw [hbs]
        exact (((((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
          (((heval x').comp wMap.continuous).sub ((heval x).comp wMap.continuous))).add
          continuous_const).norm).div_const ‖x' - x‖).sub continuous_const }
  rw [jointHistStretch_def, essSup_congr_ae (g := fun s : ℝ ↦
      if hs : s ∈ Set.Icc (-T) (0 : ℝ) then gCont ⟨s, hs⟩ else 0) (by
    filter_upwards [hx', hx, ae_restrict_mem measurableSet_Icc] with s hs' hs hsIcc
    simp only [hsIcc, ↓reduceDIte]
    exact (bondStretch_congr_pts (w₂ := fun y ↦ G (s, y)) hs' hs).trans
      (bondStretch_congr_pts (dite_eq_left_of_eq_true (eq_true hsIcc))
        (dite_eq_left_of_eq_true (eq_true hsIcc))))]
  exact essSup_eq_sSup_of_continuous_Icc hT gCont

end Papers.arxiv_2610_13355
