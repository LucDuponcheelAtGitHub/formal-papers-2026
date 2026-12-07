module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gautam Neelakantan Memana, "A
   Counterexample to Fourier Alignment in Single-Neuron Modular Addition", arXiv:2608.04451v2,
   https://arxiv.org/abs/2608.04451v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04451.SymmetricChamber

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Persistent Sliding Trajectory and Finite Capture (`arXiv:2608.04451`)

This module constructs the persistent sliding region `slideRegion p γstar X`, defines the
stratum-wise Clarke sliding vector field `stratumField p γstar R C` using the gap function
`slideGap`, proves admissibility and sliding (`lem_app_sliding`), proves absence of off-cross
activation (`lem_app_no_offcross`), and establishes finite-time capture of all `2 * (p - 1)` cross
gates (`lem_app_finite_capture`) yielding a global Clarke trajectory reaching the full sliding face.

## Main declarations

* `slideBasePoint`, `slideRegion`, `slideGap`, `stratumAlpha`, `stratumField`, `IsStratumState`:
  sliding region, gap function, stratum kink coefficients, and stratum state predicate.
* `slideGap_le_of_pos`, `lipschitzOnWith_stratumField`, `linearGrowth_stratumField`: upper bound,
  local Lipschitz continuity, and global linear growth of `stratumField`.
* `stratum_flow_props`, `lem_app_no_offcross`, `lem_app_sliding`, `lem_app_finite_capture`,
  `exists_persistentSlideTrajectory`: invariant preservation, finite capture, and global
  piecewise-smooth Clarke sliding trajectory.

## Source correspondence

* `appendix.tex` (`\label{app:U1}`–`\label{app:A-bound}`, `\label{lem:app-sliding}`,
  `\label{lem:app-no-offcross}`, `\label{lem:app-finite-capture}`)
-/

namespace Papers.arxiv_2608_04451

open Filter Function intervalIntegral MeasureTheory Metric ODE Set
open VariationalAnalysis
open scoped InnerProductSpace NNReal Topology

public section

section SlideDefs

/-- Canonical base point `(u(0)=v(0)=X, u(j)=v(j)=-3X, w(0)=2pγ_*, w(j)=0)` for
`U_slide`. -/
noncomputable def slideBasePoint (p : ℕ) (γstar X : ℝ) : ParamSpace p :=
  mkParam p
    (WithLp.toLp 2 fun j : ZMod p ↦ if j = 0 then X else -3 * X)
    (WithLp.toLp 2 fun j : ZMod p ↦ if j = 0 then X else -3 * X)
    (WithLp.toLp 2 fun j : ZMod p ↦ if j = 0 then 2 * (p : ℝ) * γstar else 0)

/-- Open persistent sliding region `U_slide`: `X < u(0)+v(0)`, all noncentral gates negative,
and `γ_* < γ_j(w)` for all `j ≠ 0`. -/
def slideRegion (p : ℕ) [NeZero p] (γstar X : ℝ) : Set (ParamSpace p) :=
  {θ : ParamSpace p |
    X < preact p θ 0 0 ∧
    (∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p θ a b < 0) ∧
    (∀ j : ZMod p, j ≠ 0 → γstar < kinkSlope p j (wPart p θ))}

/-- Central logit gap function `A(x, w) = w(0) - ∑ c, q_c(x, w) w(c) = -lossSlope p 0 x w`. -/
noncomputable def slideGap (p : ℕ) [NeZero p] (x : ℝ) (w : VecSpace p) : ℝ :=
  w 0 - ∑ c : ZMod p, softmaxProb p x w c * w c

/-- Unit-interval clamp `min 1 (max 0 t)`. -/
def clamp01 (t : ℝ) : ℝ := min 1 (max 0 t)

/-- Admissible clamped kink coefficient on stratum `S` for coordinate `j`. -/
noncomputable def stratumAlpha (p : ℕ) [NeZero p] (γstar : ℝ) (S : Finset (ZMod p))
    (θ : ParamSpace p) (j : ZMod p) : ℝ :=
  clamp01 (slideGap p (preact p θ 0 0) (wPart p θ) /
    (((S.card : ℝ) + 1) * max (kinkSlope p j (wPart p θ)) (γstar / 2)))

/-- Stratum vector field selecting central smooth gradient plus row- and column-kink sliding
contributions on `(R.erase 0, C.erase 0)`. -/
noncomputable def stratumField (p : ℕ) [NeZero p] (γstar : ℝ)
    (R C : Finset (ZMod p)) (θ : ParamSpace p) : ParamSpace p :=
  centralSmoothField p θ
    - ∑ j ∈ R.erase 0, ((p : ℝ) ^ 2)⁻¹ • mkParam p
        ((stratumAlpha p γstar R θ j * kinkSlope p j (wPart p θ)) • eVec p 0)
        ((stratumAlpha p γstar R θ j * kinkSlope p j (wPart p θ)) • eVec p j) 0
    - ∑ j ∈ C.erase 0, ((p : ℝ) ^ 2)⁻¹ • mkParam p
        ((stratumAlpha p γstar C θ j * kinkSlope p j (wPart p θ)) • eVec p j)
        ((stratumAlpha p γstar C θ j * kinkSlope p j (wPart p θ)) • eVec p 0) 0

/-- Stratum entry invariant `IsStratumState p γstar X R C θ`: central gate above `X`, captured
cross gates at `0`, uncaptured cross gates `< 0`, off-cross gates `< 0`, and `γ_j > γ_*`. -/
def IsStratumState (p : ℕ) [NeZero p] (γstar X : ℝ)
    (R C : Finset (ZMod p)) (θ : ParamSpace p) : Prop :=
  (0 : ZMod p) ∉ R ∧ (0 : ZMod p) ∉ C ∧
  X < preact p θ 0 0 ∧
  (∀ j ∈ R, preact p θ 0 j = 0) ∧
  (∀ j : ZMod p, j ≠ 0 → j ∉ R → preact p θ 0 j < 0) ∧
  (∀ j ∈ C, preact p θ j 0 = 0) ∧
  (∀ j : ZMod p, j ≠ 0 → j ∉ C → preact p θ j 0 < 0) ∧
  (∀ i j : ZMod p, i ≠ 0 → j ≠ 0 → preact p θ i j < 0) ∧
  (∀ j : ZMod p, j ≠ 0 → γstar < kinkSlope p j (wPart p θ))

end SlideDefs

section BasicSlideLemmas

/-- Definitional formula for `slideBasePoint`. -/
theorem slideBasePoint_def {p : ℕ} (γstar X : ℝ) :
    slideBasePoint p γstar X =
      mkParam p
        (WithLp.toLp 2 fun j : ZMod p ↦ if j = 0 then X else -3 * X)
        (WithLp.toLp 2 fun j : ZMod p ↦ if j = 0 then X else -3 * X)
        (WithLp.toLp 2 fun j : ZMod p ↦ if j = 0 then 2 * (p : ℝ) * γstar else 0) := by rfl

variable {p : ℕ} [NeZero p]

/-- Membership characterization for `slideRegion`. -/
theorem mem_slideRegion_iff (γstar X : ℝ) {θ : ParamSpace p} :
    θ ∈ slideRegion p γstar X ↔
      X < preact p θ 0 0 ∧
      (∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p θ a b < 0) ∧
      (∀ j : ZMod p, j ≠ 0 → γstar < kinkSlope p j (wPart p θ)) := by rfl

/-- Definitional formula for `slideGap`. -/
theorem slideGap_def (x : ℝ) (w : VecSpace p) :
    slideGap p x w = w 0 - ∑ c : ZMod p, softmaxProb p x w c * w c := by rfl

/-- `slideGap p x w` equals `-lossSlope p 0 x w`. -/
theorem slideGap_eq_neg_lossSlope (x : ℝ) (w : VecSpace p) :
    slideGap p x w = -lossSlope p 0 x w := by
  rw [slideGap_def, lossSlope_def]; ring

/-- Definitional formula for `clamp01`. -/
theorem clamp01_def (t : ℝ) : clamp01 t = min 1 (max 0 t) := by rfl

/-- Nonnegativity of `clamp01`. -/
theorem clamp01_nonneg (t : ℝ) : 0 ≤ clamp01 t :=
  le_min zero_le_one (le_max_left 0 t)

/-- Unit upper bound on `clamp01`. -/
theorem clamp01_le_one (t : ℝ) : clamp01 t ≤ 1 :=
  min_le_left 1 _

/-- On `[0, 1]`, `clamp01 t = t`. -/
theorem clamp01_eq_self {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : clamp01 t = t := by
  rw [clamp01_def, max_eq_right h0, min_eq_right h1]

/-- Global `1`-Lipschitzness of `clamp01`. -/
theorem lipschitzWith_clamp01 : LipschitzWith 1 clamp01 := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have hmono : Monotone clamp01 := fun x y hxy ↦
    min_le_min le_rfl (max_le_max le_rfl hxy)
  have hle : ∀ {x y : ℝ}, y ≤ x → clamp01 x - clamp01 y ≤ x - y := fun {x y} hxy ↦ by
    dsimp only [clamp01]
    have hmax : max 0 x ≤ max 0 y + (x - y) :=
      max_le (by linarith [le_max_left (0 : ℝ) y]) (by linarith [le_max_right (0 : ℝ) y])
    by_cases h1 : max 0 y ≤ 1
    · rw [min_eq_right h1]; linarith [min_le_right (1 : ℝ) (max 0 x)]
    · rw [min_eq_left (le_of_not_ge h1)]; linarith [min_le_left (1 : ℝ) (max 0 x)]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (hmono hab)), neg_sub]
    calc clamp01 b - clamp01 a ≤ b - a := hle hab
      _ ≤ |a - b| := by rw [abs_sub_comm]; exact le_abs_self _
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono hba))]
    calc clamp01 a - clamp01 b ≤ a - b := hle hba
      _ ≤ |a - b| := le_abs_self _

/-- Definitional formula for `stratumAlpha`. -/
theorem stratumAlpha_def (γstar : ℝ) (S : Finset (ZMod p)) (θ : ParamSpace p) (j : ZMod p) :
    stratumAlpha p γstar S θ j = clamp01 (slideGap p (preact p θ 0 0) (wPart p θ) /
      (((S.card : ℝ) + 1) * max (kinkSlope p j (wPart p θ)) (γstar / 2))) := by rfl

/-- Definitional formula for `stratumField`. -/
theorem stratumField_def (γstar : ℝ) (R C : Finset (ZMod p)) (θ : ParamSpace p) :
    stratumField p γstar R C θ =
      centralSmoothField p θ
        - ∑ j ∈ R.erase 0, ((p : ℝ) ^ 2)⁻¹ • mkParam p
            ((stratumAlpha p γstar R θ j * kinkSlope p j (wPart p θ)) • eVec p 0)
            ((stratumAlpha p γstar R θ j * kinkSlope p j (wPart p θ)) • eVec p j) 0
        - ∑ j ∈ C.erase 0, ((p : ℝ) ^ 2)⁻¹ • mkParam p
            ((stratumAlpha p γstar C θ j * kinkSlope p j (wPart p θ)) • eVec p j)
            ((stratumAlpha p γstar C θ j * kinkSlope p j (wPart p θ)) • eVec p 0) 0 := by rfl

/-- Equivalence characterization for `IsStratumState`. -/
theorem isStratumState_iff (γstar X : ℝ) (R C : Finset (ZMod p)) (θ : ParamSpace p) :
    IsStratumState p γstar X R C θ ↔
      (0 : ZMod p) ∉ R ∧ (0 : ZMod p) ∉ C ∧
      X < preact p θ 0 0 ∧
      (∀ j ∈ R, preact p θ 0 j = 0) ∧
      (∀ j : ZMod p, j ≠ 0 → j ∉ R → preact p θ 0 j < 0) ∧
      (∀ j ∈ C, preact p θ j 0 = 0) ∧
      (∀ j : ZMod p, j ≠ 0 → j ∉ C → preact p θ j 0 < 0) ∧
      (∀ i j : ZMod p, i ≠ 0 → j ≠ 0 → preact p θ i j < 0) ∧
      (∀ j : ZMod p, j ≠ 0 → γstar < kinkSlope p j (wPart p θ)) := by rfl

/-- Continuity of `kinkSlope p j ∘ wPart p`. -/
@[fun_prop]
theorem continuous_kinkSlope_wPart (j : ZMod p) :
    Continuous (fun θ : ParamSpace p ↦ kinkSlope p j (wPart p θ)) := by
  have heq : (fun θ : ParamSpace p ↦ kinkSlope p j (wPart p θ)) =
      fun θ ↦ meanWeight p (wPart p θ) - wPart p θ j := by
    ext θ; simp [kinkSlope_def]
  rw [heq]
  exact (continuous_meanWeight.comp (wPart p).continuous).sub
    ((EuclideanSpace.proj j).continuous.comp (wPart p).continuous)

/-- Continuity of `slideGap p (preact p θ 0 0) (wPart p θ)`. -/
@[fun_prop]
theorem continuous_slideGap_param :
    Continuous (fun θ : ParamSpace p ↦ slideGap p (preact p θ 0 0) (wPart p θ)) := by
  have heq : (fun θ : ParamSpace p ↦ slideGap p (preact p θ 0 0) (wPart p θ)) =
      fun θ ↦ -lossSlope p 0 (preact p θ 0 0) (wPart p θ) := by
    ext θ; exact slideGap_eq_neg_lossSlope _ _
  rw [heq]
  have hpair : Continuous (fun θ : ParamSpace p ↦
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (VecSpace p)).symm
        (preact p θ 0 0, wPart p θ)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (VecSpace p)).symm.continuous.comp
      ((continuous_preact 0 0).prodMk (wPart p).continuous)
  exact ((continuous_lossSlope (p := p) 0).comp hpair).neg

/-- `slideRegion p γstar X` is open in `ParamSpace p`. -/
theorem isOpen_slideRegion (γstar X : ℝ) : IsOpen (slideRegion p γstar X) := by
  have heq : slideRegion p γstar X =
      {θ : ParamSpace p | X < preact p θ 0 0} ∩
      ((⋂ a : ZMod p, ⋂ b : ZMod p, ⋂ (_ : (a, b) ≠ (0, 0)),
        {θ : ParamSpace p | preact p θ a b < 0}) ∩
       (⋂ j : ZMod p, ⋂ (_ : j ≠ 0), {θ : ParamSpace p | γstar < kinkSlope p j (wPart p θ)})) := by
    ext θ; simp [slideRegion]
  rw [heq]
  refine (isOpen_lt continuous_const (continuous_preact 0 0)).inter
    ((isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun b ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_preact a b) continuous_const).inter
      (isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_lt continuous_const (continuous_kinkSlope_wPart j)))

/-- Whenever `0 < X`, `slideRegion p γstar X ⊆ initActiveSet p`. -/
theorem slideRegion_subset_initActiveSet {γstar X : ℝ} (hX : 0 < X) :
    slideRegion p γstar X ⊆ initActiveSet p := fun _ hθ ↦
  mem_initActiveSet_iff.mpr (isInitiallyActive_iff.mpr ⟨0, 0, hX.trans hθ.1⟩)

/-- Whenever `0 < γstar` and `0 < X`, `slideBasePoint p γstar X ∈ slideRegion p γstar X`. -/
theorem slideBasePoint_mem_slideRegion {γstar X : ℝ} (hγ : 0 < γstar) (hX : 0 < X) :
    slideBasePoint p γstar X ∈ slideRegion p γstar X := by
  rw [mem_slideRegion_iff, slideBasePoint_def]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hmean : meanWeight p (wPart p (mkParam p
      (WithLp.toLp 2 fun j : ZMod p ↦ if j = 0 then X else -3 * X)
      (WithLp.toLp 2 fun j : ZMod p ↦ if j = 0 then X else -3 * X)
      (WithLp.toLp 2 fun j : ZMod p ↦ if j = 0 then 2 * (p : ℝ) * γstar else 0))) =
      2 * γstar := by
    rw [meanWeight_def, wPart_mkParam]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [hp]
  refine ⟨by simp [preact_def]; linarith, fun a b hab ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases ha : a = 0 <;> by_cases hb : b = 0
    · exact absurd (Prod.ext ha hb) hab
    · simp [preact_def, ha, hb]; linarith
    · simp [preact_def, ha, hb]; linarith
    · simp [preact_def, ha, hb]; linarith
  · rw [kinkSlope_def, hmean]
    simp only [wPart_mkParam, PiLp.toLp_apply, hj, ↓reduceIte, sub_zero]
    linarith

/-- Any `θ ∈ slideRegion p γstar X` satisfies the initial stratum invariant for `(∅, ∅)`. -/
theorem isStratumState_empty_of_mem_slideRegion {γstar X : ℝ} {θ : ParamSpace p}
    (hθ : θ ∈ slideRegion p γstar X) : IsStratumState p γstar X ∅ ∅ θ := by
  rw [mem_slideRegion_iff] at hθ
  refine (isStratumState_iff _ _ _ _ _).mpr
    ⟨Finset.notMem_empty 0, Finset.notMem_empty 0, hθ.1, fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun j hj _ ↦ hθ.2.1 0 j (fun h ↦ hj (congrArg Prod.snd h)),
      fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun j hj _ ↦ hθ.2.1 j 0 (fun h ↦ hj (congrArg Prod.fst h)),
      fun i j hi _ ↦ hθ.2.1 i j (fun h ↦ hi (congrArg Prod.fst h)), hθ.2.2⟩

/-- Identity `w 0 - meanWeight p w = ∑ j ∈ univ.erase 0, kinkSlope p j w`. -/
theorem w_zero_sub_meanWeight_eq_sum_kinkSlope (w : VecSpace p) :
    w 0 - meanWeight p w = ∑ j ∈ Finset.univ.erase 0, kinkSlope p j w := by
  have hsum : ∑ j ∈ Finset.univ.erase (0 : ZMod p), kinkSlope p j w =
      ∑ j : ZMod p, kinkSlope p j w - kinkSlope p 0 w :=
    eq_sub_of_add_eq' (Finset.add_sum_erase Finset.univ (fun j ↦ kinkSlope p j w)
      (Finset.mem_univ 0))
  have htot : ∑ j : ZMod p, kinkSlope p j w = 0 := by
    simp_rw [kinkSlope_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, meanWeight_def]
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul, sub_self]
  rw [hsum, htot, zero_sub, kinkSlope_def, neg_sub]

/-- Formula `w 0 - w j = (∑ i ∈ univ.erase 0, kinkSlope p i w) + kinkSlope p j w`. -/
theorem w_zero_sub_eq_sum_kinkSlope (w : VecSpace p) (j : ZMod p) :
    w 0 - w j = (∑ i ∈ Finset.univ.erase 0, kinkSlope p i w) + kinkSlope p j w := by
  rw [← w_zero_sub_meanWeight_eq_sum_kinkSlope w, kinkSlope_def]; ring

/-- Lower bound `w 0 - w j ≥ p * γ_*` whenever `∀ i ≠ 0, γ_* ≤ kinkSlope p i w`. -/
theorem w_zero_sub_ge_of_kinkSlope_ge {w : VecSpace p} {γstar : ℝ}
    (hγ : ∀ i : ZMod p, i ≠ 0 → γstar ≤ kinkSlope p i w) {j : ZMod p} (hj : j ≠ 0) :
    (p : ℝ) * γstar ≤ w 0 - w j := by
  rw [w_zero_sub_eq_sum_kinkSlope]
  have hsum : ((p : ℝ) - 1) * γstar ≤ ∑ i ∈ Finset.univ.erase 0, kinkSlope p i w := by
    have hcard : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
    calc ((p : ℝ) - 1) * γstar
        = ∑ _ ∈ Finset.univ.erase (0 : ZMod p), γstar := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (NeZero.pos p), Nat.cast_one]
      _ ≤ ∑ i ∈ Finset.univ.erase 0, kinkSlope p i w :=
          Finset.sum_le_sum fun i hi ↦ hγ i (Finset.ne_of_mem_erase hi)
  linarith [hγ j hj]

/-- Sum representation `slideGap p x w = ∑ j ∈ univ.erase 0, softmaxProb p x w j * (w 0 - w j)`.
-/
theorem slideGap_eq_sum (x : ℝ) (w : VecSpace p) :
    slideGap p x w = ∑ j ∈ Finset.univ.erase (0 : ZMod p), softmaxProb p x w j * (w 0 - w j) := by
  rw [slideGap_def]
  have h1 : w 0 = ∑ c : ZMod p, softmaxProb p x w c * w 0 := by
    rw [← Finset.sum_mul, sum_softmaxProb, one_mul]
  calc w 0 - ∑ c : ZMod p, softmaxProb p x w c * w c
      = ∑ c : ZMod p, softmaxProb p x w c * (w 0 - w c) := by
        conv_lhs => rw [h1, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
    _ = softmaxProb p x w 0 * (w 0 - w 0) +
          ∑ j ∈ Finset.univ.erase 0, softmaxProb p x w j * (w 0 - w j) :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)).symm
    _ = ∑ j ∈ Finset.univ.erase 0, softmaxProb p x w j * (w 0 - w j) := by simp

/-- Positivity of `slideGap p x w` when `2 ≤ p` and `∀ j ≠ 0, 0 < w 0 - w j`. -/
theorem slideGap_pos (hp2 : 2 ≤ p) (x : ℝ) {w : VecSpace p}
    (hd : ∀ j : ZMod p, j ≠ 0 → 0 < w 0 - w j) : 0 < slideGap p x w := by
  rw [slideGap_eq_sum]
  have h1ne0 : (1 : ZMod p) ≠ 0 := by
    have : Fact (1 < p) := ⟨by omega⟩
    intro h; have hv := congrArg ZMod.val h; rw [ZMod.val_zero, ZMod.val_one] at hv; omega
  refine Finset.sum_pos' (fun j hj ↦ mul_nonneg (softmaxProb_pos x w j).le
    (hd j (Finset.ne_of_mem_erase hj)).le)
    ⟨1, Finset.mem_erase.mpr ⟨h1ne0, Finset.mem_univ 1⟩,
      mul_pos (softmaxProb_pos x w 1) (hd 1 h1ne0)⟩

/-- Upper bound `slideGap p x w ≤ ((p : ℝ) - 1) / (Real.exp 1 * x)` (`app:A-bound`) whenever
`0 < x` and `∀ j ≠ 0, 0 ≤ w 0 - w j`. -/
theorem slideGap_le_of_pos {x : ℝ} (hx : 0 < x) {w : VecSpace p}
    (hd : ∀ j : ZMod p, j ≠ 0 → 0 ≤ w 0 - w j) :
    slideGap p x w ≤ ((p : ℝ) - 1) / (Real.exp 1 * x) := by
  rw [slideGap_eq_sum]
  have hexp_bound : ∀ z : ℝ, z * Real.exp (-z) ≤ (Real.exp 1)⁻¹ := fun z ↦ by
    have h1 := Real.add_one_le_exp (z - 1)
    have h2 : z ≤ Real.exp z * (Real.exp 1)⁻¹ := by
      have : z - 1 + 1 = z := by ring
      rw [this, Real.exp_sub, div_eq_mul_inv] at h1; exact h1
    have hp := Real.exp_pos z
    calc z * Real.exp (-z)
        ≤ (Real.exp z * (Real.exp 1)⁻¹) * Real.exp (-z) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = (Real.exp 1)⁻¹ := by rw [Real.exp_neg]; field_simp [hp.ne']
  have hterm : ∀ j ∈ Finset.univ.erase (0 : ZMod p),
      softmaxProb p x w j * (w 0 - w j) ≤ (Real.exp 1 * x)⁻¹ := fun j hj ↦ by
    have hdj := hd j (Finset.ne_of_mem_erase hj)
    have hden : Real.exp (x * w 0) ≤ ∑ c : ZMod p, Real.exp (x * w c) :=
      Finset.single_le_sum (fun c _ ↦ (Real.exp_pos (x * w c)).le) (Finset.mem_univ 0)
    have hq_le : softmaxProb p x w j ≤ Real.exp (-(x * (w 0 - w j))) := by
      rw [softmaxProb_def]
      calc Real.exp (x * w j) / ∑ c : ZMod p, Real.exp (x * w c)
          ≤ Real.exp (x * w j) / Real.exp (x * w 0) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hden
        _ = Real.exp (-(x * (w 0 - w j))) := by
            rw [← Real.exp_sub]; congr 1; ring
    have h1 := mul_le_mul_of_nonneg_right hq_le hdj
    calc softmaxProb p x w j * (w 0 - w j)
        ≤ Real.exp (-(x * (w 0 - w j))) * (w 0 - w j) := h1
      _ = x⁻¹ * ((x * (w 0 - w j)) * Real.exp (-(x * (w 0 - w j)))) := by
          field_simp [hx.ne']
      _ ≤ x⁻¹ * (Real.exp 1)⁻¹ := mul_le_mul_of_nonneg_left (hexp_bound _) (inv_nonneg.mpr hx.le)
      _ = (Real.exp 1 * x)⁻¹ := by rw [mul_inv, mul_comm]
  have hcard : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  calc ∑ j ∈ Finset.univ.erase 0, softmaxProb p x w j * (w 0 - w j)
      ≤ ∑ _ ∈ Finset.univ.erase (0 : ZMod p), (Real.exp 1 * x)⁻¹ :=
        Finset.sum_le_sum hterm
    _ = ((p : ℝ) - 1) / (Real.exp 1 * x) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (NeZero.pos p), Nat.cast_one,
          div_eq_mul_inv]

end BasicSlideLemmas

section StratumRegularity

variable {p : ℕ} [NeZero p]

private lemma lipschitzOnWith_mul' {E : Type*} [PseudoMetricSpace E] {s : Set E}
    {f g : E → ℝ} {Kf Kg : ℝ≥0} {Mf Mg : ℝ} (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    (hf : LipschitzOnWith Kf f s) (hg : LipschitzOnWith Kg g s)
    (hfb : ∀ x ∈ s, |f x| ≤ Mf) (hgb : ∀ x ∈ s, |g x| ≤ Mg) :
    LipschitzOnWith (Real.toNNReal Mf * Kg + Real.toNNReal Mg * Kf) (fun x ↦ f x * g x) s := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_
  rw [Real.dist_eq, show f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) by ring]
  have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hf) x hx y hy
  have h2 := (lipschitzOnWith_iff_dist_le_mul.mp hg) x hx y hy
  rw [Real.dist_eq] at h1 h2
  calc |f x * (g x - g y) + g y * (f x - f y)|
      ≤ |f x * (g x - g y)| + |g y * (f x - f y)| := abs_add_le _ _
    _ = |f x| * |g x - g y| + |g y| * |f x - f y| := by rw [abs_mul, abs_mul]
    _ ≤ Mf * ((Kg : ℝ) * dist x y) + Mg * ((Kf : ℝ) * dist x y) := by
        gcongr <;> [exact hfb x hx; exact hgb y hy]
    _ = ((Real.toNNReal Mf * Kg + Real.toNNReal Mg * Kf : ℝ≥0) : ℝ) * dist x y := by
        simp only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal Mf hMf,
          Real.coe_toNNReal Mg hMg]; ring

private lemma lipschitzOnWith_div_pos' {E : Type*} [PseudoMetricSpace E] {s : Set E}
    {f g : E → ℝ} {Kf Kg : ℝ≥0} {Mf m : ℝ} (hMf : 0 ≤ Mf) (hm : 0 < m)
    (hf : LipschitzOnWith Kf f s) (hg : LipschitzOnWith Kg g s)
    (hfb : ∀ x ∈ s, |f x| ≤ Mf) (hgm : ∀ x ∈ s, m ≤ g x) :
    LipschitzOnWith (Kf / Real.toNNReal m + (Real.toNNReal Mf / Real.toNNReal (m ^ 2)) * Kg)
      (fun x ↦ f x / g x) s := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_
  have hgx := hgm x hx
  have hgy := hgm y hy
  have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hf) x hx y hy
  have h2 := (lipschitzOnWith_iff_dist_le_mul.mp hg) x hx y hy
  rw [Real.dist_eq] at h1 h2 ⊢
  have heq : f x / g x - f y / g y =
      (f x - f y) / g x + f y * (g y - g x) / (g x * g y) := by
    field_simp [(hm.trans_le hgx).ne', (hm.trans_le hgy).ne']; ring
  have ht1 : |(f x - f y) / g x| ≤ ((Kf : ℝ) / m) * dist x y := by
    rw [abs_div, abs_of_pos (hm.trans_le hgx)]
    calc |f x - f y| / g x ≤ ((Kf : ℝ) * dist x y) / m :=
          div_le_div₀ (by positivity) h1 hm hgx
      _ = ((Kf : ℝ) / m) * dist x y := by ring
  have ht2 : |f y * (g y - g x) / (g x * g y)| ≤ (Mf / m ^ 2 * (Kg : ℝ)) * dist x y := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos (hm.trans_le hgx) (hm.trans_le hgy)), abs_sub_comm]
    have hnum : |f y| * |g x - g y| ≤ Mf * ((Kg : ℝ) * dist x y) :=
      mul_le_mul (hfb y hy) h2 (abs_nonneg _) hMf
    have hm2 : m ^ 2 ≤ g x * g y := by nlinarith
    calc |f y| * |g x - g y| / (g x * g y)
        ≤ (Mf * ((Kg : ℝ) * dist x y)) / m ^ 2 :=
          div_le_div₀ (by positivity) hnum (sq_pos_of_pos hm) hm2
      _ = (Mf / m ^ 2 * (Kg : ℝ)) * dist x y := by ring
  calc |f x / g x - f y / g y|
      ≤ |(f x - f y) / g x| + |f y * (g y - g x) / (g x * g y)| := by rw [heq]; exact abs_add_le _ _
    _ ≤ ((Kf : ℝ) / m) * dist x y + (Mf / m ^ 2 * (Kg : ℝ)) * dist x y := add_le_add ht1 ht2
    _ = ((Kf / Real.toNNReal m +
          (Real.toNNReal Mf / Real.toNNReal (m ^ 2)) * Kg : ℝ≥0) : ℝ) * dist x y := by
        simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, Real.coe_toNNReal Mf hMf,
          Real.coe_toNNReal m hm.le, Real.coe_toNNReal (m ^ 2) (sq_nonneg m)]; ring

/-- Local Lipschitzness of `stratumField p γstar R C` on every closed ball when `0 < γstar`. -/
theorem lipschitzOnWith_stratumField {γstar : ℝ} (hγ : 0 < γstar) (R C : Finset (ZMod p))
    (R₀ : ℝ) : ∃ K : ℝ≥0, LipschitzOnWith K (stratumField p γstar R C) (closedBall 0 R₀) := by
  by_cases hR₀ : R₀ < 0
  · refine ⟨0, fun x hx ↦ ?_⟩
    rw [mem_closedBall_zero_iff] at hx
    exact absurd (hx.trans_lt hR₀) (not_lt_of_ge (norm_nonneg x))
  have hR₀_nn : 0 ≤ R₀ := not_lt.mp hR₀
  obtain ⟨K_c, hK_c⟩ := lipschitzOnWith_closedBall_of_contDiff
    (contDiff_centralSmoothField (p := p)) R₀
  have hA_cd : ContDiff ℝ 1 (fun θ : ParamSpace p ↦ slideGap p (preact p θ 0 0) (wPart p θ)) := by
    have heq : (fun θ : ParamSpace p ↦ slideGap p (preact p θ 0 0) (wPart p θ)) =
        fun θ ↦ -lossSlope p 0 (preact p θ 0 0) (wPart p θ) := by
      ext θ; exact slideGap_eq_neg_lossSlope _ _
    rw [heq]
    have hpre : ContDiff ℝ 1 (fun θ : ParamSpace p ↦ preact p θ 0 0) := by
      simpa only [← preactCLM_apply] using (preactCLM p 0 0).contDiff
    have hw : ∀ c : ZMod p, ContDiff ℝ 1 fun θ : ParamSpace p ↦ wPart p θ c := fun c ↦
      (EuclideanSpace.proj c).contDiff.comp (wPart p).contDiff
    have hexp : ∀ c : ZMod p, ContDiff ℝ 1 fun θ : ParamSpace p ↦
        Real.exp (preact p θ 0 0 * wPart p θ c) := fun c ↦ (hpre.mul (hw c)).exp
    have hZ : ContDiff ℝ 1 fun θ : ParamSpace p ↦
        ∑ d : ZMod p, Real.exp (preact p θ 0 0 * wPart p θ d) := ContDiff.sum fun d _ ↦ hexp d
    have hsoft : ∀ c : ZMod p, ContDiff ℝ 1 fun θ : ParamSpace p ↦
        softmaxProb p (preact p θ 0 0) (wPart p θ) c := fun c ↦ by
      simp_rw [softmaxProb_def]; exact (hexp c).div hZ fun θ ↦ (sum_exp_pos _ _).ne'
    simp_rw [lossSlope_def]
    exact ((ContDiff.sum fun c _ ↦ (hsoft c).mul (hw c)).sub (hw 0)).neg
  obtain ⟨K_A, hK_A⟩ := lipschitzOnWith_closedBall_of_contDiff hA_cd R₀
  have hA_bd : ∀ θ ∈ closedBall (0 : ParamSpace p) R₀,
      |slideGap p (preact p θ 0 0) (wPart p θ)| ≤ 2 * R₀ := fun θ hθ ↦ by
    rw [mem_closedBall_zero_iff] at hθ
    rw [slideGap_def]
    have hc : ∀ c : ZMod p, |wPart p θ c| ≤ R₀ := fun c ↦
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (wPart p θ) c).trans (norm_wPart_le θ)).trans hθ
    have hsum : |∑ c : ZMod p, softmaxProb p (preact p θ 0 0) (wPart p θ) c * wPart p θ c| ≤ R₀ :=
      (Finset.abs_sum_le_sum_abs _ _).trans (by
        calc ∑ c : ZMod p, |softmaxProb p (preact p θ 0 0) (wPart p θ) c * wPart p θ c|
            ≤ ∑ c : ZMod p, softmaxProb p (preact p θ 0 0) (wPart p θ) c * R₀ :=
              Finset.sum_le_sum fun c _ ↦ by
                rw [abs_mul, abs_of_nonneg (softmaxProb_pos _ _ _).le]
                exact mul_le_mul_of_nonneg_left (hc c) (softmaxProb_pos _ _ _).le
          _ = R₀ := by rw [← Finset.sum_mul, sum_softmaxProb, one_mul])
    exact (abs_sub _ _).trans (by linarith [hc 0])
  have hγ_lip : ∀ j : ZMod p, LipschitzWith 2 (fun θ : ParamSpace p ↦ kinkSlope p j (wPart p θ)) :=
    fun j ↦ LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ by
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_ofNat]
      have h1 : meanWeight p (wPart p θ₁) - meanWeight p (wPart p θ₂) =
          meanWeight p (wPart p (θ₁ - θ₂)) := by
        simp [meanWeight_def, Finset.sum_sub_distrib]; ring
      have hsub : kinkSlope p j (wPart p θ₁) - kinkSlope p j (wPart p θ₂) =
          meanWeight p (wPart p (θ₁ - θ₂)) - wPart p (θ₁ - θ₂) j := by
        simp only [kinkSlope_def]; rw [← h1]; simp only [map_sub, PiLp.sub_apply]; ring
      have hw_bd : ∀ c : ZMod p, |wPart p (θ₁ - θ₂) c| ≤ ‖θ₁ - θ₂‖ := fun c ↦ by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le _ c).trans (norm_wPart_le _)
      have hm_le : |meanWeight p (wPart p (θ₁ - θ₂))| ≤ ‖θ₁ - θ₂‖ := by
        rw [meanWeight_def, abs_mul, abs_of_nonneg (by positivity)]
        have hsum : |∑ c : ZMod p, wPart p (θ₁ - θ₂) c| ≤ (p : ℝ) * ‖θ₁ - θ₂‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans (by
            calc ∑ c : ZMod p, |wPart p (θ₁ - θ₂) c|
                ≤ ∑ _ : ZMod p, ‖θ₁ - θ₂‖ := Finset.sum_le_sum fun c _ ↦ hw_bd c
              _ = (p : ℝ) * ‖θ₁ - θ₂‖ := by simp [ZMod.card])
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
        calc (p : ℝ)⁻¹ * |∑ c : ZMod p, wPart p (θ₁ - θ₂) c|
            ≤ (p : ℝ)⁻¹ * ((p : ℝ) * ‖θ₁ - θ₂‖) := mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = ‖θ₁ - θ₂‖ := by field_simp [hp_pos.ne']
      rw [hsub]; exact (abs_sub _ _).trans (by linarith [hw_bd j])
  have hγ_bd : ∀ j : ZMod p, ∀ θ ∈ closedBall (0 : ParamSpace p) R₀,
      |kinkSlope p j (wPart p θ)| ≤ 2 * R₀ := fun j θ hθ ↦ by
    have h := (hγ_lip j).dist_le_mul θ 0
    have h0 : kinkSlope p j (wPart p 0) = 0 := by simp [kinkSlope_def, meanWeight_def]
    rw [h0, Real.dist_eq, sub_zero, dist_zero_right, NNReal.coe_ofNat] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hθ) zero_le_two)
  have hcoeff : ∀ (S : Finset (ZMod p)) (j : ZMod p), ∃ K : ℝ≥0,
      LipschitzOnWith K (fun θ : ParamSpace p ↦
        stratumAlpha p γstar S θ j * kinkSlope p j (wPart p θ)) (closedBall 0 R₀) := fun S j ↦ by
    let den : ParamSpace p → ℝ := fun θ ↦
      ((S.card : ℝ) + 1) * max (kinkSlope p j (wPart p θ)) (γstar / 2)
    have hden_lip : LipschitzOnWith (Real.toNNReal ((S.card : ℝ) + 1) * 2) den
        (closedBall 0 R₀) := by
      refine lipschitzOnWith_iff_dist_le_mul.mpr fun θ₁ _ θ₂ _ ↦ ?_
      rw [Real.dist_eq]
      dsimp only [den]
      have hmax : |max (kinkSlope p j (wPart p θ₁)) (γstar / 2) -
          max (kinkSlope p j (wPart p θ₂)) (γstar / 2)| ≤
          2 * dist θ₁ θ₂ := by
        have h1 := (hγ_lip j).dist_le_mul θ₁ θ₂
        rw [Real.dist_eq, NNReal.coe_ofNat] at h1
        have h2 : ∀ a b c : ℝ, |max a c - max b c| ≤ |a - b| := fun a b c ↦ by
          rcases le_total a c with hac | hca <;> rcases le_total b c with hbc | hcb
          · simp [max_eq_right hac, max_eq_right hbc]
          · rw [max_eq_right hac, max_eq_left hcb,
              abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
          · rw [max_eq_left hca, max_eq_right hbc,
              abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · rw [max_eq_left hca, max_eq_left hcb]
        exact (h2 _ _ _).trans h1
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (S.card : ℝ) + 1),
        NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (by positivity)]
      calc ((S.card : ℝ) + 1) * |max _ _ - max _ _|
          ≤ ((S.card : ℝ) + 1) * (2 * dist θ₁ θ₂) := mul_le_mul_of_nonneg_left hmax (by positivity)
        _ = ((S.card : ℝ) + 1) * 2 * dist θ₁ θ₂ := by ring
    have hden_pos : ∀ θ ∈ closedBall (0 : ParamSpace p) R₀, γstar / 2 ≤ den θ := fun θ _ ↦ by
      dsimp only [den]
      have h1 : (1 : ℝ) ≤ (S.card : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
      calc γstar / 2 ≤ ((S.card : ℝ) + 1) * (γstar / 2) := le_mul_of_one_le_left (by positivity) h1
        _ ≤ ((S.card : ℝ) + 1) * max (kinkSlope p j (wPart p θ)) (γstar / 2) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    have hq_lip := lipschitzOnWith_div_pos' (by positivity : 0 ≤ 2 * R₀) (half_pos hγ)
      hK_A hden_lip hA_bd hden_pos
    have hα_lip : LipschitzOnWith (1 * _) (fun θ : ParamSpace p ↦ stratumAlpha p γstar S θ j)
        (closedBall 0 R₀) :=
      lipschitzWith_clamp01.comp_lipschitzOnWith hq_lip
    have hα_bd : ∀ θ ∈ closedBall (0 : ParamSpace p) R₀, |stratumAlpha p γstar S θ j| ≤ 1 :=
      fun θ _ ↦ by
        rw [stratumAlpha_def, abs_of_nonneg (clamp01_nonneg _)]
        exact clamp01_le_one _
    exact ⟨_, lipschitzOnWith_mul' zero_le_one (by positivity) hα_lip
      (hγ_lip j).lipschitzOnWith hα_bd (hγ_bd j)⟩
  have hterm : ∀ (S : Finset (ZMod p)) (F : ZMod p → ParamSpace p),
      ∀ j : ZMod p, ∃ K : ℝ≥0, LipschitzOnWith K (fun θ : ParamSpace p ↦
        ((p : ℝ) ^ 2)⁻¹ • ((stratumAlpha p γstar S θ j * kinkSlope p j (wPart p θ)) • F j))
        (closedBall 0 R₀) := fun S F j ↦ by
    obtain ⟨Kj, hKj⟩ := hcoeff S j
    refine ⟨Real.toNNReal (((p : ℝ) ^ 2)⁻¹) * (Kj * ‖F j‖₊),
      lipschitzOnWith_iff_dist_le_mul.mpr fun θ₁ h₁ θ₂ h₂ ↦ ?_⟩
    have hd := (lipschitzOnWith_iff_dist_le_mul.mp hKj) θ₁ h₁ θ₂ h₂
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), ← sub_smul,
      norm_smul]
    rw [Real.dist_eq] at hd
    rw [NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), coe_nnNorm]
    calc ((p : ℝ) ^ 2)⁻¹ * (|stratumAlpha p γstar S θ₁ j * kinkSlope p j (wPart p θ₁) -
          stratumAlpha p γstar S θ₂ j * kinkSlope p j (wPart p θ₂)| * ‖F j‖)
        ≤ ((p : ℝ) ^ 2)⁻¹ * (((Kj : ℝ) * dist θ₁ θ₂) * ‖F j‖) := by gcongr
      _ = ((p : ℝ) ^ 2)⁻¹ * ((Kj : ℝ) * ‖F j‖) * dist θ₁ θ₂ := by ring
  have hsum_lip : ∀ (T : Finset (ZMod p)) (G : ZMod p → ParamSpace p → ParamSpace p),
      (∀ j ∈ T, ∃ Kj : ℝ≥0, LipschitzOnWith Kj (G j) (closedBall 0 R₀)) →
      ∃ K : ℝ≥0, LipschitzOnWith K (fun θ ↦ ∑ j ∈ T, G j θ) (closedBall 0 R₀) := by
    intro T G hG
    classical
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨0, lipschitzOnWith_iff_dist_le_mul.mpr fun _ _ _ _ ↦ by simp⟩
    | insert a T ha ih =>
      obtain ⟨Ka, hKa⟩ := hG a (Finset.mem_insert_self a T)
      obtain ⟨KT, hKT⟩ := ih fun j hj ↦ hG j (Finset.mem_insert_of_mem hj)
      refine ⟨Ka + KT, lipschitzOnWith_iff_dist_le_mul.mpr fun θ₁ h₁ θ₂ h₂ ↦ ?_⟩
      simp only [Finset.sum_insert ha]
      have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hKa) θ₁ h₁ θ₂ h₂
      have h2 := (lipschitzOnWith_iff_dist_le_mul.mp hKT) θ₁ h₁ θ₂ h₂
      rw [dist_eq_norm] at h1 h2 ⊢
      calc ‖(G a θ₁ + ∑ x ∈ T, G x θ₁) - (G a θ₂ + ∑ x ∈ T, G x θ₂)‖
          = ‖(G a θ₁ - G a θ₂) + (∑ x ∈ T, G x θ₁ - ∑ x ∈ T, G x θ₂)‖ := by congr 1; abel
        _ ≤ ‖G a θ₁ - G a θ₂‖ + ‖∑ x ∈ T, G x θ₁ - ∑ x ∈ T, G x θ₂‖ := norm_add_le _ _
        _ ≤ (Ka : ℝ) * dist θ₁ θ₂ + (KT : ℝ) * dist θ₁ θ₂ := add_le_add h1 h2
        _ = ((Ka + KT : ℝ≥0) : ℝ) * dist θ₁ θ₂ := by push_cast; ring
  have hrow_eq : ∀ j : ZMod p, (fun θ : ParamSpace p ↦
      ((p : ℝ) ^ 2)⁻¹ • mkParam p
        ((stratumAlpha p γstar R θ j * kinkSlope p j (wPart p θ)) • eVec p 0)
        ((stratumAlpha p γstar R θ j * kinkSlope p j (wPart p θ)) • eVec p j) 0) =
      fun θ ↦ ((p : ℝ) ^ 2)⁻¹ • ((stratumAlpha p γstar R θ j * kinkSlope p j (wPart p θ)) •
        mkParam p (eVec p 0) (eVec p j) 0) := fun j ↦ by
    ext θ ⟨i, c⟩; fin_cases i <;> simp [mkParam_def]
  have hcol_eq : ∀ j : ZMod p, (fun θ : ParamSpace p ↦
      ((p : ℝ) ^ 2)⁻¹ • mkParam p
        ((stratumAlpha p γstar C θ j * kinkSlope p j (wPart p θ)) • eVec p j)
        ((stratumAlpha p γstar C θ j * kinkSlope p j (wPart p θ)) • eVec p 0) 0) =
      fun θ ↦ ((p : ℝ) ^ 2)⁻¹ • ((stratumAlpha p γstar C θ j * kinkSlope p j (wPart p θ)) •
        mkParam p (eVec p j) (eVec p 0) 0) := fun j ↦ by
    ext θ ⟨i, c⟩; fin_cases i <;> simp [mkParam_def]
  obtain ⟨Kr, hKr⟩ := hsum_lip (R.erase 0) _ fun j _ ↦ hterm R (fun k ↦ mkParam p (eVec p 0)
    (eVec p k) 0) j
  obtain ⟨Kc, hKc⟩ := hsum_lip (C.erase 0) _ fun j _ ↦ hterm C (fun k ↦ mkParam p (eVec p k)
    (eVec p 0) 0) j
  refine ⟨K_c + Kr + Kc, lipschitzOnWith_iff_dist_le_mul.mpr fun θ₁ h₁ θ₂ h₂ ↦ ?_⟩
  simp only [stratumField_def]
  have hsum_r : ∀ θ, (∑ j ∈ R.erase 0, ((p : ℝ) ^ 2)⁻¹ • mkParam p
      ((stratumAlpha p γstar R θ j * kinkSlope p j (wPart p θ)) • eVec p 0)
      ((stratumAlpha p γstar R θ j * kinkSlope p j (wPart p θ)) • eVec p j) 0) =
      ∑ j ∈ R.erase 0, ((p : ℝ) ^ 2)⁻¹ • ((stratumAlpha p γstar R θ j *
        kinkSlope p j (wPart p θ)) • mkParam p (eVec p 0) (eVec p j) 0) :=
    fun θ ↦ Finset.sum_congr rfl fun j _ ↦ congrFun (hrow_eq j) θ
  have hsum_c : ∀ θ, (∑ j ∈ C.erase 0, ((p : ℝ) ^ 2)⁻¹ • mkParam p
      ((stratumAlpha p γstar C θ j * kinkSlope p j (wPart p θ)) • eVec p j)
      ((stratumAlpha p γstar C θ j * kinkSlope p j (wPart p θ)) • eVec p 0) 0) =
      ∑ j ∈ C.erase 0, ((p : ℝ) ^ 2)⁻¹ • ((stratumAlpha p γstar C θ j *
        kinkSlope p j (wPart p θ)) • mkParam p (eVec p j) (eVec p 0) 0) :=
    fun θ ↦ Finset.sum_congr rfl fun j _ ↦ congrFun (hcol_eq j) θ
  rw [hsum_r θ₁, hsum_r θ₂, hsum_c θ₁, hsum_c θ₂]
  have d1 := (lipschitzOnWith_iff_dist_le_mul.mp hK_c) θ₁ h₁ θ₂ h₂
  have d2 := (lipschitzOnWith_iff_dist_le_mul.mp hKr) θ₁ h₁ θ₂ h₂
  have d3 := (lipschitzOnWith_iff_dist_le_mul.mp hKc) θ₁ h₁ θ₂ h₂
  rw [dist_eq_norm] at d1 d2 d3 ⊢
  let F1 := centralSmoothField p θ₁
  let F2 := centralSmoothField p θ₂
  let R1 := ∑ j ∈ R.erase 0, ((p : ℝ) ^ 2)⁻¹ • ((stratumAlpha p γstar R θ₁ j *
    kinkSlope p j (wPart p θ₁)) • mkParam p (eVec p 0) (eVec p j) 0)
  let R2 := ∑ j ∈ R.erase 0, ((p : ℝ) ^ 2)⁻¹ • ((stratumAlpha p γstar R θ₂ j *
    kinkSlope p j (wPart p θ₂)) • mkParam p (eVec p 0) (eVec p j) 0)
  let C1 := ∑ j ∈ C.erase 0, ((p : ℝ) ^ 2)⁻¹ • ((stratumAlpha p γstar C θ₁ j *
    kinkSlope p j (wPart p θ₁)) • mkParam p (eVec p j) (eVec p 0) 0)
  let C2 := ∑ j ∈ C.erase 0, ((p : ℝ) ^ 2)⁻¹ • ((stratumAlpha p γstar C θ₂ j *
    kinkSlope p j (wPart p θ₂)) • mkParam p (eVec p j) (eVec p 0) 0)
  change ‖(F1 - R1 - C1) - (F2 - R2 - C2)‖ ≤ _
  have hdiff : (F1 - R1 - C1) - (F2 - R2 - C2) = (F1 - F2) - (R1 - R2) - (C1 - C2) := by abel
  calc ‖(F1 - R1 - C1) - (F2 - R2 - C2)‖
      ≤ ‖F1 - F2‖ + ‖R1 - R2‖ + ‖C1 - C2‖ := by
        rw [hdiff]
        exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (K_c : ℝ) * dist θ₁ θ₂ + (Kr : ℝ) * dist θ₁ θ₂ + (Kc : ℝ) * dist θ₁ θ₂ :=
        add_le_add (add_le_add d1 d2) d3
    _ = ((K_c + Kr + Kc : ℝ≥0) : ℝ) * dist θ₁ θ₂ := by push_cast; ring

/-- Global linear growth bound on `stratumField p γstar R C`. -/
theorem linearGrowth_stratumField (γstar : ℝ) (R C : Finset (ZMod p)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ θ : ParamSpace p, ‖stratumField p γstar R C θ‖ ≤ K * ‖θ‖ + 0 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  refine ⟨4 + 2 * Real.sqrt p + 8 * p, by positivity, fun θ ↦ ?_⟩
  rw [add_zero, stratumField_def]
  have h1 : ‖centralSmoothField p θ‖ ≤ (4 + 2 * Real.sqrt p) * ‖θ‖ := by
    simpa only [add_zero] using linearGrowth_centralSmoothField θ
  have hk_le : ∀ j : ZMod p, |kinkSlope p j (wPart p θ)| ≤ 2 * ‖θ‖ := fun j ↦ by
    rw [kinkSlope_def]
    have hc : ∀ c : ZMod p, |wPart p θ c| ≤ ‖θ‖ := fun c ↦ by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (wPart p θ) c).trans (norm_wPart_le θ)
    have hm : |meanWeight p (wPart p θ)| ≤ ‖θ‖ := by
      rw [meanWeight_def, abs_mul, abs_of_nonneg (by positivity)]
      have hsum : |∑ c : ZMod p, wPart p θ c| ≤ (p : ℝ) * ‖θ‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (by
          calc ∑ c : ZMod p, |wPart p θ c| ≤ ∑ _ : ZMod p, ‖θ‖ :=
                Finset.sum_le_sum fun c _ ↦ hc c
            _ = (p : ℝ) * ‖θ‖ := by simp [ZMod.card])
      calc (p : ℝ)⁻¹ * |∑ c : ZMod p, wPart p θ c| ≤ (p : ℝ)⁻¹ * ((p : ℝ) * ‖θ‖) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = ‖θ‖ := by field_simp [hp_pos.ne']
    exact (abs_sub _ _).trans (by linarith [hc j])
  have hsum_bd : ∀ (T S : Finset (ZMod p)) (F₁ F₂ : ZMod p → VecSpace p),
      (∀ j, ‖F₁ j‖ = 1) → (∀ j, ‖F₂ j‖ = 1) →
      ‖∑ j ∈ T, ((p : ℝ) ^ 2)⁻¹ • mkParam p
        ((stratumAlpha p γstar S θ j * kinkSlope p j (wPart p θ)) • F₁ j)
        ((stratumAlpha p γstar S θ j * kinkSlope p j (wPart p θ)) • F₂ j) 0‖ ≤
        4 * (p : ℝ) * ‖θ‖ := by
    intro T S F₁ F₂ hF₁ hF₂
    have hcard : (T.card : ℝ) ≤ p := by
      exact_mod_cast (Finset.card_le_univ T).trans_eq (ZMod.card p)
    have hterm_le : ∀ j : ZMod p,
        ‖((p : ℝ) ^ 2)⁻¹ • mkParam p
          ((stratumAlpha p γstar S θ j * kinkSlope p j (wPart p θ)) • F₁ j)
          ((stratumAlpha p γstar S θ j * kinkSlope p j (wPart p θ)) • F₂ j) 0‖ ≤
          4 * ((p : ℝ) ^ 2)⁻¹ * ‖θ‖ := fun j ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hmk : ‖mkParam p
          ((stratumAlpha p γstar S θ j * kinkSlope p j (wPart p θ)) • F₁ j)
          ((stratumAlpha p γstar S θ j * kinkSlope p j (wPart p θ)) • F₂ j) 0‖ ≤
          4 * ‖θ‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_mkParam, norm_zero,
          zero_pow two_ne_zero, add_zero, norm_smul, norm_smul, hF₁ j, hF₂ j, mul_one,
          Real.norm_eq_abs]
        have hα1 : |stratumAlpha p γstar S θ j| ≤ 1 := by
          rw [stratumAlpha_def, abs_of_nonneg (clamp01_nonneg _)]
          exact clamp01_le_one _
        have hprod : |stratumAlpha p γstar S θ j * kinkSlope p j (wPart p θ)| ≤ 2 * ‖θ‖ := by
          rw [abs_mul]
          exact (mul_le_mul hα1 (hk_le j) (abs_nonneg _) zero_le_one).trans (by linarith)
        have hsq : |stratumAlpha p γstar S θ j * kinkSlope p j (wPart p θ)| ^ 2 ≤
            (2 * ‖θ‖) ^ 2 := by
          rw [sq, sq]; exact mul_self_le_mul_self (abs_nonneg _) hprod
        calc |stratumAlpha p γstar S θ j * kinkSlope p j (wPart p θ)| ^ 2 +
              |stratumAlpha p γstar S θ j * kinkSlope p j (wPart p θ)| ^ 2
            ≤ (2 * ‖θ‖) ^ 2 + (2 * ‖θ‖) ^ 2 := add_le_add hsq hsq
          _ = 8 * ‖θ‖ ^ 2 := by ring
          _ ≤ (4 * ‖θ‖) ^ 2 := by nlinarith [sq_nonneg ‖θ‖]
      calc ((p : ℝ) ^ 2)⁻¹ * ‖mkParam p _ _ 0‖ ≤ ((p : ℝ) ^ 2)⁻¹ * (4 * ‖θ‖) := by gcongr
        _ = 4 * ((p : ℝ) ^ 2)⁻¹ * ‖θ‖ := by ring
    have hp2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ p := by exact_mod_cast NeZero.pos p
      nlinarith
    have hinv : ((p : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp2
    have hmul_inv : 4 * (p : ℝ) * ((p : ℝ) ^ 2)⁻¹ * ‖θ‖ ≤ 4 * (p : ℝ) * 1 * ‖θ‖ := by
      gcongr
    calc ‖∑ j ∈ T, _‖ ≤ ∑ j ∈ T, _ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ T, 4 * ((p : ℝ) ^ 2)⁻¹ * ‖θ‖ := Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = (T.card : ℝ) * (4 * ((p : ℝ) ^ 2)⁻¹ * ‖θ‖) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p : ℝ) * (4 * ((p : ℝ) ^ 2)⁻¹ * ‖θ‖) := by gcongr
      _ = 4 * (p : ℝ) * ((p : ℝ) ^ 2)⁻¹ * ‖θ‖ := by ring
      _ ≤ 4 * (p : ℝ) * 1 * ‖θ‖ := hmul_inv
      _ = 4 * (p : ℝ) * ‖θ‖ := by ring
  have hr := hsum_bd (R.erase 0) R (fun _ ↦ eVec p 0) (eVec p)
    (fun _ ↦ norm_eVec 0) (fun j ↦ norm_eVec j)
  have hc := hsum_bd (C.erase 0) C (eVec p) (fun _ ↦ eVec p 0)
    (fun j ↦ norm_eVec j) (fun _ ↦ norm_eVec 0)
  calc ‖centralSmoothField p θ - _ - _‖
      ≤ ‖centralSmoothField p θ‖ + ‖∑ j ∈ R.erase 0, _‖ + ‖∑ j ∈ C.erase 0, _‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (4 + 2 * Real.sqrt p) * ‖θ‖ + 4 * p * ‖θ‖ + 4 * p * ‖θ‖ := by linarith
    _ = (4 + 2 * Real.sqrt p + 8 * p) * ‖θ‖ := by ring

end StratumRegularity

section StratumAnalysis

variable {p : ℕ} [NeZero p]

/-- Exact coordinatewise formulas for `stratumField` when `0 ∉ R` and `0 ∉ C`. -/
theorem stratumField_parts_eq {γstar : ℝ} {R C : Finset (ZMod p)} (hR0 : (0 : ZMod p) ∉ R)
    (hC0 : (0 : ZMod p) ∉ C) (θ : ParamSpace p) :
    let x := preact p θ 0 0
    let w := wPart p θ
    let A := slideGap p x w
    (uPart p (stratumField p γstar R C θ) 0 =
      ((p : ℝ) ^ 2)⁻¹ * (A - ∑ j ∈ R, stratumAlpha p γstar R θ j * kinkSlope p j w)) ∧
    (∀ j : ZMod p, j ≠ 0 → uPart p (stratumField p γstar R C θ) j =
      if j ∈ C then
        -(((p : ℝ) ^ 2)⁻¹ * (stratumAlpha p γstar C θ j * kinkSlope p j w))
      else 0) ∧
    (vPart p (stratumField p γstar R C θ) 0 =
      ((p : ℝ) ^ 2)⁻¹ * (A - ∑ j ∈ C, stratumAlpha p γstar C θ j * kinkSlope p j w)) ∧
    (∀ j : ZMod p, j ≠ 0 → vPart p (stratumField p γstar R C θ) j =
      if j ∈ R then
        -(((p : ℝ) ^ 2)⁻¹ * (stratumAlpha p γstar R θ j * kinkSlope p j w))
      else 0) ∧
    (∀ c : ZMod p,
      wPart p (stratumField p γstar R C θ) c = wPart p (centralSmoothField p θ) c) := by
  have hRe : R.erase 0 = R := Finset.erase_eq_of_notMem hR0
  have hCe : C.erase 0 = C := Finset.erase_eq_of_notMem hC0
  have hu_sum : ∀ (S : Finset (ZMod p)) (f : ZMod p → ParamSpace p) (c : ZMod p),
      uPart p (∑ j ∈ S, f j) c = ∑ j ∈ S, uPart p (f j) c := fun S f c ↦ by
    change ((EuclideanSpace.proj c).comp (uPart p)) (∑ j ∈ S, f j) = _
    rw [map_sum]; rfl
  have hv_sum : ∀ (S : Finset (ZMod p)) (f : ZMod p → ParamSpace p) (c : ZMod p),
      vPart p (∑ j ∈ S, f j) c = ∑ j ∈ S, vPart p (f j) c := fun S f c ↦ by
    change ((EuclideanSpace.proj c).comp (vPart p)) (∑ j ∈ S, f j) = _
    rw [map_sum]; rfl
  have hw_sum : ∀ (S : Finset (ZMod p)) (f : ZMod p → ParamSpace p) (c : ZMod p),
      wPart p (∑ j ∈ S, f j) c = ∑ j ∈ S, wPart p (f j) c := fun S f c ↦ by
    change ((EuclideanSpace.proj c).comp (wPart p)) (∑ j ∈ S, f j) = _
    rw [map_sum]; rfl
  have hsum_neg : ∀ (S : Finset (ZMod p)) (a : ZMod p) (f : ZMod p → ℝ),
      (∑ j ∈ S, if a = j then f j else 0) = if a ∈ S then f a else 0 := fun S a f ↦ by
    classical
    by_cases ha : a ∈ S
    · rw [ite_eq_left ha, Finset.sum_eq_single a]
      · simp
      · intro j _ hja; simp [Ne.symm hja]
      · intro h; exact absurd ha h
    · rw [ite_eq_right ha]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : a ≠ j := fun h ↦ ha (h ▸ hj)
      simp [hne]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [stratumField_def, hRe, hCe]
    simp only [map_sub, PiLp.sub_apply, hu_sum, map_smul, PiLp.smul_apply, smul_eq_mul,
      uPart_mkParam, eVec_apply, ite_true, mul_one, centralSmoothField_def, gateGrad_def,
      map_neg, PiLp.neg_apply, add_zero, slideGap_eq_neg_lossSlope]
    have hC0' : ∑ j ∈ C, ((p : ℝ) ^ 2)⁻¹ *
        ((stratumAlpha p γstar C θ j * kinkSlope p j (wPart p θ)) *
          if (0 : ZMod p) = j then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have h0j : (0 : ZMod p) ≠ j := fun h ↦ hC0 (h ▸ hj)
        simp [h0j]
    rw [hC0', sub_zero, ← Finset.mul_sum]
    ring
  · intro j hj
    rw [stratumField_def, hRe, hCe]
    simp only [map_sub, PiLp.sub_apply, hu_sum, map_smul, PiLp.smul_apply, smul_eq_mul,
      uPart_mkParam, eVec_apply, hj, ite_false, mul_zero, centralSmoothField_def, gateGrad_def,
      map_neg, PiLp.neg_apply, neg_zero]
    have hR0' : ∑ x ∈ R, (0 : ℝ) = 0 := Finset.sum_const_zero
    rw [hR0', sub_self, zero_sub]
    have h1 := hsum_neg C j fun k ↦ ((p : ℝ) ^ 2)⁻¹ *
      (stratumAlpha p γstar C θ k * kinkSlope p k (wPart p θ))
    have h2 : ∑ k ∈ C, ((p : ℝ) ^ 2)⁻¹ *
        ((stratumAlpha p γstar C θ k * kinkSlope p k (wPart p θ)) *
          if j = k then 1 else 0) =
        ∑ k ∈ C, if j = k then ((p : ℝ) ^ 2)⁻¹ *
          (stratumAlpha p γstar C θ k * kinkSlope p k (wPart p θ)) else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    rw [h2, h1]
    split_ifs <;> ring
  · rw [stratumField_def, hRe, hCe]
    simp only [map_sub, PiLp.sub_apply, hv_sum, map_smul, PiLp.smul_apply, smul_eq_mul,
      vPart_mkParam, eVec_apply, ite_true, mul_one, centralSmoothField_def, gateGrad_def,
      map_neg, PiLp.neg_apply, add_zero, slideGap_eq_neg_lossSlope]
    have hR0' : ∑ j ∈ R, ((p : ℝ) ^ 2)⁻¹ *
        ((stratumAlpha p γstar R θ j * kinkSlope p j (wPart p θ)) *
          if (0 : ZMod p) = j then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have h0j : (0 : ZMod p) ≠ j := fun h ↦ hR0 (h ▸ hj)
        simp [h0j]
    rw [hR0', sub_zero, ← Finset.mul_sum]
    ring
  · intro j hj
    rw [stratumField_def, hRe, hCe]
    simp only [map_sub, PiLp.sub_apply, hv_sum, map_smul, PiLp.smul_apply, smul_eq_mul,
      vPart_mkParam, eVec_apply, hj, ite_false, mul_zero, centralSmoothField_def, gateGrad_def,
      map_neg, PiLp.neg_apply, neg_zero]
    have hC0' : ∑ x ∈ C, (0 : ℝ) = 0 := Finset.sum_const_zero
    rw [hC0', sub_zero, zero_sub]
    have h1 := hsum_neg R j fun k ↦ ((p : ℝ) ^ 2)⁻¹ *
      (stratumAlpha p γstar R θ k * kinkSlope p k (wPart p θ))
    have h2 : ∑ k ∈ R, ((p : ℝ) ^ 2)⁻¹ *
        ((stratumAlpha p γstar R θ k * kinkSlope p k (wPart p θ)) *
          if j = k then 1 else 0) =
        ∑ k ∈ R, if j = k then ((p : ℝ) ^ 2)⁻¹ *
          (stratumAlpha p γstar R θ k * kinkSlope p k (wPart p θ)) else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    rw [h2, h1]
    split_ifs <;> ring
  · intro c
    rw [stratumField_def]
    simp only [map_sub, PiLp.sub_apply, hw_sum, map_smul, PiLp.smul_apply, wPart_mkParam,
      PiLp.zero_apply, smul_eq_mul, mul_zero, Finset.sum_const_zero, sub_zero]

/-- Admissibility (`0 ≤ α_j ≤ 1`) and negative subgradient membership when `(0, 0)` is active,
all uncaptured cross gates are `≤ 0`, off-cross gates are `< 0`, `X ≤ x`, and `γ_* ≤ γ_j`
(`lem:app-sliding`). -/
theorem lem_app_sliding (hp5 : 5 ≤ p) {γstar X : ℝ} (hγ : 0 < γstar)
    (hX : ((p : ℝ) - 1) / (Real.exp 1 * γstar) < X) {R C : Finset (ZMod p)}
    (hR0 : (0 : ZMod p) ∉ R) (hC0 : (0 : ZMod p) ∉ C) {θ : ParamSpace p}
    (hx : X ≤ preact p θ 0 0) (hkink : ∀ j : ZMod p, j ≠ 0 → γstar ≤ kinkSlope p j (wPart p θ))
    (hrow_z : ∀ j ∈ R, preact p θ 0 j = 0)
    (hcol_z : ∀ j ∈ C, preact p θ j 0 = 0)
    (hrow_nonpos : ∀ j : ZMod p, j ≠ 0 → j ∉ R → preact p θ 0 j ≤ 0)
    (hcol_nonpos : ∀ j : ZMod p, j ≠ 0 → j ∉ C → preact p θ j 0 ≤ 0)
    (hoff : ∀ i j : ZMod p, i ≠ 0 → j ≠ 0 → preact p θ i j < 0) :
    (∀ S : Finset (ZMod p), ∀ j : ZMod p, j ≠ 0 →
      0 ≤ slideGap p (preact p θ 0 0) (wPart p θ) /
          (((S.card : ℝ) + 1) * max (kinkSlope p j (wPart p θ)) (γstar / 2)) ∧
        slideGap p (preact p θ 0 0) (wPart p θ) /
          (((S.card : ℝ) + 1) * max (kinkSlope p j (wPart p θ)) (γstar / 2)) ≤ 1) ∧
    (∀ j ∈ R, stratumAlpha p γstar R θ j * kinkSlope p j (wPart p θ) =
      slideGap p (preact p θ 0 0) (wPart p θ) / ((R.card : ℝ) + 1)) ∧
    (∀ j ∈ C, stratumAlpha p γstar C θ j * kinkSlope p j (wPart p θ) =
      slideGap p (preact p θ 0 0) (wPart p θ) / ((C.card : ℝ) + 1)) ∧
    -(stratumField p γstar R C θ) ∈ clarkeGradSubdiff (lossFun p) θ := by
  have hp2 : 2 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hX_pos : 0 < X := lt_of_le_of_lt (by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    exact div_nonneg (by linarith) (mul_pos (Real.exp_pos 1) hγ).le) hX
  have hx_pos : 0 < preact p θ 0 0 := lt_of_lt_of_le hX_pos hx
  have hd_pos : ∀ j : ZMod p, j ≠ 0 → 0 < wPart p θ 0 - wPart p θ j := fun j hj ↦ by
    have := w_zero_sub_ge_of_kinkSlope_ge hkink hj
    linarith [mul_pos hp_pos hγ]
  have hA_pos : 0 < slideGap p (preact p θ 0 0) (wPart p θ) :=
    slideGap_pos hp2 _ hd_pos
  have hA_le : slideGap p (preact p θ 0 0) (wPart p θ) ≤ ((p : ℝ) - 1) / (Real.exp 1 * X) :=
    (slideGap_le_of_pos hx_pos fun j hj ↦ (hd_pos j hj).le).trans
      (div_le_div_of_nonneg_left (by
        have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
        linarith) (mul_pos (Real.exp_pos 1) hX_pos)
        (mul_le_mul_of_nonneg_left hx (Real.exp_pos 1).le))
  have hadm : ∀ (S : Finset (ZMod p)) (j : ZMod p), j ≠ 0 →
      0 ≤ slideGap p (preact p θ 0 0) (wPart p θ) /
          (((S.card : ℝ) + 1) * max (kinkSlope p j (wPart p θ)) (γstar / 2)) ∧
        slideGap p (preact p θ 0 0) (wPart p θ) /
          (((S.card : ℝ) + 1) * max (kinkSlope p j (wPart p θ)) (γstar / 2)) ≤ 1 := by
    intro S j hj
    have hkj := hkink j hj
    have hmax : max (kinkSlope p j (wPart p θ)) (γstar / 2) = kinkSlope p j (wPart p θ) :=
      max_eq_left (by linarith)
    rw [hmax]
    have hden_pos : 0 < ((S.card : ℝ) + 1) * kinkSlope p j (wPart p θ) :=
      mul_pos (by positivity) (lt_of_lt_of_le hγ hkj)
    refine ⟨div_nonneg hA_pos.le hden_pos.le, (div_le_one hden_pos).mpr ?_⟩
    have hprod1 : ((p : ℝ) - 1) / (Real.exp 1 * X) < γstar := by
      have heX : 0 < Real.exp 1 * X := mul_pos (Real.exp_pos 1) hX_pos
      have heγ : 0 < Real.exp 1 * γstar := mul_pos (Real.exp_pos 1) hγ
      rw [div_lt_iff₀ heX]
      calc (p : ℝ) - 1 < X * (Real.exp 1 * γstar) := (div_lt_iff₀ heγ).mp hX
        _ = γstar * (Real.exp 1 * X) := by ring
    have hprod2 : γstar ≤ ((S.card : ℝ) + 1) * kinkSlope p j (wPart p θ) := by
      have h1 : (1 : ℝ) ≤ (S.card : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
      calc γstar ≤ ((S.card : ℝ) + 1) * γstar := le_mul_of_one_le_left hγ.le h1
        _ ≤ ((S.card : ℝ) + 1) * kinkSlope p j (wPart p θ) :=
          mul_le_mul_of_nonneg_left hkj (by positivity)
    linarith
  have hr_eq : ∀ j ∈ R, stratumAlpha p γstar R θ j * kinkSlope p j (wPart p θ) =
      slideGap p (preact p θ 0 0) (wPart p θ) / ((R.card : ℝ) + 1) := fun j hjR ↦ by
    have hj : j ≠ 0 := fun h ↦ hR0 (h ▸ hjR)
    have h := hadm R j hj
    have hkj := hkink j hj
    have hmax : max (kinkSlope p j (wPart p θ)) (γstar / 2) = kinkSlope p j (wPart p θ) :=
      max_eq_left (by linarith)
    rw [stratumAlpha_def, clamp01_eq_self h.1 h.2, hmax]
    have hne : kinkSlope p j (wPart p θ) ≠ 0 := (lt_of_lt_of_le hγ hkj).ne'
    have hR1 : (R.card : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne, hR1]
  have hc_eq : ∀ j ∈ C, stratumAlpha p γstar C θ j * kinkSlope p j (wPart p θ) =
      slideGap p (preact p θ 0 0) (wPart p θ) / ((C.card : ℝ) + 1) := fun j hjC ↦ by
    have hj : j ≠ 0 := fun h ↦ hC0 (h ▸ hjC)
    have h := hadm C j hj
    have hkj := hkink j hj
    have hmax : max (kinkSlope p j (wPart p θ)) (γstar / 2) = kinkSlope p j (wPart p θ) :=
      max_eq_left (by linarith)
    rw [stratumAlpha_def, clamp01_eq_self h.1 h.2, hmax]
    have hne : kinkSlope p j (wPart p θ) ≠ 0 := (lt_of_lt_of_le hγ hkj).ne'
    have hC1 : (C.card : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne, hC1]
  refine ⟨hadm, hr_eq, hc_eq, ?_⟩
  let α : ZMod p → ZMod p → ℝ := fun a b ↦
    if a = 0 then if b ∈ R then stratumAlpha p γstar R θ b else 0
    else if b = 0 then if a ∈ C then stratumAlpha p γstar C θ a else 0
    else 0
  have hα : ∀ a b : ZMod p, α a b ∈ Icc (0 : ℝ) 1 := fun a b ↦ by
    dsimp only [α]
    split_ifs
    · exact ⟨clamp01_nonneg _, clamp01_le_one _⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨clamp01_nonneg _, clamp01_le_one _⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hreg : ∀ a b : ZMod p, preact p θ a b = 0 → 0 ≤ kinkSlope p (a + b) (wPart p θ) := by
    intro a b hz
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb; linarith
      · rw [zero_add]; exact (hγ.trans_le (hkink b hb)).le
    · by_cases hb : b = 0
      · subst hb; rw [add_zero]; exact (hγ.trans_le (hkink a ha)).le
      · exact absurd hz (hoff a b ha hb).ne
  have hsum_eq : ∑ a : ZMod p, ∑ b : ZMod p, gateSubgrad p θ α a b =
      -(stratumField p γstar R C θ) := by
    have h00 : gateSubgrad p θ α 0 0 = -centralSmoothField p θ := by
      rw [gateSubgrad_def, ite_eq_left hx_pos, centralSmoothField_def, neg_neg]
    have hrow_sum : ∑ b ∈ Finset.univ.erase (0 : ZMod p), gateSubgrad p θ α 0 b =
        ∑ j ∈ R.erase 0, ((p : ℝ) ^ 2)⁻¹ • mkParam p
          ((stratumAlpha p γstar R θ j * kinkSlope p j (wPart p θ)) • eVec p 0)
          ((stratumAlpha p γstar R θ j * kinkSlope p j (wPart p θ)) • eVec p j) 0 := by
      rw [Finset.erase_eq_of_notMem hR0]
      have hR_sub : R ⊆ Finset.univ.erase (0 : ZMod p) := fun j hj ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hR0 (h ▸ hj), Finset.mem_univ j⟩
      rw [← Finset.sum_subset hR_sub]
      · refine Finset.sum_congr rfl fun j hjR ↦ ?_
        have hzj := hrow_z j hjR
        rw [gateSubgrad_def, ite_eq_right hzj.not_gt, ite_eq_left hzj, zero_add]
        simp only [α, ite_true, hjR]
      · intro j hj hbR
        have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
        have hnp := hrow_nonpos j hj0 hbR
        rw [gateSubgrad_def, ite_eq_right hnp.not_gt]
        by_cases hzj : preact p θ 0 j = 0
        · rw [ite_eq_left hzj]
          simp [α, hbR]
        · exact ite_eq_right hzj
    have hcol_sum : ∑ a ∈ Finset.univ.erase (0 : ZMod p), ∑ b : ZMod p, gateSubgrad p θ α a b =
        ∑ j ∈ C.erase 0, ((p : ℝ) ^ 2)⁻¹ • mkParam p
          ((stratumAlpha p γstar C θ j * kinkSlope p j (wPart p θ)) • eVec p j)
          ((stratumAlpha p γstar C θ j * kinkSlope p j (wPart p θ)) • eVec p 0) 0 := by
      have ha_eq : ∀ a ∈ Finset.univ.erase (0 : ZMod p),
          (∑ b : ZMod p, gateSubgrad p θ α a b) = gateSubgrad p θ α a 0 := fun a ha ↦ by
        have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
        have hrest : ∑ b ∈ Finset.univ.erase (0 : ZMod p), gateSubgrad p θ α a b = 0 :=
          Finset.sum_eq_zero fun b hb ↦ by
            have hn := hoff a b ha0 (Finset.ne_of_mem_erase hb)
            rw [gateSubgrad_def, ite_eq_right hn.not_gt, ite_eq_right hn.ne]
        rw [hrest, add_zero]
      rw [Finset.sum_congr rfl ha_eq, Finset.erase_eq_of_notMem hC0]
      have hC_sub : C ⊆ Finset.univ.erase (0 : ZMod p) := fun j hj ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hC0 (h ▸ hj), Finset.mem_univ j⟩
      rw [← Finset.sum_subset hC_sub]
      · refine Finset.sum_congr rfl fun j hjC ↦ ?_
        have hj0 : j ≠ 0 := fun h ↦ hC0 (h ▸ hjC)
        have hzj := hcol_z j hjC
        rw [gateSubgrad_def, ite_eq_right hzj.not_gt, ite_eq_left hzj, add_zero]
        simp only [α, hj0, ite_false, ite_true, hjC]
      · intro j hj hbC
        have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
        have hnp := hcol_nonpos j hj0 hbC
        rw [gateSubgrad_def, ite_eq_right hnp.not_gt]
        by_cases hzj : preact p θ j 0 = 0
        · rw [ite_eq_left hzj]
          simp [α, hj0, hbC]
        · exact ite_eq_right hzj
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
      h00, hrow_sum, hcol_sum, stratumField_def]
    abel
  rw [← hsum_eq]
  exact sum_gateSubgrad_mem_clarkeGradSubdiff_lossFun hreg hα

end StratumAnalysis

end

end Papers.arxiv_2608_04451
