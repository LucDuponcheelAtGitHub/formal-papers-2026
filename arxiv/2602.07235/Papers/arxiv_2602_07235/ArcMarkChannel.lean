module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Gilani, Sajani Vithana, Carol Xuan
   Long, Oliver Kosut, Lalitha Sankar, Flavio P. Calmon, "ArcMark: Distortion-Free Multi-Byte
   LLM Watermark via Optimal Transport", arXiv:2602.07235 (v2),
   https://arxiv.org/abs/2602.07235. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedGraph.CircularColoring
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2602_07235.ArcMarkScheme
public import Papers.arxiv_2602_07235.UniformPairs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Distance Spectrum and Optimal Transport Coupling for ArcMark on Token Pairs

Formalizes the geometric and optimal-transport core of Appendix E (`mydraft.tex:866-920`) of
`arXiv:2602.07235v2`, together with the sharp odd-`N` repair `r = 2 * N` in a unified framework
covering `IsCapOptimalShift N r := (r = N ∧ Even N) ∨ r = 2 * N`:

- **Exact distance spectrum** (`mydraft.tex:891-904`): `angleRank`, `targetAngle_eq_oddHalfGrid`,
  `dist_tokenAngle_targetAngle_eq`, bijectivity of `angleRank`, and `d = dMax ↔ angleRank = N - 1`.
- **Antipodal involution & unique OT coupling** (`mydraft.tex:883-891`): `antipodeShift`,
  `pairNearestToken`, `pairDetPMF`, `pairDetPlan`, `arcMarkOptimalPlan_pairTokenPMF_eq`, and
  `couplingCondPMF_arcMarkOptimalPlan_pairTokenPMF`.

## Formalization Notes

See `README.md#formalization-notes` for the `r = N` parity requirement (requiring `Even N` for
Eq. (15), repaired for all `N ≥ 2` by `r = 2 * N`).
-/

public section

namespace Papers.arxiv_2602_07235

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

section ShiftRegimes

/-- Parameter condition ensuring half-grid target alignment and antipodal involution symmetry:
either `r = N` with `N` even (Eq. (15)) or `r = 2 * N` (sharp repair valid for all
`N ≥ 2`). -/
@[nolint defsWithUnderscore]
def IsCapOptimalShift (N r : ℕ) : Prop := (r = N ∧ Even N) ∨ r = 2 * N

lemma isCapOptimalShift_def (N r : ℕ) :
    IsCapOptimalShift N r = ((r = N ∧ Even N) ∨ r = 2 * N) := by rfl

@[simp] theorem isCapOptimalShift_iff (N r : ℕ) :
    IsCapOptimalShift N r ↔ (r = N ∧ Even N) ∨ r = 2 * N := Iff.rfl

theorem isCapOptimalShift_self_of_even {N : ℕ} (hN : Even N) :
    IsCapOptimalShift N N := Or.inl ⟨rfl, hN⟩

theorem isCapOptimalShift_two_mul (N : ℕ) : IsCapOptimalShift N (2 * N) := Or.inr rfl

theorem IsCapOptimalShift.neZero_right {N r : ℕ} [NeZero N] (hr : IsCapOptimalShift N r) :
    NeZero r := by rcases hr with ⟨rfl, _⟩ | rfl <;> infer_instance

theorem IsCapOptimalShift.even_right {N r : ℕ} (hr : IsCapOptimalShift N r) : Even r := by
  rcases hr with ⟨rfl, hN⟩ | rfl <;> [exact hN; exact even_two_mul N]

end ShiftRegimes

section DistanceSpectrum

/-- Number of tokens in `Fin N` strictly closer to `z` than `x` under `tokenAngle N π`. -/
@[nolint defsWithUnderscore]
noncomputable def angleRank (N : ℕ) (π : Equiv.Perm (Fin N)) (z : AddCircle (2 * Real.pi))
    (x : Fin N) : ℕ :=
  (Finset.univ.filter fun y : Fin N ↦ dist (tokenAngle N π y) z < dist (tokenAngle N π x) z).card

lemma angleRank_def (N : ℕ) (π : Equiv.Perm (Fin N)) (z : AddCircle (2 * Real.pi)) (x : Fin N) :
    angleRank N π z x = (Finset.univ.filter fun y : Fin N ↦
      dist (tokenAngle N π y) z < dist (tokenAngle N π x) z).card := by rfl

theorem angleRank_lt {N : ℕ} (π : Equiv.Perm (Fin N)) (z : AddCircle (2 * Real.pi))
    (x : Fin N) : angleRank N π z x < N := by
  classical
  have hsub : (Finset.univ.filter fun y : Fin N ↦
      dist (tokenAngle N π y) z < dist (tokenAngle N π x) z) ⊆ Finset.univ.erase x :=
    fun y hy ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
      have hy' := (Finset.mem_filter.mp hy).2; rw [h] at hy'; exact lt_irrefl _ hy',
      Finset.mem_univ y⟩
  simpa [angleRank_def] using
    lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem (Finset.mem_univ x))

private lemma addCircle_coe_add_int_mul (p x : ℝ) (q : ℤ) :
    ((x + (q : ℝ) * p : ℝ) : AddCircle p) = (x : AddCircle p) := by
  rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
    smul_zero, add_zero]

/-- Under `IsCapOptimalShift N r` and `φ = π / (2 * N)`, every `targetAngle N r φ c v` lies on
the half-grid `π * (2 * m + 1) / (2 * N)`. -/
theorem targetAngle_eq_oddHalfGrid {N r : ℕ} [NeZero N] (hr : IsCapOptimalShift N r)
    (c : ZMod N) (v : ZMod r) :
    ∃ m : ℤ, targetAngle N r (Real.pi / (2 * N)) c v =
      ((Real.pi * ((2 * m + 1 : ℤ) : ℝ) / (2 * (N : ℝ)) : ℝ) : AddCircle (2 * Real.pi)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [targetAngle_eq_coe]
  rcases hr with ⟨rfl, _⟩ | rfl
  · refine ⟨2 * ((c.val : ℤ) + (v.val : ℤ)), ?_⟩; congr 1; push_cast; field_simp [hN0]
  · refine ⟨2 * (c.val : ℤ) + (v.val : ℤ), ?_⟩; congr 1; push_cast; field_simp [hN0]

private def oddHalfStep (N : ℕ) (m : ℤ) (k : Fin N) : ℤ :=
  ((4 * (k.1 : ℤ) - (2 * m + 1) + 2 * (N : ℤ)) % (4 * (N : ℤ))) - 2 * (N : ℤ)

private lemma oddHalfStep_bounds {N : ℕ} [NeZero N] (m : ℤ) (k : Fin N) :
    -2 * (N : ℤ) ≤ oddHalfStep N m k ∧ oddHalfStep N m k < 2 * (N : ℤ) := by
  have h4N : (0 : ℤ) < 4 * (N : ℤ) := by have := NeZero.pos N; omega
  dsimp only [oddHalfStep]
  have := Int.emod_nonneg (4 * (k.1 : ℤ) - (2 * m + 1) + 2 * (N : ℤ)) h4N.ne'
  have := Int.emod_lt_of_pos (4 * (k.1 : ℤ) - (2 * m + 1) + 2 * (N : ℤ)) h4N
  omega

private lemma oddHalfStep_mod_eq (N : ℕ) (m : ℤ) (k : Fin N) :
    ∃ q : ℤ, 4 * (k.1 : ℤ) - (2 * m + 1) = oddHalfStep N m k + 4 * ((N : ℤ) * q) :=
  ⟨(4 * (k.1 : ℤ) - (2 * m + 1) + 2 * (N : ℤ)) / (4 * (N : ℤ)),
    by rw [oddHalfStep, Int.emod_def]; ring⟩

private lemma oddHalfStep_natAbs_eq {N : ℕ} (m : ℤ) (k : Fin N) :
    oddHalfStep N m k % 2 = 1 ∧
      (oddHalfStep N m k).natAbs = 2 * ((oddHalfStep N m k).natAbs / 2) + 1 := by
  obtain ⟨q, hq⟩ := oddHalfStep_mod_eq N m k; omega

private lemma oddHalfStep_inj {N : ℕ} (m : ℤ) :
    Function.Injective (fun k : Fin N ↦ (oddHalfStep N m k).natAbs / 2) := by
  intro k₁ k₂ h; dsimp only at h
  have h1 := (oddHalfStep_natAbs_eq m k₁).2; have h2 := (oddHalfStep_natAbs_eq m k₂).2
  obtain ⟨q₁, hq₁⟩ := oddHalfStep_mod_eq N m k₁; obtain ⟨q₂, hq₂⟩ := oddHalfStep_mod_eq N m k₂
  rcases Int.natAbs_eq_natAbs_iff.mp (by omega :
      (oddHalfStep N m k₁).natAbs = (oddHalfStep N m k₂).natAbs) with heq | hneg
  · have hk1 : (k₁.1 : ℤ) < N := Int.ofNat_lt.mpr k₁.2
    have hk2 : (k₂.1 : ℤ) < N := Int.ofNat_lt.mpr k₂.2
    have hdiff : (k₁.1 : ℤ) - (k₂.1 : ℤ) = (N : ℤ) * (q₁ - q₂) := by
      linarith [show (N : ℤ) * (q₁ - q₂) = (N : ℤ) * q₁ - (N : ℤ) * q₂ by ring]
    have hq0 : q₁ - q₂ = 0 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with _ | _ <;> nlinarith
    exact Fin.ext (Int.ofNat.inj (by nlinarith : (k₁.1 : ℤ) = k₂.1))
  · exfalso
    have : 4 * ((k₁.1 : ℤ) + (k₂.1 : ℤ) - m) - 2 = 4 * ((N : ℤ) * q₁ + (N : ℤ) * q₂) := by
      linarith
    omega

private noncomputable def oddHalfRankFin {N : ℕ} [NeZero N] (π : Equiv.Perm (Fin N)) (m : ℤ) :
    Fin N ≃ Fin N :=
  Equiv.ofBijective
    (fun x : Fin N ↦ ⟨(oddHalfStep N m (π x)).natAbs / 2, by
      have hb := oddHalfStep_bounds m (π x); have ho := (oddHalfStep_natAbs_eq m (π x)).1; omega⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ π.injective (oddHalfStep_inj m (congrArg Fin.val h)), rfl⟩)

private lemma dist_tokenAngle_oddHalfGrid_aux {N : ℕ} [NeZero N] (π : Equiv.Perm (Fin N))
    (m : ℤ) (x : Fin N) :
    dist (tokenAngle N π x)
        ((Real.pi * ((2 * m + 1 : ℤ) : ℝ) / (2 * (N : ℝ)) : ℝ) : AddCircle (2 * Real.pi)) =
      Real.pi * (2 * ((oddHalfRankFin π m x).1 : ℝ) + 1) / (2 * (N : ℝ)) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h4N : (0 : ℝ) < 4 * (N : ℝ) := by
    have := Nat.cast_pos (α := ℝ).mpr (NeZero.pos N); positivity
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hscale := AddCircle.dist_scale hpi h4N (tokenAngle N π x)
    ((Real.pi * ((2 * m + 1 : ℤ) : ℝ) / (2 * (N : ℝ)) : ℝ) : AddCircle (2 * Real.pi))
  rw [tokenAngle_apply, AddCircle.scale_coe, AddCircle.scale_coe,
    show (4 * (N : ℝ) / (2 * Real.pi)) * (2 * Real.pi * ((π x).1 : ℝ) / (N : ℝ)) =
      4 * ((π x).1 : ℝ) by field_simp [Real.pi_ne_zero, hN0],
    show (4 * (N : ℝ) / (2 * Real.pi)) * (Real.pi * ((2 * m + 1 : ℤ) : ℝ) / (2 * (N : ℝ))) =
      2 * (m : ℝ) + 1 by push_cast; field_simp [Real.pi_ne_zero, hN0]; ring,
    dist_eq_norm, ← AddCircle.coe_sub] at hscale
  obtain ⟨q, hq⟩ := oddHalfStep_mod_eq N m (π x)
  have hsub : 4 * ((π x).1 : ℝ) - (2 * (m : ℝ) + 1) =
      (oddHalfStep N m (π x) : ℝ) + (q : ℝ) * (4 * (N : ℝ)) := by
    exact_mod_cast (by linarith [hq] : (4 : ℤ) * ((π x).1 : ℤ) - (2 * m + 1) =
      oddHalfStep N m (π x) + q * (4 * (N : ℤ)))
  rw [show ((4 * ((π x).1 : ℝ) - (2 * (m : ℝ) + 1) : ℝ) : AddCircle (4 * (N : ℝ))) =
      ((oddHalfStep N m (π x) : ℝ) : AddCircle (4 * (N : ℝ))) by
      rw [hsub, addCircle_coe_add_int_mul]] at hscale
  have hb := oddHalfStep_bounds m (π x)
  have habs_le : |(oddHalfStep N m (π x) : ℝ)| ≤ |4 * (N : ℝ)| / 2 := by
    have hb1 : (-2 : ℝ) * (N : ℝ) ≤ (oddHalfStep N m (π x) : ℝ) := by exact_mod_cast hb.1
    have hb2 : (oddHalfStep N m (π x) : ℝ) ≤ (2 : ℝ) * (N : ℝ) := by exact_mod_cast hb.2.le
    rw [abs_of_pos h4N, abs_le]; constructor <;> linarith
  rw [(AddCircle.norm_coe_eq_abs_iff (4 * (N : ℝ)) h4N.ne').mpr habs_le] at hscale
  have hna : |oddHalfStep N m (π x)| = ((2 * ((oddHalfRankFin π m x).1) + 1 : ℕ) : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast (oddHalfStep_natAbs_eq m (π x)).2
  have hnat : |(oddHalfStep N m (π x) : ℝ)| = 2 * ((oddHalfRankFin π m x).1 : ℝ) + 1 := by
    rw [← Int.cast_abs, hna, Int.cast_natCast]; push_cast; ring
  rw [hnat] at hscale
  calc dist (tokenAngle N π x) _
      = (4 * (N : ℝ) / (2 * Real.pi))⁻¹ *
          ((4 * (N : ℝ) / (2 * Real.pi)) * dist (tokenAngle N π x) _) := by
        rw [← mul_assoc, inv_mul_cancel₀ (div_pos h4N hpi).ne', one_mul]
    _ = (4 * (N : ℝ) / (2 * Real.pi))⁻¹ * (2 * ((oddHalfRankFin π m x).1 : ℝ) + 1) := by
        rw [tokenAngle_apply, ← hscale]
    _ = Real.pi * (2 * ((oddHalfRankFin π m x).1 : ℝ) + 1) / (2 * (N : ℝ)) := by
        field_simp [Real.pi_ne_zero, hN0]; ring

private lemma angleRank_oddHalfGrid_eq {N : ℕ} [NeZero N] (π : Equiv.Perm (Fin N))
    (m : ℤ) (x : Fin N) :
    angleRank N π
        ((Real.pi * ((2 * m + 1 : ℤ) : ℝ) / (2 * (N : ℝ)) : ℝ) : AddCircle (2 * Real.pi)) x =
      (oddHalfRankFin π m x).1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hlt_iff : ∀ y : Fin N,
      dist (tokenAngle N π y)
          ((Real.pi * ((2 * m + 1 : ℤ) : ℝ) / (2 * (N : ℝ)) : ℝ) : AddCircle (2 * Real.pi)) <
        dist (tokenAngle N π x)
          ((Real.pi * ((2 * m + 1 : ℤ) : ℝ) / (2 * (N : ℝ)) : ℝ) : AddCircle (2 * Real.pi)) ↔
      (oddHalfRankFin π m y).1 < (oddHalfRankFin π m x).1 := fun y ↦ by
    rw [dist_tokenAngle_oddHalfGrid_aux π m y, dist_tokenAngle_oddHalfGrid_aux π m x,
      div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * (N : ℝ))]
    exact ⟨fun h ↦ Nat.cast_lt (α := ℝ).mp (by nlinarith [Real.pi_pos]), fun h ↦ by
      have : ((oddHalfRankFin π m y).1 : ℝ) < ((oddHalfRankFin π m x).1 : ℝ) := Nat.cast_lt.mpr h
      nlinarith [Real.pi_pos]⟩
  rw [angleRank_def, ← Finset.card_range ((oddHalfRankFin π m x).1)]
  refine Finset.card_bij (fun y _ ↦ (oddHalfRankFin π m y).1)
    (fun y hy ↦ Finset.mem_range.mpr ((hlt_iff y).mp (Finset.mem_filter.mp hy).2))
    (fun _ _ _ _ h ↦ (oddHalfRankFin π m).injective (Fin.ext h)) ?_
  intro a ha; have ha' : a < (oddHalfRankFin π m x).1 := Finset.mem_range.mp ha
  refine ⟨(oddHalfRankFin π m).symm ⟨a, lt_trans ha' (oddHalfRankFin π m x).2⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, congrArg Fin.val (Equiv.apply_symm_apply _ _)⟩
  rw [hlt_iff, Equiv.apply_symm_apply]; exact ha'

/-- Exact distance formula from `tokenAngle N π x` to any half-grid angle
`π * (2 * m + 1) / (2 * N)`. -/
theorem dist_tokenAngle_oddHalfGrid {N : ℕ} [NeZero N] (π : Equiv.Perm (Fin N))
    (m : ℤ) (x : Fin N) :
    dist (tokenAngle N π x)
        ((Real.pi * ((2 * m + 1 : ℤ) : ℝ) / (2 * (N : ℝ)) : ℝ) : AddCircle (2 * Real.pi)) =
      Real.pi * (2 * (angleRank N π
        ((Real.pi * ((2 * m + 1 : ℤ) : ℝ) / (2 * (N : ℝ)) : ℝ) : AddCircle (2 * Real.pi))
        x : ℝ) + 1) / (2 * (N : ℝ)) := by
  rw [angleRank_oddHalfGrid_eq]; exact dist_tokenAngle_oddHalfGrid_aux π m x

/-- Exact distance spectrum (Eq. (61)) for `targetAngle N r (π / (2 * N)) c v` under
`IsCapOptimalShift N r`. -/
theorem dist_tokenAngle_targetAngle_eq {N r : ℕ} [NeZero N] (hr : IsCapOptimalShift N r)
    (π : Equiv.Perm (Fin N)) (c : ZMod N) (v : ZMod r) (x : Fin N) :
    dist (tokenAngle N π x) (targetAngle N r (Real.pi / (2 * N)) c v) =
      Real.pi * (2 * (angleRank N π (targetAngle N r (Real.pi / (2 * N)) c v) x : ℝ) + 1) /
        (2 * (N : ℝ)) := by
  obtain ⟨m, hm⟩ := targetAngle_eq_oddHalfGrid hr c v
  rw [hm]
  exact dist_tokenAngle_oddHalfGrid π m x

/-- Injectivity of `x ↦ angleRank N π (targetAngle N r (π / (2 * N)) c v) x` on `Fin N`. -/
theorem injective_angleRank_targetAngle {N r : ℕ} [NeZero N] (hr : IsCapOptimalShift N r)
    (π : Equiv.Perm (Fin N)) (c : ZMod N) (v : ZMod r) :
    Function.Injective (angleRank N π (targetAngle N r (Real.pi / (2 * N)) c v)) := by
  obtain ⟨m, hm⟩ := targetAngle_eq_oddHalfGrid hr c v; intro x₁ x₂ h
  rw [hm, angleRank_oddHalfGrid_eq, angleRank_oddHalfGrid_eq] at h
  exact (oddHalfRankFin π m).injective (Fin.ext h)

/-- Bijectivity of `angleRank` viewed as a map `Fin N → Fin N`. -/
theorem bijective_angleRank_targetAngle {N r : ℕ} [NeZero N] (hr : IsCapOptimalShift N r)
    (π : Equiv.Perm (Fin N)) (c : ZMod N) (v : ZMod r) :
    Function.Bijective (fun x : Fin N ↦
      (⟨angleRank N π (targetAngle N r (Real.pi / (2 * N)) c v) x, angleRank_lt π _ x⟩ : Fin N)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h ↦ injective_angleRank_targetAngle hr π c v (congrArg Fin.val h), rfl⟩

/-- Strict injectivity of circular distances to `targetAngle N r (π / (2 * N)) c v` (no ties). -/
theorem injective_dist_tokenAngle_targetAngle {N r : ℕ} [NeZero N] (hr : IsCapOptimalShift N r)
    (π : Equiv.Perm (Fin N)) (c : ZMod N) (v : ZMod r) :
    Function.Injective
      (fun x : Fin N ↦ dist (tokenAngle N π x) (targetAngle N r (Real.pi / (2 * N)) c v)) := by
  intro x₁ x₂ h; dsimp only at h
  rw [dist_tokenAngle_targetAngle_eq hr, dist_tokenAngle_targetAngle_eq hr] at h
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hlin := mul_left_cancel₀ Real.pi_ne_zero
    ((div_left_inj₀ (by positivity : (2 * (N : ℝ)) ≠ 0)).mp h)
  exact injective_angleRank_targetAngle hr π c v
    (Nat.cast_injective (show (angleRank N π _ x₁ : ℝ) = (angleRank N π _ x₂ : ℝ) by linarith))

/-- Maximum circular distance bound `d(tokenAngle N π x, z) ≤ d_max = π - π / (2 * N)`. -/
theorem dist_tokenAngle_targetAngle_le_dMax {N r : ℕ} [NeZero N] (hr : IsCapOptimalShift N r)
    (π : Equiv.Perm (Fin N)) (c : ZMod N) (v : ZMod r) (x : Fin N) :
    dist (tokenAngle N π x) (targetAngle N r (Real.pi / (2 * N)) c v) ≤
      Real.pi - Real.pi / (2 * (N : ℝ)) := by
  rw [dist_tokenAngle_targetAngle_eq hr]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hrank : (angleRank N π (targetAngle N r (Real.pi / (2 * N)) c v) x : ℝ) ≤ (N : ℝ) - 1 := by
    have hlt := angleRank_lt π (targetAngle N r (Real.pi / (2 * N)) c v) x
    have hs : ((angleRank N π (targetAngle N r (Real.pi / (2 * N)) c v) x + 1 : ℕ) : ℝ) ≤ N := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    push_cast at hs; linarith
  have hnum : Real.pi * (2 * (angleRank N π (targetAngle N r (Real.pi / (2 * N)) c v) x : ℝ) + 1) ≤
      Real.pi * (2 * ((N : ℝ) - 1) + 1) := mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
  refine (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq ?_
  field_simp [hNpos.ne']; ring

/-- Equality `d = d_max` holds if and only if `angleRank = N - 1`. -/
theorem dist_tokenAngle_targetAngle_eq_dMax_iff {N r : ℕ} [NeZero N] (hr : IsCapOptimalShift N r)
    (π : Equiv.Perm (Fin N)) (c : ZMod N) (v : ZMod r) (x : Fin N) :
    dist (tokenAngle N π x) (targetAngle N r (Real.pi / (2 * N)) c v) =
        Real.pi - Real.pi / (2 * (N : ℝ)) ↔
      angleRank N π (targetAngle N r (Real.pi / (2 * N)) c v) x = N - 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [dist_tokenAngle_targetAngle_eq hr, show Real.pi - Real.pi / (2 * (N : ℝ)) =
      Real.pi * (2 * ((N - 1 : ℕ) : ℝ) + 1) / (2 * (N : ℝ)) from by
    rw [Nat.cast_sub (NeZero.pos N), Nat.cast_one]; field_simp [hNpos.ne']; ring,
    div_left_inj₀ (by positivity), mul_right_inj' Real.pi_ne_zero]
  exact ⟨fun h ↦ Nat.cast_injective
      (show (angleRank N π (targetAngle N r (Real.pi / (2 * N)) c v) x : ℝ) =
        ((N - 1 : ℕ) : ℝ) by linarith),
    fun h ↦ by rw [h]⟩

/-- Strict inequality `d < d_max` holds if and only if `angleRank < N - 1`. -/
theorem dist_tokenAngle_targetAngle_lt_dMax_iff {N r : ℕ} [NeZero N] (hr : IsCapOptimalShift N r)
    (π : Equiv.Perm (Fin N)) (c : ZMod N) (v : ZMod r) (x : Fin N) :
    dist (tokenAngle N π x) (targetAngle N r (Real.pi / (2 * N)) c v) <
        Real.pi - Real.pi / (2 * (N : ℝ)) ↔
      angleRank N π (targetAngle N r (Real.pi / (2 * N)) c v) x < N - 1 := by
  have hle := dist_tokenAngle_targetAngle_le_dMax hr π c v x
  have hlt := angleRank_lt π (targetAngle N r (Real.pi / (2 * N)) c v) x
  have heq := dist_tokenAngle_targetAngle_eq_dMax_iff hr π c v x
  exact ⟨fun h ↦ by have : angleRank N π _ x ≠ N - 1 := fun h' ↦ h.ne (heq.mpr h'); omega,
    fun h ↦ lt_of_le_of_ne hle fun h' ↦ (Nat.ne_of_lt h) (heq.mp h')⟩

/-- Decoded distance bound `dist (codeSymbolAngle ...) (estCodeAngle ...) ≤ π - π / (2 * N)`. -/
theorem dist_codeSymbolAngle_estCodeAngle_le_dMax {N r : ℕ} [NeZero N]
    (hr : IsCapOptimalShift N r) (π : Equiv.Perm (Fin N)) (c : ZMod N) (v : ZMod r) (x : Fin N) :
    dist (codeSymbolAngle N (Real.pi / (2 * N)) c) (estCodeAngle N r π x v) ≤
      Real.pi - Real.pi / (2 * (N : ℝ)) := by
  rw [← dist_targetAngle_tokenAngle, dist_comm]
  exact dist_tokenAngle_targetAngle_le_dMax hr π c v x

/-- Decoded distance equality `dist (C_m^{ang}, \hat C) = d_max ↔ angleRank = N - 1`. -/
theorem dist_codeSymbolAngle_estCodeAngle_eq_dMax_iff {N r : ℕ} [NeZero N]
    (hr : IsCapOptimalShift N r) (π : Equiv.Perm (Fin N)) (c : ZMod N) (v : ZMod r) (x : Fin N) :
    dist (codeSymbolAngle N (Real.pi / (2 * N)) c) (estCodeAngle N r π x v) =
        Real.pi - Real.pi / (2 * (N : ℝ)) ↔
      angleRank N π (targetAngle N r (Real.pi / (2 * N)) c v) x = N - 1 := by
  rw [← dist_targetAngle_tokenAngle, dist_comm]
  exact dist_tokenAngle_targetAngle_eq_dMax_iff hr π c v x

/-- Decoded distance strict bound `dist (C_m^{ang}, \hat C) < d_max ↔ angleRank < N - 1`. -/
theorem dist_codeSymbolAngle_estCodeAngle_lt_dMax_iff {N r : ℕ} [NeZero N]
    (hr : IsCapOptimalShift N r) (π : Equiv.Perm (Fin N)) (c : ZMod N) (v : ZMod r) (x : Fin N) :
    dist (codeSymbolAngle N (Real.pi / (2 * N)) c) (estCodeAngle N r π x v) <
        Real.pi - Real.pi / (2 * (N : ℝ)) ↔
      angleRank N π (targetAngle N r (Real.pi / (2 * N)) c v) x < N - 1 := by
  rw [← dist_targetAngle_tokenAngle, dist_comm]
  exact dist_tokenAngle_targetAngle_lt_dMax_iff hr π c v x

end DistanceSpectrum

section AntipodalCoupling

/-- Half-period shift in `ZMod r`: `N / 2` when `r = N` (`Even N`), `N` when `r = 2 * N`. -/
@[nolint defsWithUnderscore]
def antipodeShift (N r : ℕ) : ZMod r :=
  if r = 2 * N then (N : ZMod r) else ((N / 2 : ℕ) : ZMod r)

lemma antipodeShift_def (N r : ℕ) :
    antipodeShift N r = if r = 2 * N then (N : ZMod r) else ((N / 2 : ℕ) : ZMod r) := by rfl

private lemma antipodeShift_val {N r : ℕ} [NeZero N] (hr : IsCapOptimalShift N r) :
    (antipodeShift N r).val = r / 2 := by
  have : NeZero r := hr.neZero_right; rw [antipodeShift_def]
  rcases hr with ⟨hr_eq, _⟩ | hr_eq
  · rw [ite_eq_right_iff.mpr (by intro h; have := NeZero.pos N; omega), ZMod.val_natCast, hr_eq,
      Nat.mod_eq_of_lt (Nat.div_lt_self (NeZero.pos N) (by decide))]
  · rw [ite_eq_left_iff.mpr (by intro h; exact absurd hr_eq h), ZMod.val_natCast, hr_eq,
      Nat.mod_eq_of_lt (by have := NeZero.pos N; omega), Nat.mul_div_right _ (by decide)]

private lemma secretShiftAngle_add {r : ℕ} [NeZero r] (v w : ZMod r) :
    secretShiftAngle r (v + w) = secretShiftAngle r v + secretShiftAngle r w := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  let q : ℤ := ((v.val + w.val : ℕ) : ℤ) / (r : ℤ)
  have hq : ((v + w).val : ℝ) = (v.val : ℝ) + (w.val : ℝ) - (q : ℝ) * (r : ℝ) := by
    exact_mod_cast (by rw [show (((v + w).val : ℕ) : ℤ) = ((v.val + w.val : ℕ) : ℤ) % (r : ℤ)
      from by exact_mod_cast ZMod.val_add v w, Int.emod_def]; push_cast [q]; ring :
      (((v + w).val : ℕ) : ℤ) = (v.val : ℤ) + (w.val : ℤ) - q * (r : ℤ))
  rw [secretShiftAngle_apply, secretShiftAngle_apply, secretShiftAngle_apply, hq,
    ← AddCircle.coe_add,
    show 2 * Real.pi * ((v.val : ℝ) + (w.val : ℝ) - (q : ℝ) * (r : ℝ)) / (r : ℝ) =
      (2 * Real.pi * (v.val : ℝ) / (r : ℝ) + 2 * Real.pi * (w.val : ℝ) / (r : ℝ)) +
        ((-q : ℤ) : ℝ) * (2 * Real.pi) by push_cast; field_simp [hr0]; ring,
    addCircle_coe_add_int_mul]

/-- Shifting the shared key `v` by `antipodeShift N r` sends `targetAngle` to its exact circle
antipode. -/
theorem targetAngle_add_antipodeShift {N p r : ℕ} [NeZero N] (hr : IsCapOptimalShift N r)
    (φ : ℝ) (c : ZMod p) (v : ZMod r) :
    targetAngle p r φ c (v + antipodeShift N r) =
      AddCircle.antipode (2 * Real.pi) (targetAngle p r φ c v) := by
  have : NeZero r := hr.neZero_right; have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  conv_lhs => rw [targetAngle_def, secretShiftAngle_add, ← add_assoc, ← targetAngle_def]
  rw [AddCircle.antipode_def]; congr 1; rw [secretShiftAngle_apply, antipodeShift_val hr]; congr 1
  have hr2 : (2 : ℝ) * ((r / 2 : ℕ) : ℝ) = (r : ℝ) := by
    obtain ⟨k, hk⟩ := hr.even_right; exact_mod_cast (by omega : 2 * (r / 2) = r)
  field_simp [hr0]; linarith

/-- Antipodal symmetry of circular distances under `v ↦ v + antipodeShift N r`. -/
theorem dist_tokenAngle_targetAngle_add_antipodeShift {N p r : ℕ} [NeZero N]
    (hr : IsCapOptimalShift N r) (φ : ℝ) (π : Equiv.Perm (Fin N)) (c : ZMod p) (v : ZMod r)
    (x : Fin N) :
    dist (tokenAngle N π x) (targetAngle p r φ c (v + antipodeShift N r)) =
      Real.pi - dist (tokenAngle N π x) (targetAngle p r φ c v) := by
  rw [targetAngle_add_antipodeShift hr, AddCircle.dist_antipode_right (by positivity)]
  congr 1; ring

/-- Exactly half (`r / 2`) of all shifts `v : ZMod r` place `p.1.1` strictly closer to
`targetAngle` than `p.1.2`. -/
theorem card_filter_dist_tokenAngle_targetAngle_lt {N r : ℕ} [NeZero N] [NeZero r]
    (hr : IsCapOptimalShift N r) (π : Equiv.Perm (Fin N)) (c : ZMod N) (p : OrderedPair N) :
    2 * (Finset.univ.filter fun v : ZMod r ↦
      dist (tokenAngle N π p.1.1) (targetAngle N r (Real.pi / (2 * N)) c v) <
        dist (tokenAngle N π p.1.2) (targetAngle N r (Real.pi / (2 * N)) c v)).card = r := by
  classical
  let S := Finset.univ.filter fun v : ZMod r ↦
    dist (tokenAngle N π p.1.1) (targetAngle N r (Real.pi / (2 * N)) c v) <
      dist (tokenAngle N π p.1.2) (targetAngle N r (Real.pi / (2 * N)) c v)
  have hcomp_card : Sᶜ.card = S.card := by
    refine Finset.card_bij (fun v _ ↦ v + antipodeShift N r)
      ?_ (fun _ _ _ _ h ↦ add_right_cancel h) ?_
    · intro v hv
      have hgt := lt_of_le_of_ne (not_lt.mp (by simpa [S] using hv : ¬ _ < _))
        (Ne.symm fun h ↦ p.2.ne (injective_dist_tokenAngle_targetAngle hr π c v h))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [dist_tokenAngle_targetAngle_add_antipodeShift hr,
        dist_tokenAngle_targetAngle_add_antipodeShift hr]; linarith
    · intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      refine ⟨v - antipodeShift N r, Finset.mem_compl.mpr ?_, sub_add_cancel v _⟩
      rw [Finset.mem_filter, not_and]; intro _ hlt
      have hsub : ∀ x : Fin N, dist (tokenAngle N π x) (targetAngle N r (Real.pi / (2 * N)) c v) =
          Real.pi - dist (tokenAngle N π x)
            (targetAngle N r (Real.pi / (2 * N)) c (v - antipodeShift N r)) := fun x ↦ by
        simpa [sub_add_cancel] using dist_tokenAngle_targetAngle_add_antipodeShift
          hr (Real.pi / (2 * N)) π c (v - antipodeShift N r) x
      linarith [hsub p.1.1, hsub p.1.2]
  have htot := Finset.card_add_card_compl S
  rw [hcomp_card, ZMod.card, ← two_mul] at htot; exact htot

/-- Deterministic nearest-token selector from a pair `p : OrderedPair N` toward
`targetAngle N r (π / (2 * N)) c v`. -/
@[nolint defsWithUnderscore]
noncomputable def pairNearestToken (N r : ℕ) (π : Equiv.Perm (Fin N)) (c : ZMod N)
    (p : OrderedPair N) (v : ZMod r) : Fin N :=
  if dist (tokenAngle N π p.1.1) (targetAngle N r (Real.pi / (2 * N)) c v) <
      dist (tokenAngle N π p.1.2) (targetAngle N r (Real.pi / (2 * N)) c v)
  then p.1.1 else p.1.2

lemma pairNearestToken_def (N r : ℕ) (π : Equiv.Perm (Fin N)) (c : ZMod N)
    (p : OrderedPair N) (v : ZMod r) :
    pairNearestToken N r π c p v =
      if dist (tokenAngle N π p.1.1) (targetAngle N r (Real.pi / (2 * N)) c v) <
          dist (tokenAngle N π p.1.2) (targetAngle N r (Real.pi / (2 * N)) c v)
      then p.1.1 else p.1.2 := by rfl

private lemma pairNearestToken_mem {N r : ℕ} (π : Equiv.Perm (Fin N)) (c : ZMod N)
    (p : OrderedPair N) (v : ZMod r) :
    pairNearestToken N r π c p v = p.1.1 ∨ pairNearestToken N r π c p v = p.1.2 := by
  dsimp only [pairNearestToken]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

theorem pairNearestToken_eq_fst_iff {N r : ℕ}
    (π : Equiv.Perm (Fin N)) (c : ZMod N) (p : OrderedPair N) (v : ZMod r) :
    pairNearestToken N r π c p v = p.1.1 ↔
      dist (tokenAngle N π p.1.1) (targetAngle N r (Real.pi / (2 * N)) c v) <
        dist (tokenAngle N π p.1.2) (targetAngle N r (Real.pi / (2 * N)) c v) := by
  dsimp only [pairNearestToken]; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false p.2.ne.symm h

theorem pairNearestToken_eq_snd_iff {N r : ℕ} [NeZero N] (hr : IsCapOptimalShift N r)
    (π : Equiv.Perm (Fin N)) (c : ZMod N) (p : OrderedPair N) (v : ZMod r) :
    pairNearestToken N r π c p v = p.1.2 ↔
      dist (tokenAngle N π p.1.2) (targetAngle N r (Real.pi / (2 * N)) c v) <
        dist (tokenAngle N π p.1.1) (targetAngle N r (Real.pi / (2 * N)) c v) := by
  have hne : dist (tokenAngle N π p.1.1) (targetAngle N r (Real.pi / (2 * N)) c v) ≠
      dist (tokenAngle N π p.1.2) (targetAngle N r (Real.pi / (2 * N)) c v) :=
    fun h ↦ p.2.ne (injective_dist_tokenAngle_targetAngle hr π c v h)
  dsimp only [pairNearestToken]; split_ifs with h
  · exact iff_of_false p.2.ne h.not_gt
  · exact iff_of_true rfl (lt_of_le_of_ne (not_lt.mp h) hne.symm)

/-- Deterministic optimal transport `PMF` coupling `pairTokenPMF p` and
`PMF.uniformFintype (ZMod r)`. -/
@[nolint defsWithUnderscore]
noncomputable def pairDetPMF (N r : ℕ) [NeZero r] (π : Equiv.Perm (Fin N)) (c : ZMod N)
    (p : OrderedPair N) : PMF (Fin N × ZMod r) :=
  (PMF.uniformFintype (ZMod r)).map fun v ↦ (pairNearestToken N r π c p v, v)

lemma pairDetPMF_def (N r : ℕ) [NeZero r] (π : Equiv.Perm (Fin N)) (c : ZMod N)
    (p : OrderedPair N) :
    pairDetPMF N r π c p =
      (PMF.uniformFintype (ZMod r)).map fun v ↦ (pairNearestToken N r π c p v, v) := by rfl

@[simp] theorem pairDetPMF_apply (N r : ℕ) [NeZero r] (π : Equiv.Perm (Fin N)) (c : ZMod N)
    (p : OrderedPair N) (x : Fin N) (v : ZMod r) :
    pairDetPMF N r π c p (x, v) =
      if x = pairNearestToken N r π c p v then (r : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [pairDetPMF_def, PMF.map_apply, tsum_fintype,
    Finset.sum_eq_single v (fun w _ hw ↦ by simp [hw.symm]) (fun h ↦ absurd (Finset.mem_univ v) h)]
  by_cases hx : x = pairNearestToken N r π c p v <;> simp [hx, PMF.uniformFintype_apply]

/-- Deterministic optimal transport measure `pairDetPlan` solving Eq. (5) on `pairTokenPMF p`.
-/
@[nolint defsWithUnderscore]
noncomputable def pairDetPlan (N r : ℕ) [NeZero r] (π : Equiv.Perm (Fin N)) (c : ZMod N)
    (p : OrderedPair N) : Measure (Fin N × ZMod r) :=
  (pairDetPMF N r π c p).toMeasure

lemma pairDetPlan_def (N r : ℕ) [NeZero r] (π : Equiv.Perm (Fin N)) (c : ZMod N)
    (p : OrderedPair N) :
    pairDetPlan N r π c p = (pairDetPMF N r π c p).toMeasure := by rfl

@[simp] theorem pairDetPlan_singleton (N r : ℕ) [NeZero r] (π : Equiv.Perm (Fin N)) (c : ZMod N)
    (p : OrderedPair N) (x : Fin N) (v : ZMod r) :
    pairDetPlan N r π c p {(x, v)} =
      if x = pairNearestToken N r π c p v then (r : ℝ≥0∞)⁻¹ else 0 := by
  rw [pairDetPlan_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    pairDetPMF_apply]

/-- `pairDetPlan` is a valid coupling of `pairTokenPMF p` and `PMF.uniformFintype (ZMod r)`. -/
theorem isCoupling_pairDetPlan {N r : ℕ} [NeZero N] [NeZero r] (hr : IsCapOptimalShift N r)
    (π : Equiv.Perm (Fin N)) (c : ZMod N) (p : OrderedPair N) :
    TauCeti.IsCoupling (pairDetPlan N r π c p)
      (pairTokenPMF p).toMeasure (PMF.uniformFintype (ZMod r)).toMeasure := by
  classical
  have hfst_pmf : (pairDetPMF N r π c p).map Prod.fst = pairTokenPMF p := by
    rw [pairDetPMF_def, PMF.map_comp]; ext x; rw [PMF.map_apply, tsum_fintype]
    dsimp only [Function.comp_def]
    let S := Finset.univ.filter fun v : ZMod r ↦
      dist (tokenAngle N π p.1.1) (targetAngle N r (Real.pi / (2 * N)) c v) <
        dist (tokenAngle N π p.1.2) (targetAngle N r (Real.pi / (2 * N)) c v)
    have hS : 2 * S.card = r := card_filter_dist_tokenAngle_targetAngle_lt hr π c p
    have hSc : 2 * Sᶜ.card = r := by
      have htot := Finset.card_add_card_compl S; rw [ZMod.card] at htot; omega
    have hhalf (T : Finset (ZMod r)) (hT : 2 * T.card = r) (x0 : Fin N)
        (hx0 : ∀ v : ZMod r, x0 = pairNearestToken N r π c p v ↔ v ∈ T) :
        (∑ v : ZMod r, if x0 = pairNearestToken N r π c p v
          then PMF.uniformFintype (ZMod r) v else 0) = (2 : ℝ≥0∞)⁻¹ := by
      have hT0 : (T.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 ↦ by
        rw [h0, mul_zero] at hT; exact NeZero.ne r hT.symm
      have hsum : (∑ v : ZMod r, if x0 = pairNearestToken N r π c p v
          then PMF.uniformFintype (ZMod r) v else 0) =
          ∑ v : ZMod r, if v ∈ T then (r : ℝ≥0∞)⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [PMF.uniformFintype_apply, ZMod.card]
        by_cases hv : v ∈ T
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((hx0 v).mpr hv) h,
            ite_eq_left_iff.mpr fun h ↦ absurd hv h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h fun heq ↦ hv ((hx0 v).mp heq),
            ite_eq_right_iff.mpr fun h ↦ absurd h hv]
      rw [hsum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul,
        ← show (2 : ℝ≥0∞) * (T.card : ℝ≥0∞) = r from by exact_mod_cast hT,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_left_comm,
        ENNReal.mul_inv_cancel hT0 (ENNReal.natCast_ne_top _), mul_one]
    by_cases hx1 : x = p.1.1
    · subst hx1; rw [pairTokenPMF_fst]
      have h1 : ∀ v : ZMod r, p.1.1 = pairNearestToken N r π c p v ↔ v ∈ S := fun v ↦ by
        rw [eq_comm, pairNearestToken_eq_fst_iff]
        exact ⟨fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
          fun h ↦ (Finset.mem_filter.mp h).2⟩
      convert hhalf S hS p.1.1 h1
    · by_cases hx2 : x = p.1.2
      · subst hx2; rw [pairTokenPMF_snd]
        have h2 : ∀ v : ZMod r, p.1.2 = pairNearestToken N r π c p v ↔ v ∈ Sᶜ := fun v ↦ by
          have hne : dist (tokenAngle N π p.1.1) (targetAngle N r (Real.pi / (2 * N)) c v) ≠
              dist (tokenAngle N π p.1.2) (targetAngle N r (Real.pi / (2 * N)) c v) :=
            fun h ↦ p.2.ne (injective_dist_tokenAngle_targetAngle hr π c v h)
          rw [eq_comm, pairNearestToken_eq_snd_iff hr, Finset.mem_compl, Finset.mem_filter]
          exact ⟨fun h ⟨_, h1⟩ ↦ h.not_gt h1,
            fun h ↦ lt_of_le_of_ne (not_lt.mp fun h1 ↦ h ⟨Finset.mem_univ v, h1⟩)
              (fun heq ↦ hne heq.symm)⟩
        convert hhalf Sᶜ hSc p.1.2 h2
      · have hz : ∀ v : ZMod r, x ≠ pairNearestToken N r π c p v := fun v h ↦ by
          rcases pairNearestToken_mem π c p v with h1 | h2 <;>
            [exact hx1 (h.trans h1); exact hx2 (h.trans h2)]
        simp [hz, pairTokenPMF_of_ne p hx1 hx2]
  have hsnd_pmf : (pairDetPMF N r π c p).map Prod.snd = PMF.uniformFintype (ZMod r) := by
    rw [pairDetPMF_def, PMF.map_comp]; exact PMF.map_id _
  exact ⟨by rw [pairDetPlan_def, Measure.fst, PMF.toMeasure_map _ _ measurable_fst, hfst_pmf],
    by rw [pairDetPlan_def, Measure.snd, PMF.toMeasure_map _ _ measurable_snd, hsnd_pmf]⟩

private lemma coupling_row_sum {N r : ℕ} [NeZero r] {σ : Measure (Fin N × ZMod r)}
    {q : PMF (Fin N)}
    (hσ : TauCeti.IsCoupling σ q.toMeasure (PMF.uniformFintype (ZMod r)).toMeasure) (x : Fin N) :
    ∑ w : ZMod r, σ {(x, w)} = q x := by
  have hdisj : Pairwise fun w₁ w₂ : ZMod r ↦
      Disjoint ({(x, w₁)} : Set (Fin N × ZMod r)) {(x, w₂)} := fun _ _ hne ↦ by simp [hne]
  rw [← tsum_fintype (L := SummationFilter.unconditional (ZMod r)),
    ← measure_iUnion hdisj (fun w ↦ measurableSet_singleton (x, w)),
    show (⋃ w : ZMod r, ({(x, w)} : Set (Fin N × ZMod r))) = {x} ×ˢ Set.univ by
      ext ⟨j, w⟩; simp [eq_comm],
    hσ.measure_prod_univ (measurableSet_singleton x),
    PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x)]

private lemma coupling_col_sum {N r : ℕ} [NeZero r] {σ : Measure (Fin N × ZMod r)}
    {q : PMF (Fin N)}
    (hσ : TauCeti.IsCoupling σ q.toMeasure (PMF.uniformFintype (ZMod r)).toMeasure) (v : ZMod r) :
    ∑ x : Fin N, σ {(x, v)} = (r : ℝ≥0∞)⁻¹ := by
  have hdisj : Pairwise fun x₁ x₂ : Fin N ↦
      Disjoint ({(x₁, v)} : Set (Fin N × ZMod r)) {(x₂, v)} := fun _ _ hne ↦ by simp [hne]
  rw [← tsum_fintype (L := SummationFilter.unconditional (Fin N)),
    ← measure_iUnion hdisj (fun x ↦ measurableSet_singleton (x, v)),
    show (⋃ x : Fin N, ({(x, v)} : Set (Fin N × ZMod r))) = Set.univ ×ˢ {v} by
      ext ⟨j, w⟩; simp [eq_comm],
    hσ.measure_univ_prod (measurableSet_singleton v),
    PMF.toMeasure_apply_singleton _ v (measurableSet_singleton v),
    PMF.uniformFintype_apply, ZMod.card]

/-- Uniqueness of the deterministic optimal coupling `pairDetPlan` solving Eq. (5) on
`pairTokenPMF p`. -/
theorem eq_pairDetPlan_of_cost_le {N r : ℕ} [NeZero N] [NeZero r] (hr : IsCapOptimalShift N r)
    (π : Equiv.Perm (Fin N)) (c : ZMod N) (p : OrderedPair N)
    {σ : Measure (Fin N × ZMod r)}
    (hσ : TauCeti.IsCoupling σ (pairTokenPMF p).toMeasure (PMF.uniformFintype (ZMod r)).toMeasure)
    (hle : ∑ z : Fin N × ZMod r,
        dist (tokenAngle N π z.1) (targetAngle N r (Real.pi / (2 * N)) c z.2) * (σ {z}).toReal ≤
      ∑ z : Fin N × ZMod r,
        dist (tokenAngle N π z.1) (targetAngle N r (Real.pi / (2 * N)) c z.2) *
          (pairDetPlan N r π c p {z}).toReal) :
    σ = pairDetPlan N r π c p := by
  let d : ZMod r → Fin N → ℝ :=
    fun v x ↦ dist (tokenAngle N π x) (targetAngle N r (Real.pi / (2 * N)) c v)
  let a : ZMod r → Fin N := fun v ↦ pairNearestToken N r π c p v
  let b : ZMod r → Fin N := fun v ↦ if d v p.1.1 < d v p.1.2 then p.1.2 else p.1.1
  have hab_ne : ∀ v : ZMod r, a v ≠ b v := fun v ↦ by
    dsimp only [a, b, pairNearestToken, d]; split_ifs <;> [exact p.2.ne; exact p.2.ne.symm]
  have hab_lt : ∀ v : ZMod r, d v (a v) < d v (b v) := fun v ↦ by
    dsimp only [a, b, pairNearestToken, d]; split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h)
        fun heq ↦ p.2.ne (injective_dist_tokenAngle_targetAngle hr π c v heq.symm)
  have hab_cov : ∀ v x, x ≠ a v → x ≠ b v → x ≠ p.1.1 ∧ x ≠ p.1.2 := fun v x hxa hxb ↦ by
    dsimp only [a, b, pairNearestToken, d] at hxa hxb
    split_ifs at hxa hxb <;> exact ⟨by tauto, by tauto⟩
  have hzero_out : ∀ (x : Fin N) (v : ZMod r), x ≠ p.1.1 → x ≠ p.1.2 → σ {(x, v)} = 0 :=
    fun x v hx1 hx2 ↦ Finset.sum_eq_zero_iff.mp
      ((coupling_row_sum hσ x).trans (pairTokenPMF_of_ne p hx1 hx2)) v (Finset.mem_univ v)
  have hcol_sum : ∀ v : ZMod r, σ {(a v, v)} + σ {(b v, v)} = (r : ℝ≥0∞)⁻¹ := fun v ↦ by
    rw [← coupling_col_sum hσ v, eq_comm]
    refine Finset.sum_eq_add (a v) (b v) (hab_ne v) (fun x _ hx ↦
        hzero_out x v (hab_cov v x hx.1 hx.2).1 (hab_cov v x hx.1 hx.2).2)
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)
  have hprob : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
  have hcol_real : ∀ v : ZMod r, (σ {(a v, v)}).toReal + (σ {(b v, v)}).toReal = (r : ℝ)⁻¹ :=
    fun v ↦ by
      have h := congrArg ENNReal.toReal (hcol_sum v)
      rwa [ENNReal.toReal_add (measure_ne_top σ _) (measure_ne_top σ _),
        ENNReal.toReal_inv, ENNReal.toReal_natCast] at h
  have hcost_σ : ∑ z : Fin N × ZMod r, d z.2 z.1 * (σ {z}).toReal =
      ∑ v : ZMod r, (d v (a v) * (r : ℝ)⁻¹ + (d v (b v) - d v (a v)) * (σ {(b v, v)}).toReal) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hsum_v : ∑ x : Fin N, d v x * (σ {(x, v)}).toReal =
        d v (a v) * (σ {(a v, v)}).toReal + d v (b v) * (σ {(b v, v)}).toReal := by
      refine Finset.sum_eq_add (a v) (b v) (hab_ne v) (fun x _ hx ↦ by
          rw [hzero_out x v (hab_cov v x hx.1 hx.2).1 (hab_cov v x hx.1 hx.2).2,
            ENNReal.toReal_zero, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)
    rw [hsum_v, show (σ {(a v, v)}).toReal = (r : ℝ)⁻¹ - (σ {(b v, v)}).toReal by
      linarith [hcol_real v]]; ring
  have hcost_det : ∑ z : Fin N × ZMod r, d z.2 z.1 * (pairDetPlan N r π c p {z}).toReal =
      ∑ v : ZMod r, d v (a v) * (r : ℝ)⁻¹ := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_eq_single (a v) (fun x _ hx ↦ by simp [a, pairDetPlan_singleton, hx])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [a, pairDetPlan_singleton]
  change ∑ z : Fin N × ZMod r, d z.2 z.1 * (σ {z}).toReal ≤
    ∑ z : Fin N × ZMod r, d z.2 z.1 * (pairDetPlan N r π c p {z}).toReal at hle
  rw [hcost_σ, hcost_det, Finset.sum_add_distrib] at hle
  have hdiff_nn : ∀ v ∈ (Finset.univ : Finset (ZMod r)),
      0 ≤ (d v (b v) - d v (a v)) * (σ {(b v, v)}).toReal := fun v _ ↦
    mul_nonneg (sub_pos.mpr (hab_lt v)).le ENNReal.toReal_nonneg
  have hb_zero : ∀ v : ZMod r, σ {(b v, v)} = 0 := fun v ↦
    ((ENNReal.toReal_eq_zero_iff _).mp ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        hdiff_nn).mp (le_antisymm (by linarith) (Finset.sum_nonneg hdiff_nn)) v
        (Finset.mem_univ v))).resolve_left (sub_pos.mpr (hab_lt v)).ne')).resolve_right
      (measure_ne_top σ _)
  have ha_eq : ∀ v : ZMod r, σ {(a v, v)} = (r : ℝ≥0∞)⁻¹ := fun v ↦ by
    have h := hcol_sum v; rwa [hb_zero v, add_zero] at h
  refine Measure.ext_of_singleton fun ⟨x, v⟩ ↦ ?_; rw [pairDetPlan_singleton]
  by_cases hx : x = a v
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, hx]; exact ha_eq v
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    by_cases hxb : x = b v
    · subst hxb; exact hb_zero v
    · exact hzero_out x v (hab_cov v x hx hxb).1 (hab_cov v x hx hxb).2

/-- The canonical optimal plan `arcMarkOptimalPlan` on `pairTokenPMF p` equals `pairDetPlan`. -/
theorem arcMarkOptimalPlan_pairTokenPMF_eq {N r : ℕ} [NeZero N] [NeZero r]
    (hr : IsCapOptimalShift N r) (π : Equiv.Perm (Fin N)) (c : ZMod N) (p : OrderedPair N) :
    arcMarkOptimalPlan N N r (Real.pi / (2 * N)) π c (pairTokenPMF p) = pairDetPlan N r π c p :=
  eq_pairDetPlan_of_cost_le hr π c p (arcMarkOptimalPlan_isCoupling N N r (Real.pi / (2 * N)) π c _)
    (arcMarkOptimalPlan_cost_sum_le N N r (Real.pi / (2 * N)) π c (pairTokenPMF p)
      (isCoupling_pairDetPlan hr π c p))

/-- Exact deterministic conditional distribution `couplingCondPMF` (`mydraft.tex:884-890`) for
`pairTokenPMF p`. -/
theorem couplingCondPMF_arcMarkOptimalPlan_pairTokenPMF {N r : ℕ} [NeZero N] [NeZero r]
    (hr : IsCapOptimalShift N r) (π : Equiv.Perm (Fin N)) (c : ZMod N) (p : OrderedPair N)
    (v : ZMod r) :
    couplingCondPMF
        (arcMarkOptimalPlan N N r (Real.pi / (2 * N)) π c (pairTokenPMF p))
        (arcMarkOptimalPlan_isCoupling N N r (Real.pi / (2 * N)) π c (pairTokenPMF p)) v =
      PMF.pure (pairNearestToken N r π c p v) := by
  ext x
  rw [couplingCondPMF_apply, arcMarkOptimalPlan_pairTokenPMF_eq hr, pairDetPlan_singleton,
    PMF.pure_apply]
  by_cases hx : x = pairNearestToken N r π c p v
  · subst hx; simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne r))
      (ENNReal.natCast_ne_top r)]
  · simp [hx]

theorem couplingCondPMF_arcMarkOptimalPlan_pairTokenPMF_apply {N r : ℕ} [NeZero N] [NeZero r]
    (hr : IsCapOptimalShift N r) (π : Equiv.Perm (Fin N)) (c : ZMod N) (p : OrderedPair N)
    (v : ZMod r) (x : Fin N) :
    couplingCondPMF
        (arcMarkOptimalPlan N N r (Real.pi / (2 * N)) π c (pairTokenPMF p))
        (arcMarkOptimalPlan_isCoupling N N r (Real.pi / (2 * N)) π c (pairTokenPMF p)) v x =
      if x = p.1.1 then
        if dist (tokenAngle N π p.1.1) (targetAngle N r (Real.pi / (2 * N)) c v) <
            dist (tokenAngle N π p.1.2) (targetAngle N r (Real.pi / (2 * N)) c v)
        then 1 else 0
      else if x = p.1.2 then
        if dist (tokenAngle N π p.1.2) (targetAngle N r (Real.pi / (2 * N)) c v) <
            dist (tokenAngle N π p.1.1) (targetAngle N r (Real.pi / (2 * N)) c v)
        then 1 else 0
      else 0 := by
  rw [couplingCondPMF_arcMarkOptimalPlan_pairTokenPMF hr, PMF.pure_apply]
  by_cases hlt : dist (tokenAngle N π p.1.1) (targetAngle N r (Real.pi / (2 * N)) c v) <
      dist (tokenAngle N π p.1.2) (targetAngle N r (Real.pi / (2 * N)) c v)
  · rw [(pairNearestToken_eq_fst_iff π c p v).mpr hlt]
    by_cases hx1 : x = p.1.1
    · subst hx1; simp [-tokenAngle_apply, -targetAngle_apply, hlt]
    · by_cases hx2 : x = p.1.2
      · subst hx2; simp [-tokenAngle_apply, -targetAngle_apply, p.2.ne.symm, hlt.not_gt]
      · simp [hx1, hx2]
  · have hgt := lt_of_le_of_ne (not_lt.mp hlt)
      (Ne.symm fun h ↦ p.2.ne (injective_dist_tokenAngle_targetAngle hr π c v h))
    rw [(pairNearestToken_eq_snd_iff hr π c p v).mpr hgt]
    by_cases hx1 : x = p.1.1
    · subst hx1; simp [-tokenAngle_apply, -targetAngle_apply, p.2.ne, hlt]
    · by_cases hx2 : x = p.1.2
      · subst hx2; simp [-tokenAngle_apply, -targetAngle_apply, hx1, hgt]
      · simp [hx1, hx2]

end AntipodalCoupling

end Papers.arxiv_2602_07235
