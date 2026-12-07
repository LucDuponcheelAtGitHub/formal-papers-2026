module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Local
   Second-Order Limit Dynamics of the Alternating Direction Method of Multipliers for
   Semidefinite Programming", arXiv:2602.20103 (v3), https://arxiv.org/abs/2602.20103. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SymmFrobenius
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Matrix.PosDef

/-!
# Directional Derivatives and Spectral Functions on `Matrix.SymmFrobenius`

This module provides the foundational directional-derivative calculus, orthogonal conjugation,
block-diagonal spectral diagonalization, spectral functions, and Frobenius perturbation bounds
used for the first- and parabolic second-order directional derivatives of spectral functions in
Section 3 and Appendix A of Kang & Yang (`arXiv:2602.20103v3`).
-/

@[expose] public section

namespace Papers.arxiv_2602_20103

open Filter Topology
open Matrix (SymmFrobenius orthogonalGroup)
open scoped Matrix

/-! ### 1. First-order and parabolic second-order directional derivatives -/

section DirDeriv

variable {E G G' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- `F` has first-order directional derivative `d` at `z` along `h`. -/
def HasFirstDirDeriv (F : E → G) (z h : E) (d : G) : Prop :=
  Tendsto (fun t : ℝ ↦ t⁻¹ • (F (z + t • h) - F z)) (𝓝[>] 0) (𝓝 d)

/-- `F` has first derivative `d₁` and parabolic second derivative `d₂` along `(h, w)`. -/
def HasSecondDirDeriv (F : E → G) (z h w : E) (d₁ d₂ : G) : Prop :=
  HasFirstDirDeriv F z h d₁ ∧ Tendsto (fun t : ℝ ↦ ((2⁻¹ : ℝ) * t ^ 2)⁻¹ •
    (F (z + t • h + ((2⁻¹ : ℝ) * t ^ 2) • w) - F z - t • d₁)) (𝓝[>] 0) (𝓝 d₂)

/-- Canonical first-order directional derivative `F'(z; h)` via `limUnder`. -/
noncomputable def firstDirDeriv (F : E → G) (z h : E) : G :=
  limUnder (𝓝[>] (0 : ℝ)) (fun t : ℝ ↦ t⁻¹ • (F (z + t • h) - F z))

/-- Canonical parabolic second-order directional derivative `F''(z; h, w)` via `limUnder`. -/
noncomputable def secondDirDeriv (F : E → G) (z h w : E) : G :=
  limUnder (𝓝[>] (0 : ℝ)) (fun t : ℝ ↦ ((2⁻¹ : ℝ) * t ^ 2)⁻¹ •
    (F (z + t • h + ((2⁻¹ : ℝ) * t ^ 2) • w) - F z - t • firstDirDeriv F z h))

/-- Uniqueness of the first-order directional derivative. -/
theorem HasFirstDirDeriv.unique {F : E → G} {z h : E} {d₁ d₂ : G}
    (h₁ : HasFirstDirDeriv F z h d₁) (h₂ : HasFirstDirDeriv F z h d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂
/-- `firstDirDeriv F z h` equals any witness `d` of `HasFirstDirDeriv F z h d`. -/
theorem HasFirstDirDeriv.firstDirDeriv_eq {F : E → G} {z h : E} {d : G}
    (hd : HasFirstDirDeriv F z h d) : firstDirDeriv F z h = d := hd.limUnder_eq
/-- Uniqueness of the parabolic second-order directional derivative. -/
theorem HasSecondDirDeriv.unique {F : E → G} {z h w : E} {d₁ d₁' d₂ d₂' : G}
    (h₁ : HasSecondDirDeriv F z h w d₁ d₂) (h₂ : HasSecondDirDeriv F z h w d₁' d₂') :
    d₁ = d₁' ∧ d₂ = d₂' := by
  have h1 := h₁.1.unique h₂.1; subst h1; exact ⟨rfl, tendsto_nhds_unique h₁.2 h₂.2⟩
/-- `secondDirDeriv F z h w` equals `d₂` when `HasSecondDirDeriv F z h w d₁ d₂`. -/
theorem HasSecondDirDeriv.secondDirDeriv_eq {F : E → G} {z h w : E} {d₁ d₂ : G}
    (hd : HasSecondDirDeriv F z h w d₁ d₂) : secondDirDeriv F z h w = d₂ := by
  unfold secondDirDeriv; rw [hd.1.firstDirDeriv_eq]; exact hd.2.limUnder_eq
/-- First-order directional derivative of a constant map is `0`. -/
theorem hasFirstDirDeriv_const (c : G) (z h : E) : HasFirstDirDeriv (fun _ : E ↦ c) z h 0 := by
  simp [HasFirstDirDeriv]
/-- Second-order directional derivative of a constant map is `(0, 0)`. -/
theorem hasSecondDirDeriv_const (c : G) (z h w : E) :
    HasSecondDirDeriv (fun _ : E ↦ c) z h w 0 0 := ⟨hasFirstDirDeriv_const c z h, by simp⟩
/-- First-order directional derivative of the identity map is `h`. -/
theorem hasFirstDirDeriv_id (z h : E) : HasFirstDirDeriv (fun x : E ↦ x) z h h :=
  tendsto_const_nhds.congr' <| Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
    simp [add_sub_cancel_left, inv_smul_smul₀ ht.ne']
/-- Second-order directional derivative of the identity map is `(h, w)`. -/
theorem hasSecondDirDeriv_id (z h w : E) : HasSecondDirDeriv (fun x : E ↦ x) z h w h w :=
  ⟨hasFirstDirDeriv_id z h, tendsto_const_nhds.congr' <|
    Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
      dsimp only
      rw [show z + t • h + ((2⁻¹ : ℝ) * t ^ 2) • w - z - t • h = ((2⁻¹ : ℝ) * t ^ 2) • w by abel,
        inv_smul_smul₀ (by positivity)]⟩
/-- First-order directional derivative of a sum. -/
theorem HasFirstDirDeriv.add {F₁ F₂ : E → G} {z h : E} {d₁ d₂ : G}
    (h₁ : HasFirstDirDeriv F₁ z h d₁) (h₂ : HasFirstDirDeriv F₂ z h d₂) :
    HasFirstDirDeriv (fun x ↦ F₁ x + F₂ x) z h (d₁ + d₂) :=
  (Filter.Tendsto.add h₁ h₂).congr fun _ ↦ by module
/-- First-order directional derivative of a scalar multiple. -/
theorem HasFirstDirDeriv.smul {F : E → G} {z h : E} {d : G} (c : ℝ)
    (hF : HasFirstDirDeriv F z h d) : HasFirstDirDeriv (fun x ↦ c • F x) z h (c • d) :=
  (hF.const_smul c).congr fun _ ↦ by rw [smul_comm, ← smul_sub]
/-- First-order directional derivative of a difference. -/
theorem HasFirstDirDeriv.sub {F₁ F₂ : E → G} {z h : E} {d₁ d₂ : G}
    (h₁ : HasFirstDirDeriv F₁ z h d₁) (h₂ : HasFirstDirDeriv F₂ z h d₂) :
    HasFirstDirDeriv (fun x ↦ F₁ x - F₂ x) z h (d₁ - d₂) := by
  simpa [sub_eq_add_neg] using h₁.add (h₂.smul (-1))
/-- Second-order directional derivative of a sum. -/
theorem HasSecondDirDeriv.add {F₁ F₂ : E → G} {z h w : E} {d₁ d₁' d₂ d₂' : G}
    (h₁ : HasSecondDirDeriv F₁ z h w d₁ d₂) (h₂ : HasSecondDirDeriv F₂ z h w d₁' d₂') :
    HasSecondDirDeriv (fun x ↦ F₁ x + F₂ x) z h w (d₁ + d₁') (d₂ + d₂') :=
  ⟨h₁.1.add h₂.1, (Filter.Tendsto.add h₁.2 h₂.2).congr fun _ ↦ by module⟩
/-- Second-order directional derivative of a scalar multiple. -/
theorem HasSecondDirDeriv.smul {F : E → G} {z h w : E} {d₁ d₂ : G} (c : ℝ)
    (hF : HasSecondDirDeriv F z h w d₁ d₂) :
    HasSecondDirDeriv (fun x ↦ c • F x) z h w (c • d₁) (c • d₂) :=
  ⟨hF.1.smul c, (hF.2.const_smul c).congr fun _ ↦ by module⟩
/-- Second-order directional derivative of a difference. -/
theorem HasSecondDirDeriv.sub {F₁ F₂ : E → G} {z h w : E} {d₁ d₁' d₂ d₂' : G}
    (h₁ : HasSecondDirDeriv F₁ z h w d₁ d₂) (h₂ : HasSecondDirDeriv F₂ z h w d₁' d₂') :
    HasSecondDirDeriv (fun x ↦ F₁ x - F₂ x) z h w (d₁ - d₁') (d₂ - d₂') := by
  simpa [sub_eq_add_neg] using h₁.add (h₂.smul (-1))
/-- Post-composition of a first-order directional derivative with a continuous linear map. -/
theorem HasFirstDirDeriv.continuousLinearMap_comp {F : E → G} {z h : E} {d : G} (L : G →L[ℝ] G')
    (hF : HasFirstDirDeriv F z h d) : HasFirstDirDeriv (fun x ↦ L (F x)) z h (L d) :=
  ((L.continuous.tendsto d).comp hF).congr fun _ ↦ by simp [map_smul, map_sub]
/-- Post-composition of a second-order directional derivative with a continuous linear map. -/
theorem HasSecondDirDeriv.continuousLinearMap_comp {F : E → G} {z h w : E} {d₁ d₂ : G}
    (L : G →L[ℝ] G') (hF : HasSecondDirDeriv F z h w d₁ d₂) :
    HasSecondDirDeriv (fun x ↦ L (F x)) z h w (L d₁) (L d₂) :=
  ⟨hF.1.continuousLinearMap_comp L,
    ((L.continuous.tendsto d₂).comp hF.2).congr fun _ ↦ by simp [map_smul, map_sub]⟩
/-- First-order directional derivative along the zero direction is `0`. -/
theorem hasFirstDirDeriv_zero_dir (F : E → G) (z : E) : HasFirstDirDeriv F z 0 0 := by
  simp [HasFirstDirDeriv]
/-- Positive homogeneity of first-order directional derivatives in the direction variable. -/
theorem HasFirstDirDeriv.smul_dir {F : E → G} {z h : E} {d : G} {c : ℝ} (hc : 0 ≤ c)
    (hF : HasFirstDirDeriv F z h d) : HasFirstDirDeriv F z (c • h) (c • d) := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simpa using hasFirstDirDeriv_zero_dir F z
  · have hmul : Tendsto (fun t : ℝ ↦ t * c) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const c).mono_left nhdsWithin_le_nhds,
       Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ mul_pos ht hpos⟩
    refine ((hF.comp hmul).const_smul c).congr' <| Eventually.mono self_mem_nhdsWithin fun t
      (ht : 0 < t) ↦ by simp only [Function.comp_apply, smul_smul]; rw [show c * (t * c)⁻¹ = t⁻¹
        by field_simp [ht.ne', hpos.ne'], mul_comm t c]

/-- Extract a first-order directional derivative from a convergent second-order remainder. -/
theorem hasFirstDirDeriv_of_tendsto_second {F : E → G} {z h : E} {d₁ d₂ : G}
    (h2 : Tendsto (fun t : ℝ ↦ ((2⁻¹ : ℝ) * t ^ 2)⁻¹ • (F (z + t • h) - F z - t • d₁))
      (𝓝[>] 0) (𝓝 d₂)) : HasFirstDirDeriv F z h d₁ := by
  have ht0 : Tendsto (fun t : ℝ ↦ (2⁻¹ : ℝ) * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (2⁻¹ : ℝ)).mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun t : ℝ ↦ t⁻¹ • (F (z + t • h) - F z) - d₁) (𝓝[>] 0) (𝓝 0) :=
    (by simpa using ht0.smul h2 : Tendsto (fun t : ℝ ↦ ((2⁻¹ : ℝ) * t) •
      (((2⁻¹ : ℝ) * t ^ 2)⁻¹ • (F (z + t • h) - F z - t • d₁))) (𝓝[>] 0) (𝓝 0)).congr' <|
      Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
        dsimp only; rw [smul_smul, show (2⁻¹ : ℝ) * t * ((2⁻¹ : ℝ) * t ^ 2)⁻¹ = t⁻¹ by
          field_simp [ht.ne'], smul_sub, inv_smul_smul₀ ht.ne']
  simpa [HasFirstDirDeriv] using hsub.add_const d₁

/-- An `O(t^{p+1})` error vanishes after division by `t^p` as `t ↓ 0`. -/
theorem tendsto_inv_pow_smul_zero {e : ℝ → G} {C : ℝ} {p : ℕ}
    (he : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖e t‖ ≤ C * t ^ (p + 1)) :
    Tendsto (fun t : ℝ ↦ (t ^ p)⁻¹ • e t) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul C).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, he] with t (ht : 0 < t) hle
  have hp : 0 < t ^ p := pow_pos ht p
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hp.le)).trans_eq
    (by rw [pow_succ]; field_simp [hp.ne'])

end DirDeriv

/-! ### 2. Scalar directional differentiability and local quadratic Lipschitz modulus -/

section ScalarApprox

/-- Scalar `f : ℝ → ℝ` is parabolically second-order directionally differentiable at `z`. -/
def IsSecondDirDiffAt (f : ℝ → ℝ) (z : ℝ) : Prop :=
  ∀ h w : ℝ, ∃ d₁ d₂ : ℝ, HasSecondDirDeriv f z h w d₁ d₂
/-- Canonical witness lemma for `IsSecondDirDiffAt`. -/
theorem IsSecondDirDiffAt.hasSecondDirDeriv {f : ℝ → ℝ} {z : ℝ} (hf : IsSecondDirDiffAt f z)
    (h w : ℝ) : HasSecondDirDeriv f z h w (firstDirDeriv f z h) (secondDirDeriv f z h w) := by
  obtain ⟨d₁, d₂, hd⟩ := hf h w; rwa [hd.1.firstDirDeriv_eq, hd.secondDirDeriv_eq]

private lemma hasLocalModulus_of_isSecondDirDiffAt {f : ℝ → ℝ} {μ : ℝ}
    (hf : IsSecondDirDiffAt f μ) :
    ∃ L ≥ 0, ∀ ε > 0, ∃ δ > 0, ∀ u v : ℝ, |u| ≤ δ → |v| ≤ δ →
      |f (μ + u) - f (μ + v)| ≤ L * |u - v| + ε * (u ^ 2 + v ^ 2) := by
  let p₁ := firstDirDeriv f μ 1; let p₂ := firstDirDeriv f μ (-1)
  let q₁ := secondDirDeriv f μ 1 0; let q₂ := secondDirDeriv f μ (-1) 0
  let L := |p₁| + |p₂| + |q₁| + |q₂|
  let g : ℝ → ℝ := fun u ↦ if 0 ≤ u then p₁ * u + (2⁻¹ : ℝ) * q₁ * u ^ 2
    else -p₂ * u + (2⁻¹ : ℝ) * q₂ * u ^ 2
  refine ⟨L, by positivity, fun ε hε ↦ ?_⟩
  have hside : ∀ s : ℝ, ∃ δ > 0, ∀ t : ℝ, 0 < t → t ≤ δ →
      |f (μ + t * s) - (f μ + firstDirDeriv f μ s * t +
        (2⁻¹ : ℝ) * secondDirDeriv f μ s 0 * t ^ 2)| ≤ ε * t ^ 2 := fun s ↦ by
    have hlim := (hf.hasSecondDirDeriv s 0).2; simp only [smul_eq_mul, mul_zero, add_zero] at hlim
    obtain ⟨δ, hδ, H⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hlim) (2 * ε) (by positivity)
    refine ⟨δ / 2, by positivity, fun t ht htd ↦ ?_⟩
    have hbd := H ht (by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; linarith)
    rw [Real.dist_eq] at hbd; have h2t : 0 < (2⁻¹ : ℝ) * t ^ 2 := by positivity
    rw [show f (μ + t * s) - (f μ + firstDirDeriv f μ s * t +
        (2⁻¹ : ℝ) * secondDirDeriv f μ s 0 * t ^ 2) = ((2⁻¹ : ℝ) * t ^ 2) *
        (((2⁻¹ : ℝ) * t ^ 2)⁻¹ * (f (μ + t * s) - f μ - t * firstDirDeriv f μ s) -
          secondDirDeriv f μ s 0) by field_simp [ht.ne']; ring, abs_mul, abs_of_pos h2t]
    nlinarith [mul_le_mul_of_nonneg_left hbd.le h2t.le]
  obtain ⟨δ₁, hδ₁, H1⟩ := hside 1; obtain ⟨δ₂, hδ₂, H2⟩ := hside (-1)
  refine ⟨min 1 (min δ₁ δ₂), by positivity, fun u v hu hv ↦ ?_⟩
  have hquad : ∀ a b c d : ℝ, |a| + |b| ≤ L → |c| ≤ 1 → |d| ≤ 1 →
      |(a * c + (2⁻¹ : ℝ) * b * c ^ 2) - (a * d + (2⁻¹ : ℝ) * b * d ^ 2)| ≤ L * |c - d| :=
    fun a b c d hab hc hd ↦ by
      rw [show (a * c + (2⁻¹ : ℝ) * b * c ^ 2) - (a * d + (2⁻¹ : ℝ) * b * d ^ 2) =
          (a + (2⁻¹ : ℝ) * b * (c + d)) * (c - d) by ring, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hcd : |c + d| ≤ 2 := (abs_add_le c d).trans (by linarith)
      have hb : |(2⁻¹ : ℝ) * b * (c + d)| ≤ |b| := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹)]; nlinarith [abs_nonneg b]
      linarith [abs_add_le a ((2⁻¹ : ℝ) * b * (c + d))]
  have hL1 : |p₁| + |q₁| ≤ L := by dsimp [L]; linarith [abs_nonneg p₂, abs_nonneg q₂]
  have hL2 : |-p₂| + |q₂| ≤ L := by rw [abs_neg]; dsimp [L]; linarith [abs_nonneg p₁, abs_nonneg q₁]
  have hg_le : ∀ w : ℝ, |w| ≤ 1 → |g w| ≤ L * |w| := fun w hw ↦ by
    by_cases hw0 : 0 ≤ w <;> simp only [g, hw0, ↓reduceIte]
    · simpa using hquad p₁ q₁ w 0 hL1 hw (by simp)
    · simpa using hquad (-p₂) q₂ w 0 hL2 hw (by simp)
  have hlip : |g u - g v| ≤ L * |u - v| := by
    have hu1 := hu.trans (min_le_left _ _); have hv1 := hv.trans (min_le_left _ _)
    rcases le_or_gt 0 u with hu0 | hu0 <;> rcases le_or_gt 0 v with hv0 | hv0
    · simpa [g, hu0, hv0] using hquad p₁ q₁ u v hL1 hu1 hv1
    · have h3 : |u - v| = |u| + |v| := by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg hu0, abs_of_neg hv0]; ring
      rw [h3, mul_add]; linarith [abs_sub (g u) (g v), hg_le u hu1, hg_le v hv1]
    · have h3 : |u - v| = |u| + |v| := by
        rw [abs_of_neg (by linarith), abs_of_neg hu0, abs_of_nonneg hv0]; ring
      rw [h3, mul_add]; linarith [abs_sub (g u) (g v), hg_le u hu1, hg_le v hv1]
    · simpa [g, not_le.mpr hu0, not_le.mpr hv0] using hquad (-p₂) q₂ u v hL2 hu1 hv1
  have hrem : ∀ w : ℝ, |w| ≤ min 1 (min δ₁ δ₂) → |f (μ + w) - (f μ + g w)| ≤ ε * w ^ 2 := by
    intro w hw; have hwd := hw.trans (min_le_right _ _)
    rcases lt_trichotomy w 0 with hneg | rfl | hpos
    · simpa [g, not_le.mpr hneg, p₂, q₂, add_assoc] using H2 (-w) (neg_pos.mpr hneg)
        (by rw [abs_of_neg hneg] at hwd; exact hwd.trans (min_le_right _ _))
    · simp [g]
    · simpa [g, hpos.le, p₁, q₁, add_assoc] using H1 w hpos
        (by rw [abs_of_pos hpos] at hwd; exact hwd.trans (min_le_left _ _))
  rw [show f (μ + u) - f (μ + v) =
    (g u - g v) + (f (μ + u) - (f μ + g u)) - (f (μ + v) - (f μ + g v)) by ring, mul_add]
  linarith [abs_sub ((g u - g v) + (f (μ + u) - (f μ + g u))) (f (μ + v) - (f μ + g v)),
    abs_add_le (g u - g v) (f (μ + u) - (f μ + g u)), hrem u hu, hrem v hv]

private lemma exists_sep_radius {n : Type*} [Finite n] (d : n → ℝ) :
    ∃ δ > 0, ∀ i j : n, d i ≠ d j → 4 * δ ≤ |d i - d j| := by
  classical
  cases nonempty_fintype n
  let s : Finset ℝ := ((Finset.univ ×ˢ Finset.univ).filter fun p : n × n ↦ d p.1 ≠ d p.2).image
    fun p ↦ |d p.1 - d p.2|
  by_cases hs : s.Nonempty
  · refine ⟨s.min' hs / 4, ?_, fun i j hij ↦ by
      have hm := Finset.min'_le s _ (Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩)
      linarith⟩
    obtain ⟨⟨i, j⟩, hij, _⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
    linarith [abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hij).2)]
  · exact ⟨1, zero_lt_one, fun i j hij ↦ False.elim <| hs ⟨|d i - d j|, Finset.mem_image.mpr
      ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩⟩⟩

end ScalarApprox

/-! ### 3. Diagonal matrices, principal submatrices, orthogonal conjugation, and spectral maps -/

section DiagAndSubmatrix

variable {n : Type*}

/-- Diagonal symmetric matrix `diagSymm d ∈ Matrix.SymmFrobenius n`. -/
def diagSymm [DecidableEq n] (d : n → ℝ) : SymmFrobenius n :=
  SymmFrobenius.ofIsSymm (Matrix.diagonal d) (Matrix.isSymm_diagonal d)
/-- Underlying matrix of `diagSymm d` is `Matrix.diagonal d`. -/
@[simp] lemma toMatrix_diagSymm [DecidableEq n] (d : n → ℝ) :
    (diagSymm d).toMatrix = Matrix.diagonal d := rfl
/-- Principal submatrix of `X : Matrix.SymmFrobenius n` indexed by `{i // p i}`. -/
def principalSubmatrix (p : n → Prop) (X : SymmFrobenius n) :
    SymmFrobenius {i // p i} :=
  SymmFrobenius.ofIsSymm (X.toMatrix.submatrix Subtype.val Subtype.val) <| by
    ext i j; simp [Matrix.submatrix_apply, X.toMatrix_apply_comm]
/-- Entry `(i, j)` of `principalSubmatrix p X`. -/
@[simp] lemma toMatrix_principalSubmatrix_apply (p : n → Prop) (X : SymmFrobenius n)
    (i j : {k // p k}) : (principalSubmatrix p X).toMatrix i j = X.toMatrix i.1 j.1 := rfl

end DiagAndSubmatrix

section SpectralFunctions

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius in
/-- The Frobenius norm of `X.toMatrix` equals `‖X‖` on `Matrix.SymmFrobenius n`. -/
theorem norm_toMatrix_eq (X : SymmFrobenius n) : ‖X.toMatrix‖ = ‖X‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
      SymmFrobenius.norm_sq_eq_sum_sq]; simp [sq]
/-- Orthogonal matrix identity `Q * Qᵀ = 1`. -/
lemma orth_mul_transpose (Q : orthogonalGroup n ℝ) : Q.1 * Q.1ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (A := Q.1)).mp Q.2
/-- Orthogonal matrix identity `Qᵀ * Q = 1`. -/
lemma orth_transpose_mul (Q : orthogonalGroup n ℝ) : Q.1ᵀ * Q.1 = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (A := Q.1)).mp Q.2
/-- Underlying matrix of `Q⁻¹` in `Matrix.orthogonalGroup n ℝ` is `Qᵀ`. -/
lemma orth_inv_val (Q : orthogonalGroup n ℝ) : (Q⁻¹).1 = Q.1ᵀ := by
  change (star Q.1 : Matrix n n ℝ) = Q.1ᵀ; ext i j; simp
/-- Orthogonal conjugation `X ↦ Q X Qᵀ` on `Matrix.SymmFrobenius n`. -/
def conjOrth (Q : orthogonalGroup n ℝ) (X : SymmFrobenius n) :
    SymmFrobenius n :=
  SymmFrobenius.ofIsSymm (Q.1 * X.toMatrix * Q.1ᵀ) <| by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      X.transpose_toMatrix, Matrix.mul_assoc]
/-- Underlying matrix of `conjOrth Q X` is `Q X Qᵀ`. -/
@[simp] lemma conjOrth_toMatrix (Q : orthogonalGroup n ℝ) (X : SymmFrobenius n) :
    (conjOrth Q X).toMatrix = Q.1 * X.toMatrix * Q.1ᵀ := rfl
/-- Conjugation by `1` is the identity. -/
@[simp] lemma conjOrth_one (X : SymmFrobenius n) :
    conjOrth (1 : orthogonalGroup n ℝ) X = X :=
  SymmFrobenius.toMatrix_injective (by simp)
/-- Group action law `conjOrth (Q₁ * Q₂) X = conjOrth Q₁ (conjOrth Q₂ X)`. -/
theorem conjOrth_mul (Q₁ Q₂ : orthogonalGroup n ℝ) (X : SymmFrobenius n) :
    conjOrth (Q₁ * Q₂) X = conjOrth Q₁ (conjOrth Q₂ X) :=
  SymmFrobenius.toMatrix_injective <| by
    simp only [conjOrth_toMatrix, Matrix.UnitaryGroup.mul_val, Matrix.transpose_mul,
      Matrix.mul_assoc]
/-- Left inverse cancellation `conjOrth Q⁻¹ (conjOrth Q X) = X`. -/
@[simp] lemma conjOrth_inv_conjOrth (Q : orthogonalGroup n ℝ) (X : SymmFrobenius n) :
    conjOrth Q⁻¹ (conjOrth Q X) = X := by rw [← conjOrth_mul, inv_mul_cancel, conjOrth_one]
/-- Right inverse cancellation `conjOrth Q (conjOrth Q⁻¹ X) = X`. -/
@[simp] lemma conjOrth_conjOrth_inv (Q : orthogonalGroup n ℝ) (X : SymmFrobenius n) :
    conjOrth Q (conjOrth Q⁻¹ X) = X := by rw [← conjOrth_mul, mul_inv_cancel, conjOrth_one]
/-- Additivity of `conjOrth Q`. -/
theorem conjOrth_add (Q : orthogonalGroup n ℝ) (X Y : SymmFrobenius n) :
    conjOrth Q (X + Y) = conjOrth Q X + conjOrth Q Y :=
  SymmFrobenius.toMatrix_injective (by simp [Matrix.mul_add, Matrix.add_mul])
/-- Subtraction compatibility of `conjOrth Q`. -/
theorem conjOrth_sub (Q : orthogonalGroup n ℝ) (X Y : SymmFrobenius n) :
    conjOrth Q (X - Y) = conjOrth Q X - conjOrth Q Y :=
  SymmFrobenius.toMatrix_injective (by simp [Matrix.mul_sub, Matrix.sub_mul])
/-- Scalar homogeneity of `conjOrth Q`. -/
theorem conjOrth_smul (Q : orthogonalGroup n ℝ) (c : ℝ) (X : SymmFrobenius n) :
    conjOrth Q (c • X) = c • conjOrth Q X :=
  SymmFrobenius.toMatrix_injective (by simp)
/-- Orthogonal conjugation preserves the Frobenius inner product. -/
theorem inner_conjOrth (Q : orthogonalGroup n ℝ) (X Y : SymmFrobenius n) :
    inner ℝ (conjOrth Q X) (conjOrth Q Y) = inner ℝ X Y := by
  rw [SymmFrobenius.inner_eq_trace_mul, SymmFrobenius.inner_eq_trace_mul,
    conjOrth_toMatrix, conjOrth_toMatrix, show Q.1 * X.toMatrix * Q.1ᵀ * (Q.1 * Y.toMatrix * Q.1ᵀ) =
      Q.1 * (X.toMatrix * Y.toMatrix) * Q.1ᵀ by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Q.1ᵀ Q.1, orth_transpose_mul,
          Matrix.one_mul], Matrix.trace_mul_cycle, orth_transpose_mul, Matrix.one_mul]
/-- Orthogonal conjugation preserves the Frobenius norm. -/
theorem norm_conjOrth (Q : orthogonalGroup n ℝ) (X : SymmFrobenius n) :
    ‖conjOrth Q X‖ = ‖X‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_conjOrth]
/-- Orthogonal conjugation as a linear isometry equivalence on `Matrix.SymmFrobenius n`. -/
noncomputable def conjOrthLinearIsometryEquiv (Q : orthogonalGroup n ℝ) :
    SymmFrobenius n ≃ₗᵢ[ℝ] SymmFrobenius n where
  toFun := conjOrth Q; map_add' := conjOrth_add Q; map_smul' := conjOrth_smul Q
  invFun := conjOrth Q⁻¹; left_inv := conjOrth_inv_conjOrth Q
  right_inv := conjOrth_conjOrth_inv Q; norm_map' := norm_conjOrth Q
/-- Evaluation of `conjOrthLinearIsometryEquiv`. -/
@[simp] lemma conjOrthLinearIsometryEquiv_apply (Q : orthogonalGroup n ℝ)
    (X : SymmFrobenius n) : conjOrthLinearIsometryEquiv Q X = conjOrth Q X := rfl

private lemma mul_diag_mul_transpose_apply (Q : Matrix n n ℝ) (e : n → ℝ) (i j : n) :
    (Q * Matrix.diagonal e * Qᵀ) i j = ∑ k : n, Q i k * e k * Q j k := by
  rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mul_diagonal]; rfl
omit [DecidableEq n] in
private lemma sum_eq_sum_subtype {α : Type*} [DecidableEq α] (key : n → α) (a : α) (g : n → ℝ)
    (hg : ∀ k, key k ≠ a → g k = 0) : ∑ k : n, g k = ∑ k : {k // key k = a}, g k.1 :=
  (Finset.sum_subset (Finset.filter_subset (fun k : n ↦ key k = a) _) fun k _ hk ↦
    hg k fun h ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).symm.trans
    (Finset.sum_subtype _ (p := fun k ↦ key k = a) (by simp) g)

/-- Two diagonalizations of the same matrix differ by a block-diagonal orthogonal matrix. -/
theorem orth_comm_diag_zero {Q₁ Q₂ : orthogonalGroup n ℝ} {d₁ d₂ : n → ℝ}
    (h : conjOrth Q₁ (diagSymm d₁) = conjOrth Q₂ (diagSymm d₂)) {i j : n} (hij : d₁ i ≠ d₂ j) :
    (Q₁⁻¹ * Q₂).1 i j = 0 := by
  let W := Q₁⁻¹ * Q₂
  have hmat := congrArg SymmFrobenius.toMatrix (show diagSymm d₁ = conjOrth W (diagSymm d₂)
    by rw [← conjOrth_inv_conjOrth Q₁ (diagSymm d₁), h, ← conjOrth_mul])
  simp only [toMatrix_diagSymm, conjOrth_toMatrix] at hmat
  have h1 := congrFun (congrFun (show Matrix.diagonal d₁ * W.1 = W.1 * Matrix.diagonal d₂ by
    rw [hmat, Matrix.mul_assoc, Matrix.mul_assoc, orth_transpose_mul, Matrix.mul_one]) i) j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h1
  exact (mul_eq_zero.mp (by linarith : (d₁ i - d₂ j) * W.1 i j = 0)).resolve_left
    (sub_ne_zero.mpr hij)

/-- A `key`-block-diagonal orthogonal matrix commutes with `diagSymm (g ∘ key)`. -/
theorem conjOrth_diag_of_blockDiag {α : Type*} (key : n → α) (g : α → ℝ)
    (Q : orthogonalGroup n ℝ) (hQ : ∀ i j, key i ≠ key j → Q.1 i j = 0) :
    conjOrth Q (diagSymm (fun i ↦ g (key i))) = diagSymm (fun i ↦ g (key i)) :=
  SymmFrobenius.toMatrix_injective <| by
    rw [conjOrth_toMatrix, toMatrix_diagSymm, show Q.1 * Matrix.diagonal (fun i ↦ g (key i)) =
        Matrix.diagonal (fun i ↦ g (key i)) * Q.1 by
      ext i j; simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases h : key i = key j <;> simp [h, mul_comm, hQ],
      Matrix.mul_assoc, orth_mul_transpose, Matrix.mul_one]

/-- Principal submatrix of a `key`-block-diagonal orthogonal matrix on `{i // key i = a}`. -/
def blockSubmatrixOrth {α : Type*} [DecidableEq α] (key : n → α) (a : α)
    (Q : orthogonalGroup n ℝ) (hQ : ∀ i j, key i ≠ key j → Q.1 i j = 0) :
    orthogonalGroup {i // key i = a} ℝ :=
  ⟨Q.1.submatrix Subtype.val Subtype.val, by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := congrFun (congrFun (orth_mul_transpose Q) i.1) j.1
    rw [Matrix.mul_apply, Matrix.one_apply, sum_eq_sum_subtype key a
      (fun k ↦ Q.1 i.1 k * Q.1ᵀ k j.1) fun k hk ↦ by simp [hQ i.1 k (by rwa [i.2, ne_comm])]] at h1
    simpa [Matrix.submatrix_apply, Subtype.ext_iff] using h1⟩
/-- Principal submatrix of `conjOrth Q X` for a `key`-block-diagonal orthogonal matrix `Q`. -/
theorem principalSubmatrix_conjOrth_of_blockDiag {α : Type*} [DecidableEq α] (key : n → α)
    (a : α) (Q : orthogonalGroup n ℝ) (hQ : ∀ i j, key i ≠ key j → Q.1 i j = 0)
    (X : SymmFrobenius n) :
    principalSubmatrix (fun i ↦ key i = a) (conjOrth Q X) =
      conjOrth (blockSubmatrixOrth key a Q hQ) (principalSubmatrix (fun i ↦ key i = a) X) := by
  ext i j; simp only [toMatrix_principalSubmatrix_apply, conjOrth_toMatrix, Matrix.mul_apply,
    blockSubmatrixOrth, Matrix.submatrix_apply, Matrix.transpose_apply]
  rw [sum_eq_sum_subtype key a _ fun b hb ↦ by simp [hQ j.1 b (by rwa [j.2, ne_comm])]]
  exact Finset.sum_congr rfl fun b _ ↦ congrArg (· * _) <|
    sum_eq_sum_subtype key a _ fun c hc ↦ by simp [hQ i.1 c (by rwa [i.2, ne_comm])]

/-- Entrywise convergence along `𝓝[>] 0` implies convergence of `diagSymm`. -/
theorem tendsto_diagSymm {a : ℝ → n → ℝ} {b : n → ℝ}
    (ha : ∀ i : n, Tendsto (fun t ↦ a t i) (𝓝[>] 0) (𝓝 (b i))) :
    Tendsto (fun t ↦ diagSymm (a t)) (𝓝[>] 0) (𝓝 (diagSymm b)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum : Tendsto (fun t ↦ ∑ i : n, (a t i - b i) ^ 2) (𝓝[>] 0) (𝓝 0) :=
    Finset.induction_on (s := (Finset.univ : Finset n)) (by simp) fun i s hi ih ↦ by
      simpa [Finset.sum_insert hi] using
        (by simpa using ((ha i).sub_const (b i)).pow 2 :
          Tendsto (fun t ↦ (a t i - b i) ^ 2) (𝓝[>] 0) (𝓝 0)).add ih
  refine (by simpa using hsum.sqrt : Tendsto (fun t ↦ √(∑ i : n, (a t i - b i) ^ 2))
    (𝓝[>] 0) (𝓝 0)).congr fun t ↦ ?_
  rw [SymmFrobenius.norm_eq_sqrt_sum_sq]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [diagSymm, hji.symm])
    (fun h ↦ False.elim (h (Finset.mem_univ i)))]; simp [diagSymm]

/-- Spectral theorem on `Matrix.SymmFrobenius n`: `X = conjOrth Q (diagSymm d)`. -/
theorem exists_conjOrth_eq_diagSymm (X : SymmFrobenius n) :
    ∃ (Q : orthogonalGroup n ℝ) (d : n → ℝ), X = conjOrth Q (diagSymm d) := by
  let hA := X.isHermitian_toMatrix; let U := hA.eigenvectorUnitary
  have hstar : star U.1 = U.1ᵀ := by ext i j; simp
  refine ⟨⟨U.1, by rw [Matrix.mem_orthogonalGroup_iff, ← hstar]; exact U.2.2⟩,
    hA.eigenvalues, SymmFrobenius.toMatrix_injective ?_⟩
  have hspec := hA.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hspec
  change X.toMatrix = U.1 * Matrix.diagonal hA.eigenvalues * U.1ᵀ
  rw [← hstar]; simpa [Function.comp_def] using hspec
/-- Simultaneous block-diagonal orthogonal diagonalization of a `key`-block-diagonal matrix. -/
theorem exists_blockDiag_conjOrth_eq_diagSymm {α : Type*} (key : n → α)
    (M : SymmFrobenius n) (hM : ∀ i j, key i ≠ key j → M.toMatrix i j = 0) :
    ∃ (Q : orthogonalGroup n ℝ) (e : n → ℝ),
      (∀ i j, key i ≠ key j → Q.1 i j = 0) ∧ M = conjOrth Q (diagSymm e) := by
  classical
  choose Qa ea hQa using fun a : α ↦
    exists_conjOrth_eq_diagSymm (principalSubmatrix (fun i ↦ key i = a) M)
  let Qmat : Matrix n n ℝ := Matrix.of fun i j ↦
    if h : key i = key j then (Qa (key i)).1 ⟨i, rfl⟩ ⟨j, h.symm⟩ else 0
  let e : n → ℝ := fun i ↦ ea (key i) ⟨i, rfl⟩
  have hQ_eq : ∀ (a : α) (i j : n) (hi : key i = a) (hj : key j = a),
      Qmat i j = (Qa a).1 ⟨i, hi⟩ ⟨j, hj⟩ := by intro a i j hi hj; subst hi; simp [Qmat, hj.symm]
  have he_eq : ∀ (a : α) (i : n) (hi : key i = a), e i = ea a ⟨i, hi⟩ := by
    intro a i hi; subst hi; rfl
  have hQ0 : ∀ i j, key i ≠ key j → Qmat i j = 0 := fun i j hij ↦ by simp [Qmat, hij]
  have hzero : ∀ i j k, key i ≠ key j → Qmat i k = 0 ∨ Qmat j k = 0 := fun i j k hij ↦ by
    by_cases hik : key i = key k
    · exact Or.inr (hQ0 j k fun h ↦ hij (hik.trans h.symm))
    · exact Or.inl (hQ0 i k hik)
  have hQorth : Qmat ∈ orthogonalGroup n ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hij : key i = key j
    · set a := key i; have hi : key i = a := rfl; have hj : key j = a := hij.symm
      rw [sum_eq_sum_subtype key a _ fun k hk ↦ by simp [hQ0 i k hk.symm],
        show ∑ k : {k // key k = a}, Qmat i k.1 * Qmatᵀ k.1 j =
          ((Qa a).1 * (Qa a).1ᵀ) ⟨i, hi⟩ ⟨j, hj⟩ by
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [hQ_eq a i k.1 hi k.2, hQ_eq a j k.1 hj k.2],
        orth_mul_transpose (Qa a)]; simp [Matrix.one_apply]
    · simp only [show i ≠ j from fun h ↦ hij (congrArg key h), ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rcases hzero i j k hij with h | h <;> simp [h]
  refine ⟨⟨Qmat, hQorth⟩, e, hQ0, SymmFrobenius.toMatrix_injective ?_⟩
  ext i j; rw [conjOrth_toMatrix, toMatrix_diagSymm, mul_diag_mul_transpose_apply]; dsimp only
  by_cases hij : key i = key j
  · set a := key i; have hi : key i = a := rfl; have hj : key j = a := hij.symm
    have hspec := congrArg (fun X ↦ X.toMatrix ⟨i, hi⟩ ⟨j, hj⟩) (hQa a)
    simp only [toMatrix_principalSubmatrix_apply, conjOrth_toMatrix, toMatrix_diagSymm,
      mul_diag_mul_transpose_apply] at hspec
    rw [hspec, sum_eq_sum_subtype key a _ fun k hk ↦ by simp [hQ0 i k hk.symm]]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [hQ_eq a i k.1 hi k.2, he_eq a k.1 k.2, hQ_eq a j k.1 hj k.2]
  · rw [hM i j hij]; exact (Finset.sum_eq_zero fun k _ ↦ by
      rcases hzero i j k hij with h | h <;> simp [h]).symm

/-- Spectral function `F(X) = Q diag(f ∘ d) Qᵀ` generated by `f : ℝ → ℝ`. -/
noncomputable def spectralFun (f : ℝ → ℝ) (X : SymmFrobenius n) : SymmFrobenius n :=
  let h := exists_conjOrth_eq_diagSymm X
  conjOrth (Classical.choose h) (diagSymm (f ∘ Classical.choose (Classical.choose_spec h)))
/-- Well-definedness of `spectralFun` for any orthogonal diagonalization. -/
theorem spectralFun_conjOrth_diag (f : ℝ → ℝ) (Q : orthogonalGroup n ℝ) (d : n → ℝ) :
    spectralFun f (conjOrth Q (diagSymm d)) = conjOrth Q (diagSymm (f ∘ d)) := by
  unfold spectralFun; dsimp only
  set h := exists_conjOrth_eq_diagSymm (conjOrth Q (diagSymm d))
  set Q₁ := Classical.choose h; set d₁ := Classical.choose (Classical.choose_spec h)
  let W : orthogonalGroup n ℝ := Q₁⁻¹ * Q
  have hfcomm : Matrix.diagonal (f ∘ d₁) * W.1 = W.1 * Matrix.diagonal (f ∘ d) := by
    ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply]
    by_cases hij : d₁ i = d j
    · rw [hij, mul_comm]
    · rw [orth_comm_diag_zero (Classical.choose_spec (Classical.choose_spec h)).symm hij,
        mul_zero, zero_mul]
  rw [show diagSymm (f ∘ d₁) = conjOrth W (diagSymm (f ∘ d)) from
      SymmFrobenius.toMatrix_injective <| by
        simp only [toMatrix_diagSymm, conjOrth_toMatrix]
        rw [← Matrix.mul_one (Matrix.diagonal _), ← orth_mul_transpose W,
          ← Matrix.mul_assoc, hfcomm], ← conjOrth_mul, mul_inv_cancel_left]
/-- Orthogonal equivariance of `spectralFun`. -/
theorem spectralFun_conjOrth (f : ℝ → ℝ) (Q : orthogonalGroup n ℝ)
    (X : SymmFrobenius n) : spectralFun f (conjOrth Q X) = conjOrth Q (spectralFun f X) := by
  obtain ⟨U, d, rfl⟩ := exists_conjOrth_eq_diagSymm X
  rw [← conjOrth_mul, spectralFun_conjOrth_diag, spectralFun_conjOrth_diag, conjOrth_mul]
/-- Value of `spectralFun f` on a diagonal symmetric matrix. -/
@[simp] theorem spectralFun_diag (f : ℝ → ℝ) (d : n → ℝ) :
    spectralFun f (diagSymm d) = diagSymm (f ∘ d) := by simpa using spectralFun_conjOrth_diag f 1 d
/-- `spectralFun id` is the identity map. -/
@[simp] theorem spectralFun_id (X : SymmFrobenius n) : spectralFun id X = X := by
  obtain ⟨U, d, rfl⟩ := exists_conjOrth_eq_diagSymm X; rw [spectralFun_conjOrth_diag]; rfl
/-- Exact squared Frobenius distance between two orthogonally diagonalized symmetric matrices. -/
theorem norm_sq_conjOrth_diagSymm_sub (U V : orthogonalGroup n ℝ) (lam mu : n → ℝ) :
    ‖conjOrth U (diagSymm lam) - conjOrth V (diagSymm mu)‖ ^ 2 =
      ∑ i : n, ∑ j : n, (lam i - mu j) ^ 2 * ((U⁻¹ * V).1 i j) ^ 2 := by
  let W : orthogonalGroup n ℝ := U⁻¹ * V
  let D := Matrix.diagonal lam * W.1 - W.1 * Matrix.diagonal mu
  have hM : (diagSymm lam - conjOrth W (diagSymm mu)).toMatrix = D * W.1ᵀ := by
    simp only [map_sub, toMatrix_diagSymm, conjOrth_toMatrix, D, Matrix.sub_mul, Matrix.mul_assoc,
      orth_mul_transpose, Matrix.mul_one]
  rw [show ‖conjOrth U (diagSymm lam) - conjOrth V (diagSymm mu)‖ =
      ‖diagSymm lam - conjOrth W (diagSymm mu)‖ by
      rw [← norm_conjOrth U⁻¹, conjOrth_sub, conjOrth_inv_conjOrth, ← conjOrth_mul],
    SymmFrobenius.norm_sq_eq_trace_sq, hM, show (D * W.1ᵀ * (D * W.1ᵀ)).trace =
      (Dᵀ * D).trace by
      have hsym : (D * W.1ᵀ)ᵀ = D * W.1ᵀ := by rw [← hM, SymmFrobenius.transpose_toMatrix]
      calc (D * W.1ᵀ * (D * W.1ᵀ)).trace = ((D * W.1ᵀ)ᵀ * (D * W.1ᵀ)).trace := by rw [hsym]
        _ = (W.1 * Dᵀ * D * W.1ᵀ).trace := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = (W.1ᵀ * W.1 * (Dᵀ * D)).trace := by rw [Matrix.trace_mul_cycle]; simp [Matrix.mul_assoc]
        _ = (Dᵀ * D).trace := by rw [orth_transpose_mul, Matrix.one_mul]]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show D i j = (lam i - mu j) * W.1 i j by
    simp only [D, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring]; ring
/-- Frobenius Lipschitzness of `spectralFun f` on matrices whose eigenvalues lie in `s`. -/
theorem norm_spectralFun_sub_le {f : ℝ → ℝ} {s : Set ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ L * |x - y|)
    {U V : orthogonalGroup n ℝ} {lam mu : n → ℝ}
    (hlam : ∀ i, lam i ∈ s) (hmu : ∀ j, mu j ∈ s) :
    ‖spectralFun f (conjOrth U (diagSymm lam)) - spectralFun f (conjOrth V (diagSymm mu))‖ ≤
      L * ‖conjOrth U (diagSymm lam) - conjOrth V (diagSymm mu)‖ := by
  rw [spectralFun_conjOrth_diag, spectralFun_conjOrth_diag]
  refine le_of_sq_le_sq ?_ (mul_nonneg hL (norm_nonneg _))
  rw [mul_pow, norm_sq_conjOrth_diagSymm_sub, norm_sq_conjOrth_diagSymm_sub, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  have h2 : (f (lam i) - f (mu j)) ^ 2 ≤ L ^ 2 * (lam i - mu j) ^ 2 := by
    simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf _ (hlam i) _ (hmu j)) 2
  dsimp only [Function.comp_apply]; nlinarith [sq_nonneg ((U⁻¹ * V).1 i j)]
/-- Weyl / Hoffman–Wielandt eigenvalue proximity near `diagSymm d`. -/
theorem exists_abs_sub_le_norm (d : n → ℝ) (V : orthogonalGroup n ℝ) (mu : n → ℝ) (j : n) :
    ∃ i : n, |mu j - d i| ≤ ‖conjOrth V (diagSymm mu) - diagSymm d‖ := by
  by_contra! h
  have hcol : ∑ i : n, (V.1 i j) ^ 2 = 1 := by
    simpa [Matrix.mul_apply, sq] using congrFun (congrFun (orth_transpose_mul V) j) j
  have ⟨i₀, hi₀⟩ : ∃ i₀ : n, 0 < (V.1 i₀ j) ^ 2 := by
    by_contra! hall
    linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) ↦ le_antisymm (hall i) (sq_nonneg _)]
  have hsq : ∀ i, ‖conjOrth V (diagSymm mu) - diagSymm d‖ ^ 2 < (d i - mu j) ^ 2 := fun i ↦ by
    simpa [sq_abs, show (mu j - d i) ^ 2 = (d i - mu j) ^ 2 by ring] using
      pow_lt_pow_left₀ (h i) (norm_nonneg _) two_ne_zero
  have hlt : ‖conjOrth V (diagSymm mu) - diagSymm d‖ ^ 2 <
      ∑ i : n, (d i - mu j) ^ 2 * (V.1 i j) ^ 2 := by
    rw [show ‖conjOrth V (diagSymm mu) - diagSymm d‖ ^ 2 =
        ∑ i : n, ‖conjOrth V (diagSymm mu) - diagSymm d‖ ^ 2 * (V.1 i j) ^ 2 by
      rw [← Finset.mul_sum, hcol, mul_one]]
    exact Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (hsq i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_right (hsq i₀) hi₀⟩
  have hle : ∑ i : n, (d i - mu j) ^ 2 * (V.1 i j) ^ 2 ≤
      ‖conjOrth V (diagSymm mu) - diagSymm d‖ ^ 2 := by
    rw [← norm_sub_rev (diagSymm d), ← conjOrth_one (diagSymm d), norm_sq_conjOrth_diagSymm_sub]
    simp only [inv_one, one_mul]; rw [Finset.sum_comm]
    exact Finset.single_le_sum (f := fun k ↦ ∑ i : n, (d i - mu k) ^ 2 * (V.1 i k) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ j)
  linarith

/-- Second-order perturbation stability of `spectralFun f` near `diagSymm d`. -/
theorem tendsto_spectralFun_sub_div_sq {f : ℝ → ℝ} {d : n → ℝ}
    (hf : ∀ i : n, IsSecondDirDiffAt f (d i))
    {X Y : ℝ → SymmFrobenius n} {C : ℝ} (hC : 0 ≤ C)
    (hX : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖X t - diagSymm d‖ ≤ C * t)
    (hY : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖Y t - diagSymm d‖ ≤ C * t)
    (hXY : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ • (X t - Y t)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ ((2⁻¹ : ℝ) * t ^ 2)⁻¹ • (spectralFun f (X t) - spectralFun f (Y t)))
      (𝓝[>] 0) (𝓝 0) := by
  suffices hbase : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ • (spectralFun f (X t) - spectralFun f (Y t)))
      (𝓝[>] 0) (𝓝 0) by simpa [smul_smul, mul_inv, mul_comm] using hbase.const_smul (2 : ℝ)
  by_cases hne : IsEmpty n
  · exact tendsto_const_nhds.congr fun t ↦ by
      rw [show spectralFun f (X t) - spectralFun f (Y t) = 0 from Subsingleton.elim _ _, smul_zero]
  rw [not_isEmpty_iff] at hne
  have hne_fin : (Finset.univ : Finset n).Nonempty := Finset.univ_nonempty
  obtain ⟨δ₀, hδ₀, hsep⟩ := exists_sep_radius d
  choose Li hLi0 hLi using fun i ↦ hasLocalModulus_of_isSecondDirDiffAt (hf i)
  choose δb hδb_pos hδb using fun i ↦ hLi i 1 zero_lt_one
  let δ_bd := min δ₀ (Finset.univ.inf' hne_fin δb)
  have hδ_bd : 0 < δ_bd := lt_min hδ₀ ((Finset.lt_inf'_iff hne_fin).mpr fun i _ ↦ hδb_pos i)
  let M : ℝ := ∑ i : n, (|f (d i)| + Li i * δ_bd + δ_bd ^ 2)
  let L_all : ℝ := max (∑ i : n, Li i) (M / δ_bd)
  have hL_all0 : 0 ≤ L_all := le_max_of_le_left (Finset.sum_nonneg fun k _ ↦ hLi0 k)
  have hval_bd : ∀ i x, |x - d i| ≤ δ_bd → |f x| ≤ M := fun i x hx ↦ by
    have hs := hδb i (x - d i) 0
      (hx.trans ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))))
      (by simpa using (hδb_pos i).le)
    rw [add_sub_cancel, add_zero, sub_zero, one_mul, zero_pow two_ne_zero, add_zero] at hs
    have hsq : (x - d i) ^ 2 ≤ δ_bd ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
    exact (by linarith [abs_sub_abs_le_abs_sub (f x) (f (d i)),
      mul_le_mul_of_nonneg_left hx (hLi0 i)] : |f x| ≤ |f (d i)| + Li i * δ_bd + δ_bd ^ 2).trans
      (Finset.single_le_sum (f := fun k ↦ |f (d k)| + Li k * δ_bd + δ_bd ^ 2)
        (fun k _ ↦ by have := hLi0 k; positivity) (Finset.mem_univ i))
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
  let Mcard : ℝ := √(Fintype.card n : ℝ) + 1; have hMcard : 0 < Mcard := by positivity
  let η : ℝ := ε / (6 * Mcard * (C + 1) ^ 2); have hη : 0 < η := by positivity
  choose δi hδi_pos hδi using fun i ↦ hLi i η hη
  let δ1 := min δ_bd (Finset.univ.inf' hne_fin δi)
  have hδ1 : 0 < δ1 := lt_min hδ_bd ((Finset.lt_inf'_iff hne_fin).mpr fun i _ ↦ hδi_pos i)
  have hXY_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, (2 * L_all) * ‖(t ^ 2)⁻¹ • (X t - Y t)‖ < ε / 2 :=
    (by simpa using hXY.norm.const_mul (2 * L_all) :
      Tendsto (fun t ↦ (2 * L_all) * ‖(t ^ 2)⁻¹ • (X t - Y t)‖) (𝓝[>] 0) (𝓝 0)).eventually
      (gt_mem_nhds (by positivity))
  have ht_lim : Tendsto (fun t : ℝ ↦ (C + 1) * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (C + 1)).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hX, hY, hXY_ev,
    (ht_lim.eventually (gt_mem_nhds hδ1)).mono fun _ h ↦ h.le] with t (ht : 0 < t) hXt hYt hXYt hts
  have ht2 : 0 < t ^ 2 := pow_pos ht 2; have hCt : C * t ≤ δ1 := by nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos ht2]
  obtain ⟨U, lam, hU⟩ := exists_conjOrth_eq_diagSymm (X t)
  obtain ⟨V, mu, hV⟩ := exists_conjOrth_eq_diagSymm (Y t)
  have hpair : ∀ a b : n, (f (lam a) - f (mu b)) ^ 2 ≤
      2 * L_all ^ 2 * (lam a - mu b) ^ 2 + 8 * η ^ 2 * (C * t) ^ 4 := fun a b ↦ by
    obtain ⟨i, hi⟩ := exists_abs_sub_le_norm d U lam a; rw [← hU] at hi
    obtain ⟨j, hj⟩ := exists_abs_sub_le_norm d V mu b; rw [← hV] at hj
    have hi1 : |lam a - d i| ≤ C * t := hi.trans hXt
    have hj1 : |mu b - d j| ≤ C * t := hj.trans hYt
    have hlin : |f (lam a) - f (mu b)| ≤ L_all * |lam a - mu b| + 2 * η * (C * t) ^ 2 := by
      by_cases hij : d i = d j
      · rw [hij] at hi1
        have hδj := hCt.trans ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j)))
        have hs := hδi j (lam a - d j) (mu b - d j) (hi1.trans hδj) (hj1.trans hδj)
        rw [add_sub_cancel, add_sub_cancel, show (lam a - d j) - (mu b - d j) = lam a - mu b by
          ring] at hs
        have hLi_le : Li j ≤ L_all :=
          (Finset.single_le_sum (fun k _ ↦ hLi0 k) (Finset.mem_univ j)).trans (le_max_left _ _)
        nlinarith [mul_le_mul_of_nonneg_right hLi_le (abs_nonneg (lam a - mu b)),
          show (lam a - d j) ^ 2 ≤ (C * t) ^ 2 by
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi1 2,
          show (mu b - d j) ^ 2 ≤ (C * t) ^ 2 by
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hj1 2]
      · have hdiff : 2 * δ_bd ≤ |lam a - mu b| := by
          have h1 := abs_add_le ((mu b - d j) - (lam a - d i)) (lam a - mu b)
          rw [show (mu b - d j) - (lam a - d i) + (lam a - mu b) = d i - d j by ring] at h1
          linarith [abs_sub (mu b - d j) (lam a - d i), hsep i j hij,
            min_le_left δ₀ (Finset.univ.inf' hne_fin δb), hCt.trans (min_le_left _ _)]
        have hMle : |f (lam a) - f (mu b)| ≤ L_all * |lam a - mu b| := calc
          |f (lam a) - f (mu b)| ≤ M + M := (abs_sub _ _).trans
            (add_le_add (hval_bd i _ (hi1.trans (hCt.trans (min_le_left _ _))))
              (hval_bd j _ (hj1.trans (hCt.trans (min_le_left _ _)))))
          _ = (M / δ_bd) * (2 * δ_bd) := by field_simp [hδ_bd.ne']; ring
          _ ≤ L_all * |lam a - mu b| := (mul_le_mul_of_nonneg_left hdiff (div_nonneg
              (Finset.sum_nonneg fun k _ ↦ by have := hLi0 k; positivity) hδ_bd.le)).trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
        nlinarith [show 0 ≤ 2 * η * (C * t) ^ 2 by positivity]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hlin 2; rw [sq_abs] at hsq
    nlinarith [sq_nonneg (L_all * |lam a - mu b| - 2 * η * (C * t) ^ 2), sq_abs (lam a - mu b)]
  let W := U⁻¹ * V
  have hle : ‖spectralFun f (X t) - spectralFun f (Y t)‖ ≤
      2 * L_all * ‖X t - Y t‖ + 3 * √(Fintype.card n : ℝ) * η * (C * t) ^ 2 := by
    have hWsum : ∑ a : n, ∑ b : n, (W.1 a b) ^ 2 = (Fintype.card n : ℝ) := by
      simp [show ∀ a : n, ∑ b : n, (W.1 a b) ^ 2 = 1 from fun a ↦ by
        simpa [Matrix.mul_apply, sq] using congrFun (congrFun (orth_mul_transpose W) a) a]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hU, hV, spectralFun_conjOrth_diag, spectralFun_conjOrth_diag,
      norm_sq_conjOrth_diagSymm_sub, ← hU, ← hV]
    calc ∑ a : n, ∑ b : n, ((f ∘ lam) a - (f ∘ mu) b) ^ 2 * (W.1 a b) ^ 2
        ≤ ∑ a : n, ∑ b : n, (2 * L_all ^ 2 * (lam a - mu b) ^ 2 * (W.1 a b) ^ 2 +
            8 * η ^ 2 * (C * t) ^ 4 * (W.1 a b) ^ 2) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
            dsimp only [Function.comp_apply]; nlinarith [hpair a b, sq_nonneg (W.1 a b)]
      _ = 2 * L_all ^ 2 * ‖X t - Y t‖ ^ 2 + 8 * (Fintype.card n : ℝ) * η ^ 2 * (C * t) ^ 4 := by
          rw [hU, hV, norm_sq_conjOrth_diagSymm_sub]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc, hWsum]; ring
      _ ≤ (2 * L_all * ‖X t - Y t‖ + 3 * √(Fintype.card n : ℝ) * η * (C * t) ^ 2) ^ 2 := by
          have hsqc : √(Fintype.card n : ℝ) ^ 2 = (Fintype.card n : ℝ) :=
            Real.sq_sqrt (Nat.cast_nonneg _)
          have hexp : (2 * L_all * ‖X t - Y t‖ + 3 * √(Fintype.card n : ℝ) * η * (C * t) ^ 2) ^ 2 =
              4 * L_all ^ 2 * ‖X t - Y t‖ ^ 2 + 9 * (Fintype.card n : ℝ) * η ^ 2 * (C * t) ^ 4 +
              12 * (L_all * ‖X t - Y t‖ * (√(Fintype.card n : ℝ) * η * (C * t) ^ 2)) := by
            calc (2 * L_all * ‖X t - Y t‖ + 3 * √(Fintype.card n : ℝ) * η * (C * t) ^ 2) ^ 2
                = 4 * L_all ^ 2 * ‖X t - Y t‖ ^ 2 +
                    9 * √(Fintype.card n : ℝ) ^ 2 * η ^ 2 * (C * t) ^ 4 +
                    12 * (L_all * ‖X t - Y t‖ * (√(Fintype.card n : ℝ) * η * (C * t) ^ 2)) := by
                  ring
              _ = 4 * L_all ^ 2 * ‖X t - Y t‖ ^ 2 + 9 * (Fintype.card n : ℝ) * η ^ 2 * (C * t) ^ 4 +
                    12 * (L_all * ‖X t - Y t‖ * (√(Fintype.card n : ℝ) * η * (C * t) ^ 2)) := by
                  rw [hsqc]
          rw [hexp]
          have h1 : 0 ≤ L_all ^ 2 * ‖X t - Y t‖ ^ 2 := by positivity
          have h2 : 0 ≤ (Fintype.card n : ℝ) * η ^ 2 * (C * t) ^ 4 := by positivity
          have h3 : 0 ≤ L_all * ‖X t - Y t‖ * (√(Fintype.card n : ℝ) * η * (C * t) ^ 2) := by
            positivity
          linarith
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht2] at hXYt
  have hrem : (t ^ 2)⁻¹ * (3 * √(Fintype.card n : ℝ) * η * (C * t) ^ 2) ≤ ε / 2 := by
    rw [mul_pow, show (t ^ 2)⁻¹ * (3 * √(Fintype.card n : ℝ) * η * (C ^ 2 * t ^ 2)) =
        3 * (√(Fintype.card n : ℝ) * C ^ 2) * η by field_simp [ht2.ne']]
    have h1 := mul_le_mul (show √(Fintype.card n : ℝ) ≤ Mcard by dsimp [Mcard]; linarith)
      (pow_le_pow_left₀ hC (show C ≤ C + 1 by linarith) 2) (sq_nonneg C) hMcard.le
    have h2 : 3 * (Mcard * (C + 1) ^ 2) * η = ε / 2 := by
      have hC1 : (C + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
      dsimp [η]; field_simp [hMcard.ne', hC1]; ring
    nlinarith [hη.le]
  linarith [mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ht2.le)]

end SpectralFunctions

end Papers.arxiv_2602_20103
