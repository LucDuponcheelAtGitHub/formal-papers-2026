module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangyuan Lin, Noah Krever, Jakub Černý,
   Lily Xu, "Not All Mislabels Are Equal: Efficient Task-Aware Auditing with Confidence
   Sequences", arXiv:2610.33262 (v1), https://arxiv.org/abs/2610.33262. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33262.EntropyUpperLower
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp

import Mathlib.Analysis.Convex.Deriv

/-!
# Convex Profile, Supporting-Plane Bound, and Stake Mixtures for Lower Entropy Auditing

This module formalizes the convex optimization certificate and stake-scale mixture closure for the
lower-end entropy e-process from `arXiv:2610.33262v2`:

- **Convexity of `F_t(p; h)` (`ent:prop:profile`)**: `lowerStepFactor`, `convexOn_lowerLogProfile`,
  proving convexity of the lower log wealth profile over the standard probability simplex `Δ^{L-1}`
  for all `h ≤ hmax` under `SatisfiesLowerCap`.
- **Supporting-plane lower bound (`ent:eq:plane`, `ent:prop:profile`)**: `lowerLogProfileGrad`,
  `supportingPlaneLowerBound`, `supportingPlaneLowerBound_le`,
  `supportingPlaneLowerBound_eq_time`, and `supportingPlaneRuleOut_valid` (preserving
  `ent:thm:lower` when `ruleOut` checks `log (1 / α_-) ≤ F̲_t(h)`).
- **Stake scale mixtures (`ent:app:profile`)**: `mixtureLowerEntropyEProcess`,
  `mixtureLowerLogProfile`, `mixtureLowerLogProfile_eq_logSumExp`,
  `convexOn_mixtureLowerLogProfile`, `mixtureLowerLogProfile_antitoneOn`, and
  `mixtureLowerEntropyBound_valid` using `Finset.logSumExp` and `Finset.convexOn_univ_logSumExp`.

## Main declarations

- `Papers.arxiv_2610_33262.lowerStepFactor`,
  `Papers.arxiv_2610_33262.convexOn_lowerLogProfile`
- `Papers.arxiv_2610_33262.lowerLogProfileGrad`,
  `Papers.arxiv_2610_33262.supportingPlaneLowerBound`,
  `Papers.arxiv_2610_33262.supportingPlaneLowerBound_le`,
  `Papers.arxiv_2610_33262.supportingPlaneRuleOut`,
  `Papers.arxiv_2610_33262.supportingPlaneRuleOut_valid`
- `Papers.arxiv_2610_33262.mixtureLowerEntropyEProcess`,
  `Papers.arxiv_2610_33262.mixtureLowerLogProfile`,
  `Papers.arxiv_2610_33262.convexOn_mixtureLowerLogProfile`,
  `Papers.arxiv_2610_33262.mixtureLowerEntropyBound_valid`

## Source correspondence

- `appendices/confidence_sequences_appendices.tex`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2610_33262

/-! ### Convexity and supporting-plane helpers -/

section Helpers

private lemma card_I_pos {I L G : Type*} [Fintype I] [Fintype L] [Fintype G]
    (pop : LabeledPopulation I L G) : (0 : ℝ) < Fintype.card I := by
  rw [← popSize_def pop]; exact Nat.cast_pos.mpr (popSize_pos pop)

private lemma convexOn_Icc_add_deriv_le {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ)
    {d : ℝ} (hderiv : HasDerivWithinAt φ d (Set.Icc 0 1) 0) : φ 0 + d ≤ φ 1 := by
  have hslope : ∀ t ∈ Set.Icc (0 : ℝ) 1 \ {0}, slope φ 0 t ≤ φ 1 - φ 0 := fun t ht ↦ by
    have ht0 : 0 < t := lt_of_le_of_ne ht.1.1 (Ne.symm ht.2)
    have hc := hφ.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1) ⟨zero_le_one, le_rfl⟩
      (sub_nonneg.mpr ht.1.2) ht0.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hc
    rw [slope_def_field, sub_zero, div_le_iff₀ ht0]; linarith
  have hne : (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] (0 : ℝ)).NeBot := by
    rw [show Set.Icc (0 : ℝ) 1 \ {0} = Set.Iic 1 ∩ Set.Ioi 0 by
        ext x; simp [Set.mem_Ioi, lt_iff_le_and_ne, ne_comm]; tauto,
      nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one))]
    exact nhdsWithin_Ioi_neBot le_rfl
  linarith [le_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.mp hderiv)
    (eventually_mem_nhdsWithin.mono hslope)]

private lemma hasDerivAt_log_inv_smoothedCandProp {L : Type*} [Fintype L] [Nonempty L] {N : ℝ}
    (hN : 0 < N) (p₀ y : L → ℝ) {u : ℝ} (s : L)
    (hpos : 0 < N * (p₀ s + u * y s) + 1) :
    HasDerivAt
      (fun x : ℝ ↦ Real.log (1 / smoothedCandProp N (fun t ↦ p₀ t + x * y t) s))
      (-(N / (N * (p₀ s + u * y s) + 1)) * y s) u := by
  have hL : (0 : ℝ) < Fintype.card L := Nat.cast_pos.mpr Fintype.card_pos
  have hden : 0 < N + (Fintype.card L : ℝ) := add_pos hN hL
  have hlin : HasDerivAt (fun x : ℝ ↦ N * (p₀ s + x * y s) + 1) (N * y s) u := by
    have h1 : HasDerivAt (fun x : ℝ ↦ p₀ s + x * y s) (y s) u := by
      simpa only [zero_add, one_mul] using
        (hasDerivAt_const u (p₀ s)).fun_add ((hasDerivAt_id' u).mul_const (y s))
    simpa only [mul_assoc] using (h1.const_mul N).add_const (1 : ℝ)
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (N + (Fintype.card L : ℝ)) -
      Real.log (N * (p₀ s + x * y s) + 1)) (-(N * y s / (N * (p₀ s + u * y s) + 1))) u := by
    simpa only [zero_sub] using
      (hasDerivAt_const u (Real.log (N + (Fintype.card L : ℝ)))).fun_sub (hlin.log hpos.ne')
  have hev : (fun x : ℝ ↦ Real.log (1 / smoothedCandProp N (fun t ↦ p₀ t + x * y t) s)) =ᶠ[𝓝 u]
      fun x : ℝ ↦ Real.log (N + (Fintype.card L : ℝ)) - Real.log (N * (p₀ s + x * y s) + 1) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ N * (p₀ s + x * y s) + 1) u := hlin.continuousAt
    filter_upwards [hcont.preimage_mem_nhds (Ioi_mem_nhds hpos)] with x hx
    have hx_pos : 0 < N * (p₀ s + x * y s) + 1 := hx
    rw [smoothedCandProp_def, one_div_div, Real.log_div hden.ne' hx_pos.ne']
  have hderiv_eq : -(N * y s / (N * (p₀ s + u * y s) + 1)) =
      -(N / (N * (p₀ s + u * y s) + 1)) * y s := by ring
  exact hderiv_eq ▸ hlog.congr_of_eventuallyEq hev

private lemma hasDerivAt_inv_weight {N : ℝ} (p₀ y : ℝ) {u : ℝ} (hpos : 0 < N * (p₀ + u * y) + 1) :
    HasDerivAt (fun x : ℝ ↦ N / (N * (p₀ + x * y) + 1))
      (-((N / (N * (p₀ + u * y) + 1)) ^ 2 * y)) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ p₀ + x * y) y u := by
    simpa only [zero_add, one_mul] using
      (hasDerivAt_const u p₀).fun_add ((hasDerivAt_id' u).mul_const y)
  have hlin : HasDerivAt (fun x : ℝ ↦ N * (p₀ + x * y) + 1) (N * y) u := by
    simpa only [mul_assoc] using (h1.const_mul N).add_const (1 : ℝ)
  have hinv := (hlin.inv hpos.ne').const_mul N
  have hfn : (fun x : ℝ ↦ N * (fun z ↦ N * (p₀ + z * y) + 1)⁻¹ x) =
      fun x : ℝ ↦ N / (N * (p₀ + x * y) + 1) := by
    ext x; exact (div_eq_mul_inv _ _).symm
  rw [hfn] at hinv
  have hval : N * (-(N * y) / (N * (p₀ + u * y) + 1) ^ 2) =
      -((N / (N * (p₀ + u * y) + 1)) ^ 2 * y) := by
    field_simp [hpos.ne']
  exact hval ▸ hinv

private lemma line_mem_stdSimplex {L : Type*} [Finite L] {p₀ p₁ : L → ℝ}
    (hp₀ : p₀ ∈ Set.range fun t : Convexity.StdSimplex ℝ L ↦ ⇑t.weights)
    (hp₁ : p₁ ∈ Set.range fun t : Convexity.StdSimplex ℝ L ↦ ⇑t.weights)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (fun s ↦ p₀ s + u * (p₁ s - p₀ s)) ∈
      Set.range fun t : Convexity.StdSimplex ℝ L ↦ ⇑t.weights := by
  let _ := Fintype.ofFinite L
  have hq0 := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff (R := ℝ) (X := L)).mp hp₀
  have hq1 := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff (R := ℝ) (X := L)).mp hp₁
  rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
  refine ⟨fun s ↦ ?_, ?_⟩
  · have : p₀ s + u * (p₁ s - p₀ s) = (1 - u) * p₀ s + u * p₁ s := by ring
    rw [this]; exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) (hq0.1 s))
      (mul_nonneg hu.1 (hq1.1 s))
  · calc ∑ s : L, (p₀ s + u * (p₁ s - p₀ s))
        = (1 - u) * ∑ s : L, p₀ s + u * ∑ s : L, p₁ s := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ = 1 := by rw [hq0.2, hq1.2]; ring

end Helpers

/-! ### Convexity of the lower log wealth profile (`ent:prop:profile`) -/

section ConvexProfile

variable {I L G : Type*} [Fintype I] [Fintype L] [Fintype G] [DecidableEq I] [DecidableEq G]

/-- Single-step lower betting factor `1 + λ^L (Z(p) - h - c)` (`ent:app:lower`). -/
noncomputable def lowerStepFactor (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (muHat pi : G → ℝ) (lam h : ℝ) (j : I) (p : L → ℝ) : ℝ :=
  1 + lam * (lowerEntropyObsAt pop v A p muHat pi j - h -
    Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ)))

lemma lowerStepFactor_def (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (muHat pi : G → ℝ) (lam h : ℝ) (j : I) (p : L → ℝ) :
    lowerStepFactor pop v A muHat pi lam h j p =
      1 + lam * (lowerEntropyObsAt pop v A p muHat pi j - h -
        Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ))) := by rfl

/-- Gradient coordinate `∂_s F_t(p; h)` of the lower log wealth profile (`ent:eq:plane`):
`∂_s F_t(p; h) = - ∑_{i < t} (λ^L_i χ_{i, s} υ_s(p)) / (1 + λ^L_i (Z_i(p) - h - c))`. -/
noncomputable def lowerStepGrad [DecidableEq L] (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) (muHat pi : G → ℝ) (lam h : ℝ) (s : L) (j : I) (p : L → ℝ) : ℝ :=
  -(lam * lowerObsWeight pop v A pi j s *
      ((Fintype.card I : ℝ) / ((Fintype.card I : ℝ) * p s + 1))) /
    lowerStepFactor pop v A muHat pi lam h j p

lemma lowerStepGrad_def [DecidableEq L] (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (muHat pi : G → ℝ) (lam h : ℝ) (s : L) (j : I) (p : L → ℝ) :
    lowerStepGrad pop v A muHat pi lam h s j p =
      -(lam * lowerObsWeight pop v A pi j s *
          ((Fintype.card I : ℝ) / ((Fintype.card I : ℝ) * p s + 1))) /
        lowerStepFactor pop v A muHat pi lam h j p := by rfl

lemma lowerStepGrad_nonpos [DecidableEq L] (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) {muHat pi : G → ℝ} {lam h : ℝ} (hlam : 0 ≤ lam)
    (s : L) (j : I) (hpi : 0 ≤ pi (pop.stratum j)) {p : L → ℝ} (hp₀ : 0 ≤ p s)
    (hfac : 0 < lowerStepFactor pop v A muHat pi lam h j p) :
    lowerStepGrad pop v A muHat pi lam h s j p ≤ 0 := by
  rw [lowerStepGrad_def]
  have hwt := lowerObsWeight_nonneg pop v A j hpi s
  have hden : 0 < (Fintype.card I : ℝ) * p s + 1 := by positivity
  have hu : 0 ≤ (Fintype.card I : ℝ) / ((Fintype.card I : ℝ) * p s + 1) := by positivity
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (mul_nonneg hlam hwt) hu))
    hfac.le

/-- Full gradient vector `∇ F_t(p; h)` of the lower log wealth profile (`ent:eq:plane`). -/
noncomputable def lowerLogProfileGrad [DecidableEq L] {Ω : Type*} (pop : LabeledPopulation I L G)
    (v : I → L) (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I) (pi muHat : ℕ → Ω → G → ℝ)
    (lamL : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) (h : ℝ) (p : L → ℝ) (s : L) : ℝ :=
  ∑ i ∈ Finset.range t,
    lowerStepGrad pop v (audited i ω) (muHat i ω) (pi i ω) (lamL i ω) h s (rec i ω) p

lemma lowerLogProfileGrad_def [DecidableEq L] {Ω : Type*} (pop : LabeledPopulation I L G)
    (v : I → L) (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I) (pi muHat : ℕ → Ω → G → ℝ)
    (lamL : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) (h : ℝ) (p : L → ℝ) (s : L) :
    lowerLogProfileGrad pop v audited rec pi muHat lamL t ω h p s =
      ∑ i ∈ Finset.range t,
        lowerStepGrad pop v (audited i ω) (muHat i ω) (pi i ω) (lamL i ω) h s (rec i ω) p := by
  rfl

lemma lowerLogProfileGrad_nonpos [DecidableEq L] {Ω : Type*} (pop : LabeledPopulation I L G)
    (v : I → L) (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I) (pi muHat : ℕ → Ω → G → ℝ)
    (lamL : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) (h : ℝ) {p : L → ℝ} (hp₀ : ∀ s, 0 ≤ p s)
    (hlam : ∀ i < t, 0 ≤ lamL i ω) (hpi : ∀ i < t, 0 ≤ pi i ω (pop.stratum (rec i ω)))
    (hfac : ∀ i < t, 0 < lowerStepFactor pop v (audited i ω) (muHat i ω) (pi i ω) (lamL i ω) h
      (rec i ω) p) (s : L) :
    lowerLogProfileGrad pop v audited rec pi muHat lamL t ω h p s ≤ 0 :=
  Finset.sum_nonpos fun i hi ↦
    have hi' := Finset.mem_range.mp hi
    lowerStepGrad_nonpos pop v (audited i ω) (hlam i hi') s (rec i ω) (hpi i hi')
      (hp₀ s) (hfac i hi')

private lemma hasDerivAt_lowerStepFactor [DecidableEq L] (pop : LabeledPopulation I L G)
    (v : I → L) (A : Finset I) (muHat pi : G → ℝ) (lam h : ℝ) (j : I) (p₀ p₁ : L → ℝ) {u : ℝ}
    (hu : ∀ s : L, 0 < (Fintype.card I : ℝ) * (p₀ s + u * (p₁ s - p₀ s)) + 1) :
    HasDerivAt
      (fun x : ℝ ↦ lowerStepFactor pop v A muHat pi lam h j (fun s ↦ p₀ s + x * (p₁ s - p₀ s)))
      (-lam * ∑ s : L, lowerObsWeight pop v A pi j s *
        ((Fintype.card I : ℝ) / ((Fintype.card I : ℝ) * (p₀ s + u * (p₁ s - p₀ s)) + 1)) *
        (p₁ s - p₀ s)) u := by
  have : Nonempty L := pop.nonemptyLabels
  have hN := card_I_pos pop
  let c : ℝ := Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ))
  let ϱ : ℝ := lowerObsOffset pop A muHat pi j
  have hfn : (fun x : ℝ ↦ lowerStepFactor pop v A muHat pi lam h j
      (fun s ↦ p₀ s + x * (p₁ s - p₀ s))) =
      fun x : ℝ ↦ 1 + lam * ((∑ s : L, lowerObsWeight pop v A pi j s *
        Real.log (1 / smoothedCandProp (Fintype.card I : ℝ) (fun s ↦ p₀ s + x * (p₁ s - p₀ s)) s))
        + ϱ - h - c) := by
    ext x; rw [lowerStepFactor_def, lowerEntropyObsAt_eq_sum_log]
  rw [hfn]
  have hsum : HasDerivAt
      (fun x : ℝ ↦ ∑ s : L, lowerObsWeight pop v A pi j s *
        Real.log (1 / smoothedCandProp (Fintype.card I : ℝ) (fun s ↦ p₀ s + x * (p₁ s - p₀ s)) s))
      (∑ s : L, lowerObsWeight pop v A pi j s *
        (-((Fintype.card I : ℝ) / ((Fintype.card I : ℝ) * (p₀ s + u * (p₁ s - p₀ s)) + 1)) *
          (p₁ s - p₀ s))) u :=
    HasDerivAt.fun_sum fun s _ ↦
      (hasDerivAt_log_inv_smoothedCandProp hN p₀ (fun t ↦ p₁ t - p₀ t) s (hu s)).const_mul _
  have hinner := ((hsum.add_const ϱ).sub_const h).sub_const c
  have hfull := (hinner.const_mul lam).const_add (1 : ℝ)
  have hval : lam * ∑ s : L, lowerObsWeight pop v A pi j s *
      (-((Fintype.card I : ℝ) / ((Fintype.card I : ℝ) * (p₀ s + u * (p₁ s - p₀ s)) + 1)) *
        (p₁ s - p₀ s)) =
      -lam * ∑ s : L, lowerObsWeight pop v A pi j s *
        ((Fintype.card I : ℝ) / ((Fintype.card I : ℝ) * (p₀ s + u * (p₁ s - p₀ s)) + 1)) *
        (p₁ s - p₀ s) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  exact hval ▸ hfull

private lemma convexOn_Icc_log_lowerStepFactor (pop : LabeledPopulation I L G) (v : I → L)
    {A : Finset I} {n : ℕ} (hcard : A.card ≤ n) {muHat pi : G → ℝ} {lam hmax h : ℝ}
    (hcap : SatisfiesLowerCap pop A n muHat pi lam hmax) (hh : h ≤ hmax) (j : I)
    (hrem : A = Finset.univ ∨ (j ∉ A ∧ 0 < pi (pop.stratum j))) {p₀ p₁ : L → ℝ}
    (hp₀ : p₀ ∈ Set.range fun t : Convexity.StdSimplex ℝ L ↦ ⇑t.weights)
    (hp₁ : p₁ ∈ Set.range fun t : Convexity.StdSimplex ℝ L ↦ ⇑t.weights) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun u : ℝ ↦
      Real.log (lowerStepFactor pop v A muHat pi lam h j (fun s ↦ p₀ s + u * (p₁ s - p₀ s)))) := by
  classical
  have : Nonempty L := pop.nonemptyLabels
  have hN := card_I_pos pop
  let y : L → ℝ := fun s ↦ p₁ s - p₀ s
  let q : ℝ → L → ℝ := fun u s ↦ p₀ s + u * y s
  let g : ℝ → ℝ := fun u ↦ lowerStepFactor pop v A muHat pi lam h j (q u)
  let υ : ℝ → L → ℝ := fun u s ↦ (Fintype.card I : ℝ) / ((Fintype.card I : ℝ) * q u s + 1)
  let g' : ℝ → ℝ := fun u ↦ -lam * ∑ s : L, lowerObsWeight pop v A pi j s * υ u s * y s
  let g'' : ℝ → ℝ := fun u ↦ lam * ∑ s : L, lowerObsWeight pop v A pi j s * (υ u s * y s) ^ 2
  have hden_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s : L, 0 < (Fintype.card I : ℝ) * q u s + 1 :=
    fun u hu s ↦ by
      have hq := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff (R := ℝ) (X := L)).mp
        (line_mem_stdSimplex hp₀ hp₁ hu)
      have := mul_nonneg hN.le (hq.1 s)
      linarith
  have hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u := fun u hu ↦ by
    have hq := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff (R := ℝ) (X := L)).mp
      (line_mem_stdSimplex hp₀ hp₁ hu)
    exact lowerEntropyFactor_pos v hcard hcap hh hq.1 hq.2 j hrem
  have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' u) u := fun u hu ↦
    hasDerivAt_lowerStepFactor pop v A muHat pi lam h j p₀ p₁ (hden_pos u hu)
  have hg'_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' u) u := fun u hu ↦ by
    have hsum : HasDerivAt
        (fun x : ℝ ↦ ∑ s : L, lowerObsWeight pop v A pi j s * υ x s * y s)
        (∑ s : L, lowerObsWeight pop v A pi j s *
          (-((υ u s) ^ 2 * y s)) * y s) u := by
      refine HasDerivAt.fun_sum fun s _ ↦ ?_
      have hυ := hasDerivAt_inv_weight (p₀ s) (y s) (hden_pos u hu s)
      exact ((hυ.const_mul (lowerObsWeight pop v A pi j s)).mul_const (y s))
    have hmul := hsum.const_mul (-lam)
    have hval : -lam * ∑ s : L, lowerObsWeight pop v A pi j s * (-((υ u s) ^ 2 * y s)) * y s =
        g'' u := by
      dsimp only [g'']
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    exact hval ▸ hmul
  let φ : ℝ → ℝ := fun u ↦ Real.log (g u)
  let φ' : ℝ → ℝ := fun u ↦ g' u / g u
  let φ'' : ℝ → ℝ := fun u ↦ (g'' u * g u - (g' u) ^ 2) / (g u) ^ 2
  have hφ_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' u) u := fun u hu ↦
    (hg_deriv u hu).log (hg_pos u hu).ne'
  have hφ'_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' u) u := fun u hu ↦ by
    have hdiv := (hg'_deriv u hu).fun_div (hg_deriv u hu) (hg_pos u hu).ne'
    have hval : (g'' u * g u - g' u * g' u) / g u ^ 2 = φ'' u := by dsimp only [φ'']; ring
    exact hval ▸ hdiv
  have hcont : ContinuousOn φ (Set.Icc 0 1) :=
    fun u hu ↦ (hφ_deriv u hu).continuousAt.continuousWithinAt
  have hdiff1 : DifferentiableOn ℝ φ (interior (Set.Icc 0 1)) :=
    fun u hu ↦ (hφ_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
  have hev_deriv : ∀ u ∈ interior (Set.Icc 0 1), deriv φ =ᶠ[𝓝 u] φ' := fun u hu ↦ by
    have hopen : interior (Set.Icc (0 : ℝ) 1) ∈ 𝓝 u := isOpen_interior.mem_nhds hu
    filter_upwards [hopen] with x hx
    exact (hφ_deriv x (interior_subset hx)).deriv
  have hdiff2 : DifferentiableOn ℝ (deriv φ) (interior (Set.Icc 0 1)) :=
    fun u hu ↦ ((hφ'_deriv u (interior_subset hu)).congr_of_eventuallyEq
      (hev_deriv u hu)).differentiableAt.differentiableWithinAt
  have h2_nn : ∀ u ∈ interior (Set.Icc 0 1), 0 ≤ (deriv^[2] φ) u := fun u hu ↦ by
    have hu_icc : u ∈ Set.Icc (0 : ℝ) 1 := interior_subset hu
    have hd2 : (deriv^[2] φ) u = φ'' u := by
      change deriv (deriv φ) u = φ'' u
      exact ((hφ'_deriv u hu_icc).congr_of_eventuallyEq (hev_deriv u hu)).deriv
    rw [hd2]
    refine div_nonneg ?_ (sq_nonneg _)
    have hq := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff (R := ℝ) (X := L)).mp
      (line_mem_stdSimplex hp₀ hp₁ hu_icc)
    have hJ_nn : 0 ≤ ∑ s : L, lowerObsWeight pop v A pi j s *
        Real.log (1 / smoothedCandProp (Fintype.card I : ℝ) (q u) s) := by
      refine Finset.sum_nonneg fun s _ ↦ mul_nonneg ?_ ?_
      · rcases hrem with rfl | ⟨_, hpi⟩
        · rw [lowerObsWeight_def, remSize_univ]; simpa using div_nonneg (Nat.cast_nonneg _) hN.le
        · exact lowerObsWeight_nonneg pop v A j hpi.le s
      · obtain ⟨hlo, hhi⟩ := smoothedCandProp_bounds hN hq.1 hq.2 s
        exact Real.log_nonneg ((one_le_div (lt_of_lt_of_le (by positivity) hlo)).mpr hhi)
    have hcap_le := lam_mul_sum_lowerObsWeight_le v hcard hcap hh j (hrem.imp id And.left)
    have hg_ge : lam * ∑ s : L, lowerObsWeight pop v A pi j s ≤ g u := by
      dsimp only [g]
      rw [lowerStepFactor_def, lowerEntropyObsAt_eq_sum_log]
      linarith [mul_nonneg hcap.nonneg hJ_nn]
    have hwt_nn : ∀ s : L, 0 ≤ lowerObsWeight pop v A pi j s := fun s ↦ by
      rcases hrem with rfl | ⟨_, hpi⟩
      · rw [lowerObsWeight_def, remSize_univ]; simpa using div_nonneg (Nat.cast_nonneg _) hN.le
      · exact lowerObsWeight_nonneg pop v A j hpi.le s
    have hS_nn : 0 ≤ ∑ s : L, lowerObsWeight pop v A pi j s * (υ u s * y s) ^ 2 :=
      Finset.sum_nonneg fun s _ ↦ mul_nonneg (hwt_nn s) (sq_nonneg _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset L)
      (fun s ↦ Real.sqrt (lowerObsWeight pop v A pi j s))
      (fun s ↦ Real.sqrt (lowerObsWeight pop v A pi j s) * (υ u s * y s))
    have hL_eq : (∑ s : L, Real.sqrt (lowerObsWeight pop v A pi j s) *
        (Real.sqrt (lowerObsWeight pop v A pi j s) * (υ u s * y s))) =
        ∑ s : L, lowerObsWeight pop v A pi j s * υ u s * y s :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (hwt_nn s), mul_assoc]
    have hR1_eq : (∑ s : L, Real.sqrt (lowerObsWeight pop v A pi j s) ^ 2) =
        ∑ s : L, lowerObsWeight pop v A pi j s :=
      Finset.sum_congr rfl fun s _ ↦ Real.sq_sqrt (hwt_nn s)
    have hR2_eq : (∑ s : L, (Real.sqrt (lowerObsWeight pop v A pi j s) * (υ u s * y s)) ^ 2) =
        ∑ s : L, lowerObsWeight pop v A pi j s * (υ u s * y s) ^ 2 :=
      Finset.sum_congr rfl fun s _ ↦ by rw [mul_pow, Real.sq_sqrt (hwt_nn s)]
    rw [hL_eq, hR1_eq, hR2_eq] at hcs
    have h1 : lam ^ 2 * ((∑ s : L, lowerObsWeight pop v A pi j s) *
        (∑ s : L, lowerObsWeight pop v A pi j s * (υ u s * y s) ^ 2)) ≤
        (lam * (∑ s : L, lowerObsWeight pop v A pi j s * (υ u s * y s) ^ 2)) * g u := by
      have := mul_le_mul_of_nonneg_left hg_ge (mul_nonneg hcap.nonneg hS_nn)
      linarith
    have h2 : (g' u) ^ 2 ≤ lam ^ 2 * ((∑ s : L, lowerObsWeight pop v A pi j s) *
        (∑ s : L, lowerObsWeight pop v A pi j s * (υ u s * y s) ^ 2)) := by
      dsimp only [g']
      rw [neg_mul, neg_sq, mul_pow]
      exact mul_le_mul_of_nonneg_left hcs (sq_nonneg lam)
    dsimp only [g'']
    linarith
  exact convexOn_of_deriv2_nonneg (convex_Icc 0 1) hcont hdiff1 hdiff2 h2_nn

theorem convexOn_log_lowerStepFactor (pop : LabeledPopulation I L G) (v : I → L)
    {A : Finset I} {n : ℕ} (hcard : A.card ≤ n) {muHat pi : G → ℝ} {lam hmax h : ℝ}
    (hcap : SatisfiesLowerCap pop A n muHat pi lam hmax) (hh : h ≤ hmax) (j : I)
    (hrem : A = Finset.univ ∨ (j ∉ A ∧ 0 < pi (pop.stratum j))) :
    ConvexOn ℝ (Set.range fun t : Convexity.StdSimplex ℝ L ↦ ⇑t.weights)
      (fun p ↦ Real.log (lowerStepFactor pop v A muHat pi lam h j p)) := by
  refine ⟨Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ L,
    fun p₀ hp₀ p₁ hp₁ a b ha hb hab ↦ ?_⟩
  have hconv := convexOn_Icc_log_lowerStepFactor pop v hcard hcap hh j hrem hp₀ hp₁
  have hc := hconv.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1) ⟨zero_le_one, le_rfl⟩
    ha hb hab
  have hpt : (fun s : L ↦ p₀ s + (a • (0 : ℝ) + b • (1 : ℝ)) * (p₁ s - p₀ s)) =
      a • p₀ + b • p₁ := by
    ext s; simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Pi.add_apply, Pi.smul_apply]
    have : a = 1 - b := by linarith
    rw [this]; ring
  have hp0_eq : (fun s : L ↦ p₀ s + (0 : ℝ) * (p₁ s - p₀ s)) = p₀ := by ext s; simp
  have hp1_eq : (fun s : L ↦ p₀ s + (1 : ℝ) * (p₁ s - p₀ s)) = p₁ := by ext s; simp
  dsimp only at hc
  rw [hpt, hp0_eq, hp1_eq] at hc
  exact hc

/-- **Proposition `ent:prop:profile` (Part 1: Convexity of `F_t(p; h)`)**: under
`SatisfiesLowerCap` with `h ≤ hmax`, `p ↦ lowerLogProfile ... p h t ω` is convex on the standard
probability simplex `Δ^{L-1}`. -/
theorem convexOn_lowerLogProfile {Ω : Type*} (pop : LabeledPopulation I L G) (v : I → L)
    (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I) (pi muHat : ℕ → Ω → G → ℝ)
    (lamL : ℕ → Ω → ℝ) (hmax : ℕ → ℝ) {h : ℝ} (t : ℕ) (ω : Ω)
    (hcard : ∀ i < t, (audited i ω).card ≤ i)
    (hcap : ∀ i < t, SatisfiesLowerCap pop (audited i ω) i (muHat i ω) (pi i ω) (lamL i ω)
      (hmax i))
    (hh : ∀ i < t, h ≤ hmax i)
    (hrem : ∀ i < t, audited i ω = Finset.univ ∨
      (rec i ω ∉ audited i ω ∧ 0 < pi i ω (pop.stratum (rec i ω)))) :
    ConvexOn ℝ (Set.range fun u : Convexity.StdSimplex ℝ L ↦ ⇑u.weights)
      (fun p ↦ lowerLogProfile pop v audited rec pi muHat lamL p h t ω) := by
  refine ⟨Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ L,
    fun p₀ hp₀ p₁ hp₁ a b ha hb hab ↦ ?_⟩
  have hmem (p : L → ℝ) (hp : p ∈ Set.range fun u : Convexity.StdSimplex ℝ L ↦ ⇑u.weights) :=
    (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff (R := ℝ) (X := L)).mp hp
  have hcomb := (Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ L) hp₀ hp₁ ha hb hab
  have hpos_p (p : L → ℝ) (hp : p ∈ Set.range fun u : Convexity.StdSimplex ℝ L ↦ ⇑u.weights) :
      ∀ i < t, lowerStepFactor pop v (audited i ω) (muHat i ω) (pi i ω) (lamL i ω) h
        (rec i ω) p ≠ 0 := fun i hi ↦
    (lowerEntropyFactor_pos v (hcard i hi) (hcap i hi) (hh i hi) (hmem p hp).1 (hmem p hp).2
      (rec i ω) (hrem i hi)).ne'
  dsimp only
  rw [lowerLogProfile_eq_sum_log pop v audited rec pi muHat lamL _ h t ω (hpos_p _ hcomb),
    lowerLogProfile_eq_sum_log pop v audited rec pi muHat lamL _ h t ω (hpos_p _ hp₀),
    lowerLogProfile_eq_sum_log pop v audited rec pi muHat lamL _ h t ω (hpos_p _ hp₁),
    smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  have hc := (convexOn_log_lowerStepFactor pop v (hcard i hi') (hcap i hi') (hh i hi')
    (rec i ω) (hrem i hi')).2 hp₀ hp₁ ha hb hab
  simpa only [smul_eq_mul, lowerStepFactor_def] using hc

private lemma hasDerivAt_lowerLogProfile_line [DecidableEq L] {Ω : Type*}
    (pop : LabeledPopulation I L G) (v : I → L) (audited : ℕ → Ω → Finset I)
    (rec : ℕ → Ω → I) (pi muHat : ℕ → Ω → G → ℝ) (lamL : ℕ → Ω → ℝ) (hmax : ℕ → ℝ)
    {h : ℝ} (t : ℕ) (ω : Ω) (hcard : ∀ i < t, (audited i ω).card ≤ i)
    (hcap : ∀ i < t, SatisfiesLowerCap pop (audited i ω) i (muHat i ω) (pi i ω) (lamL i ω)
      (hmax i))
    (hh : ∀ i < t, h ≤ hmax i)
    (hrem : ∀ i < t, audited i ω = Finset.univ ∨
      (rec i ω ∉ audited i ω ∧ 0 < pi i ω (pop.stratum (rec i ω))))
    {p₀ : L → ℝ} (hp₀ : p₀ ∈ Set.range fun u : Convexity.StdSimplex ℝ L ↦ ⇑u.weights)
    (p₁ : L → ℝ) :
    HasDerivAt (fun x : ℝ ↦ lowerLogProfile pop v audited rec pi muHat lamL
      (fun s ↦ p₀ s + x * (p₁ s - p₀ s)) h t ω)
      (∑ s : L, lowerLogProfileGrad pop v audited rec pi muHat lamL t ω h p₀ s * (p₁ s - p₀ s))
      0 := by
  have hN := card_I_pos pop
  have hmem (p : L → ℝ) (hp : p ∈ Set.range fun u : Convexity.StdSimplex ℝ L ↦ ⇑u.weights) :=
    (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff (R := ℝ) (X := L)).mp hp
  let q : ℝ → L → ℝ := fun x s ↦ p₀ s + x * (p₁ s - p₀ s)
  have hq0 : q 0 = p₀ := by ext s; simp [q]
  have hden0 : ∀ s : L, 0 < (Fintype.card I : ℝ) * (p₀ s + (0 : ℝ) * (p₁ s - p₀ s)) + 1 :=
    fun s ↦ by simp; have := mul_nonneg hN.le ((hmem p₀ hp₀).1 s); linarith
  have hterm : ∀ i ∈ Finset.range t, HasDerivAt
      (fun x : ℝ ↦ Real.log (lowerStepFactor pop v (audited i ω) (muHat i ω) (pi i ω) (lamL i ω) h
        (rec i ω) (q x)))
      (∑ s : L, lowerStepGrad pop v (audited i ω) (muHat i ω) (pi i ω) (lamL i ω) h s
        (rec i ω) p₀ * (p₁ s - p₀ s)) 0 := fun i hi ↦ by
    have hi' := Finset.mem_range.mp hi
    have hf0 := hasDerivAt_lowerStepFactor pop v (audited i ω) (muHat i ω) (pi i ω) (lamL i ω) h
      (rec i ω) p₀ p₁ hden0
    have hf_pos : 0 < lowerStepFactor pop v (audited i ω) (muHat i ω) (pi i ω) (lamL i ω) h
        (rec i ω) (q 0) := by
      rw [hq0]; exact lowerEntropyFactor_pos v (hcard i hi') (hcap i hi') (hh i hi')
        (hmem p₀ hp₀).1 (hmem p₀ hp₀).2 (rec i ω) (hrem i hi')
    have hlog := hf0.log hf_pos.ne'
    simp only [zero_mul, add_zero] at hlog
    have heq : (-lamL i ω * ∑ s : L, lowerObsWeight pop v (audited i ω) (pi i ω) (rec i ω) s *
        ((Fintype.card I : ℝ) / ((Fintype.card I : ℝ) * p₀ s + 1)) * (p₁ s - p₀ s)) /
        lowerStepFactor pop v (audited i ω) (muHat i ω) (pi i ω) (lamL i ω) h
          (rec i ω) p₀ =
        ∑ s : L, lowerStepGrad pop v (audited i ω) (muHat i ω) (pi i ω) (lamL i ω) h s
          (rec i ω) p₀ * (p₁ s - p₀ s) := by
      rw [Finset.mul_sum, Finset.sum_div]
      simp only [lowerStepGrad_def]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    exact heq ▸ hlog
  have hsum := HasDerivAt.fun_sum hterm
  have hsum_eq : (∑ i ∈ Finset.range t, ∑ s : L, lowerStepGrad pop v (audited i ω) (muHat i ω)
      (pi i ω) (lamL i ω) h s (rec i ω) p₀ * (p₁ s - p₀ s)) =
      ∑ s : L, lowerLogProfileGrad pop v audited rec pi muHat lamL t ω h p₀ s * (p₁ s - p₀ s) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [lowerLogProfileGrad_def, Finset.sum_mul]
  rw [hsum_eq] at hsum
  have hev : (fun x : ℝ ↦ lowerLogProfile pop v audited rec pi muHat lamL (q x) h t ω) =ᶠ[𝓝 0]
      fun x : ℝ ↦ ∑ i ∈ Finset.range t, Real.log (lowerStepFactor pop v (audited i ω) (muHat i ω)
        (pi i ω) (lamL i ω) h (rec i ω) (q x)) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ fun i : Finset.range t ↦
        lowerStepFactor pop v (audited i ω) (muHat i ω) (pi i ω) (lamL i ω) h (rec i ω) (q x)) 0 :=
      continuousAt_pi.mpr fun i ↦ (hasDerivAt_lowerStepFactor pop v (audited i.1 ω) (muHat i.1 ω)
        (pi i.1 ω) (lamL i.1 ω) h (rec i.1 ω) p₀ p₁ hden0).continuousAt
    have hpos_i : ∀ i : Finset.range t, 0 < lowerStepFactor pop v (audited i.1 ω) (muHat i.1 ω)
        (pi i.1 ω) (lamL i.1 ω) h (rec i.1 ω) (q 0) := fun i ↦ by
      have hi' := Finset.mem_range.mp i.2
      rw [hq0]; exact lowerEntropyFactor_pos v (hcard i.1 hi') (hcap i.1 hi') (hh i.1 hi')
        (hmem p₀ hp₀).1 (hmem p₀ hp₀).2 (rec i.1 ω) (hrem i.1 hi')
    have hopen : {x : ℝ | ∀ i : Finset.range t, 0 < lowerStepFactor pop v (audited i.1 ω)
        (muHat i.1 ω) (pi i.1 ω) (lamL i.1 ω) h (rec i.1 ω) (q x)} ∈ 𝓝 (0 : ℝ) := by
      have hset : {f : Finset.range t → ℝ | ∀ i, 0 < f i} =
          ⋂ i : Finset.range t, {f : Finset.range t → ℝ | 0 < f i} := by ext f; simp
      exact hcont.preimage_mem_nhds (hset ▸ (isOpen_iInter_of_finite fun i ↦
        isOpen_lt continuous_const (continuous_apply i)).mem_nhds (Set.mem_iInter.mpr hpos_i))
    filter_upwards [hopen] with x hx
    exact lowerLogProfile_eq_sum_log pop v audited rec pi muHat lamL (q x) h t ω fun i hi ↦
      (hx ⟨i, Finset.mem_range.mpr hi⟩).ne'
  exact hsum.congr_of_eventuallyEq hev

/-- Tangent lower bound for `F_t(p; h)` at any `p₀, p ∈ Δ^{L-1}`:
`F_t(p₀; h) + ∑_s ∂_s F_t(p₀; h) (p_s - p₀_s) ≤ F_t(p; h)`. -/
theorem lowerLogProfile_add_grad_le [DecidableEq L] {Ω : Type*} (pop : LabeledPopulation I L G)
    (v : I → L) (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I) (pi muHat : ℕ → Ω → G → ℝ)
    (lamL : ℕ → Ω → ℝ) (hmax : ℕ → ℝ) {h : ℝ} (t : ℕ) (ω : Ω)
    (hcard : ∀ i < t, (audited i ω).card ≤ i)
    (hcap : ∀ i < t, SatisfiesLowerCap pop (audited i ω) i (muHat i ω) (pi i ω) (lamL i ω)
      (hmax i))
    (hh : ∀ i < t, h ≤ hmax i)
    (hrem : ∀ i < t, audited i ω = Finset.univ ∨
      (rec i ω ∉ audited i ω ∧ 0 < pi i ω (pop.stratum (rec i ω))))
    {p₀ p : L → ℝ} (hp₀ : p₀ ∈ Set.range fun u : Convexity.StdSimplex ℝ L ↦ ⇑u.weights)
    (hp : p ∈ Set.range fun u : Convexity.StdSimplex ℝ L ↦ ⇑u.weights) :
    lowerLogProfile pop v audited rec pi muHat lamL p₀ h t ω +
        ∑ s : L, lowerLogProfileGrad pop v audited rec pi muHat lamL t ω h p₀ s * (p s - p₀ s) ≤
      lowerLogProfile pop v audited rec pi muHat lamL p h t ω := by
  let φ : ℝ → ℝ := fun x ↦
    lowerLogProfile pop v audited rec pi muHat lamL (fun s ↦ p₀ s + x * (p s - p₀ s)) h t ω
  have hconv_full := convexOn_lowerLogProfile pop v audited rec pi muHat lamL hmax t ω hcard hcap hh
    hrem
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ := by
    refine ⟨convex_Icc 0 1, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
    have hmem1 := line_mem_stdSimplex hp₀ hp hu₁
    have hmem2 := line_mem_stdSimplex hp₀ hp hu₂
    have hpt : (fun s : L ↦ p₀ s + (a • u₁ + b • u₂) * (p s - p₀ s)) =
        a • (fun s ↦ p₀ s + u₁ * (p s - p₀ s)) + b • (fun s ↦ p₀ s + u₂ * (p s - p₀ s)) := by
      ext s; simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
      calc p₀ s + (a * u₁ + b * u₂) * (p s - p₀ s)
          = (a + b) * p₀ s + (a * u₁ + b * u₂) * (p s - p₀ s) := by rw [hab, one_mul]
        _ = a * (p₀ s + u₁ * (p s - p₀ s)) + b * (p₀ s + u₂ * (p s - p₀ s)) := by ring
    simpa only [φ, hpt] using hconv_full.2 hmem1 hmem2 ha hb hab
  have hderiv := (hasDerivAt_lowerLogProfile_line pop v audited rec pi muHat lamL hmax t ω hcard
    hcap hh hrem hp₀ p).hasDerivWithinAt (s := Set.Icc 0 1)
  have hle := convexOn_Icc_add_deriv_le hconv hderiv
  have h0 : φ 0 = lowerLogProfile pop v audited rec pi muHat lamL p₀ h t ω := by
    simp [φ]
  have h1 : φ 1 = lowerLogProfile pop v audited rec pi muHat lamL p h t ω := by
    simp [φ]
  rwa [h0, h1] at hle

/-! ### Supporting-plane lower bound (`ent:eq:plane`, `ent:prop:profile`) -/

section SupportingPlane

variable [DecidableEq L]

/-- Supporting-plane lower bound `F̲_t(h)` on `min_{p ∈ 𝒫_t} F_t(p; h)` evaluated at trial point
`p₀` (`ent:eq:plane`), using exact remaining mass `1 - |A_t| / N`. -/
noncomputable def supportingPlaneLowerBound {Ω : Type*} (pop : LabeledPopulation I L G) (v : I → L)
    (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I) (pi muHat : ℕ → Ω → G → ℝ)
    (lamL : ℕ → Ω → ℝ) (p₀ : L → ℝ) (h : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  let grad := lowerLogProfileGrad pop v audited rec pi muHat lamL t ω h p₀
  let minGrad := Finset.univ.inf' (@Finset.univ_nonempty L _ pop.nonemptyLabels) grad
  lowerLogProfile pop v audited rec pi muHat lamL p₀ h t ω - (∑ s : L, grad s * p₀ s) +
    ((∑ s : L, grad s * (auditedVerifiedCount v (audited t ω) s : ℝ)) / (Fintype.card I : ℝ)) +
    (1 - ((audited t ω).card : ℝ) / (Fintype.card I : ℝ)) * minGrad

lemma supportingPlaneLowerBound_def {Ω : Type*} (pop : LabeledPopulation I L G) (v : I → L)
    (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I) (pi muHat : ℕ → Ω → G → ℝ)
    (lamL : ℕ → Ω → ℝ) (p₀ : L → ℝ) (h : ℝ) (t : ℕ) (ω : Ω) :
    supportingPlaneLowerBound pop v audited rec pi muHat lamL p₀ h t ω =
      let grad := lowerLogProfileGrad pop v audited rec pi muHat lamL t ω h p₀
      let minGrad := Finset.univ.inf' (@Finset.univ_nonempty L _ pop.nonemptyLabels) grad
      lowerLogProfile pop v audited rec pi muHat lamL p₀ h t ω - (∑ s : L, grad s * p₀ s) +
        ((∑ s : L, grad s * (auditedVerifiedCount v (audited t ω) s : ℝ)) /
          (Fintype.card I : ℝ)) +
        (1 - ((audited t ω).card : ℝ) / (Fintype.card I : ℝ)) * minGrad := by rfl

/-- When `#A_t = t` (for `t ≤ N` distinct audits), `supportingPlaneLowerBound` matches
`ent:eq:plane` with exact `(1 - t / N)` coefficient. -/
theorem supportingPlaneLowerBound_eq_time {Ω : Type*} (pop : LabeledPopulation I L G) (v : I → L)
    (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I) (pi muHat : ℕ → Ω → G → ℝ)
    (lamL : ℕ → Ω → ℝ) (p₀ : L → ℝ) (h : ℝ) {t : ℕ} {ω : Ω}
    (hcard : (audited t ω).card = t) :
    supportingPlaneLowerBound pop v audited rec pi muHat lamL p₀ h t ω =
      let grad := lowerLogProfileGrad pop v audited rec pi muHat lamL t ω h p₀
      let minGrad := Finset.univ.inf' (@Finset.univ_nonempty L _ pop.nonemptyLabels) grad
      lowerLogProfile pop v audited rec pi muHat lamL p₀ h t ω - (∑ s : L, grad s * p₀ s) +
        ((∑ s : L, grad s * (auditedVerifiedCount v (audited t ω) s : ℝ)) /
          (Fintype.card I : ℝ)) +
        (1 - (t : ℝ) / (Fintype.card I : ℝ)) * minGrad := by
  rw [supportingPlaneLowerBound_def, hcard]

/-- **Proposition `ent:prop:profile` (Part 2: Supporting-plane bound `ent:eq:plane`)**:
for any trial point `p₀ ∈ Δ^{L-1}` and any feasible composition `p ∈ 𝒫_t`,
`F̲_t(h) ≤ F_t(p; h)`. -/
theorem supportingPlaneLowerBound_le {Ω : Type*} (pop : LabeledPopulation I L G) (v : I → L)
    (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I) (pi muHat : ℕ → Ω → G → ℝ)
    (lamL : ℕ → Ω → ℝ) (hmax : ℕ → ℝ) {h : ℝ} (t : ℕ) (ω : Ω)
    (hcard : ∀ i < t, (audited i ω).card ≤ i)
    (hcap : ∀ i < t, SatisfiesLowerCap pop (audited i ω) i (muHat i ω) (pi i ω) (lamL i ω)
      (hmax i))
    (hh : ∀ i < t, h ≤ hmax i)
    (hrem : ∀ i < t, audited i ω = Finset.univ ∨
      (rec i ω ∉ audited i ω ∧ 0 < pi i ω (pop.stratum (rec i ω))))
    {p₀ : L → ℝ} (hp₀ : p₀ ∈ Set.range fun u : Convexity.StdSimplex ℝ L ↦ ⇑u.weights)
    {p : L → ℝ} (hp : p ∈ feasibleCompSet pop v (audited t ω)) :
    supportingPlaneLowerBound pop v audited rec pi muHat lamL p₀ h t ω ≤
      lowerLogProfile pop v audited rec pi muHat lamL p h t ω := by
  have hp_mem := (mem_feasibleCompSet_iff).mp hp
  have hp_simplex : p ∈ Set.range fun u : Convexity.StdSimplex ℝ L ↦ ⇑u.weights :=
    (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff (R := ℝ) (X := L)).mpr
      ⟨hp_mem.1, hp_mem.2.1⟩
  have htan := lowerLogProfile_add_grad_le pop v audited rec pi muHat lamL hmax t ω hcard hcap hh
    hrem hp₀ hp_simplex
  let grad := lowerLogProfileGrad pop v audited rec pi muHat lamL t ω h p₀
  let minGrad := Finset.univ.inf' (@Finset.univ_nonempty L _ pop.nonemptyLabels) grad
  have hlin : (∑ s : L, grad s * (auditedVerifiedCount v (audited t ω) s : ℝ)) /
      (Fintype.card I : ℝ) +
      (1 - ((audited t ω).card : ℝ) / (Fintype.card I : ℝ)) * minGrad ≤
      ∑ s : L, grad s * p s := by
    have hrem_nn : ∀ s : L, 0 ≤ p s - (auditedVerifiedCount v (audited t ω) s : ℝ) /
        (Fintype.card I : ℝ) := fun s ↦ sub_nonneg.mpr (hp_mem.2.2 s)
    have hsum_rem : ∑ s : L, (p s - (auditedVerifiedCount v (audited t ω) s : ℝ) /
        (Fintype.card I : ℝ)) = 1 - ((audited t ω).card : ℝ) / (Fintype.card I : ℝ) := by
      rw [Finset.sum_sub_distrib, hp_mem.2.1, ← Finset.sum_div]
      have haud : ∑ s : L, (auditedVerifiedCount v (audited t ω) s : ℝ) =
          ((audited t ω).card : ℝ) := by exact_mod_cast sum_auditedVerifiedCount v (audited t ω)
      rw [haud]
    have hmin_le : (1 - ((audited t ω).card : ℝ) / (Fintype.card I : ℝ)) * minGrad ≤
        ∑ s : L, grad s * (p s - (auditedVerifiedCount v (audited t ω) s : ℝ) /
          (Fintype.card I : ℝ)) := by
      rw [← hsum_rem, Finset.sum_mul]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [mul_comm _ minGrad]
      exact mul_le_mul_of_nonneg_right (Finset.inf'_le grad (Finset.mem_univ s)) (hrem_nn s)
    have hsplit : ∑ s : L, grad s * p s =
        (∑ s : L, grad s * (auditedVerifiedCount v (audited t ω) s : ℝ)) /
          (Fintype.card I : ℝ) +
        ∑ s : L, grad s * (p s - (auditedVerifiedCount v (audited t ω) s : ℝ) /
          (Fintype.card I : ℝ)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_div_assoc', ← Finset.sum_div]
      ring
    linarith
  have hsplit_tan : ∑ s : L, grad s * (p s - p₀ s) =
      (∑ s : L, grad s * p s) - ∑ s : L, grad s * p₀ s := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [supportingPlaneLowerBound_def]
  change lowerLogProfile pop v audited rec pi muHat lamL p₀ h t ω - (∑ s : L, grad s * p₀ s) +
      ((∑ s : L, grad s * (auditedVerifiedCount v (audited t ω) s : ℝ)) / (Fintype.card I : ℝ)) +
      (1 - ((audited t ω).card : ℝ) / (Fintype.card I : ℝ)) * minGrad ≤
    lowerLogProfile pop v audited rec pi muHat lamL p h t ω
  linarith

/-- Lower-end rule-out predicate using the supporting-plane bound `F̲_t(h) ≥ log (1 / α_-)`
(`ent:eq:plane`, `ent:prop:profile`). -/
def supportingPlaneRuleOut {Ω : Type*} (pop : LabeledPopulation I L G) (v : I → L)
    (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I) (pi muHat : ℕ → Ω → G → ℝ)
    (lamL : ℕ → Ω → ℝ) (pCand : ℕ → Ω → L → ℝ) (αm : ℝ) (t : ℕ) (ω : Ω) (h : ℝ) : Prop :=
  Real.log (1 / αm) ≤ supportingPlaneLowerBound pop v audited rec pi muHat lamL (pCand t ω) h t ω

lemma supportingPlaneRuleOut_def {Ω : Type*} (pop : LabeledPopulation I L G) (v : I → L)
    (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I) (pi muHat : ℕ → Ω → G → ℝ)
    (lamL : ℕ → Ω → ℝ) (pCand : ℕ → Ω → L → ℝ) (αm : ℝ) (t : ℕ) (ω : Ω) (h : ℝ) :
    supportingPlaneRuleOut pop v audited rec pi muHat lamL pCand αm t ω h =
      (Real.log (1 / αm) ≤
        supportingPlaneLowerBound pop v audited rec pi muHat lamL (pCand t ω) h t ω) := by rfl

/-- **Proposition `ent:prop:profile` (Part 3: Supporting-plane rule preserves `ent:thm:lower`)**:
for any predictable or adaptive trial compositions `pCand s ω ∈ Δ^{L-1}` (for instance from
projected gradient descent on `𝒫_s`), ruling out `h` by `log (1 / α_-) ≤ F̲_s(h)` achieves
anytime-valid coverage `1 - α_- ≤ P{L_t ≤ H^\star ∀ t}`. -/
theorem supportingPlaneRuleOut_valid {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
    {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (v : I → L)
    {muHat : ℕ → Ω → G → ℝ} (hmu_m : ∀ n g, StronglyMeasurable[ℱ n] (fun ω ↦ muHat n ω g))
    (hmu_bdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g, |muHat n ω g| ≤ C) {lamL : ℕ → Ω → ℝ}
    (hlam_m : ∀ n, StronglyMeasurable[ℱ n] (lamL n))
    (hcap : ∀ n, ∀ᵐ ω ∂P, SatisfiesLowerCap pop (audited n ω) n (muHat n ω) (pi n ω) (lamL n ω)
      (Real.log (Fintype.card L)))
    {αm : ℝ} (hαm : 0 < αm) {pCand : ℕ → Ω → L → ℝ}
    (hpCand : ∀ s, ∀ᵐ ω ∂P,
      pCand s ω ∈ Set.range fun u : Convexity.StdSimplex ℝ L ↦ ⇑u.weights) :
    let pstar := correctedProp (fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ))
    let ruleOut := supportingPlaneRuleOut pop v audited rec pi muHat lamL pCand αm
    let L_b := lowerEntropyBound ruleOut (Fintype.card L)
    1 - αm ≤ P.real {ω | ∀ t : ℕ, L_b t ω ≤ shannonVec pstar} := by
  intro pstar ruleOut L_b
  have hae_cap := ae_all_iff.mpr hcap
  have hae_rem := ae_all_iff.mpr fun i ↦ hAudit.ae_univ_or_notMem_and_pi_pos i
  have hae_cand := ae_all_iff.mpr hpCand
  refine lowerEntropyBound_valid hAudit v hmu_m hmu_bdd hlam_m hcap hαm ?_
  filter_upwards [hae_cap, hae_rem, hae_cand] with ω hcapω hremω hcandω s h hh_icc hrule p hp
  have hle := supportingPlaneLowerBound_le pop v audited rec pi muHat lamL
    (fun _ ↦ Real.log (Fintype.card L)) s ω (fun i _ ↦ hAudit.audited_card_le i ω)
    (fun i _ ↦ hcapω i) (fun _ _ ↦ hh_icc.2) (fun i _ ↦ hremω i) (hcandω s) hp
  exact hrule.trans hle

end SupportingPlane

end ConvexProfile

/-! ### Stake scale mixtures (`ent:app:profile`) -/

section EnsembleHelpers

private lemma filter_pos_nonempty {ι : Type*} {J : Finset ι} {w : ι → ℝ}
    (hw_nn : ∀ j ∈ J, 0 ≤ w j) (hw_sum : ∑ j ∈ J, w j = 1) :
    (J.filter (fun j ↦ 0 < w j)).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hzero : ∀ j ∈ J, w j = 0 := fun j hj ↦ le_antisymm (by
    by_contra hgt
    have : j ∈ J.filter (fun k ↦ 0 < w k) := Finset.mem_filter.mpr ⟨hj, not_le.mp hgt⟩
    rw [hne] at this; simp at this) (hw_nn j hj)
  have h0 : ∑ j ∈ J, w j = 0 := Finset.sum_eq_zero hzero
  linarith

/-- Convex combinations of e-processes over a finite ensemble `J` form an e-process. -/
theorem isEProcess_sum_mul_of_sum_eq_one {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {J : Finset ι} {w : ι → ℝ}
    (hw_nn : ∀ j ∈ J, 0 ≤ w j) (hw_sum : ∑ j ∈ J, w j = 1)
    {E : ι → ℕ → Ω → ℝ} (hE : ∀ j ∈ J, IsEProcess (E j) ℱ P) :
    IsEProcess (fun n ω ↦ ∑ j ∈ J, w j * E j n ω) ℱ P := by
  refine ⟨fun n ↦ Finset.stronglyMeasurable_fun_sum J fun j hj ↦
      stronglyMeasurable_const.fun_mul ((hE j hj).stronglyAdapted n), fun n ↦ ?_, fun τ hτ ↦ ?_⟩
  · have hae : ∀ᵐ ω ∂P, ∀ j ∈ J, 0 ≤ E j n ω :=
      (Filter.eventually_all_finset J).mpr fun j hj ↦ (hE j hj).ae_nonneg n
    filter_upwards [hae] with ω hω
    exact Finset.sum_nonneg fun j hj ↦ mul_nonneg (hw_nn j hj) (hω j hj)
  · have hind : {ω | τ ω ≠ ⊤}.indicator (stoppedValue (fun n ω ↦ ∑ j ∈ J, w j * E j n ω) τ) =
        fun ω ↦ ∑ j ∈ J, w j * ({ω | τ ω ≠ ⊤}.indicator (stoppedValue (E j) τ) ω) := by
      ext ω
      by_cases htop : τ ω = ⊤
      · simp [htop]
      · have hmem : ω ∈ {x | τ x ≠ ⊤} := htop
        lift τ ω to ℕ using htop with k hk
        simp [hmem, stoppedValue]
    rw [hind]
    exact IsEVariable.sum_mul_of_sum_eq_one hw_nn hw_sum fun j hj ↦
      (hE j hj).isEVariable_stoppedValue_indicator hτ

end EnsembleHelpers

section StakeMixtures

variable {I L G Ω ι : Type*} [Fintype I] [Fintype L] [Fintype G] [DecidableEq I] [DecidableEq G]

/-- Weighted average of lower-end e-processes over a finite stake ensemble `J`:
`E^mix_t(p; h) = ∑_{j ∈ J} w_j E^L_t^{(j)}(p; h)` (`ent:app:profile`). -/
noncomputable def mixtureLowerEntropyEProcess (pop : LabeledPopulation I L G) (v : I → L)
    (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I) (pi muHat : ℕ → Ω → G → ℝ)
    (J : Finset ι) (w : ι → ℝ) (lamSeq : ι → ℕ → Ω → ℝ) (p : L → ℝ) (h : ℝ) (t : ℕ)
    (ω : Ω) : ℝ :=
  ∑ j ∈ J, w j * lowerEntropyEProcess pop v audited rec pi muHat (lamSeq j) p h t ω

lemma mixtureLowerEntropyEProcess_def (pop : LabeledPopulation I L G) (v : I → L)
    (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I) (pi muHat : ℕ → Ω → G → ℝ)
    (J : Finset ι) (w : ι → ℝ) (lamSeq : ι → ℕ → Ω → ℝ) (p : L → ℝ) (h : ℝ) (t : ℕ)
    (ω : Ω) :
    mixtureLowerEntropyEProcess pop v audited rec pi muHat J w lamSeq p h t ω =
      ∑ j ∈ J, w j * lowerEntropyEProcess pop v audited rec pi muHat (lamSeq j) p h t ω := by rfl

/-- Log wealth profile of a stake-scale mixture: `log (∑_{j ∈ J} w_j exp F_t^{(j)}(p; h))`
(`ent:app:profile`). -/
noncomputable def mixtureLowerLogProfile (pop : LabeledPopulation I L G) (v : I → L)
    (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I) (pi muHat : ℕ → Ω → G → ℝ)
    (J : Finset ι) (w : ι → ℝ) (lamSeq : ι → ℕ → Ω → ℝ) (p : L → ℝ) (h : ℝ) (t : ℕ)
    (ω : Ω) : ℝ :=
  Real.log (mixtureLowerEntropyEProcess pop v audited rec pi muHat J w lamSeq p h t ω)

lemma mixtureLowerLogProfile_def (pop : LabeledPopulation I L G) (v : I → L)
    (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I) (pi muHat : ℕ → Ω → G → ℝ)
    (J : Finset ι) (w : ι → ℝ) (lamSeq : ι → ℕ → Ω → ℝ) (p : L → ℝ) (h : ℝ) (t : ℕ)
    (ω : Ω) :
    mixtureLowerLogProfile pop v audited rec pi muHat J w lamSeq p h t ω =
      Real.log (mixtureLowerEntropyEProcess pop v audited rec pi muHat J w lamSeq p h t ω) := by
  rfl

/-- Rewrites `mixtureLowerLogProfile` as `Finset.logSumExp` over the active positive-weight
indices `J.filter (fun j ↦ 0 < w j)` (`PaperLib.Analysis.GibbsMeasuresAs.LogSumExp`). -/
theorem mixtureLowerLogProfile_eq_logSumExp (pop : LabeledPopulation I L G) (v : I → L)
    (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I) (pi muHat : ℕ → Ω → G → ℝ)
    {J : Finset ι} {w : ι → ℝ} (hw_nn : ∀ j ∈ J, 0 ≤ w j)
    (lamSeq : ι → ℕ → Ω → ℝ) (p : L → ℝ) (h : ℝ) (t : ℕ) (ω : Ω)
    (hE_pos : ∀ j ∈ J, 0 < lowerEntropyEProcess pop v audited rec pi muHat (lamSeq j) p h t ω) :
    mixtureLowerLogProfile pop v audited rec pi muHat J w lamSeq p h t ω =
      (J.filter (fun j ↦ 0 < w j)).logSumExp (fun j ↦ Real.log (w j) +
        lowerLogProfile pop v audited rec pi muHat (lamSeq j) p h t ω) := by
  classical
  rw [mixtureLowerLogProfile_def, mixtureLowerEntropyEProcess_def, Finset.logSumExp_def]
  congr 1
  have hzero : ∀ j ∈ J, j ∉ J.filter (fun k ↦ 0 < w k) →
      w j * lowerEntropyEProcess pop v audited rec pi muHat (lamSeq j) p h t ω = 0 :=
    fun j hj hnot ↦ by
      have hw0 : w j = 0 := le_antisymm
        (not_lt.mp fun hpos ↦ hnot (Finset.mem_filter.mpr ⟨hj, hpos⟩)) (hw_nn j hj)
      simp [hw0]
  rw [← Finset.sum_subset (Finset.filter_subset _ J) hzero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjJ : j ∈ J := (Finset.mem_filter.mp hj).1
  have hwj : 0 < w j := (Finset.mem_filter.mp hj).2
  rw [Real.exp_add, Real.exp_log hwj, lowerLogProfile_def, Real.exp_log (hE_pos j hjJ)]

/-- **Convexity of stake-scale mixture profiles (`ent:app:profile`)**: `p ↦ log ∑ w_j exp F^{(j)}`
is convex on `Δ^{L-1}` via `Finset.convexOn_univ_logSumExp` and `Finset.logSumExp_mono`. -/
theorem convexOn_mixtureLowerLogProfile (pop : LabeledPopulation I L G) (v : I → L)
    (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I) (pi muHat : ℕ → Ω → G → ℝ)
    {J : Finset ι} {w : ι → ℝ} (hw_nn : ∀ j ∈ J, 0 ≤ w j) (hw_sum : ∑ j ∈ J, w j = 1)
    (lamSeq : ι → ℕ → Ω → ℝ) (hmax : ℕ → ℝ) {h : ℝ} (t : ℕ) (ω : Ω)
    (hcard : ∀ i < t, (audited i ω).card ≤ i)
    (hcap : ∀ j ∈ J, ∀ i < t, SatisfiesLowerCap pop (audited i ω) i (muHat i ω) (pi i ω)
      (lamSeq j i ω) (hmax i))
    (hh : ∀ i < t, h ≤ hmax i)
    (hrem : ∀ i < t, audited i ω = Finset.univ ∨
      (rec i ω ∉ audited i ω ∧ 0 < pi i ω (pop.stratum (rec i ω)))) :
    ConvexOn ℝ (Set.range fun u : Convexity.StdSimplex ℝ L ↦ ⇑u.weights)
      (fun p ↦ mixtureLowerLogProfile pop v audited rec pi muHat J w lamSeq p h t ω) := by
  classical
  have hJpos : (J.filter (fun j ↦ 0 < w j)).Nonempty := filter_pos_nonempty hw_nn hw_sum
  have hmem (p : L → ℝ) (hp : p ∈ Set.range fun u : Convexity.StdSimplex ℝ L ↦ ⇑u.weights) :=
    (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff (R := ℝ) (X := L)).mp hp
  have hE_pos (p : L → ℝ) (hp : p ∈ Set.range fun u : Convexity.StdSimplex ℝ L ↦ ⇑u.weights) :
      ∀ j ∈ J, 0 < lowerEntropyEProcess pop v audited rec pi muHat (lamSeq j) p h t ω :=
    fun j hj ↦ lowerEntropyEProcess_pos pop v audited rec pi muHat (lamSeq j) p h t ω fun i hi ↦
      lowerEntropyFactor_pos v (hcard i hi) (hcap j hj i hi) (hh i hi) (hmem p hp).1
        (hmem p hp).2 (rec i ω) (hrem i hi)
  refine ⟨Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ L,
    fun p₀ hp₀ p₁ hp₁ a b ha hb hab ↦ ?_⟩
  have hp_comb := (Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ L) hp₀ hp₁ ha hb hab
  dsimp only
  rw [mixtureLowerLogProfile_eq_logSumExp pop v audited rec pi muHat hw_nn lamSeq _ h t ω
      (hE_pos _ hp_comb),
    mixtureLowerLogProfile_eq_logSumExp pop v audited rec pi muHat hw_nn lamSeq _ h t ω
      (hE_pos _ hp₀),
    mixtureLowerLogProfile_eq_logSumExp pop v audited rec pi muHat hw_nn lamSeq _ h t ω
      (hE_pos _ hp₁)]
  let Jpos := J.filter (fun j ↦ 0 < w j)
  let u₀ : ι → ℝ := fun j ↦ Real.log (w j) +
    lowerLogProfile pop v audited rec pi muHat (lamSeq j) p₀ h t ω
  let u₁ : ι → ℝ := fun j ↦ Real.log (w j) +
    lowerLogProfile pop v audited rec pi muHat (lamSeq j) p₁ h t ω
  let u_c : ι → ℝ := fun j ↦ Real.log (w j) +
    lowerLogProfile pop v audited rec pi muHat (lamSeq j) (a • p₀ + b • p₁) h t ω
  have hpt : ∀ j ∈ Jpos, u_c j ≤ (a • u₀ + b • u₁) j := fun j hj ↦ by
    have hjJ : j ∈ J := (Finset.mem_filter.mp hj).1
    have hconv_j := (convexOn_lowerLogProfile pop v audited rec pi muHat (lamSeq j) hmax t ω
      hcard (hcap j hjJ) hh hrem).2 hp₀ hp₁ ha hb hab
    dsimp only at hconv_j
    simp only [smul_eq_mul] at hconv_j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u_c, u₀, u₁]
    linarith [show a * Real.log (w j) + b * Real.log (w j) = Real.log (w j) by
      rw [← add_mul, hab, one_mul]]
  exact (Finset.logSumExp_mono hJpos hpt).trans
    ((Finset.convexOn_univ_logSumExp hJpos).2 trivial trivial ha hb hab)

/-- Monotonicity (antitonicity in `h ≤ hmax`) of stake-scale mixture profiles
(`ent:app:profile`). -/
theorem mixtureLowerLogProfile_antitoneOn (pop : LabeledPopulation I L G) (v : I → L)
    (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I) (pi muHat : ℕ → Ω → G → ℝ)
    {J : Finset ι} {w : ι → ℝ} (hw_nn : ∀ j ∈ J, 0 ≤ w j) (hw_sum : ∑ j ∈ J, w j = 1)
    (lamSeq : ι → ℕ → Ω → ℝ) (p : L → ℝ) {hmax : ℝ} (t : ℕ) (ω : Ω)
    (hlam : ∀ j ∈ J, ∀ i < t, 0 ≤ lamSeq j i ω)
    (hfac : ∀ j ∈ J, ∀ i < t, 0 < 1 + lamSeq j i ω * (lowerEntropyObsAt pop v (audited i ω)
      p (muHat i ω) (pi i ω) (rec i ω) - hmax -
        Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ)))) :
    AntitoneOn (fun h ↦ mixtureLowerLogProfile pop v audited rec pi muHat J w lamSeq p h t ω)
      (Set.Iic hmax) := by
  intro h₁ hh₁ h₂ hh₂ hle
  have hJpos : (J.filter (fun j ↦ 0 < w j)).Nonempty := filter_pos_nonempty hw_nn hw_sum
  have hE_pos (h : ℝ) (hh : h ≤ hmax) :
      ∀ j ∈ J, 0 < lowerEntropyEProcess pop v audited rec pi muHat (lamSeq j) p h t ω :=
    fun j hj ↦ lowerEntropyEProcess_pos pop v audited rec pi muHat (lamSeq j) p h t ω fun i hi ↦ by
      linarith [hfac j hj i hi, mul_le_mul_of_nonneg_left (show _ - hmax - _ ≤ _ - h - _ by
        linarith) (hlam j hj i hi)]
  dsimp only
  rw [mixtureLowerLogProfile_eq_logSumExp pop v audited rec pi muHat hw_nn lamSeq p h₁ t ω
      (hE_pos h₁ hh₁),
    mixtureLowerLogProfile_eq_logSumExp pop v audited rec pi muHat hw_nn lamSeq p h₂ t ω
      (hE_pos h₂ hh₂)]
  refine Finset.logSumExp_mono hJpos fun j hj ↦ add_le_add le_rfl ?_
  have hjJ : j ∈ J := (Finset.mem_filter.mp hj).1
  exact lowerLogProfile_antitoneOn pop v audited rec pi muHat (lamSeq j) p t ω (hlam j hjJ)
    (hfac j hjJ) hh₁ hh₂ hle

/-- **Theorem `ent:thm:lower` for stake-scale mixtures (`ent:app:profile`)**:
any convex mixture of lower-end stake sequences each satisfying `SatisfiesLowerCap` yields a
valid lower confidence sequence at level `1 - α_-`. -/
theorem mixtureLowerEntropyBound_valid [DecidableEq L] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
    {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (v : I → L)
    {muHat : ℕ → Ω → G → ℝ} (hmu_m : ∀ n g, StronglyMeasurable[ℱ n] (fun ω ↦ muHat n ω g))
    (hmu_bdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g, |muHat n ω g| ≤ C)
    {J : Finset ι} {w : ι → ℝ} (hw_nn : ∀ j ∈ J, 0 ≤ w j) (hw_sum : ∑ j ∈ J, w j = 1)
    {lamSeq : ι → ℕ → Ω → ℝ} (hlam_m : ∀ j ∈ J, ∀ n, StronglyMeasurable[ℱ n] (lamSeq j n))
    (hcap : ∀ j ∈ J, ∀ n, ∀ᵐ ω ∂P, SatisfiesLowerCap pop (audited n ω) n (muHat n ω) (pi n ω)
      (lamSeq j n ω) (Real.log (Fintype.card L)))
    {αm : ℝ} (hαm : 0 < αm) {ruleOut : ℕ → Ω → ℝ → Prop}
    (hcert : ∀ᵐ ω ∂P, ∀ s h, h ∈ Set.Icc (0 : ℝ) (Real.log (Fintype.card L)) → ruleOut s ω h →
      ∀ p ∈ feasibleCompSet pop v (audited s ω), Real.log (1 / αm) ≤
        mixtureLowerLogProfile pop v audited rec pi muHat J w lamSeq p h s ω) :
    let pstar := correctedProp (fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ))
    let L_b := lowerEntropyBound ruleOut (Fintype.card L)
    1 - αm ≤ P.real {ω | ∀ t : ℕ, L_b t ω ≤ shannonVec pstar} := by
  intro pstar L_b
  obtain ⟨hp₀, hp₁⟩ := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff (R := ℝ) (X := L)).mp
    (pstar_mem_stdSimplex pop v)
  obtain ⟨hH_nn, hH_le⟩ := shannonVec_bounds hp₀ hp₁
  have hE_mix : IsEProcess (mixtureLowerEntropyEProcess pop v audited rec pi muHat J w lamSeq
      pstar (shannonVec pstar)) ℱ P :=
    isEProcess_sum_mul_of_sum_eq_one hw_nn hw_sum fun j hj ↦
      isEProcess_lowerEntropyEProcess hAudit v hmu_m hmu_bdd (hlam_m j hj) (hcap j hj)
        (fun _ ↦ Eventually.of_forall fun _ ↦ hH_le)
  have hville := hE_mix.measureReal_exists_one_div_le hαm
  have hJpos : (J.filter (fun j ↦ 0 < w j)).Nonempty := filter_pos_nonempty hw_nn hw_sum
  have hae_good : ∀ᵐ ω ∂P, ∀ j ∈ J, ∀ i : ℕ, 0 ≤ lamSeq j i ω ∧
      0 < 1 + lamSeq j i ω * (lowerEntropyObsAt pop v (audited i ω) pstar (muHat i ω) (pi i ω)
        (rec i ω) - Real.log (Fintype.card L) -
          Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ))) := by
    rw [Filter.eventually_all_finset]; intro j hj; rw [ae_all_iff]; intro i
    filter_upwards [hAudit.ae_univ_or_notMem_and_pi_pos i, hcap j hj i] with ω hrem hcapω
    exact ⟨hcapω.nonneg, lowerEntropyFactor_pos v (hAudit.audited_card_le i ω) hcapω le_rfl
      hp₀ hp₁ (rec i ω) hrem⟩
  have hcomp_le : P.real {ω | ∀ t : ℕ, L_b t ω ≤ shannonVec pstar}ᶜ ≤ αm := by
    refine (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)).trans hville
    filter_upwards [hae_good, hcert] with ω hgood hcertω hnot
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hnot
    obtain ⟨t, ht⟩ := hnot
    have hlt : shannonVec pstar < sSup ({h ∈ Set.Icc (0 : ℝ) (Real.log (Fintype.card L)) |
        ∃ s ≤ t, ruleOut s ω h} ∪ {0}) := by simpa only [L_b, lowerEntropyBound_def] using ht
    obtain ⟨h, ⟨hh_icc, s, _, hrule⟩ | rfl, hh_gt⟩ := exists_lt_of_lt_csSup ⟨_, Or.inr rfl⟩ hlt
    · have hlog_H := (hcertω s h hh_icc hrule pstar
        (correctedProp_mem_feasibleCompSet pop v _)).trans
        (mixtureLowerLogProfile_antitoneOn pop v audited rec pi muHat hw_nn hw_sum lamSeq pstar
          s ω (fun j hj i _ ↦ (hgood j hj i).1) (fun j hj i _ ↦ (hgood j hj i).2)
          hH_le hh_icc.2 hh_gt.le)
      have hEmix_pos : 0 < mixtureLowerEntropyEProcess pop v audited rec pi muHat J w lamSeq
          pstar (shannonVec pstar) s ω := by
        rw [mixtureLowerEntropyEProcess_def]
        have hsum_pos : 0 < ∑ j ∈ J.filter (fun k ↦ 0 < w k), w j * lowerEntropyEProcess pop v
            audited rec pi muHat (lamSeq j) pstar (shannonVec pstar) s ω := by
          refine Finset.sum_pos (fun j hj ↦ mul_pos (Finset.mem_filter.mp hj).2 ?_) hJpos
          have hjJ := (Finset.mem_filter.mp hj).1
          exact lowerEntropyEProcess_pos pop v audited rec pi muHat (lamSeq j) pstar
            (shannonVec pstar) s ω fun i _ ↦ by
              linarith [(hgood j hjJ i).2, mul_le_mul_of_nonneg_left
                (show _ - Real.log (Fintype.card L) - _ ≤ _ - shannonVec pstar - _ by linarith)
                (hgood j hjJ i).1]
        have hzero : ∀ j ∈ J, j ∉ J.filter (fun k ↦ 0 < w k) →
            w j * lowerEntropyEProcess pop v audited rec pi muHat (lamSeq j) pstar
              (shannonVec pstar) s ω = 0 := fun j hj hnot ↦ by
          have hw0 : w j = 0 := le_antisymm
            (not_lt.mp fun hpos ↦ hnot (Finset.mem_filter.mpr ⟨hj, hpos⟩)) (hw_nn j hj)
          simp [hw0]
        rwa [← Finset.sum_subset (Finset.filter_subset _ J) hzero]
      dsimp only at hlog_H
      exact ⟨s, by rwa [mixtureLowerLogProfile_def, Real.log_le_log_iff (one_div_pos.mpr hαm)
        hEmix_pos] at hlog_H⟩
    · exact False.elim (not_lt_of_ge hH_nn hh_gt)
  have hprob : (1 : ℝ) ≤ P.real {ω | ∀ t : ℕ, L_b t ω ≤ shannonVec pstar} +
      P.real {ω | ∀ t : ℕ, L_b t ω ≤ shannonVec pstar}ᶜ := by
    simpa only [Set.union_compl_self, probReal_univ] using measureReal_union_le (μ := P)
      {ω | ∀ t : ℕ, L_b t ω ≤ shannonVec pstar} {ω | ∀ t : ℕ, L_b t ω ≤ shannonVec pstar}ᶜ
  linarith

end StakeMixtures

end Papers.arxiv_2610_33262
