module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Tselishchev, "A new example of
   crystalline-type measure with unit masses and an application to tiling of the real line by
   translates of a function", arXiv:2608.09354v1, https://arxiv.org/abs/2608.09354. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09354.Distribution
public import Papers.arxiv_2608_09354.PaleyWiener

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_09354.MainTheorem

/-!
# Translational Tilings of Unbounded Density by Compactly Supported Schwartz Functions

Formalization of Section 3 (`\label{thm:tiling}`) of Anton Tselishchev's `arXiv:2608.09354v1`,
deducing from the crystalline Fourier identity `𝓕 δ_Λ = rhsDistribution` that for every target
level `w ∈ ℂ` there exists a nonzero compactly supported Schwartz function `f ∈ 𝓢(ℝ, ℂ)` tiling
`ℝ` everywhere along `Λ` at level `w`.

## Main declarations

* `Papers.«arxiv-2608.09354».exists_nonzero_compactSupport_schwartz_fourier_zero_ne`: existence of
  a nonzero compactly supported Schwartz seed `g ∈ 𝓢(ℝ, ℂ)` with `(𝓕 g) 0 ≠ 0`.
* `Papers.«arxiv-2608.09354».tilingKernelPre`, `hasCompactSupport_tilingKernelPre`,
  `fourier_tilingKernelPre`, `tilingKernelPre_ne_zero`: the eight-translate trigonometric
  multiplier convolution with `(𝓕 (tilingKernelPre g)) t = (𝓕 g) t * Φ(t)`.
* `Papers.«arxiv-2608.09354».antiderivSchwartz`, `hasCompactSupport_antiderivSchwartz`,
  `deriv_antiderivSchwartz`, `fourier_antiderivSchwartz_mul`: compactly supported Schwartz
  antiderivative for zero-mean compactly supported Schwartz functions.
* `Papers.«arxiv-2608.09354».tilesRealEverywhereAtLevel_of_rhsDistribution_fourier`,
  `Papers.«arxiv-2608.09354».exists_compactSupport_schwartz_tiling_of_fourier_eq`, and
  `Papers.«arxiv-2608.09354».exists_compactSupport_schwartz_tiling`: Theorem 1.2
  (`\label{thm:tiling}`), constructing compactly supported Schwartz tilers of `ℝ` along `Λ`
  at every level `w ∈ ℂ`.

## Source correspondence

From `cryst_and_tiling_v5.tex` (`arXiv:2608.09354v1`):
* Section 3, Case `w = 0` (lines 504–524): `tilingKernelPre`, `fourier_tilingKernelPre`,
  `tilingKernelPre_ne_zero`, `fourier_tilingKernelPre_eq_zero_of_mem_spectrumS`,
  `deriv_fourier_tilingKernelPre_zero`, `deriv_deriv_fourier_tilingKernelPre_zero`.
* Section 3, Case `w ≠ 0` (lines 526–554): `exists_nonzero_compactSupport_schwartz_fourier_zero_ne`,
  `antiderivSchwartz`, `fourier_antideriv_tilingKernelPre_properties`,
  `tilesRealEverywhereAtLevel_of_rhsDistribution_fourier`,
  `exists_compactSupport_schwartz_tiling_of_fourier_eq`, and
  `exists_compactSupport_schwartz_tiling`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Interval LineDeriv Pointwise SchwartzMap Topology

namespace Papers.arxiv_2608_09354

/-! ### 1. Nonzero Compactly Supported Schwartz Seed with Nonvanishing Mean -/

private lemma fourier_schwartz_zero_eq_integral (f : 𝓢(ℝ, ℂ)) :
    (𝓕 f) 0 = ∫ x : ℝ, f x := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp

/-- Existence of a nonzero compactly supported Schwartz function `g ∈ 𝓢(ℝ, ℂ)` whose Fourier
transform is nonzero at `0`. -/
theorem exists_nonzero_compactSupport_schwartz_fourier_zero_ne :
    ∃ g : 𝓢(ℝ, ℂ), g ≠ 0 ∧ HasCompactSupport (g : ℝ → ℂ) ∧ (𝓕 g) 0 ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := 1
      rOut := 2
      rIn_pos := zero_lt_one
      rIn_lt_rOut := one_lt_two }
  let g0 : ℝ → ℂ := Complex.ofReal ∘ (b : ℝ → ℝ)
  have hg0_supp : HasCompactSupport g0 := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hg0_smooth : ContDiff ℝ (⊤ : ℕ∞) g0 := Complex.ofRealCLM.contDiff.comp b.contDiff
  let g : 𝓢(ℝ, ℂ) := hg0_supp.toSchwartzMap hg0_smooth
  have hg_coe : (g : ℝ → ℂ) = g0 :=
    funext fun x ↦ HasCompactSupport.toSchwartzMap_toFun hg0_supp hg0_smooth x
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  have hg0 : g 0 = 1 := by
    rw [hg_coe]
    simp [g0, hb0]
  have hg_ne : g ≠ 0 := fun h ↦ by
    have : g 0 = 0 := by simp [h]
    rw [hg0] at this
    exact one_ne_zero this
  have hpos : 0 < ∫ x : ℝ, b x :=
    b.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      b.hasCompactSupport (fun _ ↦ b.nonneg)
      (by rw [hb0]; exact one_ne_zero : b 0 ≠ 0)
  have hf0 : (𝓕 g) 0 ≠ 0 := by
    rw [fourier_schwartz_zero_eq_integral]
    have hint : (∫ x : ℝ, g x) = ((∫ x : ℝ, b x : ℝ) : ℂ) := by
      have heq : (fun x : ℝ ↦ g x) = fun x : ℝ ↦ Complex.ofRealCLM (b x) := by
        ext x
        exact congrFun hg_coe x
      rw [heq, Complex.ofRealCLM.integral_comp_comm
        (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport)]
      rfl
    rw [hint]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  exact ⟨g, hg_ne, hg_coe.symm ▸ hg0_supp, hf0⟩

/-! ### 2. Eight-Translate Trigonometric Multiplier Convolution `tilingKernelPre` -/

/-- Real sign `±1` associated to a Boolean flag. -/
def trigSignVal (b : Bool) : ℝ := if b then 1 else -1

/-- Product of signs `ε₁ ε₂ ε₃ ∈ {-1, 1}` for a triple `s ∈ Bool × Bool × Bool`. -/
def trigSignProd (s : Bool × Bool × Bool) : ℂ :=
  ((trigSignVal s.1 * trigSignVal s.2.1 * trigSignVal s.2.2 : ℝ) : ℂ)

/-- Half-sum frequency shift `(ε₁ ω₁ + ε₂ ω₂ + ε₃ ω₃) / 2` for `s ∈ Bool × Bool × Bool`. -/
def trigShift (s : Bool × Bool × Bool) : ℝ :=
  (trigSignVal s.1 * omega1 + trigSignVal s.2.1 * omega2 + trigSignVal s.2.2 * omega3) / 2

private lemma sin_mul_sin_mul_sin_eq_sum (w₁ w₂ w₃ : ℂ) :
    Complex.sin w₁ * Complex.sin w₂ * Complex.sin w₃ =
      (Complex.I / 8) * ∑ s : Bool × Bool × Bool,
        trigSignProd s * Complex.exp (Complex.I *
          ((trigSignVal s.1 : ℂ) * w₁ + (trigSignVal s.2.1 : ℂ) * w₂ +
            (trigSignVal s.2.2 : ℂ) * w₃)) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, trigSignProd, trigSignVal,
    Bool.false_eq_true, ↓reduceIte]
  have h1 : Complex.I * ((1 : ℝ) * w₁ + (1 : ℝ) * w₂ + (1 : ℝ) * w₃) =
      w₁ * Complex.I + w₂ * Complex.I + w₃ * Complex.I := by push_cast; ring
  have h2 : Complex.I * ((1 : ℝ) * w₁ + (1 : ℝ) * w₂ + (-1 : ℝ) * w₃) =
      w₁ * Complex.I + w₂ * Complex.I + (-w₃ * Complex.I) := by push_cast; ring
  have h3 : Complex.I * ((1 : ℝ) * w₁ + (-1 : ℝ) * w₂ + (1 : ℝ) * w₃) =
      w₁ * Complex.I + (-w₂ * Complex.I) + w₃ * Complex.I := by push_cast; ring
  have h4 : Complex.I * ((1 : ℝ) * w₁ + (-1 : ℝ) * w₂ + (-1 : ℝ) * w₃) =
      w₁ * Complex.I + (-w₂ * Complex.I) + (-w₃ * Complex.I) := by push_cast; ring
  have h5 : Complex.I * ((-1 : ℝ) * w₁ + (1 : ℝ) * w₂ + (1 : ℝ) * w₃) =
      (-w₁ * Complex.I) + w₂ * Complex.I + w₃ * Complex.I := by push_cast; ring
  have h6 : Complex.I * ((-1 : ℝ) * w₁ + (1 : ℝ) * w₂ + (-1 : ℝ) * w₃) =
      (-w₁ * Complex.I) + w₂ * Complex.I + (-w₃ * Complex.I) := by push_cast; ring
  have h7 : Complex.I * ((-1 : ℝ) * w₁ + (-1 : ℝ) * w₂ + (1 : ℝ) * w₃) =
      (-w₁ * Complex.I) + (-w₂ * Complex.I) + w₃ * Complex.I := by push_cast; ring
  have h8 : Complex.I * ((-1 : ℝ) * w₁ + (-1 : ℝ) * w₂ + (-1 : ℝ) * w₃) =
      (-w₁ * Complex.I) + (-w₂ * Complex.I) + (-w₃ * Complex.I) := by push_cast; ring
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  simp only [Complex.exp_add, Complex.sin]
  push_cast
  calc ((Complex.exp (-w₁ * Complex.I) - Complex.exp (w₁ * Complex.I)) * Complex.I / 2) *
        ((Complex.exp (-w₂ * Complex.I) - Complex.exp (w₂ * Complex.I)) * Complex.I / 2) *
        ((Complex.exp (-w₃ * Complex.I) - Complex.exp (w₃ * Complex.I)) * Complex.I / 2)
      = -(Complex.I ^ 2 * Complex.I / 8) *
          ((Complex.exp (w₁ * Complex.I) - Complex.exp (-w₁ * Complex.I)) *
            (Complex.exp (w₂ * Complex.I) - Complex.exp (-w₂ * Complex.I)) *
            (Complex.exp (w₃ * Complex.I) - Complex.exp (-w₃ * Complex.I))) := by ring
    _ = (Complex.I / 8) *
          (1 * (Complex.exp (w₁ * Complex.I) * Complex.exp (w₂ * Complex.I) *
              Complex.exp (w₃ * Complex.I)) +
            -1 * (Complex.exp (w₁ * Complex.I) * Complex.exp (w₂ * Complex.I) *
              Complex.exp (-w₃ * Complex.I)) +
            (-1 * (Complex.exp (w₁ * Complex.I) * Complex.exp (-w₂ * Complex.I) *
              Complex.exp (w₃ * Complex.I)) +
              1 * (Complex.exp (w₁ * Complex.I) * Complex.exp (-w₂ * Complex.I) *
                Complex.exp (-w₃ * Complex.I))) +
            (-1 * (Complex.exp (-w₁ * Complex.I) * Complex.exp (w₂ * Complex.I) *
              Complex.exp (w₃ * Complex.I)) +
              1 * (Complex.exp (-w₁ * Complex.I) * Complex.exp (w₂ * Complex.I) *
                Complex.exp (-w₃ * Complex.I)) +
              (1 * (Complex.exp (-w₁ * Complex.I) * Complex.exp (-w₂ * Complex.I) *
                Complex.exp (w₃ * Complex.I)) +
                -1 * (Complex.exp (-w₁ * Complex.I) * Complex.exp (-w₂ * Complex.I) *
                  Complex.exp (-w₃ * Complex.I))))) := by
        rw [Complex.I_sq]
        ring
  norm_num

/-- Eight-translate linear combination `(i / 8) ∑_{ε ∈ {-1, 1}³} ε₁ ε₂ ε₃ g(· + c_ε)` in
`𝓢(ℝ, ℂ)` whose Fourier transform equals `(𝓕 g) * Φ` (`\eqref{eq:hdef}`). -/
def tilingKernelPre (g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  (Complex.I / 8) • ∑ s : Bool × Bool × Bool,
    trigSignProd s • g.compSubConstCLM ℂ (-trigShift s)

/-- Pointwise evaluation of `tilingKernelPre g`. -/
theorem tilingKernelPre_apply (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    tilingKernelPre g x =
      (Complex.I / 8) * ∑ s : Bool × Bool × Bool, trigSignProd s * g (x + trigShift s) := by
  simp [tilingKernelPre, sub_neg_eq_add]

/-- `tilingKernelPre g` has compact support whenever `g` has compact support. -/
theorem hasCompactSupport_tilingKernelPre {g : 𝓢(ℝ, ℂ)}
    (hg : HasCompactSupport (g : ℝ → ℂ)) :
    HasCompactSupport ((tilingKernelPre g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := by
  have heq : ((tilingKernelPre g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =
      fun x : ℝ ↦ (Complex.I / 8) *
        ∑ s : Bool × Bool × Bool, trigSignProd s * g (x + trigShift s) :=
    funext (tilingKernelPre_apply g)
  rw [heq]
  have hsum_supp : HasCompactSupport
      (fun x : ℝ ↦ ∑ s : Bool × Bool × Bool, trigSignProd s * g (x + trigShift s)) := by
    classical
    suffices h : ∀ S : Finset (Bool × Bool × Bool),
        HasCompactSupport (fun x : ℝ ↦ ∑ s ∈ S, trigSignProd s * g (x + trigShift s)) from
      h Finset.univ
    intro S
    induction S using Finset.induction_on with
    | empty =>
        exact HasCompactSupport.zero
    | insert a S ha ih =>
        have hterm : HasCompactSupport (fun x : ℝ ↦ trigSignProd a * g (x + trigShift a)) := by
          have htr : HasCompactSupport (fun x : ℝ ↦ g (x + trigShift a)) := by
            convert hg.comp_homeomorph (Homeomorph.subRight (-trigShift a)) using 1
            ext x
            simp [sub_neg_eq_add]
          exact htr.mul_left
        have hfn : (fun x : ℝ ↦ ∑ s ∈ insert a S, trigSignProd s * g (x + trigShift s)) =
            (fun x : ℝ ↦ trigSignProd a * g (x + trigShift a)) +
              (fun x : ℝ ↦ ∑ s ∈ S, trigSignProd s * g (x + trigShift s)) := by
          ext x
          simp [Finset.sum_insert ha]
        rw [hfn]
        exact hterm.add ih
  exact hsum_supp.mul_left

private lemma fourier_compSubConstCLM_neg (g : 𝓢(ℝ, ℂ)) (c t : ℝ) :
    (𝓕 (g.compSubConstCLM ℂ (-c))) t =
      Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * (t : ℂ)) * (𝓕 g) t := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have hsub :
      (∫ v : ℝ, Complex.exp (((-2 * Real.pi * v * t : ℝ) : ℂ) * Complex.I) •
        (g.compSubConstCLM ℂ (-c)) v) =
      ∫ u : ℝ, Complex.exp (((-2 * Real.pi * (u - c) * t : ℝ) : ℂ) * Complex.I) • g u := by
    have hshift := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun u : ℝ ↦ Complex.exp (((-2 * Real.pi * (u - c) * t : ℝ) : ℂ) * Complex.I) • g u) (-c)
    refine (integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)).trans hshift
    simp [sub_neg_eq_add]
  rw [hsub, ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  simp only [smul_eq_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

/-- Fourier transform of `tilingKernelPre g` (`\eqref{eq:hdef}`):
`(𝓕 (tilingKernelPre g)) t = (𝓕 g) t * Φ(t)`. -/
theorem fourier_tilingKernelPre (g : 𝓢(ℝ, ℂ)) (t : ℝ) :
    (𝓕 (tilingKernelPre g)) t = (𝓕 g) t * phiTrig t := by
  have hlin : (𝓕 (tilingKernelPre g)) t =
      (Complex.I / 8) * ∑ s : Bool × Bool × Bool,
        trigSignProd s * (𝓕 (g.compSubConstCLM ℂ (-trigShift s))) t := by
    simp [tilingKernelPre]
  rw [hlin]
  simp_rw [fourier_compSubConstCLM_neg]
  have hfac :
      (∑ s : Bool × Bool × Bool,
        trigSignProd s * (Complex.exp (2 * Real.pi * Complex.I * (trigShift s : ℂ) * (t : ℂ)) *
          (𝓕 g) t)) =
      (∑ s : Bool × Bool × Bool,
        trigSignProd s * Complex.exp (2 * Real.pi * Complex.I * (trigShift s : ℂ) * (t : ℂ))) *
        (𝓕 g) t := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hfac, phiTrig_def]
  dsimp only
  rw [sin_mul_sin_mul_sin_eq_sum]
  have hexp_eq :
      (∑ s : Bool × Bool × Bool,
        trigSignProd s * Complex.exp (2 * Real.pi * Complex.I * (trigShift s : ℂ) * (t : ℂ))) =
      ∑ s : Bool × Bool × Bool,
        trigSignProd s * Complex.exp (Complex.I *
          ((trigSignVal s.1 : ℂ) * (Real.pi * (omega1 : ℂ) * (t : ℂ)) +
            (trigSignVal s.2.1 : ℂ) * (Real.pi * (omega2 : ℂ) * (t : ℂ)) +
            (trigSignVal s.2.2 : ℂ) * (Real.pi * (omega3 : ℂ) * (t : ℂ)))) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 2
    rw [trigShift]
    push_cast
    ring
  rw [hexp_eq]
  ring

private lemma dense_compl_spectrumS : Dense (spectrumSᶜ : Set ℝ) := by
  rw [Metric.dense_iff]
  intro x r hr
  have hsub : Set.Ioo (x - r) (x + r) ⊆ Metric.ball x r := fun y hy ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hinf : (Set.Ioo (x - r) (x + r)).Infinite := Set.Ioo_infinite (by linarith)
  have hfin_Icc : (spectrumS ∩ Set.Icc (x - r) (x + r)).Finite := by
    let N0 : ℤ := ⌊x - r⌋
    let N1 : ℤ := ⌈x + r⌉
    have hcov : spectrumS ∩ Set.Icc (x - r) (x + r) ⊆
        ⋃ n ∈ Finset.Icc N0 N1, (spectrumS ∩ Set.Icc (n : ℝ) ((n : ℝ) + 1)) := by
      intro y ⟨hyS, hlo, hhi⟩
      have hceil : ⌊y⌋ ≤ N1 := Int.le_ceil_iff.mpr (by linarith [Int.floor_le y])
      refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨Int.floor_mono hlo, hceil⟩)
        ⟨hyS, Int.floor_le y, (Int.lt_floor_add_one y).le⟩
    refine Set.Finite.subset ((Finset.finite_toSet (Finset.Icc N0 N1)).biUnion fun n _ ↦ ?_) hcov
    by_cases hn : 0 ≤ n
    · lift n to ℕ using hn
      exact (spectrumS_inter_Icc_unit_ncard_le n).1
    · push Not at hn
      let m : ℕ := (-n - 1).toNat
      have hm_eq : (m : ℝ) = -(n : ℝ) - 1 := by
        have hcast : ((m : ℤ) : ℝ) = ((-n - 1 : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [Int.cast_natCast] at hcast
        push_cast at hcast
        exact hcast
      have hneg : spectrumS ∩ Set.Icc (n : ℝ) ((n : ℝ) + 1) ⊆
          Neg.neg '' (spectrumS ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1)) := by
        rintro y ⟨hyS, hlo, hhi⟩
        have hny : -y ∈ spectrumS := by
          have : -y ∈ -spectrumS := Set.mem_neg.mpr (by simpa using hyS)
          simpa using this
        exact ⟨-y, ⟨hny, by rw [hm_eq]; linarith, by rw [hm_eq]; linarith⟩, neg_neg y⟩
      exact ((spectrumS_inter_Icc_unit_ncard_le m).1.image _).subset hneg
  have hfin_Ioo : (spectrumS ∩ Set.Ioo (x - r) (x + r)).Finite :=
    hfin_Icc.subset (Set.inter_subset_inter_right _ Set.Ioo_subset_Icc_self)
  have hne : (Set.Ioo (x - r) (x + r) \ spectrumS).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact hinf (hfin_Ioo.subset (Set.subset_inter hempty Set.Subset.rfl))
  obtain ⟨y, hy_Ioo, hy_notS⟩ := hne
  exact ⟨y, hsub hy_Ioo, hy_notS⟩

/-- Non-vanishing of `tilingKernelPre g` whenever `g ≠ 0`. -/
theorem tilingKernelPre_ne_zero {g : 𝓢(ℝ, ℂ)} (hg : g ≠ 0) :
    tilingKernelPre g ≠ 0 := by
  intro hzero
  have hf_zero : 𝓕 g = 0 := by
    ext t
    have hclosed : IsClosed {u : ℝ | (𝓕 g) u = 0} :=
      isClosed_singleton.preimage (𝓕 g).continuous
    have hsub : (spectrumSᶜ : Set ℝ) ⊆ {u : ℝ | (𝓕 g) u = 0} := by
      intro u hu
      have hphi_ne : phiTrig (u : ℂ) ≠ 0 := by
        intro hphi_zero
        rw [phiTrig_eq_zero_iff] at hphi_zero
        rcases hphi_zero with ⟨s, hs, hsu⟩
        exact hu ((Complex.ofReal_injective hsu) ▸ hs)
      have hmul : (𝓕 g) u * phiTrig (u : ℂ) = 0 := by
        rw [← fourier_tilingKernelPre, hzero]
        simp
      exact (mul_eq_zero.mp hmul).resolve_right hphi_ne
    have huniv : {u : ℝ | (𝓕 g) u = 0} = Set.univ :=
      Set.Subset.antisymm (Set.subset_univ _)
        (dense_compl_spectrumS.closure_eq ▸ hclosed.closure_subset_iff.mpr hsub)
    exact Set.eq_univ_iff_forall.mp huniv t
  have hg_zero : g = 0 := by
    rw [← FourierTransform.fourierInv_fourier_eq (E := 𝓢(ℝ, ℂ)) (F := 𝓢(ℝ, ℂ)) g, hf_zero]
    ext x
    simp
  exact hg hg_zero

/-- `𝓕 (tilingKernelPre g)` vanishes at every point of `S`. -/
theorem fourier_tilingKernelPre_eq_zero_of_mem_spectrumS (g : 𝓢(ℝ, ℂ))
    {s : ℝ} (hs : s ∈ spectrumS) :
    (𝓕 (tilingKernelPre g)) s = 0 := by
  rw [fourier_tilingKernelPre, (phiTrig_eq_zero_iff (s : ℂ)).mpr ⟨s, hs, rfl⟩, mul_zero]

private lemma sin_pi_omega_differentiable (r : ℝ) :
    Differentiable ℝ (fun t : ℝ ↦ Complex.sin (Real.pi * (r : ℂ) * (t : ℂ))) :=
  (Complex.differentiable_sin.restrictScalars ℝ).comp
    ((differentiable_const _).mul Complex.ofRealCLM.differentiable)

private lemma hasDerivAt_mul_zero_of_zero {u v : ℝ → ℂ}
    (hu : DifferentiableAt ℝ u 0) (hv : DifferentiableAt ℝ v 0) (hu0 : u 0 = 0) (hv0 : v 0 = 0) :
    deriv (fun t : ℝ ↦ u t * v t) 0 = 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ u t * v t) (deriv u 0 * v 0 + u 0 * deriv v 0) 0 :=
    hu.hasDerivAt.mul hv.hasDerivAt
  rw [hu0, hv0, mul_zero, zero_mul, add_zero] at hd
  exact hd.deriv

/-- First derivative of `𝓕 (tilingKernelPre g)` vanishes at `0`. -/
theorem deriv_fourier_tilingKernelPre_zero (g : 𝓢(ℝ, ℂ)) :
    deriv (fun t : ℝ ↦ (𝓕 (tilingKernelPre g)) t) 0 = 0 := by
  have heq : (fun t : ℝ ↦ (𝓕 (tilingKernelPre g)) t) =
      fun t : ℝ ↦ ((𝓕 g) t * Complex.sin (Real.pi * (omega1 : ℂ) * (t : ℂ)) *
        Complex.sin (Real.pi * (omega2 : ℂ) * (t : ℂ))) *
        Complex.sin (Real.pi * (omega3 : ℂ) * (t : ℂ)) := by
    ext t
    rw [fourier_tilingKernelPre, phiTrig_def]
    ring
  rw [heq]
  have hs1 := sin_pi_omega_differentiable omega1
  have hs2 := sin_pi_omega_differentiable omega2
  have hs3 := sin_pi_omega_differentiable omega3
  have hu : DifferentiableAt ℝ (fun t : ℝ ↦
      (𝓕 g) t * Complex.sin (Real.pi * (omega1 : ℂ) * (t : ℂ)) *
        Complex.sin (Real.pi * (omega2 : ℂ) * (t : ℂ))) 0 :=
    (((𝓕 g).differentiableAt.mul hs1.differentiableAt).mul hs2.differentiableAt)
  exact hasDerivAt_mul_zero_of_zero hu hs3.differentiableAt (by simp) (by simp)

/-- Second derivative of `𝓕 (tilingKernelPre g)` vanishes at `0` (order `≥ 3`). -/
theorem deriv_deriv_fourier_tilingKernelPre_zero (g : 𝓢(ℝ, ℂ)) :
    deriv (deriv (fun t : ℝ ↦ (𝓕 (tilingKernelPre g)) t)) 0 = 0 := by
  let s1 : ℝ → ℂ := fun t : ℝ ↦ Complex.sin (Real.pi * (omega1 : ℂ) * (t : ℂ))
  let s2 : ℝ → ℂ := fun t : ℝ ↦ Complex.sin (Real.pi * (omega2 : ℂ) * (t : ℂ))
  let v : ℝ → ℂ := fun t : ℝ ↦ Complex.sin (Real.pi * (omega3 : ℂ) * (t : ℂ))
  let u₁ : ℝ → ℂ := fun t : ℝ ↦ (𝓕 g) t * s1 t
  let u : ℝ → ℂ := fun t : ℝ ↦ u₁ t * s2 t
  have hs1 : Differentiable ℝ s1 := sin_pi_omega_differentiable omega1
  have hs2 : Differentiable ℝ s2 := sin_pi_omega_differentiable omega2
  have hv_diff : Differentiable ℝ v := sin_pi_omega_differentiable omega3
  have hu₁_diff : Differentiable ℝ u₁ := (𝓕 g).differentiable.mul hs1
  have hu_diff : Differentiable ℝ u := hu₁_diff.mul hs2
  have hu0 : u 0 = 0 := by simp [u, s2]
  have hv0 : v 0 = 0 := by simp [v]
  have hdu0 : deriv u 0 = 0 :=
    hasDerivAt_mul_zero_of_zero hu₁_diff.differentiableAt hs2.differentiableAt
      (by simp [u₁, s1]) (by simp [s2])
  have heq1 : deriv (fun t : ℝ ↦ (𝓕 (tilingKernelPre g)) t) =
      fun t : ℝ ↦ deriv u t * v t + u t * deriv v t := by
    ext t
    have hfn : (fun x : ℝ ↦ (𝓕 (tilingKernelPre g)) x) = fun x : ℝ ↦ u x * v x := by
      ext x
      rw [fourier_tilingKernelPre, phiTrig_def]
      dsimp only [u, u₁, s1, s2, v]
      ring
    rw [hfn]
    exact (hu_diff.differentiableAt.hasDerivAt.mul hv_diff.differentiableAt.hasDerivAt).deriv
  rw [heq1]
  have hderiv_sin (r : ℝ) :
      deriv (fun t : ℝ ↦ Complex.sin (Real.pi * (r : ℂ) * (t : ℂ))) =
        fun t : ℝ ↦ Complex.cos (Real.pi * (r : ℂ) * (t : ℂ)) * ((Real.pi : ℂ) * (r : ℂ)) := by
    ext t
    have hd1 : HasDerivAt (fun x : ℝ ↦ (Real.pi : ℂ) * (r : ℂ) * (x : ℂ))
        ((Real.pi : ℂ) * (r : ℂ) * 1) t :=
      Complex.ofRealCLM.hasDerivAt.const_mul _
    have hd2 := (Complex.hasDerivAt_sin ((Real.pi : ℂ) * (r : ℂ) * (t : ℂ))).comp t hd1
    change deriv (Complex.sin ∘ fun x : ℝ ↦ (Real.pi : ℂ) * (r : ℂ) * (x : ℂ)) t = _
    simpa [mul_one] using hd2.deriv
  have hderiv_sin_diff (r : ℝ) :
      Differentiable ℝ (deriv (fun t : ℝ ↦ Complex.sin (Real.pi * (r : ℂ) * (t : ℂ)))) := by
    rw [hderiv_sin]
    exact ((Complex.differentiable_cos.restrictScalars ℝ).comp
      ((differentiable_const _).mul Complex.ofRealCLM.differentiable)).mul_const _
  have hfg_d2 : Differentiable ℝ (deriv (fun x : ℝ ↦ (𝓕 g) x)) :=
    (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp ((𝓕 g).smooth (1 + 1))).2.2).1
  have hdu_diff : DifferentiableAt ℝ (deriv u) 0 := by
    let du₁ : ℝ → ℂ := fun t : ℝ ↦
      deriv (fun x : ℝ ↦ (𝓕 g) x) t * s1 t + (𝓕 g) t * deriv s1 t
    have hdu₁_eq : deriv u₁ = du₁ := by
      ext t
      exact ((𝓕 g).differentiableAt.hasDerivAt.mul hs1.differentiableAt.hasDerivAt).deriv
    have hdu₁_diff : Differentiable ℝ du₁ :=
      (hfg_d2.mul hs1).add ((𝓕 g).differentiable.mul (hderiv_sin_diff omega1))
    have hdu_eq : deriv u = fun t : ℝ ↦ du₁ t * s2 t + u₁ t * deriv s2 t := by
      ext t
      have hd := ((hu₁_diff t).hasDerivAt.mul (hs2 t).hasDerivAt).deriv
      change deriv (u₁ * s2) t = _
      simpa [hdu₁_eq] using hd
    rw [hdu_eq]
    exact ((hdu₁_diff.mul hs2).add (hu₁_diff.mul (hderiv_sin_diff omega2))).differentiableAt
  have hdv_diff : DifferentiableAt ℝ (deriv v) 0 :=
    (hderiv_sin_diff omega3).differentiableAt
  have hd_add : deriv (fun t : ℝ ↦ deriv u t * v t + u t * deriv v t) 0 =
      deriv (fun t : ℝ ↦ deriv u t * v t) 0 + deriv (fun t : ℝ ↦ u t * deriv v t) 0 :=
    deriv_add (hdu_diff.mul hv_diff.differentiableAt) (hu_diff.differentiableAt.mul hdv_diff)
  have hd_u_dv : deriv (fun t : ℝ ↦ u t * deriv v t) 0 = 0 := by
    have hd := (hu_diff.differentiableAt.hasDerivAt.mul hdv_diff.hasDerivAt).deriv
    change deriv (u * deriv v) 0 = 0
    rw [hd, hu0, hdu0]
    ring
  rw [hd_add,
    hasDerivAt_mul_zero_of_zero hdu_diff hv_diff.differentiableAt hdu0 hv0,
    hd_u_dv, add_zero]

/-! ### 3. Compactly Supported Schwartz Antiderivative and Order-2 Analysis -/

/-- Radius `R > 0` enclosing `tsupport f` inside `(-R, R)` for compactly supported `f`. -/
def supportBoundRadius {f : 𝓢(ℝ, ℂ)} (hf : HasCompactSupport (f : ℝ → ℂ)) : ℝ :=
  max (Classical.choose (Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    hf.isCompact.isBounded)) 1 + 1

private lemma supportBoundRadius_pos {f : 𝓢(ℝ, ℂ)} (hf : HasCompactSupport (f : ℝ → ℂ)) :
    0 < supportBoundRadius hf := by
  dsimp only [supportBoundRadius]
  positivity

private lemma tsupport_subset_Ioo_supportBoundRadius {f : 𝓢(ℝ, ℂ)}
    (hf : HasCompactSupport (f : ℝ → ℂ)) :
    tsupport (f : ℝ → ℂ) ⊆ Set.Ioo (-supportBoundRadius hf) (supportBoundRadius hf) := by
  have hspec := Classical.choose_spec
    (Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hf.isCompact.isBounded)
  intro x hx
  have hcb := hspec hx
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hcb
  dsimp only [supportBoundRadius]
  have hmax : Classical.choose
      (Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hf.isCompact.isBounded) ≤
      max (Classical.choose
        (Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hf.isCompact.isBounded)) 1 :=
    le_max_left _ _
  exact ⟨by linarith [hcb.1], by linarith [hcb.2]⟩

/-- Raw antiderivative `x ↦ ∫ s in (-R)..x, f s` of a compactly supported Schwartz function `f`. -/
def rawAntideriv {f : 𝓢(ℝ, ℂ)} (hf : HasCompactSupport (f : ℝ → ℂ)) (x : ℝ) : ℂ :=
  ∫ s in (-supportBoundRadius hf)..x, f s

private lemma hasDerivAt_rawAntideriv {f : 𝓢(ℝ, ℂ)} (hf : HasCompactSupport (f : ℝ → ℂ)) (x : ℝ) :
    HasDerivAt (rawAntideriv hf) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (f.continuous.intervalIntegrable (-supportBoundRadius hf) x)
    (f.continuous.stronglyMeasurableAtFilter _ _)
    f.continuous.continuousAt

private lemma deriv_rawAntideriv {f : 𝓢(ℝ, ℂ)} (hf : HasCompactSupport (f : ℝ → ℂ)) :
    deriv (rawAntideriv hf) = (f : ℝ → ℂ) :=
  funext fun x ↦ (hasDerivAt_rawAntideriv hf x).deriv

lemma contDiff_rawAntideriv {f : 𝓢(ℝ, ℂ)} (hf : HasCompactSupport (f : ℝ → ℂ)) :
    ContDiff ℝ (⊤ : ℕ∞) (rawAntideriv hf) := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun x ↦ (hasDerivAt_rawAntideriv hf x).differentiableAt,
    (deriv_rawAntideriv hf).symm ▸ f.smooth ⊤⟩

lemma hasCompactSupport_rawAntideriv {f : 𝓢(ℝ, ℂ)} (hf : HasCompactSupport (f : ℝ → ℂ))
    (hint0 : ∫ x : ℝ, f x = 0) :
    HasCompactSupport (rawAntideriv hf) := by
  set R : ℝ := supportBoundRadius hf
  have hR_pos : 0 < R := supportBoundRadius_pos hf
  have htsupp : tsupport (f : ℝ → ℂ) ⊆ Set.Ioo (-R) R :=
    tsupport_subset_Ioo_supportBoundRadius hf
  have hsupp_sub : Function.support (rawAntideriv hf) ⊆ Set.Icc (-R) R := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hx_lo | hx_hi
    · have hzero : rawAntideriv hf x = 0 := by
        dsimp only [rawAntideriv, R]
        refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
        have hs_mem : s ∈ Set.Ioc x (-supportBoundRadius hf) := by
          rwa [Set.uIoc_comm, Set.uIoc_of_le (by dsimp only [R] at hx_lo; linarith)] at hs
        have hs_not : s ∉ tsupport (f : ℝ → ℂ) := fun hts ↦ by
          have := htsupp hts
          dsimp only [R] at this
          linarith [hs_mem.2, this.1]
        exact image_eq_zero_of_notMem_tsupport hs_not
      exact hx hzero
    · have hadj : rawAntideriv hf x =
          (∫ s in (-R)..R, f s) + ∫ s in R..x, f s :=
        (intervalIntegral.integral_add_adjacent_intervals
          (f.continuous.intervalIntegrable (-R) R)
          (f.continuous.intervalIntegrable R x)).symm
      have hfull : (∫ s in (-R)..R, f s) = 0 := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        have heq_univ : (∫ s in Set.Ioc (-R) R, f s) = ∫ s : ℝ, f s := by
          refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
          have hs_not : s ∉ tsupport (f : ℝ → ℂ) := fun hts ↦
            hs (Set.Ioo_subset_Ioc_self (htsupp hts))
          exact image_eq_zero_of_notMem_tsupport hs_not
        rw [heq_univ, hint0]
      have htail : (∫ s in R..x, f s) = 0 := by
        refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
        have hs_mem : s ∈ Set.Ioc R x := by
          rwa [Set.uIoc_of_le hx_hi.le] at hs
        have hs_not : s ∉ tsupport (f : ℝ → ℂ) := fun hts ↦ by
          have := htsupp hts
          linarith [hs_mem.1, this.2]
        exact image_eq_zero_of_notMem_tsupport hs_not
      rw [hadj, hfull, htail, add_zero] at hx
      exact hx rfl
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_sub

/-- Compactly supported Schwartz antiderivative `x ↦ ∫_{-∞}^x f(s) ds` of a compactly supported
Schwartz function `f ∈ 𝓢(ℝ, ℂ)` with zero integral. -/
def antiderivSchwartz (f : 𝓢(ℝ, ℂ)) (hf : HasCompactSupport (f : ℝ → ℂ))
    (hint0 : ∫ x : ℝ, f x = 0) : 𝓢(ℝ, ℂ) :=
  (hasCompactSupport_rawAntideriv hf hint0).toSchwartzMap (contDiff_rawAntideriv hf)

private lemma antiderivSchwartz_coe (f : 𝓢(ℝ, ℂ)) (hf : HasCompactSupport (f : ℝ → ℂ))
    (hint0 : ∫ x : ℝ, f x = 0) :
    ((antiderivSchwartz f hf hint0 : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = rawAntideriv hf :=
  funext fun x ↦ HasCompactSupport.toSchwartzMap_toFun
    (hasCompactSupport_rawAntideriv hf hint0) (contDiff_rawAntideriv hf) x

/-- `antiderivSchwartz f hf hint0` has compact support. -/
theorem hasCompactSupport_antiderivSchwartz (f : 𝓢(ℝ, ℂ)) (hf : HasCompactSupport (f : ℝ → ℂ))
    (hint0 : ∫ x : ℝ, f x = 0) :
    HasCompactSupport ((antiderivSchwartz f hf hint0 : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := by
  rw [antiderivSchwartz_coe]
  exact hasCompactSupport_rawAntideriv hf hint0

/-- Derivative identity `(antiderivSchwartz f hf hint0)' = f`. -/
theorem deriv_antiderivSchwartz (f : 𝓢(ℝ, ℂ)) (hf : HasCompactSupport (f : ℝ → ℂ))
    (hint0 : ∫ x : ℝ, f x = 0) :
    deriv ((antiderivSchwartz f hf hint0 : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = f := by
  rw [antiderivSchwartz_coe]
  exact deriv_rawAntideriv hf

/-- Fourier transform differentiation identity `2 π i t (𝓕 f₁)(t) = (𝓕 f)(t)` for
`f₁ = antiderivSchwartz f hf hint0`. -/
theorem fourier_antiderivSchwartz_mul (f : 𝓢(ℝ, ℂ)) (hf : HasCompactSupport (f : ℝ → ℂ))
    (hint0 : ∫ x : ℝ, f x = 0) (t : ℝ) :
    (2 * Real.pi * Complex.I * (t : ℂ)) * (𝓕 (antiderivSchwartz f hf hint0)) t = (𝓕 f) t := by
  set f₁ : 𝓢(ℝ, ℂ) := antiderivSchwartz f hf hint0
  have hline : ∂_{(1 : ℝ)} f₁ = f := by
    ext x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
    exact congrFun (deriv_antiderivSchwartz f hf hint0) x
  have hfour := congrFun (congrArg DFunLike.coe (SchwartzMap.fourier_lineDerivOp_eq f₁ (1 : ℝ))) t
  rw [hline] at hfour
  have hfour' : (𝓕 f) t =
      (2 * (Real.pi : ℂ) * Complex.I) •
        (SchwartzMap.smulLeftCLM ℂ (innerSL ℝ (1 : ℝ)) (𝓕 f₁)) t := by
    simpa [innerSL_apply_apply ℝ] using hfour
  rw [SchwartzMap.smulLeftCLM_apply_apply ((innerSL ℝ (1 : ℝ)).hasTemperateGrowth)] at hfour'
  simp only [innerSL_apply_apply ℝ, RCLike.inner_apply, conj_trivial, mul_one,
    Complex.real_smul, smul_eq_mul] at hfour'
  rw [mul_assoc]
  exact hfour'.symm

private lemma tendsto_sin_pi_omega_div {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ Complex.sin (Real.pi * (r : ℂ) * (t : ℂ)) / (t : ℂ))
      (𝓝[≠] 0) (𝓝 ((Real.pi : ℂ) * (r : ℂ))) := by
  have hc : (Real.pi : ℂ) * (r : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (Complex.ofReal_ne_zero.mpr hr.ne')
  have hmap : Tendsto (fun t : ℝ ↦ (Real.pi : ℂ) * (r : ℂ) * (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : ContinuousAt (fun t : ℝ ↦ (Real.pi : ℂ) * (r : ℂ) * (t : ℂ)) 0 :=
        (continuous_const.mul Complex.continuous_ofReal).continuousAt
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_ne_zero hc (Complex.ofReal_ne_zero.mpr ht)
  have hcomp := (Complex.tendsto_sin_div_nhdsNE_zero.comp hmap).mul_const ((Real.pi : ℂ) * (r : ℂ))
  rw [one_mul] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _ht
  dsimp only [Function.comp_apply]
  have hmul : (Real.pi : ℂ) * (r : ℂ) * (t : ℂ) = (t : ℂ) * ((Real.pi : ℂ) * (r : ℂ)) := by ring
  rw [hmul, ← div_div, div_mul_cancel₀ _ hc]

private lemma tendsto_phiTrig_div_cube :
    Tendsto (fun t : ℝ ↦ phiTrig (t : ℂ) / (t : ℂ) ^ 3)
      (𝓝[≠] 0) (𝓝 ((Real.pi : ℂ) ^ 3 * (omega1 : ℂ) * (omega2 : ℂ) * (omega3 : ℂ))) := by
  obtain ⟨hω1, hω2, hω3, _⟩ := omega_pos
  have hprod :=
    ((tendsto_sin_pi_omega_div hω1).mul (tendsto_sin_pi_omega_div hω2)).mul
      (tendsto_sin_pi_omega_div hω3)
  have hlim : ((Real.pi : ℂ) * (omega1 : ℂ)) * ((Real.pi : ℂ) * (omega2 : ℂ)) *
      ((Real.pi : ℂ) * (omega3 : ℂ)) =
      (Real.pi : ℂ) ^ 3 * (omega1 : ℂ) * (omega2 : ℂ) * (omega3 : ℂ) := by ring
  rw [hlim] at hprod
  refine hprod.congr fun t ↦ ?_
  rw [phiTrig_def]
  ring

private lemma tendsto_div_sq_half_second_deriv {H : ℝ → ℂ} (hH : ContDiff ℝ (1 + 1) H)
    (hH0 : H 0 = 0) (hdH0 : deriv H 0 = 0) :
    Tendsto (fun t : ℝ ↦ H t / (t : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 (deriv (deriv H) 0 / 2)) := by
  have hH1_cont : ContDiff ℝ 1 (deriv H) := (contDiff_succ_iff_deriv.mp hH).2.2
  have hH2_cont : Continuous (deriv (deriv H)) := (contDiff_one_iff_deriv.mp hH1_cont).2
  have hH_diff : Differentiable ℝ H := (contDiff_succ_iff_deriv.mp hH).1
  have hdH_diff : Differentiable ℝ (deriv H) := (contDiff_one_iff_deriv.mp hH1_cont).1
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hH2_cont.continuousAt ε hε
  refine ⟨δ, hδ_pos, fun {t} ht_ne ht_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ht_dist
  have ht_cne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_ne
  have hstep1 (u : ℝ) (hu_abs : |u| ≤ |t|) :
      ‖deriv H u - (u : ℂ) * deriv (deriv H) 0‖ ≤ ε * |u| := by
    have hftc : deriv H u - deriv H 0 = ∫ v in (0 : ℝ)..u, deriv (deriv H) v :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun v _ ↦ hdH_diff.differentiableAt.hasDerivAt)
        (hH2_cont.intervalIntegrable 0 u)).symm
    have hconst : (u : ℂ) * deriv (deriv H) 0 = ∫ _v in (0 : ℝ)..u, deriv (deriv H) 0 := by
      simp [intervalIntegral.integral_const]
    have hdiff_int : deriv H u - (u : ℂ) * deriv (deriv H) 0 =
        ∫ v in (0 : ℝ)..u, (deriv (deriv H) v - deriv (deriv H) 0) := by
      rw [hdH0, sub_zero] at hftc
      rw [hftc, hconst]
      exact (intervalIntegral.integral_sub (hH2_cont.intervalIntegrable 0 u)
        (continuous_const.intervalIntegrable 0 u)).symm
    rw [hdiff_int]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u)
      (f := fun v : ℝ ↦ deriv (deriv H) v - deriv (deriv H) 0) (C := ε) fun v hv ↦ by
        have hv_uIcc := Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hv)
        have hv_abs : |v| ≤ |u| := by
          rcases hv_uIcc with ⟨h0, hvu⟩ | ⟨huv, h0⟩
          · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hvu)]; exact hvu
          · rw [abs_of_nonpos h0, abs_of_nonpos (huv.trans h0)]; linarith
        have hv_dist : dist v 0 < δ := by
          rw [Real.dist_eq, sub_zero]
          exact (hv_abs.trans hu_abs).trans_lt ht_dist
        rw [← dist_eq_norm]
        exact (hδ hv_dist).le
    simpa only [sub_zero] using hle
  have hstep2 : ‖H t - ((t : ℂ) ^ 2 / 2) * deriv (deriv H) 0‖ ≤ ε * |t| ^ 2 / 2 := by
    have hftc : H t - H 0 = ∫ u in (0 : ℝ)..t, deriv H u :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ hH_diff.differentiableAt.hasDerivAt)
        ((contDiff_succ_iff_deriv.mp hH).2.2.continuous.intervalIntegrable 0 t)).symm
    have hquad : ((t : ℂ) ^ 2 / 2) * deriv (deriv H) 0 =
        ∫ u in (0 : ℝ)..t, (u : ℂ) * deriv (deriv H) 0 := by
      have hprim : ∀ u ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun x : ℝ ↦ ((x : ℂ) ^ 2 / 2) * deriv (deriv H) 0)
            ((u : ℂ) * deriv (deriv H) 0) u := by
        intro u _
        have hd_id : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
        have hd_sq : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ 2) (2 * (u : ℂ) ^ 1 * 1) u :=
          hd_id.pow 2
        refine ((hd_sq.div_const 2).mul_const (deriv (deriv H) 0)).congr_deriv ?_
        ring
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
        ((Complex.continuous_ofReal.mul continuous_const).intervalIntegrable 0 t)
      simpa using hint.symm
    have hdiff_int : H t - ((t : ℂ) ^ 2 / 2) * deriv (deriv H) 0 =
        ∫ u in (0 : ℝ)..t, (deriv H u - (u : ℂ) * deriv (deriv H) 0) := by
      rw [hH0, sub_zero] at hftc
      rw [hftc, hquad]
      exact (intervalIntegral.integral_sub
        ((contDiff_succ_iff_deriv.mp hH).2.2.continuous.intervalIntegrable 0 t)
        ((Complex.continuous_ofReal.mul continuous_const).intervalIntegrable 0 t)).symm
    rw [hdiff_int]
    rcases le_or_gt 0 t with ht0 | ht0
    · calc ‖∫ u in (0 : ℝ)..t, (deriv H u - (u : ℂ) * deriv (deriv H) 0)‖
          ≤ ∫ u in (0 : ℝ)..t, (ε * u) := by
            refine intervalIntegral.norm_integral_le_of_norm_le ht0
              (Filter.Eventually.of_forall fun u hu ↦ ?_)
              ((continuous_const.mul continuous_id).intervalIntegrable 0 t)
            have hu_nonneg : 0 ≤ u := hu.1.le
            have hu_abs : |u| ≤ |t| := by
              rw [abs_of_nonneg hu_nonneg, abs_of_nonneg ht0]
              exact hu.2
            calc ‖deriv H u - (u : ℂ) * deriv (deriv H) 0‖
                ≤ ε * |u| := hstep1 u hu_abs
              _ = ε * u := by rw [abs_of_nonneg hu_nonneg]
        _ = ε * (t ^ 2 / 2) := by
            rw [intervalIntegral.integral_const_mul, integral_id]
            ring
        _ = ε * |t| ^ 2 / 2 := by rw [abs_of_nonneg ht0]; ring
    · have hswap :
          ‖∫ u in (0 : ℝ)..t, (deriv H u - (u : ℂ) * deriv (deriv H) 0)‖ =
            ‖∫ u in t..0, (deriv H u - (u : ℂ) * deriv (deriv H) 0)‖ := by
        rw [intervalIntegral.integral_symm, norm_neg]
      rw [hswap]
      calc ‖∫ u in t..0, (deriv H u - (u : ℂ) * deriv (deriv H) 0)‖
          ≤ ∫ u in t..0, (ε * (-u)) := by
            refine intervalIntegral.norm_integral_le_of_norm_le ht0.le
              (Filter.Eventually.of_forall fun u hu ↦ ?_)
              ((continuous_const.mul continuous_neg).intervalIntegrable t 0)
            have hu_nonpos : u ≤ 0 := hu.2
            have hu_abs : |u| ≤ |t| := by
              rw [abs_of_nonpos hu_nonpos, abs_of_nonpos ht0.le]
              linarith [hu.1]
            calc ‖deriv H u - (u : ℂ) * deriv (deriv H) 0‖
                ≤ ε * |u| := hstep1 u hu_abs
              _ = ε * (-u) := by rw [abs_of_nonpos hu_nonpos]
        _ = ε * ((-t) ^ 2 / 2) := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, integral_id]
            ring
        _ = ε * |t| ^ 2 / 2 := by rw [abs_of_nonpos ht0.le]; ring
  rw [dist_eq_norm]
  have hdiv : H t / (t : ℂ) ^ 2 - deriv (deriv H) 0 / 2 =
      (H t - ((t : ℂ) ^ 2 / 2) * deriv (deriv H) 0) / (t : ℂ) ^ 2 := by
    field_simp [ht_cne]
  rw [hdiv, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have ht2_pos : 0 < |t| ^ 2 := sq_pos_of_ne_zero (abs_ne_zero.mpr ht_ne)
  calc ‖H t - ((t : ℂ) ^ 2 / 2) * deriv (deriv H) 0‖ / |t| ^ 2
      ≤ (ε * |t| ^ 2 / 2) / |t| ^ 2 := div_le_div_of_nonneg_right hstep2 ht2_pos.le
    _ = ε / 2 := by
        field_simp [ht2_pos.ne']
        simp [abs_ne_zero.mpr ht_ne]
    _ < ε := half_lt_self hε

/-- Spectral vanishing and exact order-2 nonvanishing at `0` for `𝓕 f₁`, where
`f₁ = antiderivSchwartz (tilingKernelPre g) ...` and `(𝓕 g) 0 ≠ 0`. -/
theorem fourier_antideriv_tilingKernelPre_properties (g : 𝓢(ℝ, ℂ))
    (hg : HasCompactSupport (g : ℝ → ℂ)) (hg0 : (𝓕 g) 0 ≠ 0) :
    let f₀ := tilingKernelPre g
    have hf₀_supp : HasCompactSupport (f₀ : ℝ → ℂ) := hasCompactSupport_tilingKernelPre hg
    have hint0 : ∫ x : ℝ, f₀ x = 0 := by
      rw [← fourier_schwartz_zero_eq_integral]
      exact fourier_tilingKernelPre_eq_zero_of_mem_spectrumS g
        (mem_spectrumS_iff.mpr (Or.inl ⟨0, by simp⟩))
    let f₁ := antiderivSchwartz f₀ hf₀_supp hint0
    (∀ s ∈ spectrumS, (𝓕 f₁) s = 0) ∧
      deriv (fun t : ℝ ↦ (𝓕 f₁) t) 0 = 0 ∧
      deriv (deriv (fun t : ℝ ↦ (𝓕 f₁) t)) 0 ≠ 0 := by
  intro f₀ hf₀_supp hint0 f₁
  set H : ℝ → ℂ := fun t : ℝ ↦ (𝓕 f₁) t
  have hH_smooth : ContDiff ℝ (1 + 1) H := (𝓕 f₁).smooth (1 + 1)
  have hH_rel (t : ℝ) :
      (2 * Real.pi * Complex.I * (t : ℂ)) * H t = (𝓕 g) t * phiTrig (t : ℂ) := by
    have h1 := fourier_antiderivSchwartz_mul f₀ hf₀_supp hint0 t
    have h2 := fourier_tilingKernelPre g t
    exact h1.trans h2
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hH0 : H 0 = 0 := by
    have hlim_lhs : Tendsto (fun t : ℝ ↦ 2 * Real.pi * Complex.I * (H t - H 0))
        (𝓝[≠] 0) (𝓝 0) := by
      have h0 : ContinuousAt (fun t : ℝ ↦ 2 * Real.pi * Complex.I * (H t - H 0)) 0 :=
        (continuous_const.mul ((𝓕 f₁).continuous.sub continuous_const)).continuousAt
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_rhs : Tendsto
        (fun t : ℝ ↦ (𝓕 g) t * (phiTrig (t : ℂ) / (t : ℂ) ^ 3) * (t : ℂ) ^ 2 -
          2 * Real.pi * Complex.I * H 0)
        (𝓝[≠] 0) (𝓝 (-(2 * Real.pi * Complex.I * H 0))) := by
      have h1 := (((𝓕 g).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
        tendsto_phiTrig_div_cube).mul
        (((Complex.continuous_ofReal.pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
      simpa using h1.sub tendsto_const_nhds
    have heq_fn :
        (fun t : ℝ ↦ 2 * Real.pi * Complex.I * (H t - H 0)) =ᶠ[𝓝[≠] 0]
        (fun t : ℝ ↦ (𝓕 g) t * (phiTrig (t : ℂ) / (t : ℂ) ^ 3) * (t : ℂ) ^ 2 -
          2 * Real.pi * Complex.I * H 0) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_cne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
      have hmul := hH_rel t
      have h1 : 2 * (Real.pi : ℂ) * Complex.I * (H t - H 0) =
          (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * H t) / (t : ℂ) -
            2 * (Real.pi : ℂ) * Complex.I * H 0 := by field_simp [ht_cne]
      rw [hmul] at h1
      have h2 : ((𝓕 g) t * phiTrig (t : ℂ)) / (t : ℂ) -
          2 * (Real.pi : ℂ) * Complex.I * H 0 =
          (𝓕 g) t * (phiTrig (t : ℂ) / (t : ℂ) ^ 3) * (t : ℂ) ^ 2 -
            2 * Real.pi * Complex.I * H 0 := by field_simp [ht_cne]
      exact h1.trans h2
    have hlim_eq : (0 : ℂ) = -(2 * Real.pi * Complex.I * H 0) :=
      tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' heq_fn.symm)
    have hprod0 : 2 * (Real.pi : ℂ) * Complex.I * H 0 = 0 := neg_eq_zero.mp hlim_eq.symm
    exact (mul_eq_zero.mp hprod0).resolve_left h2pi_ne
  have hdH0 : deriv H 0 = 0 := by
    have hslope : Tendsto (fun t : ℝ ↦ 2 * Real.pi * Complex.I * ((H t - H 0) / (t : ℂ)))
        (𝓝[≠] 0) (𝓝 (2 * Real.pi * Complex.I * deriv H 0)) := by
      have hd0_c : HasDerivAt H (deriv H 0) 0 := (𝓕 f₁).differentiableAt.hasDerivAt
      have hsl := hasDerivAt_iff_tendsto_slope.mp hd0_c
      have hrew : slope H 0 = fun t : ℝ ↦ (H t - H 0) / (t : ℂ) := by
        ext t
        rw [slope_def_module, sub_zero, Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]
      rw [hrew] at hsl
      exact hsl.const_mul _
    have hlim_rhs : Tendsto
        (fun t : ℝ ↦ (𝓕 g) t * (phiTrig (t : ℂ) / (t : ℂ) ^ 3) * (t : ℂ))
        (𝓝[≠] 0) (𝓝 0) := by
      have h1 := (((𝓕 g).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
        tendsto_phiTrig_div_cube).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      simpa using h1
    have heq_fn :
        (fun t : ℝ ↦ 2 * Real.pi * Complex.I * ((H t - H 0) / (t : ℂ))) =ᶠ[𝓝[≠] 0]
        (fun t : ℝ ↦ (𝓕 g) t * (phiTrig (t : ℂ) / (t : ℂ) ^ 3) * (t : ℂ)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_cne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
      have hmul := hH_rel t
      rw [hH0, sub_zero]
      have h1 : 2 * (Real.pi : ℂ) * Complex.I * (H t / (t : ℂ)) =
          (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * H t) / (t : ℂ) ^ 2 := by
        field_simp [ht_cne]
      rw [hmul] at h1
      have h2 : ((𝓕 g) t * phiTrig (t : ℂ)) / (t : ℂ) ^ 2 =
          (𝓕 g) t * (phiTrig (t : ℂ) / (t : ℂ) ^ 3) * (t : ℂ) := by
        field_simp [ht_cne]
      exact h1.trans h2
    have hlim_eq : 2 * (Real.pi : ℂ) * Complex.I * deriv H 0 = 0 :=
      tendsto_nhds_unique hslope (hlim_rhs.congr' heq_fn.symm)
    exact (mul_eq_zero.mp hlim_eq).resolve_left h2pi_ne
  have hd2H0 : deriv (deriv H) 0 ≠ 0 := by
    have hlim_lhs : Tendsto (fun t : ℝ ↦ 2 * Real.pi * Complex.I * (H t / (t : ℂ) ^ 2))
        (𝓝[≠] 0) (𝓝 (2 * Real.pi * Complex.I * (deriv (deriv H) 0 / 2))) :=
      (tendsto_div_sq_half_second_deriv hH_smooth hH0 hdH0).const_mul _
    have hlim_rhs : Tendsto
        (fun t : ℝ ↦ (𝓕 g) t * (phiTrig (t : ℂ) / (t : ℂ) ^ 3))
        (𝓝[≠] 0)
        (𝓝 ((𝓕 g) 0 * ((Real.pi : ℂ) ^ 3 * (omega1 : ℂ) * (omega2 : ℂ) * (omega3 : ℂ)))) :=
      ((𝓕 g).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
        tendsto_phiTrig_div_cube
    have heq_fn :
        (fun t : ℝ ↦ 2 * Real.pi * Complex.I * (H t / (t : ℂ) ^ 2)) =ᶠ[𝓝[≠] 0]
        (fun t : ℝ ↦ (𝓕 g) t * (phiTrig (t : ℂ) / (t : ℂ) ^ 3)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_cne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
      have hmul := hH_rel t
      have h1 : 2 * (Real.pi : ℂ) * Complex.I * (H t / (t : ℂ) ^ 2) =
          (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * H t) / (t : ℂ) ^ 3 := by
        field_simp [ht_cne]
      rw [hmul] at h1
      have h2 : ((𝓕 g) t * phiTrig (t : ℂ)) / (t : ℂ) ^ 3 =
          (𝓕 g) t * (phiTrig (t : ℂ) / (t : ℂ) ^ 3) := by ring
      exact h1.trans h2
    have hlim_eq :
        2 * (Real.pi : ℂ) * Complex.I * (deriv (deriv H) 0 / 2) =
          (𝓕 g) 0 * ((Real.pi : ℂ) ^ 3 * (omega1 : ℂ) * (omega2 : ℂ) * (omega3 : ℂ)) :=
      tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' heq_fn.symm)
    obtain ⟨hω1, hω2, hω3, _⟩ := omega_pos
    have hrhs_ne :
        (𝓕 g) 0 * ((Real.pi : ℂ) ^ 3 * (omega1 : ℂ) * (omega2 : ℂ) * (omega3 : ℂ)) ≠ 0 := by
      refine mul_ne_zero hg0 ?_
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero
        (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        (Complex.ofReal_ne_zero.mpr hω1.ne'))
        (Complex.ofReal_ne_zero.mpr hω2.ne'))
        (Complex.ofReal_ne_zero.mpr hω3.ne')
    intro hd2_zero
    rw [hd2_zero, zero_div, mul_zero] at hlim_eq
    exact hrhs_ne hlim_eq.symm
  refine ⟨fun s hs ↦ ?_, hdH0, hd2H0⟩
  by_cases hs0 : s = 0
  · subst hs0
    exact hH0
  · have hmul := hH_rel s
    rw [(phiTrig_eq_zero_iff (s : ℂ)).mpr ⟨s, hs, rfl⟩, mul_zero] at hmul
    have hs_cne : (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ)) ≠ 0 :=
      mul_ne_zero h2pi_ne (Complex.ofReal_ne_zero.mpr hs0)
    exact (mul_eq_zero.mp hmul).resolve_left hs_cne

/-! ### 4. Translation-Tiling Identity from `𝓕 δ_Λ = rhsDistribution` (Theorem 1.2) -/

private lemma fourierInv_reflect_shift (φ : 𝓢(ℝ, ℂ)) (y t : ℝ) :
    (𝓕⁻ ((φ.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv).compSubConstCLM ℂ y)) t =
      Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (t : ℂ)) * (𝓕 φ) t := by
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe]
  simp_rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  have hsub :
      (∫ v : ℝ, Complex.exp (((-2 * Real.pi * v * (-t) : ℝ) : ℂ) * Complex.I) •
        ((φ.compCLMOfContinuousLinearEquiv ℂ
          (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv).compSubConstCLM ℂ y) v) =
      ∫ u : ℝ, Complex.exp (((-2 * Real.pi * (y - u) * (-t) : ℝ) : ℂ) * Complex.I) • φ u := by
    have hneg_int := MeasureTheory.integral_neg_eq_self
      (fun u : ℝ ↦ Complex.exp (((-2 * Real.pi * (y - u) * (-t) : ℝ) : ℂ) * Complex.I) • φ u)
    have hshift := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun u : ℝ ↦ Complex.exp (((-2 * Real.pi * (u + y) * (-t) : ℝ) : ℂ) * Complex.I) • φ (-u)) y
    calc (∫ v : ℝ, Complex.exp (((-2 * Real.pi * v * (-t) : ℝ) : ℂ) * Complex.I) •
            ((φ.compCLMOfContinuousLinearEquiv ℂ
              (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv).compSubConstCLM ℂ y) v)
        = ∫ v : ℝ, Complex.exp (((-2 * Real.pi * (v - y + y) * (-t) : ℝ) : ℂ) * Complex.I) •
            φ (-(v - y)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
          simp
      _ = ∫ u : ℝ, Complex.exp (((-2 * Real.pi * (u + y) * (-t) : ℝ) : ℂ) * Complex.I) •
            φ (-u) := hshift
      _ = ∫ u : ℝ, Complex.exp (((-2 * Real.pi * (y - u) * (-t) : ℝ) : ℂ) * Complex.I) •
            φ u := by
          rw [← hneg_int]
          refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
          push_cast
          ring_nf
  rw [hsub, ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  simp only [smul_eq_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

private lemma deriv_deriv_exp_mul_zero {G : ℝ → ℂ} (hG : ContDiff ℝ (1 + 1) G)
    (hG0 : G 0 = 0) (hdG0 : deriv G 0 = 0) (y : ℝ) :
    deriv (deriv (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (t : ℂ)) * G t)) 0 =
      deriv (deriv G) 0 := by
  let e : ℝ → ℂ := fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (t : ℂ))
  have he_lin :
      ContDiff ℝ (1 + 1) (fun t : ℝ ↦ 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * (t : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  have he_smooth : ContDiff ℝ (1 + 1) e :=
    Complex.contDiff_exp.comp he_lin
  have he_diff : Differentiable ℝ e := (contDiff_succ_iff_deriv.mp he_smooth).1
  have hde_diff : Differentiable ℝ (deriv e) :=
    (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp he_smooth).2.2).1
  have hG_diff : Differentiable ℝ G := (contDiff_succ_iff_deriv.mp hG).1
  have hdG_diff : Differentiable ℝ (deriv G) :=
    (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hG).2.2).1
  have heq1 : deriv (fun t : ℝ ↦ e t * G t) = fun t : ℝ ↦ deriv e t * G t + e t * deriv G t := by
    ext t
    exact (he_diff.differentiableAt.hasDerivAt.mul hG_diff.differentiableAt.hasDerivAt).deriv
  rw [heq1]
  have hd_add : deriv (fun t : ℝ ↦ deriv e t * G t + e t * deriv G t) 0 =
      deriv (fun t : ℝ ↦ deriv e t * G t) 0 + deriv (fun t : ℝ ↦ e t * deriv G t) 0 :=
    deriv_add (hde_diff.differentiableAt.mul hG_diff.differentiableAt)
      (he_diff.differentiableAt.mul hdG_diff.differentiableAt)
  have hd_t1 : HasDerivAt (fun t : ℝ ↦ deriv e t * G t)
      (deriv (deriv e) 0 * G 0 + deriv e 0 * deriv G 0) 0 :=
    hde_diff.differentiableAt.hasDerivAt.mul hG_diff.differentiableAt.hasDerivAt
  have hd_t2 : HasDerivAt (fun t : ℝ ↦ e t * deriv G t)
      (deriv e 0 * deriv G 0 + e 0 * deriv (deriv G) 0) 0 :=
    he_diff.differentiableAt.hasDerivAt.mul hdG_diff.differentiableAt.hasDerivAt
  have he0 : e 0 = 1 := by simp [e]
  rw [hd_add, hd_t1.deriv, hd_t2.deriv, hG0, hdG0, he0]
  ring

/-- Pointwise everywhere translational tiling identity (`\eqref{eq:tiling_ident}`) deduced from
`𝓕 δ_Λ = rhsDistribution` for any Schwartz function `φ ∈ 𝓢(ℝ, ℂ)` whose Fourier transform
vanishes on `S` and has vanishing first derivative at `0`. -/
theorem tilesRealEverywhereAtLevel_of_rhsDistribution_fourier
    (hmain : 𝓕 deltaLambda = rhsDistribution)
    (φ : 𝓢(ℝ, ℂ))
    (hS : ∀ s ∈ spectrumS, (𝓕 φ) s = 0)
    (hd0 : deriv (fun t : ℝ ↦ (𝓕 φ) t) 0 = 0) :
    TilesRealEverywhereAtLevel φ lambdaSet (rhsDistribution (𝓕 φ)) := by
  intro y
  let ψ : 𝓢(ℝ, ℂ) :=
    (φ.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv).compSubConstCLM ℂ y
  have hψ_apply (x : ℝ) : ψ x = φ (y - x) := by
    simp [ψ]
  have hsum : Summable (fun l : ↥lambdaSet ↦ φ (y - l.1)) := by
    simpa only [hψ_apply] using summable_eval_lambdaSet ψ
  refine ⟨hsum, ?_⟩
  have htsum_eq : (∑' l : ↥lambdaSet, φ (y - l.1)) = deltaLambda ψ := by
    rw [deltaLambda_apply]
    refine tsum_congr fun l ↦ (hψ_apply l.1).symm
  rw [htsum_eq, ← FourierTransform.fourier_fourierInv_eq (E := 𝓢(ℝ, ℂ)) (F := 𝓢(ℝ, ℂ)) ψ]
  have hfour_eval : deltaLambda (𝓕 (𝓕⁻ ψ)) = (𝓕 deltaLambda) (𝓕⁻ ψ) := by
    rw [deltaLambda_apply, fourier_deltaLambda_apply]
  rw [hfour_eval, hmain, rhsDistribution_apply, rhsDistribution_apply]
  have hF_apply (t : ℝ) : (𝓕⁻ ψ) t =
      Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (t : ℂ)) * (𝓕 φ) t :=
    fourierInv_reflect_shift φ y t
  have hF0 : (𝓕⁻ ψ) 0 = (𝓕 φ) 0 := by
    rw [hF_apply]
    simp
  have hFd2 : deriv (deriv (fun t : ℝ ↦ (𝓕⁻ ψ) t)) 0 = deriv (deriv (fun t : ℝ ↦ (𝓕 φ) t)) 0 := by
    have hcoe : (fun t : ℝ ↦ (𝓕⁻ ψ) t) =
        fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (t : ℂ)) * (𝓕 φ) t :=
      funext hF_apply
    rw [hcoe]
    exact deriv_deriv_exp_mul_zero ((𝓕 φ).smooth (1 + 1))
      (hS 0 (mem_spectrumS_iff.mpr (Or.inl ⟨0, by simp⟩))) hd0 y
  have hseries_F : ∑' k : {k : ℤ // k ≠ 0}, rhsTerm (𝓕⁻ ψ) k = 0 := by
    have hterm : ∀ k : {k : ℤ // k ≠ 0}, rhsTerm (𝓕⁻ ψ) k = 0 := fun k ↦ by
      have hk1 : (𝓕⁻ ψ) (k.1 : ℝ) = 0 := by
        rw [hF_apply, hS (k.1 : ℝ) (mem_spectrumS_iff.mpr (Or.inl ⟨k.1, by simp [omega1_def]⟩)),
          mul_zero]
      have hk2 : (𝓕⁻ ψ) ((k.1 : ℝ) / omega2) = 0 := by
        rw [hF_apply, hS _ (mem_spectrumS_iff.mpr (Or.inr (Or.inl ⟨k.1, rfl⟩))), mul_zero]
      have hk3 : (𝓕⁻ ψ) ((k.1 : ℝ) / omega3) = 0 := by
        rw [hF_apply, hS _ (mem_spectrumS_iff.mpr (Or.inr (Or.inr ⟨k.1, rfl⟩))), mul_zero]
      simp [rhsTerm_def, hk1, hk2, hk3]
    simp_rw [hterm]
    exact tsum_zero
  have hseries_φ : ∑' k : {k : ℤ // k ≠ 0}, rhsTerm (𝓕 φ) k = 0 := by
    have hterm : ∀ k : {k : ℤ // k ≠ 0}, rhsTerm (𝓕 φ) k = 0 := fun k ↦ by
      have hk1 : (𝓕 φ) (k.1 : ℝ) = 0 :=
        hS (k.1 : ℝ) (mem_spectrumS_iff.mpr (Or.inl ⟨k.1, by simp [omega1_def]⟩))
      have hk2 : (𝓕 φ) ((k.1 : ℝ) / omega2) = 0 :=
        hS _ (mem_spectrumS_iff.mpr (Or.inr (Or.inl ⟨k.1, rfl⟩)))
      have hk3 : (𝓕 φ) ((k.1 : ℝ) / omega3) = 0 :=
        hS _ (mem_spectrumS_iff.mpr (Or.inr (Or.inr ⟨k.1, rfl⟩)))
      simp [rhsTerm_def, hk1, hk2, hk3]
    simp_rw [hterm]
    exact tsum_zero
  change -(1 / (8 * (Real.pi : ℂ) ^ 2 * (paramP : ℂ))) *
      deriv (deriv (fun t : ℝ ↦ (𝓕⁻ ψ) t)) 0 -
      ((paramQ : ℂ) / (24 * (paramP : ℂ))) * (𝓕⁻ ψ) 0 +
      ∑' k : {k : ℤ // k ≠ 0}, rhsTerm (𝓕⁻ ψ) k =
    -(1 / (8 * (Real.pi : ℂ) ^ 2 * (paramP : ℂ))) *
      deriv (deriv (fun t : ℝ ↦ (𝓕 φ) t)) 0 -
      ((paramQ : ℂ) / (24 * (paramP : ℂ))) * (𝓕 φ) 0 +
      ∑' k : {k : ℤ // k ≠ 0}, rhsTerm (𝓕 φ) k
  rw [hFd2, hF0, hseries_F, hseries_φ]

/-- **Theorem 1.2 (`\label{thm:tiling}`)**: assuming `𝓕 δ_Λ = rhsDistribution`, for every
complex level `w ∈ ℂ` there exists a nonzero compactly supported Schwartz function `f ∈ 𝓢(ℝ, ℂ)`
tiling `ℝ` everywhere along `Λ` at level `w`. -/
theorem exists_compactSupport_schwartz_tiling_of_fourier_eq
    (hmain : 𝓕 deltaLambda = rhsDistribution) (w : ℂ) :
    ∃ f : 𝓢(ℝ, ℂ), f ≠ 0 ∧ HasCompactSupport (f : ℝ → ℂ) ∧
      TilesRealEverywhereAtLevel f lambdaSet w := by
  obtain ⟨g, hg_ne, hg_supp, hg_f0⟩ := exists_nonzero_compactSupport_schwartz_fourier_zero_ne
  let f₀ : 𝓢(ℝ, ℂ) := tilingKernelPre g
  have hf₀_ne : f₀ ≠ 0 := tilingKernelPre_ne_zero hg_ne
  have hf₀_supp : HasCompactSupport (f₀ : ℝ → ℂ) := hasCompactSupport_tilingKernelPre hg_supp
  have hf₀_S : ∀ s ∈ spectrumS, (𝓕 f₀) s = 0 :=
    fun s hs ↦ fourier_tilingKernelPre_eq_zero_of_mem_spectrumS g hs
  have hf₀_d1 : deriv (fun t : ℝ ↦ (𝓕 f₀) t) 0 = 0 := deriv_fourier_tilingKernelPre_zero g
  have hf₀_d2 : deriv (deriv (fun t : ℝ ↦ (𝓕 f₀) t)) 0 = 0 :=
    deriv_deriv_fourier_tilingKernelPre_zero g
  by_cases hw : w = 0
  · subst hw
    have htile0 := tilesRealEverywhereAtLevel_of_rhsDistribution_fourier hmain f₀ hf₀_S hf₀_d1
    have hrhs0 : rhsDistribution (𝓕 f₀) = 0 := by
      rw [rhsDistribution_apply, hf₀_d2,
        hf₀_S 0 (mem_spectrumS_iff.mpr (Or.inl ⟨0, by simp⟩))]
      have hseries0 : ∑' k : {k : ℤ // k ≠ 0}, rhsTerm (𝓕 f₀) k = 0 := by
        have hterm : ∀ k : {k : ℤ // k ≠ 0}, rhsTerm (𝓕 f₀) k = 0 := fun k ↦ by
          have hk1 : (𝓕 f₀) (k.1 : ℝ) = 0 :=
            hf₀_S (k.1 : ℝ) (mem_spectrumS_iff.mpr (Or.inl ⟨k.1, by simp [omega1_def]⟩))
          have hk2 : (𝓕 f₀) ((k.1 : ℝ) / omega2) = 0 :=
            hf₀_S _ (mem_spectrumS_iff.mpr (Or.inr (Or.inl ⟨k.1, rfl⟩)))
          have hk3 : (𝓕 f₀) ((k.1 : ℝ) / omega3) = 0 :=
            hf₀_S _ (mem_spectrumS_iff.mpr (Or.inr (Or.inr ⟨k.1, rfl⟩)))
          simp [rhsTerm_def, hk1, hk2, hk3]
        simp_rw [hterm]
        exact tsum_zero
      rw [hseries0]
      ring
    rw [hrhs0] at htile0
    exact ⟨f₀, hf₀_ne, hf₀_supp, htile0⟩
  · have hint0 : ∫ x : ℝ, f₀ x = 0 := by
      rw [← fourier_schwartz_zero_eq_integral]
      exact hf₀_S 0 (mem_spectrumS_iff.mpr (Or.inl ⟨0, by simp⟩))
    let f₁ : 𝓢(ℝ, ℂ) := antiderivSchwartz f₀ hf₀_supp hint0
    have hf₁_supp : HasCompactSupport (f₁ : ℝ → ℂ) :=
      hasCompactSupport_antiderivSchwartz f₀ hf₀_supp hint0
    obtain ⟨hf₁_S, hf₁_d1, hf₁_d2⟩ :=
      fourier_antideriv_tilingKernelPre_properties g hg_supp hg_f0
    set w₀ : ℂ := rhsDistribution (𝓕 f₁)
    have hw₀_eq : w₀ =
        -(1 / (8 * (Real.pi : ℂ) ^ 2 * (paramP : ℂ))) *
          deriv (deriv (fun t : ℝ ↦ (𝓕 f₁) t)) 0 := by
      dsimp only [w₀]
      rw [rhsDistribution_apply, hf₁_S 0 (mem_spectrumS_iff.mpr (Or.inl ⟨0, by simp⟩))]
      have hseries0 : ∑' k : {k : ℤ // k ≠ 0}, rhsTerm (𝓕 f₁) k = 0 := by
        have hterm : ∀ k : {k : ℤ // k ≠ 0}, rhsTerm (𝓕 f₁) k = 0 := fun k ↦ by
          have hk1 : (𝓕 f₁) (k.1 : ℝ) = 0 :=
            hf₁_S (k.1 : ℝ) (mem_spectrumS_iff.mpr (Or.inl ⟨k.1, by simp [omega1_def]⟩))
          have hk2 : (𝓕 f₁) ((k.1 : ℝ) / omega2) = 0 :=
            hf₁_S _ (mem_spectrumS_iff.mpr (Or.inr (Or.inl ⟨k.1, rfl⟩)))
          have hk3 : (𝓕 f₁) ((k.1 : ℝ) / omega3) = 0 :=
            hf₁_S _ (mem_spectrumS_iff.mpr (Or.inr (Or.inr ⟨k.1, rfl⟩)))
          simp [rhsTerm_def, hk1, hk2, hk3]
        simp_rw [hterm]
        exact tsum_zero
      rw [hseries0]
      ring
    have hw₀_ne : w₀ ≠ 0 := by
      rw [hw₀_eq]
      refine mul_ne_zero (neg_ne_zero.mpr (one_div_ne_zero ?_)) hf₁_d2
      exact mul_ne_zero (mul_ne_zero (by norm_num)
        (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
        (Complex.ofReal_ne_zero.mpr paramP_pos.ne')
    have hf₁_ne : f₁ ≠ 0 := fun h ↦ by
      apply hf₁_d2
      have hfour0 : (fun t : ℝ ↦ (𝓕 f₁) t) = 0 := by
        ext t
        rw [h]
        simp
      rw [hfour0]
      simp
    set c : ℂ := w / w₀
    have hc_ne : c ≠ 0 := div_ne_zero hw hw₀_ne
    refine ⟨c • f₁, smul_ne_zero hc_ne hf₁_ne, hf₁_supp.smul_left, fun x ↦ ?_⟩
    have h1 := tilesRealEverywhereAtLevel_of_rhsDistribution_fourier hmain f₁ hf₁_S hf₁_d1 x
    refine ⟨(h1.1.const_smul c), ?_⟩
    have hsmul_tsum : (∑' l : ↥lambdaSet, (c • f₁) (x - l.1)) =
        c * ∑' l : ↥lambdaSet, f₁ (x - l.1) := by
      change (∑' l : ↥lambdaSet, c * f₁ (x - l.1)) = c * ∑' l : ↥lambdaSet, f₁ (x - l.1)
      exact h1.1.tsum_const_smul c
    rw [hsmul_tsum, h1.2]
    change (w / w₀) * w₀ = w
    exact div_mul_cancel₀ w hw₀_ne

/-- **Theorem 1.2 (`\label{thm:tiling}`)**: for every complex level `w ∈ ℂ` there exists a nonzero
compactly supported Schwartz function `f ∈ 𝓢(ℝ, ℂ)` tiling `ℝ` everywhere along `Λ` at level `w`. -/
theorem exists_compactSupport_schwartz_tiling (w : ℂ) :
    ∃ f : 𝓢(ℝ, ℂ), f ≠ 0 ∧ HasCompactSupport (f : ℝ → ℂ) ∧
      TilesRealEverywhereAtLevel f lambdaSet w :=
  exists_compactSupport_schwartz_tiling_of_fourier_eq fourier_deltaLambda_eq_rhsDistribution w

end Papers.arxiv_2608_09354
