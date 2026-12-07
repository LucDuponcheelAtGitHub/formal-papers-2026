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

public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Papers.arxiv_2608_09354.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tempered Distributions and Support Characterization for `arXiv:2608.09354v1`

Construction of the Dirac comb `δ_Λ` (`deltaLambda : 𝓢'(ℝ, ℂ)`) and the right-hand side spectral
distribution `rhsDistribution : 𝓢'(ℝ, ℂ)` of Theorem 1.1 (`\label{thm:cryst}`), unconditional
convergence of both series on `𝓢(ℝ, ℂ)`, exact computation of the distributional support
`Distribution.dsupport rhsDistribution = S`, and the Schwartz density reduction to functions with
compactly supported Fourier transform.

## Main declarations

* `Papers.«arxiv-2608.09354».summable_eval_lambdaSet`, `Papers.«arxiv-2608.09354».deltaLambda`:
  the counting measure `δ_Λ = ∑_{λ ∈ Λ} δ_λ` as a tempered distribution in `𝓢'(ℝ, ℂ)`.
* `Papers.«arxiv-2608.09354».summable_rhsTerm`,
  `Papers.«arxiv-2608.09354».rhsSeriesDistribution`, `Papers.«arxiv-2608.09354».rhsDistribution`:
  unconditional convergence of `∑_{k ≠ 0} (b_k f(k) + c_k f(k/√2) + d_k f(k/√3))` and definition
  of `-(1/(8π²P)) δ_0'' - (Q/(24P)) δ_0 + ∑_{k ≠ 0} (b_k δ_k + c_k δ_{k/√2} + d_k δ_{k/√3})`.
* `Papers.«arxiv-2608.09354».dsupport_rhsDistribution_eq_spectrumS`: proof that the distributional
  support of `rhsDistribution` equals `S = ℤ ∪ (1/√2)ℤ ∪ (1/√3)ℤ`.
* `Papers.«arxiv-2608.09354».fourier_deltaLambda_eq_rhs_of_eq_on_compactSupport_fourier`: reduction
  of `𝓕 δ_Λ = rhsDistribution` to test functions `F ∈ 𝓢(ℝ, ℂ)` with compactly supported `𝓕 F`.

## Source correspondence

From `cryst_and_tiling_v5.tex` (`arXiv:2608.09354v1`):
* Section 1.1 (lines 199–218): `deltaLambda` (`δ_Λ`).
* Theorem 1.1 (`\label{thm:cryst}`, lines 220–237) and Section 2.1 (lines 285–292):
  `rhsDistribution`, `summable_rhsTerm`, and `dsupport_rhsDistribution_eq_spectrumS`.
* Section 2.2 (lines 315–323): `fourier_deltaLambda_eq_rhs_of_eq_on_compactSupport_fourier`.
-/

@[expose] public section
noncomputable section

open scoped ContDiff FourierTransform SchwartzMap Topology

namespace Papers.arxiv_2608_09354

/-! ### 1. Dyadic Shell Bounds and `δ_Λ : 𝓢'(ℝ, ℂ)` -/

private lemma one_le_abs_of_mem_lambdaSet {x : ℝ} (hx : x ∈ lambdaSet) : 1 ≤ |x| := by
  rcases mem_lambdaSet_iff.mp hx with hx1 | hx2
  · have h := one_le_of_mem_lambdaOne hx1
    rwa [abs_of_pos (zero_lt_one.trans_le h)]
  · have h := one_le_of_mem_lambdaOne hx2
    rw [← abs_neg, abs_of_pos (zero_lt_one.trans_le h)]
    exact h

private def lambdaShell (m : ℕ) : Set ↥lambdaSet :=
  {x : ↥lambdaSet | (m : ℝ) ≤ |x.1| ∧ |x.1| < (m : ℝ) + 1}

private lemma lambdaShell_finite_and_ncard (m : ℕ) :
    (lambdaShell m).Finite ∧ (lambdaShell m).ncard ≤ 16 * (m + 1) ^ 3 := by
  have hm1_real : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hfin_box : (lambdaSet ∩ Set.Icc (-(((m + 1 : ℕ) : ℝ))) (((m + 1 : ℕ) : ℝ))).Finite :=
    (ncard_lambdaSet_inter_Icc_le (((m + 1 : ℕ) : ℝ))).1
  have hcard_box :
      ((lambdaSet ∩ Set.Icc (-(((m + 1 : ℕ) : ℝ))) (((m + 1 : ℕ) : ℝ))).ncard : ℝ) ≤
        16 * (((m + 1 : ℕ) : ℝ)) ^ 3 :=
    ncard_lambdaSet_inter_Icc_le_sixteen_mul_cube hm1_real
  have hsub : Subtype.val '' (lambdaShell m) ⊆
      lambdaSet ∩ Set.Icc (-(((m + 1 : ℕ) : ℝ))) (((m + 1 : ℕ) : ℝ)) := by
    rintro _ ⟨x, ⟨_, hhi⟩, rfl⟩
    refine ⟨x.2, ?_, ?_⟩
    · have h1 := neg_abs_le x.1
      push_cast
      linarith
    · have h2 := le_abs_self x.1
      push_cast
      linarith
  have hfin_img : (Subtype.val '' (lambdaShell m)).Finite := hfin_box.subset hsub
  have hfin : (lambdaShell m).Finite := hfin_img.of_finite_image Subtype.val_injective.injOn
  refine ⟨hfin, ?_⟩
  have hncard_le : (lambdaShell m).ncard ≤
      (lambdaSet ∩ Set.Icc (-(((m + 1 : ℕ) : ℝ))) (((m + 1 : ℕ) : ℝ))).ncard := by
    calc (lambdaShell m).ncard
        = (Subtype.val '' (lambdaShell m)).ncard :=
            (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (lambdaSet ∩ Set.Icc (-(((m + 1 : ℕ) : ℝ))) (((m + 1 : ℕ) : ℝ))).ncard :=
            Set.ncard_le_ncard hsub hfin_box
  have hncard_real : ((lambdaShell m).ncard : ℝ) ≤ 16 * (((m + 1 : ℕ) : ℝ)) ^ 3 :=
    (Nat.cast_le.mpr hncard_le).trans hcard_box
  exact_mod_cast hncard_real

private lemma norm_eval_le_seminorm_five_div (f : 𝓢(ℝ, ℂ)) {m : ℕ} (hm : 1 ≤ m)
    {x : ↥lambdaSet} (hx : x ∈ lambdaShell m) :
    ‖f x.1‖ ≤ SchwartzMap.seminorm ℂ 5 0 f / (m : ℝ) ^ 5 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm5_pos : (0 : ℝ) < (m : ℝ) ^ 5 := pow_pos hm_pos 5
  rw [le_div_iff₀ hm5_pos, mul_comm]
  have hsem : ‖x.1‖ ^ 5 * ‖f x.1‖ ≤ SchwartzMap.seminorm ℂ 5 0 f := by
    simpa using SchwartzMap.le_seminorm ℂ 5 0 f x.1
  have hpow : (m : ℝ) ^ 5 ≤ ‖x.1‖ ^ 5 := by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ hm_pos.le hx.1 5
  exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans hsem

private lemma tsum_lambdaShell_le (f : 𝓢(ℝ, ℂ)) {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun x : ↥(lambdaShell m) ↦ ‖f x.1.1‖) ∧
      ∑' x : ↥(lambdaShell m), ‖f x.1.1‖ ≤
        (128 : ℝ) / (m : ℝ) ^ 2 * SchwartzMap.seminorm ℂ 5 0 f := by
  have hshell := lambdaShell_finite_and_ncard m
  have : Finite ↥(lambdaShell m) := hshell.1
  refine ⟨Summable.of_finite, ?_⟩
  have hsum_le : ∑' x : ↥(lambdaShell m), ‖f x.1.1‖ ≤
      ∑' _x : ↥(lambdaShell m), (SchwartzMap.seminorm ℂ 5 0 f / (m : ℝ) ^ 5) :=
    Summable.tsum_le_tsum (fun x ↦ norm_eval_le_seminorm_five_div f hm x.2)
      Summable.of_finite Summable.of_finite
  rw [tsum_const, Nat.card_coe_set_eq, nsmul_eq_mul] at hsum_le
  have hcard_real : ((lambdaShell m).ncard : ℝ) ≤ 16 * ((m : ℝ) + 1) ^ 3 := by
    exact_mod_cast hshell.2
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcube : ((m : ℝ) + 1) ^ 3 ≤ 8 * (m : ℝ) ^ 3 := by
    have h2m : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
    calc ((m : ℝ) + 1) ^ 3 ≤ (2 * (m : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) h2m 3
      _ = 8 * (m : ℝ) ^ 3 := by ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hsem_nn : 0 ≤ SchwartzMap.seminorm ℂ 5 0 f := apply_nonneg _ _
  calc ∑' x : ↥(lambdaShell m), ‖f x.1.1‖
      ≤ ((lambdaShell m).ncard : ℝ) * (SchwartzMap.seminorm ℂ 5 0 f / (m : ℝ) ^ 5) := hsum_le
    _ ≤ (16 * ((m : ℝ) + 1) ^ 3) * (SchwartzMap.seminorm ℂ 5 0 f / (m : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_right hcard_real (by positivity)
    _ ≤ (16 * (8 * (m : ℝ) ^ 3)) * (SchwartzMap.seminorm ℂ 5 0 f / (m : ℝ) ^ 5) := by
          gcongr
    _ = (128 : ℝ) / (m : ℝ) ^ 2 * SchwartzMap.seminorm ℂ 5 0 f := by
          have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
          field_simp [hm_ne]
          ring

private lemma summable_one_div_nat_sq : Summable (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ 2) :=
  (Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two

private lemma fiber_tsum_norm_le (f : 𝓢(ℝ, ℂ)) (m : ℕ) :
    Summable (fun x : {x : ↥lambdaSet // ⌊|x.1|⌋₊ = m} ↦ ‖f x.1.1‖) ∧
      (∑' x : {x : ↥lambdaSet // ⌊|x.1|⌋₊ = m}, ‖f x.1.1‖) ≤
        (128 : ℝ) / (m : ℝ) ^ 2 * SchwartzMap.seminorm ℂ 5 0 f := by
  classical
  by_cases hm : m = 0
  · subst hm
    have h_empty : IsEmpty {x : ↥lambdaSet // ⌊|x.1|⌋₊ = 0} := by
      refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
      have h1 : (1 : ℝ) ≤ |x.1| := one_le_abs_of_mem_lambdaSet x.2
      have hlt : |x.1| < 1 := by
        have := Nat.lt_floor_add_one |x.1|
        rw [hx] at this
        simpa using this
      linarith
    exact ⟨Summable.of_finite, by simp⟩
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    let emb : {x : ↥lambdaSet // ⌊|x.1|⌋₊ = m} → ↥(lambdaShell m) :=
      fun ⟨x, hx⟩ ↦ ⟨x, ⟨hx ▸ Nat.floor_le (abs_nonneg x.1), by
        have := Nat.lt_floor_add_one |x.1|
        rw [hx] at this
        exact this⟩⟩
    have hemb_inj : Function.Injective emb := by
      rintro ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ h
      exact Subtype.ext (Subtype.mk.inj h)
    have hshell := tsum_lambdaShell_le f hm1
    let instCod : Fintype ↥(lambdaShell m) := (lambdaShell_finite_and_ncard m).1.fintype
    let instDom : Fintype {x : ↥lambdaSet // ⌊|x.1|⌋₊ = m} :=
      @Fintype.ofInjective _ _ instCod emb hemb_inj
    have hfin_dom : Finite {x : ↥lambdaSet // ⌊|x.1|⌋₊ = m} :=
      @Finite.of_fintype _ instDom
    refine ⟨@Summable.of_finite _ _ _ _ _ hfin_dom _ _, ?_⟩
    have hle_shell :
        (∑' x : {x : ↥lambdaSet // ⌊|x.1|⌋₊ = m}, ‖f x.1.1‖) ≤
          ∑' y : ↥(lambdaShell m), ‖f y.1.1‖ := by
      rw [tsum_eq_sum (s := @Finset.univ _ instDom)
          (fun x hx ↦ (hx (@Finset.mem_univ _ instDom x)).elim),
        tsum_eq_sum (s := @Finset.univ _ instCod)
          (fun y hy ↦ (hy (@Finset.mem_univ _ instCod y)).elim)]
      have himg :
          ∑ y ∈ (@Finset.univ _ instDom).image emb, ‖f y.1.1‖ =
            ∑ x ∈ @Finset.univ _ instDom, ‖f (emb x).1.1‖ :=
        Finset.sum_image hemb_inj.injOn
      have hsub_sum :
          ∑ y ∈ (@Finset.univ _ instDom).image emb, ‖f y.1.1‖ ≤
            ∑ y ∈ @Finset.univ _ instCod, ‖f y.1.1‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ norm_nonneg _
      calc ∑ x ∈ @Finset.univ _ instDom, ‖f x.1.1‖
          = ∑ x ∈ @Finset.univ _ instDom, ‖f (emb x).1.1‖ := rfl
        _ = ∑ y ∈ (@Finset.univ _ instDom).image emb, ‖f y.1.1‖ := himg.symm
        _ ≤ ∑ y ∈ @Finset.univ _ instCod, ‖f y.1.1‖ := hsub_sum
    exact hle_shell.trans hshell.2

/-- Absolute summability of `f` over `Λ` for every Schwartz function `f ∈ 𝓢(ℝ, ℂ)`. -/
theorem summable_norm_eval_lambdaSet (f : 𝓢(ℝ, ℂ)) :
    Summable (fun x : ↥lambdaSet ↦ ‖f x.1‖) := by
  let idx : ↥lambdaSet → ℕ := fun x ↦ ⌊|x.1|⌋₊
  rw [← (Equiv.sigmaFiberEquiv idx).summable_iff]
  have hmaj : Summable (fun m : ℕ ↦ (128 : ℝ) / (m : ℝ) ^ 2 * SchwartzMap.seminorm ℂ 5 0 f) := by
    have h1 := summable_one_div_nat_sq.mul_left (128 * SchwartzMap.seminorm ℂ 5 0 f)
    convert h1 using 1
    ext m
    ring
  exact (summable_sigma_of_nonneg
    (f := fun p : Σ m : ℕ, {x : ↥lambdaSet // idx x = m} ↦ ‖f p.2.1.1‖)
    (fun _ ↦ norm_nonneg _)).mpr
    ⟨fun m ↦ (fiber_tsum_norm_le f m).1,
     Summable.of_nonneg_of_le (fun m ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
       (fun m ↦ (fiber_tsum_norm_le f m).2) hmaj⟩

/-- Unconditional summability of `f` over `Λ` for every Schwartz function `f ∈ 𝓢(ℝ, ℂ)`. -/
theorem summable_eval_lambdaSet (f : 𝓢(ℝ, ℂ)) :
    Summable (fun x : ↥lambdaSet ↦ f x.1) :=
  (summable_norm_eval_lambdaSet f).of_norm

/-- Seminorm domination bound for `∑_{λ ∈ Λ} f(λ)` on `𝓢(ℝ, ℂ)`. -/
theorem norm_tsum_eval_lambdaSet_le (f : 𝓢(ℝ, ℂ)) :
    ‖∑' x : ↥lambdaSet, f x.1‖ ≤
      (128 * ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ 2) *
        ({(5, 0)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f := by
  let idx : ↥lambdaSet → ℕ := fun x ↦ ⌊|x.1|⌋₊
  have hnorm_le : ‖∑' x : ↥lambdaSet, f x.1‖ ≤ ∑' x : ↥lambdaSet, ‖f x.1‖ :=
    norm_tsum_le_tsum_norm (summable_norm_eval_lambdaSet f)
  have hsigma : ∑' x : ↥lambdaSet, ‖f x.1‖ =
      ∑' m : ℕ, ∑' x : {x : ↥lambdaSet // idx x = m}, ‖f x.1.1‖ := by
    rw [← (Equiv.sigmaFiberEquiv idx).tsum_eq]
    exact ((summable_norm_eval_lambdaSet f).comp_injective
      (Equiv.sigmaFiberEquiv idx).injective).tsum_sigma
  have hmaj : Summable (fun m : ℕ ↦ (128 : ℝ) / (m : ℝ) ^ 2 * SchwartzMap.seminorm ℂ 5 0 f) := by
    have h1 := summable_one_div_nat_sq.mul_left (128 * SchwartzMap.seminorm ℂ 5 0 f)
    convert h1 using 1
    ext m
    ring
  have hsum_fib : Summable (fun m : ℕ ↦ ∑' x : {x : ↥lambdaSet // idx x = m}, ‖f x.1.1‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ (fiber_tsum_norm_le f m).2) hmaj
  have htsum_bound :
      (∑' m : ℕ, ∑' x : {x : ↥lambdaSet // idx x = m}, ‖f x.1.1‖) ≤
        ∑' m : ℕ, (128 : ℝ) / (m : ℝ) ^ 2 * SchwartzMap.seminorm ℂ 5 0 f :=
    Summable.tsum_le_tsum (fun m ↦ (fiber_tsum_norm_le f m).2) hsum_fib hmaj
  have hrhs_eq :
      (∑' m : ℕ, (128 : ℝ) / (m : ℝ) ^ 2 * SchwartzMap.seminorm ℂ 5 0 f) =
        (128 * ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ 2) *
          ({(5, 0)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f := by
    simp only [Finset.sup_singleton, SchwartzMap.schwartzSeminormFamily_apply]
    have hrew : (fun m : ℕ ↦ (128 : ℝ) / (m : ℝ) ^ 2 * SchwartzMap.seminorm ℂ 5 0 f) =
        fun m : ℕ ↦ (128 * SchwartzMap.seminorm ℂ 5 0 f) * ((1 : ℝ) / (m : ℝ) ^ 2) := by
      ext m; ring
    rw [hrew, tsum_mul_left]
    ring
  calc ‖∑' x : ↥lambdaSet, f x.1‖
      ≤ ∑' x : ↥lambdaSet, ‖f x.1‖ := hnorm_le
    _ = ∑' m : ℕ, ∑' x : {x : ↥lambdaSet // idx x = m}, ‖f x.1.1‖ := hsigma
    _ ≤ ∑' m : ℕ, (128 : ℝ) / (m : ℝ) ^ 2 * SchwartzMap.seminorm ℂ 5 0 f := htsum_bound
    _ = (128 * ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ 2) *
          ({(5, 0)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f := hrhs_eq

/-- Continuous linear functional `f ↦ ∑_{λ ∈ Λ} f(λ)` on `𝓢(ℝ, ℂ)`. -/
def deltaLambdaCLM : 𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
  SchwartzMap.mkCLMtoNormedSpace
    (fun f ↦ ∑' x : ↥lambdaSet, f x.1)
    (fun f g ↦ (summable_eval_lambdaSet f).tsum_add (summable_eval_lambdaSet g))
    (fun a f ↦ (summable_eval_lambdaSet f).tsum_const_smul a)
    ⟨{(5, 0)}, 128 * ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ 2,
      mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ by positivity),
      norm_tsum_eval_lambdaSet_le⟩

/-- The counting Dirac comb `δ_Λ = ∑_{λ ∈ Λ} δ_λ` as a tempered distribution in `𝓢'(ℝ, ℂ)`. -/
def deltaLambda : 𝓢'(ℝ, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(ℝ, ℂ) ℂ deltaLambdaCLM

/-- Evaluation of `δ_Λ` on a Schwartz function `f ∈ 𝓢(ℝ, ℂ)`. -/
@[simp]
theorem deltaLambda_apply (f : 𝓢(ℝ, ℂ)) :
    deltaLambda f = ∑' x : ↥lambdaSet, f x.1 :=
  rfl

/-- Evaluation of the distributional Fourier transform `𝓕 δ_Λ` on `F ∈ 𝓢(ℝ, ℂ)`. -/
theorem fourier_deltaLambda_apply (F : 𝓢(ℝ, ℂ)) :
    (𝓕 deltaLambda) F = ∑' x : ↥lambdaSet, (𝓕 F) x.1 :=
  rfl

/-! ### 2. Unconditional Convergence of the Right-Hand Side Series in `𝓢'(ℝ, ℂ)` -/

/-- The `k`-th spectral summand `b_k f(k) + c_k f(k/√2) + d_k f(k/√3)` for `k ≠ 0`. -/
def rhsTerm (f : 𝓢(ℝ, ℂ)) (k : {k : ℤ // k ≠ 0}) : ℂ :=
  (coeffB k.1 : ℂ) * f (k.1 : ℝ) +
    (coeffC k.1 : ℂ) * f ((k.1 : ℝ) / omega2) +
    (coeffD k.1 : ℂ) * f ((k.1 : ℝ) / omega3)

/-- Definitional equality for `rhsTerm`. -/
theorem rhsTerm_def (f : 𝓢(ℝ, ℂ)) (k : {k : ℤ // k ≠ 0}) :
    rhsTerm f k = (coeffB k.1 : ℂ) * f (k.1 : ℝ) +
      (coeffC k.1 : ℂ) * f ((k.1 : ℝ) / omega2) +
      (coeffD k.1 : ℂ) * f ((k.1 : ℝ) / omega3) :=
  rfl

private lemma norm_eval_div_le (f : 𝓢(ℝ, ℂ)) {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ 2)
    {k : ℤ} (hk : k ≠ 0) :
    ‖f ((k : ℝ) / r)‖ ≤ 16 * SchwartzMap.seminorm ℂ 4 0 f / (k : ℝ) ^ 4 := by
  have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hk4_pos : (0 : ℝ) < (k : ℝ) ^ 4 := by positivity
  rw [le_div_iff₀ hk4_pos, mul_comm]
  have hsem : ‖(k : ℝ) / r‖ ^ 4 * ‖f ((k : ℝ) / r)‖ ≤ SchwartzMap.seminorm ℂ 4 0 f := by
    simpa using SchwartzMap.le_seminorm ℂ 4 0 f ((k : ℝ) / r)
  have hnorm_ge : |(k : ℝ)| / 2 ≤ ‖(k : ℝ) / r‖ := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hr_pos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hr_pos hr_le
  have hpow : (k : ℝ) ^ 4 / 16 ≤ ‖(k : ℝ) / r‖ ^ 4 := by
    have h1 : (|(k : ℝ)| / 2) ^ 4 ≤ ‖(k : ℝ) / r‖ ^ 4 :=
      pow_le_pow_left₀ (by positivity) hnorm_ge 4
    have h2 : (|(k : ℝ)| / 2) ^ 4 = (k : ℝ) ^ 4 / 16 := by
      have hsq : |(k : ℝ)| ^ 2 = (k : ℝ) ^ 2 := sq_abs (k : ℝ)
      calc (|(k : ℝ)| / 2) ^ 4 = (|(k : ℝ)| ^ 2) ^ 2 / 16 := by ring
        _ = ((k : ℝ) ^ 2) ^ 2 / 16 := by rw [hsq]
        _ = (k : ℝ) ^ 4 / 16 := by ring
    linarith
  have hmul : ((k : ℝ) ^ 4 / 16) * ‖f ((k : ℝ) / r)‖ ≤ ‖(k : ℝ) / r‖ ^ 4 * ‖f ((k : ℝ) / r)‖ :=
    mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
  linarith

private lemma norm_rhsTerm_le (f : 𝓢(ℝ, ℂ)) (k : {k : ℤ // k ≠ 0}) :
    ‖rhsTerm f k‖ ≤ (6240 * SchwartzMap.seminorm ℂ 4 0 f) / (k.1 : ℝ) ^ 2 := by
  have hk_ne : (k.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr k.2
  have hk2_pos : (0 : ℝ) < (k.1 : ℝ) ^ 2 := sq_pos_of_ne_zero hk_ne
  have hk4_eq : (k.1 : ℝ) ^ 4 = (k.1 : ℝ) ^ 2 * (k.1 : ℝ) ^ 2 := by ring
  have hω2_le : omega2 ≤ 2 := by
    rw [omega2_def]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hω3_le : omega3 ≤ 2 := by
    rw [omega3_def]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hf1 : ‖f (k.1 : ℝ)‖ ≤ 16 * SchwartzMap.seminorm ℂ 4 0 f / (k.1 : ℝ) ^ 4 := by
    simpa [omega1_def] using norm_eval_div_le f omega_pos.1 (by norm_num [omega1_def]) k.2
  have hf2 := norm_eval_div_le f omega_pos.2.1 hω2_le k.2
  have hf3 := norm_eval_div_le f omega_pos.2.2.1 hω3_le k.2
  have hb : ‖(coeffB k.1 : ℂ) * f (k.1 : ℝ)‖ ≤
      (2080 * SchwartzMap.seminorm ℂ 4 0 f) / (k.1 : ℝ) ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |coeffB k.1| * ‖f (k.1 : ℝ)‖
        ≤ (130 * (k.1 : ℝ) ^ 2) * (16 * SchwartzMap.seminorm ℂ 4 0 f / (k.1 : ℝ) ^ 4) :=
            mul_le_mul (abs_coeffB_le k.2) hf1 (norm_nonneg _) (by positivity)
      _ = (2080 * SchwartzMap.seminorm ℂ 4 0 f) / (k.1 : ℝ) ^ 2 := by
            rw [hk4_eq]
            field_simp [hk2_pos.ne']
            ring
  have hc : ‖(coeffC k.1 : ℂ) * f ((k.1 : ℝ) / omega2)‖ ≤
      (2080 * SchwartzMap.seminorm ℂ 4 0 f) / (k.1 : ℝ) ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |coeffC k.1| * ‖f ((k.1 : ℝ) / omega2)‖
        ≤ (130 * (k.1 : ℝ) ^ 2) * (16 * SchwartzMap.seminorm ℂ 4 0 f / (k.1 : ℝ) ^ 4) :=
            mul_le_mul (abs_coeffC_le k.2) hf2 (norm_nonneg _) (by positivity)
      _ = (2080 * SchwartzMap.seminorm ℂ 4 0 f) / (k.1 : ℝ) ^ 2 := by
            rw [hk4_eq]
            field_simp [hk2_pos.ne']
            ring
  have hd : ‖(coeffD k.1 : ℂ) * f ((k.1 : ℝ) / omega3)‖ ≤
      (2080 * SchwartzMap.seminorm ℂ 4 0 f) / (k.1 : ℝ) ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |coeffD k.1| * ‖f ((k.1 : ℝ) / omega3)‖
        ≤ (130 * (k.1 : ℝ) ^ 2) * (16 * SchwartzMap.seminorm ℂ 4 0 f / (k.1 : ℝ) ^ 4) :=
            mul_le_mul (abs_coeffD_le k.2) hf3 (norm_nonneg _) (by positivity)
      _ = (2080 * SchwartzMap.seminorm ℂ 4 0 f) / (k.1 : ℝ) ^ 2 := by
            rw [hk4_eq]
            field_simp [hk2_pos.ne']
            ring
  have htri : ‖rhsTerm f k‖ ≤ ‖(coeffB k.1 : ℂ) * f (k.1 : ℝ)‖ +
      ‖(coeffC k.1 : ℂ) * f ((k.1 : ℝ) / omega2)‖ +
      ‖(coeffD k.1 : ℂ) * f ((k.1 : ℝ) / omega3)‖ := by
    dsimp only [rhsTerm]
    exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  linarith [show (2080 * SchwartzMap.seminorm ℂ 4 0 f) / (k.1 : ℝ) ^ 2 +
      (2080 * SchwartzMap.seminorm ℂ 4 0 f) / (k.1 : ℝ) ^ 2 +
      (2080 * SchwartzMap.seminorm ℂ 4 0 f) / (k.1 : ℝ) ^ 2 =
      (6240 * SchwartzMap.seminorm ℂ 4 0 f) / (k.1 : ℝ) ^ 2 by ring]

private lemma summable_one_div_nonzero_int_sq :
    Summable (fun k : {k : ℤ // k ≠ 0} ↦ (1 : ℝ) / (k.1 : ℝ) ^ 2) := by
  let emb : {k : ℤ // k ≠ 0} → ℕ := fun k ↦
    2 * k.1.natAbs + if 0 < k.1 then 0 else 1
  have hemb_inj : Function.Injective emb := by
    rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ h
    apply Subtype.ext
    cases k₁ with
    | ofNat n₁ =>
      cases k₂ with
      | ofNat n₂ =>
        simp only [emb, Int.natAbs_natCast, Int.ofNat_eq_natCast] at h
        change (n₁ : ℤ) = (n₂ : ℤ)
        split_ifs at h <;> omega
      | negSucc n₂ =>
        simp only [emb, Int.natAbs_natCast, Int.natAbs_negSucc, Int.ofNat_eq_natCast] at h
        split_ifs at h <;> omega
    | negSucc n₁ =>
      cases k₂ with
      | ofNat n₂ =>
        simp only [emb, Int.natAbs_natCast, Int.natAbs_negSucc, Int.ofNat_eq_natCast] at h
        split_ifs at h <;> omega
      | negSucc n₂ =>
        simp only [emb, Int.natAbs_negSucc] at h
        change Int.negSucc n₁ = Int.negSucc n₂
        congr 1
        split_ifs at h <;> omega
  have hdom : Summable (fun k : {k : ℤ // k ≠ 0} ↦ (9 : ℝ) / (emb k : ℝ) ^ 2) := by
    have h1 := (summable_one_div_nat_sq.comp_injective hemb_inj).mul_left 9
    convert h1 using 1
    funext k
    simp only [Function.comp_apply]
    ring
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hdom
  have hk_abs_ge : 1 ≤ k.1.natAbs := Int.natAbs_pos.mpr k.2
  have hemb_le : (emb k : ℝ) ≤ 2 * (k.1.natAbs : ℝ) + 1 := by
    dsimp only [emb]
    split_ifs <;> push_cast <;> linarith
  have hemb_le_three : (emb k : ℝ) ≤ 3 * (k.1.natAbs : ℝ) := by
    have h1 : (1 : ℝ) ≤ (k.1.natAbs : ℝ) := by exact_mod_cast hk_abs_ge
    linarith
  have hk_sq : ((k.1 : ℝ)) ^ 2 = (k.1.natAbs : ℝ) ^ 2 := by
    simp
  have hk_pos : (0 : ℝ) < (k.1.natAbs : ℝ) := by exact_mod_cast hk_abs_ge
  have hemb_pos : (0 : ℝ) < (emb k : ℝ) := by
    dsimp only [emb]
    split_ifs <;> positivity
  rw [hk_sq, div_le_div_iff₀ (sq_pos_of_ne_zero hk_pos.ne') (sq_pos_of_ne_zero hemb_pos.ne')]
  nlinarith

/-- Absolute summability of the spectral series `∑_{k ≠ 0} (b_k f(k) + c_k f(k/√2) + d_k f(k/√3))`
for every Schwartz function `f ∈ 𝓢(ℝ, ℂ)`. -/
theorem summable_norm_rhsTerm (f : 𝓢(ℝ, ℂ)) :
    Summable (fun k : {k : ℤ // k ≠ 0} ↦ ‖rhsTerm f k‖) := by
  have hmaj : Summable (fun k : {k : ℤ // k ≠ 0} ↦
      (6240 * SchwartzMap.seminorm ℂ 4 0 f) / (k.1 : ℝ) ^ 2) := by
    have h1 := summable_one_div_nonzero_int_sq.mul_left (6240 * SchwartzMap.seminorm ℂ 4 0 f)
    convert h1 using 1
    funext k
    ring
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_rhsTerm_le f) hmaj

/-- Unconditional summability of the spectral series `rhsTerm f` on `𝓢(ℝ, ℂ)`. -/
theorem summable_rhsTerm (f : 𝓢(ℝ, ℂ)) :
    Summable (rhsTerm f) :=
  (summable_norm_rhsTerm f).of_norm

/-- Seminorm domination bound for `∑_{k ≠ 0} rhsTerm f k` on `𝓢(ℝ, ℂ)`. -/
theorem norm_tsum_rhsTerm_le (f : 𝓢(ℝ, ℂ)) :
    ‖∑' k : {k : ℤ // k ≠ 0}, rhsTerm f k‖ ≤
      (6240 * ∑' k : {k : ℤ // k ≠ 0}, (1 : ℝ) / (k.1 : ℝ) ^ 2) *
        ({(4, 0)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f := by
  have hmaj : Summable (fun k : {k : ℤ // k ≠ 0} ↦
      (6240 * SchwartzMap.seminorm ℂ 4 0 f) / (k.1 : ℝ) ^ 2) := by
    have h1 := summable_one_div_nonzero_int_sq.mul_left (6240 * SchwartzMap.seminorm ℂ 4 0 f)
    convert h1 using 1
    funext k
    ring
  calc ‖∑' k : {k : ℤ // k ≠ 0}, rhsTerm f k‖
      ≤ ∑' k : {k : ℤ // k ≠ 0}, ‖rhsTerm f k‖ :=
          norm_tsum_le_tsum_norm (summable_norm_rhsTerm f)
    _ ≤ ∑' k : {k : ℤ // k ≠ 0}, (6240 * SchwartzMap.seminorm ℂ 4 0 f) / (k.1 : ℝ) ^ 2 :=
          Summable.tsum_le_tsum (norm_rhsTerm_le f) (summable_norm_rhsTerm f) hmaj
    _ = (6240 * ∑' k : {k : ℤ // k ≠ 0}, (1 : ℝ) / (k.1 : ℝ) ^ 2) *
          ({(4, 0)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f := by
          simp only [Finset.sup_singleton, SchwartzMap.schwartzSeminormFamily_apply]
          have hrew : (fun k : {k : ℤ // k ≠ 0} ↦
              (6240 * SchwartzMap.seminorm ℂ 4 0 f) / (k.1 : ℝ) ^ 2) =
              fun k : {k : ℤ // k ≠ 0} ↦
                (6240 * SchwartzMap.seminorm ℂ 4 0 f) * ((1 : ℝ) / (k.1 : ℝ) ^ 2) := by
            funext k; ring
          rw [hrew, tsum_mul_left]
          ring

/-- Continuous linear functional `f ↦ ∑_{k ≠ 0} (b_k f(k) + c_k f(k/√2) + d_k f(k/√3))`
on `𝓢(ℝ, ℂ)`. -/
def rhsSeriesCLM : 𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
  SchwartzMap.mkCLMtoNormedSpace
    (fun f ↦ ∑' k : {k : ℤ // k ≠ 0}, rhsTerm f k)
    (fun f g ↦ by
      have hfg : rhsTerm (f + g) = fun k ↦ rhsTerm f k + rhsTerm g k := by
        funext k; simp only [rhsTerm, add_apply]; ring
      rw [hfg]
      exact (summable_rhsTerm f).tsum_add (summable_rhsTerm g))
    (fun a f ↦ by
      have haf : rhsTerm (a • f) = fun k ↦ a • rhsTerm f k := by
        funext k; simp only [rhsTerm, smul_apply, smul_eq_mul]; ring
      rw [haf]
      exact (summable_rhsTerm f).tsum_const_smul a)
    ⟨{(4, 0)}, 6240 * ∑' k : {k : ℤ // k ≠ 0}, (1 : ℝ) / (k.1 : ℝ) ^ 2,
      mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ by positivity),
      norm_tsum_rhsTerm_le⟩

/-- The infinite discrete sum `∑_{k ≠ 0} (b_k δ_k + c_k δ_{k/√2} + d_k δ_{k/√3})` in `𝓢'(ℝ, ℂ)`. -/
def rhsSeriesDistribution : 𝓢'(ℝ, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(ℝ, ℂ) ℂ rhsSeriesCLM

/-- Unconditional convergence of the spectral series in `𝓢'(ℝ, ℂ)`. -/
theorem hasSum_rhsSeriesDistribution :
    HasSum
      (fun k : {k : ℤ // k ≠ 0} ↦
        (coeffB k.1 : ℂ) • TemperedDistribution.delta (k.1 : ℝ) +
          (coeffC k.1 : ℂ) • TemperedDistribution.delta ((k.1 : ℝ) / omega2) +
          (coeffD k.1 : ℂ) • TemperedDistribution.delta ((k.1 : ℝ) / omega3))
      rhsSeriesDistribution := by
  rw [HasSum, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro f
  have heval :
      (fun s : Finset {k : ℤ // k ≠ 0} ↦
        (∑ k ∈ s,
          ((coeffB k.1 : ℂ) • TemperedDistribution.delta (k.1 : ℝ) +
            (coeffC k.1 : ℂ) • TemperedDistribution.delta ((k.1 : ℝ) / omega2) +
            (coeffD k.1 : ℂ) • TemperedDistribution.delta ((k.1 : ℝ) / omega3))) f) =
      fun s : Finset {k : ℤ // k ≠ 0} ↦ ∑ k ∈ s, rhsTerm f k := by
    funext s
    simp [rhsTerm]
  have hrhs : rhsSeriesDistribution f = ∑' k : {k : ℤ // k ≠ 0}, rhsTerm f k := rfl
  rw [heval, hrhs]
  exact (summable_rhsTerm f).hasSum

/-- The complete right-hand side tempered distribution of Theorem 1.1:
`-(1/(8π²P)) δ_0'' - (Q/(24P)) δ_0 + ∑_{k ≠ 0} (b_k δ_k + c_k δ_{k/√2} + d_k δ_{k/√3})`. -/
def rhsDistribution : 𝓢'(ℝ, ℂ) :=
  (-(1 / (8 * (Real.pi : ℂ) ^ 2 * (paramP : ℂ)))) •
      TemperedDistribution.derivCLM ℂ
        (TemperedDistribution.derivCLM ℂ (TemperedDistribution.delta 0)) +
    (-((paramQ : ℂ) / (24 * (paramP : ℂ)))) • TemperedDistribution.delta 0 +
    rhsSeriesDistribution

/-- Explicit evaluation of `rhsDistribution` on a Schwartz test function `f ∈ 𝓢(ℝ, ℂ)`. -/
theorem rhsDistribution_apply (f : 𝓢(ℝ, ℂ)) :
    rhsDistribution f =
      -(1 / (8 * (Real.pi : ℂ) ^ 2 * (paramP : ℂ))) * deriv (deriv f) 0 -
        ((paramQ : ℂ) / (24 * (paramP : ℂ))) * f 0 +
        ∑' k : {k : ℤ // k ≠ 0}, rhsTerm f k := by
  have hrhs : rhsSeriesDistribution f = ∑' k : {k : ℤ // k ≠ 0}, rhsTerm f k := rfl
  have hd2_neg : -((SchwartzMap.derivCLM ℂ ℂ) f) = SchwartzMap.derivCLM ℂ ℂ (-f) :=
    (map_neg (SchwartzMap.derivCLM ℂ ℂ) f).symm
  have hd_neg : ⇑((SchwartzMap.derivCLM ℂ ℂ) (-f)) = -deriv (⇑f) := by
    ext x
    simp [SchwartzMap.derivCLM_apply]
  dsimp only [rhsDistribution]
  simp only [add_apply, smul_apply, neg_apply,
    TemperedDistribution.derivCLM_apply_apply, TemperedDistribution.delta_apply,
    hd2_neg, SchwartzMap.derivCLM_apply, hd_neg, smul_eq_mul, hrhs]
  rw [deriv.neg]
  ring

/-! ### 3. Distributional Support `Distribution.dsupport rhsDistribution = S` -/

private lemma mem_spectrumS_iff' {x : ℝ} :
    x ∈ spectrumS ↔
      (∃ k : ℤ, x = (k : ℝ)) ∨
      (∃ k : ℤ, x = (k : ℝ) / omega2) ∨
      (∃ k : ℤ, x = (k : ℝ) / omega3) := by
  simp [mem_spectrumS_iff, omega1_def]

private lemma zero_mem_spectrumS : (0 : ℝ) ∈ spectrumS :=
  mem_spectrumS_iff'.mpr (Or.inl ⟨0, by simp⟩)

/-- The spectral set `S = ℤ ∪ (1/√2)ℤ ∪ (1/√3)ℤ` is closed in `ℝ`. -/
theorem isClosed_spectrumS : IsClosed spectrumS := by
  have hscaled_closed {r : ℝ} (hr : 0 < r) :
      IsClosed {x : ℝ | ∃ k : ℤ, x = (k : ℝ) / r} := by
    have heq : {x : ℝ | ∃ k : ℤ, x = (k : ℝ) / r} =
        (fun y : ℝ ↦ y * r⁻¹) '' Set.range (Int.cast : ℤ → ℝ) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_range, div_eq_mul_inv]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨(k : ℝ), ⟨k, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
    rw [heq]
    exact (Homeomorph.mulRight₀ r⁻¹ (inv_ne_zero hr.ne')).isClosed_image.mpr
      Real.isClosed_range_intCast
  have hS_eq : spectrumS =
      ({x : ℝ | ∃ k : ℤ, x = (k : ℝ) / omega1} ∪
        {x : ℝ | ∃ k : ℤ, x = (k : ℝ) / omega2}) ∪
      {x : ℝ | ∃ k : ℤ, x = (k : ℝ) / omega3} := by
    ext x
    simp only [mem_spectrumS_iff, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  rw [hS_eq]
  exact ((hscaled_closed omega_pos.1).union (hscaled_closed omega_pos.2.1)).union
    (hscaled_closed omega_pos.2.2.1)

private lemma spectrumS_inter_Icc_finite (a b : ℝ) :
    (spectrumS ∩ Set.Icc a b).Finite := by
  let N0 : ℤ := ⌊a⌋
  let N1 : ℤ := ⌈b⌉
  have hsub : spectrumS ∩ Set.Icc a b ⊆
      ⋃ n ∈ Finset.Icc N0 N1, (spectrumS ∩ Set.Icc (n : ℝ) ((n : ℝ) + 1)) := by
    intro x ⟨hxS, hax, hxb⟩
    have hfl_le : N0 ≤ ⌊x⌋ := Int.floor_mono hax
    have hceil_ge : ⌊x⌋ ≤ N1 :=
      Int.le_ceil_iff.mpr (by linarith [Int.floor_le x])
    refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hfl_le, hceil_ge⟩) ⟨hxS, ?_, ?_⟩
    · exact Int.floor_le x
    · exact (Int.lt_floor_add_one x).le
  refine Set.Finite.subset ((Finset.finite_toSet (Finset.Icc N0 N1)).biUnion fun n _ ↦ ?_) hsub
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    exact (spectrumS_inter_Icc_unit_ncard_le n).1
  · push Not at hn
    let m : ℕ := (-n - 1).toNat
    have hm_eq : (m : ℝ) = -(n : ℝ) - 1 := by
      have hnonneg : 0 ≤ -n - 1 := by omega
      have hcast : ((m : ℤ) : ℝ) = ((-n - 1 : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnonneg
      rw [Int.cast_natCast] at hcast
      push_cast at hcast
      exact hcast
    have hneg_map :
        spectrumS ∩ Set.Icc (n : ℝ) ((n : ℝ) + 1) ⊆
          Neg.neg '' (spectrumS ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1)) := by
      rintro x ⟨hxS, hlo, hhi⟩
      refine ⟨-x, ⟨(neg_spectrumS_eq ▸ Set.neg_mem_neg.mpr hxS), ?_, ?_⟩, neg_neg x⟩
      · rw [hm_eq]; linarith
      · rw [hm_eq]; linarith
    exact ((spectrumS_inter_Icc_unit_ncard_le m).1.image _).subset hneg_map

private lemma exists_isolated_bump_on_spectrumS {x : ℝ} (hx : x ∈ spectrumS)
    {U : Set ℝ} (hU_open : IsOpen U) (hxU : x ∈ U) :
    ∃ ψ : 𝓢(ℝ, ℂ), tsupport (ψ : ℝ → ℂ) ⊆ U ∧ ψ x = 1 ∧ deriv (deriv ψ) 0 = 0 ∧
      ∀ s ∈ spectrumS, s ≠ x → ψ s = 0 := by
  classical
  have hfin : ((spectrumS ∩ Set.Icc (x - 1) (x + 1)) \ {x}).Finite :=
    (spectrumS_inter_Icc_finite (x - 1) (x + 1)).sdiff
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU_open x hxU
  let D : Finset ℝ := insert (min r₀ 1) (hfin.toFinset.image fun s ↦ |s - x|)
  have hD_pos : ∀ d ∈ D, 0 < d := by
    simp only [D, Finset.mem_insert, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_sdiff,
      Set.mem_singleton_iff]
    rintro d (rfl | ⟨s, ⟨_, hsx⟩, rfl⟩)
    · exact lt_min hr₀_pos zero_lt_one
    · exact abs_pos.mpr (sub_ne_zero.mpr hsx)
  let r : ℝ := D.min' ⟨min r₀ 1, Finset.mem_insert_self _ _⟩
  have hr_pos : 0 < r := hD_pos r (Finset.min'_mem _ _)
  have hr_le_min : r ≤ min r₀ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hr_le_r₀ : r ≤ r₀ := hr_le_min.trans (min_le_left _ _)
  have hr_le_one : r ≤ 1 := hr_le_min.trans (min_le_right _ _)
  let c : ContDiffBump x :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let g : ℝ → ℂ := Complex.ofReal ∘ (c : ℝ → ℝ)
  have hsupp_g : HasCompactSupport g := c.hasCompactSupport.comp_left Complex.ofReal_zero
  have hsmooth_g : ContDiff ℝ (⊤ : ℕ∞) g :=
    (Complex.ofRealCLM.contDiff).comp c.contDiff
  let ψ : 𝓢(ℝ, ℂ) := hsupp_g.toSchwartzMap hsmooth_g
  have htsupp_ball : tsupport (ψ : ℝ → ℂ) ⊆ Metric.ball x r := by
    have hψ_eq : (ψ : ℝ → ℂ) = g := by
      ext t
      exact HasCompactSupport.toSchwartzMap_toFun hsupp_g hsmooth_g t
    have hsub1 : tsupport (ψ : ℝ → ℂ) ⊆ tsupport (c : ℝ → ℝ) := by
      rw [hψ_eq]
      exact tsupport_comp_subset Complex.ofReal_zero (c : ℝ → ℝ)
    have hsub2 : tsupport (c : ℝ → ℝ) ⊆ Metric.closedBall x (r / 2) := by
      rw [tsupport]
      refine Metric.isClosed_closedBall.closure_subset_iff.mpr ?_
      rw [c.support_eq]
      exact Metric.ball_subset_closedBall
    exact hsub1.trans (hsub2.trans (Metric.closedBall_subset_ball (half_lt_self hr_pos)))
  have hev_ψ : (ψ : ℝ → ℂ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℂ) := by
    filter_upwards [Metric.closedBall_mem_nhds x (by positivity : (0 : ℝ) < r / 4)] with t ht
    have hψt : ψ t = (c t : ℂ) := HasCompactSupport.toSchwartzMap_toFun hsupp_g hsmooth_g t
    rw [hψt, c.one_of_mem_closedBall ht, Complex.ofReal_one]
  have hψ_x : ψ x = 1 := hev_ψ.eq_of_nhds
  have hψ_deriv2 : deriv (deriv ψ) 0 = 0 := by
    by_cases hx0 : x = 0
    · subst hx0
      have hd1 : deriv (ψ : ℝ → ℂ) =ᶠ[𝓝 0] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hev_ψ.eventuallyEq_nhds] with t ht
        rw [ht.deriv_eq, deriv_const]
      rw [hd1.deriv_eq, deriv_const]
    · have h0_notMem : (0 : ℝ) ∉ tsupport (ψ : ℝ → ℂ) := by
        intro h0
        have h0_ball := htsupp_ball h0
        rw [Metric.mem_ball, Real.dist_eq] at h0_ball
        have h0_in : (0 : ℝ) ∈ (spectrumS ∩ Set.Icc (x - 1) (x + 1)) \ {x} := by
          refine ⟨⟨zero_mem_spectrumS, ?_, ?_⟩, Ne.symm hx0⟩
          · linarith [abs_lt.mp h0_ball]
          · linarith [abs_lt.mp h0_ball]
        have hr_le : r ≤ |(0 : ℝ) - x| := Finset.min'_le _ _
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr h0_in)))
        linarith
      have hev0 : (ψ : ℝ → ℂ) =ᶠ[𝓝 0] fun _ ↦ (0 : ℂ) :=
        notMem_tsupport_iff_eventuallyEq.mp h0_notMem
      have hd1 : deriv (ψ : ℝ → ℂ) =ᶠ[𝓝 0] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hev0.eventuallyEq_nhds] with t ht
        rw [ht.deriv_eq, deriv_const]
      rw [hd1.deriv_eq, deriv_const]
  refine ⟨ψ, htsupp_ball.trans ((Metric.ball_subset_ball hr_le_r₀).trans hr₀_sub),
    hψ_x, hψ_deriv2, fun s hsS hsx ↦ ?_⟩
  have hs_notMem : s ∉ tsupport (ψ : ℝ → ℂ) := by
    intro hs_ts
    have hs_ball := htsupp_ball hs_ts
    rw [Metric.mem_ball, Real.dist_eq] at hs_ball
    have hs_in : s ∈ (spectrumS ∩ Set.Icc (x - 1) (x + 1)) \ {x} := by
      refine ⟨⟨hsS, ?_, ?_⟩, hsx⟩
      · linarith [abs_lt.mp hs_ball]
      · linarith [abs_lt.mp hs_ball]
    have hr_le : r ≤ |s - x| := Finset.min'_le _ _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hs_in)))
    linarith
  exact image_eq_zero_of_notMem_tsupport hs_notMem

/-- The distributional support of `rhsDistribution` equals `S = ℤ ∪ (1/√2)ℤ ∪ (1/√3)ℤ`. -/
theorem dsupport_rhsDistribution_eq_spectrumS :
    Distribution.dsupport rhsDistribution = spectrumS := by
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hxS
    rw [Distribution.mem_dsupport_iff] at hx
    refine hxS (hx spectrumS (fun u hu ↦ ?_) isClosed_spectrumS)
    have hu_S : ∀ s ∈ spectrumS, u s = 0 := fun s hsS ↦
      image_eq_zero_of_notMem_tsupport fun hs_ts ↦ hu hs_ts hsS
    have h0_notMem : (0 : ℝ) ∉ tsupport (u : ℝ → ℂ) := fun h0 ↦ hu h0 zero_mem_spectrumS
    have hev0 : (u : ℝ → ℂ) =ᶠ[𝓝 0] fun _ ↦ (0 : ℂ) :=
      notMem_tsupport_iff_eventuallyEq.mp h0_notMem
    have hd2 : deriv (deriv u) 0 = 0 := by
      have hd1 : deriv (u : ℝ → ℂ) =ᶠ[𝓝 0] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hev0.eventuallyEq_nhds] with t ht
        rw [ht.deriv_eq, deriv_const]
      rw [hd1.deriv_eq, deriv_const]
    rw [rhsDistribution_apply]
    have hu0 : u 0 = 0 := hu_S 0 zero_mem_spectrumS
    have htsum0 : ∑' k : {k : ℤ // k ≠ 0}, rhsTerm u k = 0 := by
      have hterm0 : ∀ k : {k : ℤ // k ≠ 0}, rhsTerm u k = 0 := fun k ↦ by
        have hk1 : u (k.1 : ℝ) = 0 := hu_S _ (mem_spectrumS_iff'.mpr (Or.inl ⟨k.1, rfl⟩))
        have hk2 : u ((k.1 : ℝ) / omega2) = 0 :=
          hu_S _ (mem_spectrumS_iff'.mpr (Or.inr (Or.inl ⟨k.1, rfl⟩)))
        have hk3 : u ((k.1 : ℝ) / omega3) = 0 :=
          hu_S _ (mem_spectrumS_iff'.mpr (Or.inr (Or.inr ⟨k.1, rfl⟩)))
        simp [rhsTerm, hk1, hk2, hk3]
      simp_rw [hterm0]
      exact tsum_zero
    simp [hd2, hu0, htsum0]
  · intro x hxS
    rw [Distribution.mem_dsupport_iff_forall_exists_ne]
    intro U hxU hU_open
    obtain ⟨ψ, htsupp_ψ, hψ_x, hψ_d2, hψ_other⟩ :=
      exists_isolated_bump_on_spectrumS hxS hU_open hxU
    refine ⟨ψ, htsupp_ψ, ?_⟩
    rw [rhsDistribution_apply, hψ_d2]
    simp only [mul_zero, zero_sub]
    rcases mem_spectrumS_iff'.mp hxS with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩
    · by_cases hm : m = 0
      · subst hm
        simp only [Int.cast_zero] at hψ_x hψ_other ⊢
        have htsum0 : ∑' k : {k : ℤ // k ≠ 0}, rhsTerm ψ k = 0 := by
          have hterm0 : ∀ k : {k : ℤ // k ≠ 0}, rhsTerm ψ k = 0 := fun k ↦ by
            have hk1 : ψ (k.1 : ℝ) = 0 := hψ_other _
              (mem_spectrumS_iff'.mpr (Or.inl ⟨k.1, rfl⟩)) (Int.cast_ne_zero.mpr k.2)
            have hk2 : ψ ((k.1 : ℝ) / omega2) = 0 := hψ_other _
              (mem_spectrumS_iff'.mpr (Or.inr (Or.inl ⟨k.1, rfl⟩)))
              (div_ne_zero (Int.cast_ne_zero.mpr k.2) omega_pos.2.1.ne')
            have hk3 : ψ ((k.1 : ℝ) / omega3) = 0 := hψ_other _
              (mem_spectrumS_iff'.mpr (Or.inr (Or.inr ⟨k.1, rfl⟩)))
              (div_ne_zero (Int.cast_ne_zero.mpr k.2) omega_pos.2.2.1.ne')
            simp [rhsTerm, hk1, hk2, hk3]
          simp_rw [hterm0]
          exact tsum_zero
        rw [hψ_x, htsum0, add_zero, mul_one, neg_ne_zero]
        have hQ : (paramQ : ℂ) ≠ 0 := by exact_mod_cast paramQ_pos.ne'
        have hP : (paramP : ℂ) ≠ 0 := by exact_mod_cast paramP_pos.ne'
        exact div_ne_zero hQ (mul_ne_zero (by norm_num) hP)
      · have hψ0 : ψ 0 = 0 := hψ_other 0 zero_mem_spectrumS (Ne.symm (Int.cast_ne_zero.mpr hm))
        let k₀ : {k : ℤ // k ≠ 0} := ⟨m, hm⟩
        have htsum_eq : ∑' k : {k : ℤ // k ≠ 0}, rhsTerm ψ k = rhsTerm ψ k₀ := by
          refine tsum_eq_single k₀ fun k hk ↦ ?_
          have hk_ne : k.1 ≠ m := fun h ↦ hk (Subtype.ext h)
          have hk1 : ψ (k.1 : ℝ) = 0 := hψ_other _
            (mem_spectrumS_iff'.mpr (Or.inl ⟨k.1, rfl⟩)) (Int.cast_injective.ne hk_ne)
          have hk2 : ψ ((k.1 : ℝ) / omega2) = 0 := by
            refine hψ_other _ (mem_spectrumS_iff'.mpr (Or.inr (Or.inl ⟨k.1, rfl⟩))) fun heq ↦ ?_
            have hlin := rat_linear_indep_one_sqrt2_sqrt3 (q1 := k.1) (q2 := -m) (q3 := 0) (by
              rw [omega2_def, div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num))] at heq
              push_cast
              linarith)
            exact k.2 (by exact_mod_cast hlin.1)
          have hk3 : ψ ((k.1 : ℝ) / omega3) = 0 := by
            refine hψ_other _ (mem_spectrumS_iff'.mpr (Or.inr (Or.inr ⟨k.1, rfl⟩))) fun heq ↦ ?_
            have hlin := rat_linear_indep_one_sqrt2_sqrt3 (q1 := k.1) (q2 := 0) (q3 := -m) (by
              rw [omega3_def, div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num))] at heq
              push_cast
              linarith)
            exact k.2 (by exact_mod_cast hlin.1)
          simp [rhsTerm, hk1, hk2, hk3]
        have hk₀_2 : ψ ((m : ℝ) / omega2) = 0 := by
          refine hψ_other _ (mem_spectrumS_iff'.mpr (Or.inr (Or.inl ⟨m, rfl⟩))) fun heq ↦ ?_
          have hlin := rat_linear_indep_one_sqrt2_sqrt3 (q1 := m) (q2 := -m) (q3 := 0) (by
            rw [omega2_def, div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num))] at heq
            push_cast
            linarith)
          exact hm (by exact_mod_cast hlin.1)
        have hk₀_3 : ψ ((m : ℝ) / omega3) = 0 := by
          refine hψ_other _ (mem_spectrumS_iff'.mpr (Or.inr (Or.inr ⟨m, rfl⟩))) fun heq ↦ ?_
          have hlin := rat_linear_indep_one_sqrt2_sqrt3 (q1 := m) (q2 := 0) (q3 := -m) (by
            rw [omega3_def, div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num))] at heq
            push_cast
            linarith)
          exact hm (by exact_mod_cast hlin.1)
        rw [hψ0, htsum_eq]
        simp only [rhsTerm, k₀, hψ_x, hk₀_2, hk₀_3, mul_zero, mul_one, add_zero, neg_zero, zero_add]
        exact Complex.ofReal_ne_zero.mpr (coeffB_ne_zero hm)
    · by_cases hm : m = 0
      · subst hm
        simp only [Int.cast_zero, zero_div] at hψ_x hψ_other ⊢
        have htsum0 : ∑' k : {k : ℤ // k ≠ 0}, rhsTerm ψ k = 0 := by
          have hterm0 : ∀ k : {k : ℤ // k ≠ 0}, rhsTerm ψ k = 0 := fun k ↦ by
            have hk1 : ψ (k.1 : ℝ) = 0 := hψ_other _
              (mem_spectrumS_iff'.mpr (Or.inl ⟨k.1, rfl⟩)) (Int.cast_ne_zero.mpr k.2)
            have hk2 : ψ ((k.1 : ℝ) / omega2) = 0 := hψ_other _
              (mem_spectrumS_iff'.mpr (Or.inr (Or.inl ⟨k.1, rfl⟩)))
              (div_ne_zero (Int.cast_ne_zero.mpr k.2) omega_pos.2.1.ne')
            have hk3 : ψ ((k.1 : ℝ) / omega3) = 0 := hψ_other _
              (mem_spectrumS_iff'.mpr (Or.inr (Or.inr ⟨k.1, rfl⟩)))
              (div_ne_zero (Int.cast_ne_zero.mpr k.2) omega_pos.2.2.1.ne')
            simp [rhsTerm, hk1, hk2, hk3]
          simp_rw [hterm0]
          exact tsum_zero
        rw [hψ_x, htsum0, add_zero, mul_one, neg_ne_zero]
        have hQ : (paramQ : ℂ) ≠ 0 := by exact_mod_cast paramQ_pos.ne'
        have hP : (paramP : ℂ) ≠ 0 := by exact_mod_cast paramP_pos.ne'
        exact div_ne_zero hQ (mul_ne_zero (by norm_num) hP)
      · have hψ0 : ψ 0 = 0 := hψ_other 0 zero_mem_spectrumS
          (Ne.symm (div_ne_zero (Int.cast_ne_zero.mpr hm) omega_pos.2.1.ne'))
        let k₀ : {k : ℤ // k ≠ 0} := ⟨m, hm⟩
        have htsum_eq : ∑' k : {k : ℤ // k ≠ 0}, rhsTerm ψ k = rhsTerm ψ k₀ := by
          refine tsum_eq_single k₀ fun k hk ↦ ?_
          have hk_ne : k.1 ≠ m := fun h ↦ hk (Subtype.ext h)
          have hk1 : ψ (k.1 : ℝ) = 0 := by
            refine hψ_other _ (mem_spectrumS_iff'.mpr (Or.inl ⟨k.1, rfl⟩)) fun heq ↦ ?_
            have hlin := rat_linear_indep_one_sqrt2_sqrt3 (q1 := -m) (q2 := k.1) (q3 := 0) (by
              rw [omega2_def, eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num))] at heq
              push_cast
              linarith)
            exact k.2 (by exact_mod_cast hlin.2.1)
          have hk2 : ψ ((k.1 : ℝ) / omega2) = 0 := hψ_other _
            (mem_spectrumS_iff'.mpr (Or.inr (Or.inl ⟨k.1, rfl⟩)))
            (fun heq ↦ hk_ne (Int.cast_injective (mul_right_cancel₀ omega_pos.2.1.ne'
              ((div_eq_div_iff omega_pos.2.1.ne' omega_pos.2.1.ne').mp heq))))
          have hk3 : ψ ((k.1 : ℝ) / omega3) = 0 := by
            refine hψ_other _ (mem_spectrumS_iff'.mpr (Or.inr (Or.inr ⟨k.1, rfl⟩))) fun heq ↦ ?_
            have hlin := rat_linear_indep_one_sqrt2_sqrt3 (q1 := 0) (q2 := k.1) (q3 := -m) (by
              rw [omega2_def, omega3_def,
                div_eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num))
                  (Real.sqrt_ne_zero'.mpr (by norm_num))] at heq
              push_cast
              linarith)
            exact k.2 (by exact_mod_cast hlin.2.1)
          simp [rhsTerm, hk1, hk2, hk3]
        have hk₀_1 : ψ (m : ℝ) = 0 := by
          refine hψ_other _ (mem_spectrumS_iff'.mpr (Or.inl ⟨m, rfl⟩)) fun heq ↦ ?_
          have hlin := rat_linear_indep_one_sqrt2_sqrt3 (q1 := -m) (q2 := m) (q3 := 0) (by
            rw [omega2_def, eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num))] at heq
            push_cast
            linarith)
          exact hm (by exact_mod_cast hlin.2.1)
        have hk₀_3 : ψ ((m : ℝ) / omega3) = 0 := by
          refine hψ_other _ (mem_spectrumS_iff'.mpr (Or.inr (Or.inr ⟨m, rfl⟩))) fun heq ↦ ?_
          have hlin := rat_linear_indep_one_sqrt2_sqrt3 (q1 := 0) (q2 := m) (q3 := -m) (by
            rw [omega2_def, omega3_def, div_eq_div_iff
              (Real.sqrt_ne_zero'.mpr (by norm_num)) (Real.sqrt_ne_zero'.mpr (by norm_num))] at heq
            push_cast
            linarith)
          exact hm (by exact_mod_cast hlin.2.1)
        rw [hψ0, htsum_eq]
        simp only [rhsTerm, k₀, hψ_x, hk₀_1, hk₀_3, mul_zero, mul_one, add_zero, neg_zero, zero_add]
        exact Complex.ofReal_ne_zero.mpr (coeffC_ne_zero hm)
    · by_cases hm : m = 0
      · subst hm
        simp only [Int.cast_zero, zero_div] at hψ_x hψ_other ⊢
        have htsum0 : ∑' k : {k : ℤ // k ≠ 0}, rhsTerm ψ k = 0 := by
          have hterm0 : ∀ k : {k : ℤ // k ≠ 0}, rhsTerm ψ k = 0 := fun k ↦ by
            have hk1 : ψ (k.1 : ℝ) = 0 := hψ_other _
              (mem_spectrumS_iff'.mpr (Or.inl ⟨k.1, rfl⟩)) (Int.cast_ne_zero.mpr k.2)
            have hk2 : ψ ((k.1 : ℝ) / omega2) = 0 := hψ_other _
              (mem_spectrumS_iff'.mpr (Or.inr (Or.inl ⟨k.1, rfl⟩)))
              (div_ne_zero (Int.cast_ne_zero.mpr k.2) omega_pos.2.1.ne')
            have hk3 : ψ ((k.1 : ℝ) / omega3) = 0 := hψ_other _
              (mem_spectrumS_iff'.mpr (Or.inr (Or.inr ⟨k.1, rfl⟩)))
              (div_ne_zero (Int.cast_ne_zero.mpr k.2) omega_pos.2.2.1.ne')
            simp [rhsTerm, hk1, hk2, hk3]
          simp_rw [hterm0]
          exact tsum_zero
        rw [hψ_x, htsum0, add_zero, mul_one, neg_ne_zero]
        have hQ : (paramQ : ℂ) ≠ 0 := by exact_mod_cast paramQ_pos.ne'
        have hP : (paramP : ℂ) ≠ 0 := by exact_mod_cast paramP_pos.ne'
        exact div_ne_zero hQ (mul_ne_zero (by norm_num) hP)
      · have hψ0 : ψ 0 = 0 := hψ_other 0 zero_mem_spectrumS
          (Ne.symm (div_ne_zero (Int.cast_ne_zero.mpr hm) omega_pos.2.2.1.ne'))
        let k₀ : {k : ℤ // k ≠ 0} := ⟨m, hm⟩
        have htsum_eq : ∑' k : {k : ℤ // k ≠ 0}, rhsTerm ψ k = rhsTerm ψ k₀ := by
          refine tsum_eq_single k₀ fun k hk ↦ ?_
          have hk_ne : k.1 ≠ m := fun h ↦ hk (Subtype.ext h)
          have hk1 : ψ (k.1 : ℝ) = 0 := by
            refine hψ_other _ (mem_spectrumS_iff'.mpr (Or.inl ⟨k.1, rfl⟩)) fun heq ↦ ?_
            have hlin := rat_linear_indep_one_sqrt2_sqrt3 (q1 := -m) (q2 := 0) (q3 := k.1) (by
              rw [omega3_def, eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num))] at heq
              push_cast
              linarith)
            exact k.2 (by exact_mod_cast hlin.2.2)
          have hk2 : ψ ((k.1 : ℝ) / omega2) = 0 := by
            refine hψ_other _ (mem_spectrumS_iff'.mpr (Or.inr (Or.inl ⟨k.1, rfl⟩))) fun heq ↦ ?_
            have hlin := rat_linear_indep_one_sqrt2_sqrt3 (q1 := 0) (q2 := -m) (q3 := k.1) (by
              rw [omega2_def, omega3_def,
                div_eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num))
                  (Real.sqrt_ne_zero'.mpr (by norm_num))] at heq
              push_cast
              linarith)
            exact k.2 (by exact_mod_cast hlin.2.2)
          have hk3 : ψ ((k.1 : ℝ) / omega3) = 0 := hψ_other _
            (mem_spectrumS_iff'.mpr (Or.inr (Or.inr ⟨k.1, rfl⟩)))
            (fun heq ↦ hk_ne (Int.cast_injective (mul_right_cancel₀ omega_pos.2.2.1.ne'
              ((div_eq_div_iff omega_pos.2.2.1.ne' omega_pos.2.2.1.ne').mp heq))))
          simp [rhsTerm, hk1, hk2, hk3]
        have hk₀_1 : ψ (m : ℝ) = 0 := by
          refine hψ_other _ (mem_spectrumS_iff'.mpr (Or.inl ⟨m, rfl⟩)) fun heq ↦ ?_
          have hlin := rat_linear_indep_one_sqrt2_sqrt3 (q1 := -m) (q2 := 0) (q3 := m) (by
            rw [omega3_def, eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num))] at heq
            push_cast
            linarith)
          exact hm (by exact_mod_cast hlin.2.2)
        have hk₀_2 : ψ ((m : ℝ) / omega2) = 0 := by
          refine hψ_other _ (mem_spectrumS_iff'.mpr (Or.inr (Or.inl ⟨m, rfl⟩))) fun heq ↦ ?_
          have hlin := rat_linear_indep_one_sqrt2_sqrt3 (q1 := 0) (q2 := -m) (q3 := m) (by
            rw [omega2_def, omega3_def, div_eq_div_iff
              (Real.sqrt_ne_zero'.mpr (by norm_num)) (Real.sqrt_ne_zero'.mpr (by norm_num))] at heq
            push_cast
            linarith)
          exact hm (by exact_mod_cast hlin.2.2)
        rw [hψ0, htsum_eq]
        simp only [rhsTerm, k₀, hψ_x, hk₀_1, hk₀_2, mul_zero, mul_one, add_zero, neg_zero, zero_add]
        exact Complex.ofReal_ne_zero.mpr (coeffD_ne_zero hm)

/-! ### 4. Density Reduction to Schwartz Functions with Compactly Supported Fourier Transform -/

/-- If `𝓕 δ_Λ` and `rhsDistribution` agree on every Schwartz function `F ∈ 𝓢(ℝ, ℂ)` whose Fourier
transform `𝓕 F` has compact support, then `𝓕 δ_Λ = rhsDistribution` in `𝓢'(ℝ, ℂ)`. -/
theorem fourier_deltaLambda_eq_rhs_of_eq_on_compactSupport_fourier
    (h : ∀ F : 𝓢(ℝ, ℂ), HasCompactSupport ((𝓕 F : 𝓢(ℝ, ℂ)) : ℝ → ℂ) →
      (𝓕 deltaLambda) F = rhsDistribution F) :
    𝓕 deltaLambda = rhsDistribution := by
  ext F
  let S_cs : Set 𝓢(ℝ, ℂ) := {f : 𝓢(ℝ, ℂ) | HasCompactSupport (f : ℝ → ℂ)}
  have hdense : Dense S_cs := SchwartzMap.dense_hasCompactSupport
  have hcont_inv : Continuous (𝓕⁻ : 𝓢(ℝ, ℂ) → 𝓢(ℝ, ℂ)) :=
    ContinuousFourierInv.continuous_fourierInv
  have hmem_clos : F ∈ closure ((𝓕⁻ : 𝓢(ℝ, ℂ) → 𝓢(ℝ, ℂ)) '' S_cs) := by
    have h1 : (𝓕⁻ : 𝓢(ℝ, ℂ) → 𝓢(ℝ, ℂ)) (𝓕 F) ∈
        closure ((𝓕⁻ : 𝓢(ℝ, ℂ) → 𝓢(ℝ, ℂ)) '' S_cs) :=
      image_closure_subset_closure_image hcont_inv (Set.mem_image_of_mem _ (hdense (𝓕 F)))
    simpa [FourierTransform.fourierInv_fourier_eq] using h1
  refine isClosed_eq (𝓕 deltaLambda).continuous rhsDistribution.continuous |>.closure_subset_iff.mpr
    ?_ hmem_clos
  rintro _ ⟨f, hf, rfl⟩
  have hcs_F : HasCompactSupport ((𝓕 (𝓕⁻ f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := by
    have heq : 𝓕 (𝓕⁻ f : 𝓢(ℝ, ℂ)) = f := FourierTransform.fourier_fourierInv_eq f
    rw [heq]
    exact hf
  exact h (𝓕⁻ f) hcs_F

end Papers.arxiv_2608_09354
