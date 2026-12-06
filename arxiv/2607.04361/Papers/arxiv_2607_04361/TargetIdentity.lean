module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "Approximate Feedback
   Linearization for a Nonlinear Hyperbolic PDE Class -- Part I: Volterra Truncation",
   arXiv:2607.04361 (v1), https://arxiv.org/abs/2607.04361. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04361.TargetCharacteristics
import all Papers.arxiv_2607_04361.TargetCharacteristics
import all Papers.arxiv_2607_04361.BacksteppingKernels
import Papers.arxiv_2607_04361.L2Operators
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Mild-Level Backstepping Target-System Identity

This module establishes unconditionally under standard Lean axioms that along any canonical mild
solution $u$ of the truncated Volterra feedback closed-loop system whose spatial slices remain
within the convergence radius $\min(1 / C_K, \rho_f)$, the exact Volterra backstepping
transformation $w = \mathcal{T}[u] = u - K[u]$ satisfies the linear transport target equation with
initial profile $\mathcal{T}[u_0]$ and boundary residual
$b(t) = K_N[u(\cdot, t)](1) - K[u(\cdot, t)](1)$: a.e. on $[0, 1]$ for $L^2$ canonical mild
solutions, and pointwise everywhere on $[0, 1]$ for $L^\infty$ canonical mild solutions.

## Main declarations

* `Papers.arxiv-2607.04361.backsteppingT_ae_eq_transportSol`: a.e. mild target-system identity
  for $L^2$ canonical mild solutions.
* `Papers.arxiv-2607.04361.backsteppingT_eq_transportSol`: unconditional pointwise mild
  target-system identity on $[0, 1]$ for $L^\infty$ canonical mild solutions.

## Source correspondence

Formalizes the mild-level backstepping target-system identity of `arXiv:2607.04361v1`:
* Section 9 (`sec:mainproof`), `eq:wbdy`–`eq:bdef` (`Trunc-Aut-14.tex:593-607`):
  `backsteppingT_eq_transportSol`.
* Section 10 (`sec:L2`), `Trunc-Aut-14.tex:985-986`:
  `backsteppingT_ae_eq_transportSol`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Finset Filter
open scoped ENNReal

namespace Papers.arxiv_2607_04361

/-! ## Section 4: Characteristic Invariance and Unconditional Mild Target Identity -/

private theorem controllerKernel_char_integral_eq
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ} (hf : PlantAssump f D_f rho_f)
    {n : ℕ} (hn : 2 ≤ n) {x₀ Δ σ : ℝ} (hx₀ : x₀ ≤ 1) {β : Fin n → ℝ} (hβ : β ∈ simplex n x₀)
    (hσ0 : 0 ≤ σ) (hσm : σ ≤ min (β ⟨n - 1, by omega⟩) Δ) :
    controllerKernel f n (x₀ - σ) (fun i ↦ β i - σ) =
      controllerKernel f n x₀ β +
        ∫ τ' in Set.Icc 0 σ, rawKernelOp f n (x₀ - τ') (fun i ↦ β i - τ') := by
  let b : ℝ := β ⟨n - 1, by omega⟩; have hσb : σ ≤ b := hσm.trans (min_le_left _ _)
  let G : ℝ → ℝ := fun τ' ↦ rawKernelOp f n (x₀ - τ') (fun i ↦ β i - τ')
  have hrefl : ∀ c : ℝ, 0 ≤ c → (∫ s in Set.Icc 0 c, G (b - s)) =
      ∫ τ' in Set.Icc (b - c) b, G τ' := fun c hc ↦ by
    have hcomp := intervalIntegral.integral_comp_sub_left G b (a := 0) (b := c)
    rwa [sub_zero, intervalIntegral.integral_of_le hc, intervalIntegral.integral_of_le
      (by linarith), ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at hcomp
  have h1 : controllerKernel f n x₀ β = -∫ τ' in Set.Icc 0 b, G τ' := by
    rw [controllerKernel_eq_integral_rawKernelOp f hn]; congr 1
    rw [show (∫ s in Set.Icc (0 : ℝ) b, rawKernelOp f n (x₀ - b + s) (fun i ↦ β i - b + s)) =
        ∫ s in Set.Icc (0 : ℝ) b, G (b - s) from setIntegral_congr_fun measurableSet_Icc
        fun s _ ↦ congrArg₂ (rawKernelOp f n) (by ring) (funext fun i ↦ by ring),
      hrefl b (hβ.1 _).1, sub_self]
  have h2 : controllerKernel f n (x₀ - σ) (fun i ↦ β i - σ) = -∫ τ' in Set.Icc σ b, G τ' := by
    rw [controllerKernel_eq_integral_rawKernelOp f hn]; congr 1
    rw [show (∫ s in Set.Icc 0 (b - σ), rawKernelOp f n (x₀ - σ - (b - σ) + s)
          (fun i ↦ β i - σ - (b - σ) + s)) =
        ∫ s in Set.Icc 0 (b - σ), G (b - s) from setIntegral_congr_fun measurableSet_Icc
        fun s _ ↦ congrArg₂ (rawKernelOp f n) (by ring) (funext fun i ↦ by ring),
      hrefl (b - σ) (sub_nonneg.mpr hσb), show b - (b - σ) = σ by ring]
  obtain ⟨MG, _, hGbd⟩ := rawKernelOp_bounded hf n
  have hG_int : IntegrableOn G (Set.Icc 0 b) volume :=
    integrable_Icc_of_meas_bd (g := G) (M := MG) ((rawKernelOp_measurable hf n).comp
      ((measurable_id.const_sub x₀).prodMk
        (Measurable.of_eval fun i ↦ measurable_id.const_sub (β i))))
      fun τ' hτ' ↦ hGbd (x₀ - τ')
        ⟨by linarith [hτ'.2, (hβ.1 ⟨n - 1, by omega⟩).2], by linarith [hτ'.1, hx₀]⟩
        (fun i ↦ β i - τ') ⟨fun i ↦ ⟨sub_nonneg.mpr (hτ'.2.trans (hβ.2 (Fin.mk_le_mk.mpr
          (by omega : i.1 ≤ n - 1)))), by linarith [(hβ.1 i).2, hτ'.1]⟩,
          fun a c hac ↦ by linarith [hβ.2 hac]⟩
  rw [h1, h2, integral_Icc_split hσ0 hσb hG_int]; ring

private theorem controllerKernel_char_vanish_of_lt
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {n : ℕ} (hn : 2 ≤ n) (x₀ : ℝ) {β : Fin n → ℝ} :
    controllerKernel f n (x₀ - β ⟨n - 1, by omega⟩) (fun i ↦ β i - β ⟨n - 1, by omega⟩) = 0 := by
  rw [controllerKernel_eq_integral_rawKernelOp f hn, sub_self, Set.Icc_self,
    setIntegral_measure_zero _ Real.volume_singleton, neg_zero]

private lemma measurable_uncurry_plantF_param {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ}
    {D_f rho_f : ℝ} (hf : PlantAssump f D_f rho_f)
    {v : ℝ → ℝ → ℝ} (hv_meas : Measurable (Function.uncurry v)) :
    Measurable (fun p : ℝ × ℝ ↦ plantF f (v p.1) p.2) :=
  (funext fun p ↦ plantF_def f (v p.1) p.2 : (fun p : ℝ × ℝ ↦ plantF f (v p.1) p.2) =
      fun p ↦ ∑' k : ℕ, volterraTerm (k + 2) (f (k + 2)) (v p.1) p.2) ▸
    Measurable.tsum fun k ↦
      measurable_uncurry_volterraTerm_param (hf.measurable_uncurry (k + 2)) hv_meas

private theorem measurable_plantF_on_Icc
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r Δ : ℝ} (hf : PlantAssump f D_f rho_f)
    (_hr_rho : r < rho_f) {w : ℝ → ℝ → ℝ} (hw_meas : Measurable (Function.uncurry w))
    (_hw_l2 : ∀ σ ∈ Set.Icc 0 Δ, MemL201 (w σ) ∧ l2Norm (w σ) ≤ r) :
    Measurable (fun p : ℝ × ℝ ↦
      if p ∈ Set.Icc 0 Δ ×ˢ Set.Icc (0 : ℝ) 1 then plantF f (w p.1) p.2 else 0) :=
  Measurable.ite (measurableSet_Icc.prod measurableSet_Icc)
    (measurable_uncurry_plantF_param hf hw_meas) measurable_const

private lemma integrableOn_shifted_simplex_int {n : ℕ} {x₀ τ' : ℝ} {φ : (Fin n → ℝ) → ℝ}
    (hφ : IntegrableOn φ (simplex n (x₀ - τ')) volume) (hτ' : 0 ≤ τ') (hn : 1 ≤ n) :
    IntegrableOn (fun β ↦ φ (fun i ↦ β i - τ'))
      {β ∈ simplex n x₀ | τ' ≤ β ⟨n - 1, by omega⟩} volume ∧
      (∫ β in {β ∈ simplex n x₀ | τ' ≤ β ⟨n - 1, by omega⟩}, φ (fun i ↦ β i - τ')) =
        ∫ η in simplex n (x₀ - τ'), φ η := by
  let ψ : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.addRight (fun _ : Fin n ↦ τ')
  have himg : {β ∈ simplex n x₀ | τ' ≤ β ⟨n - 1, by omega⟩} = ψ '' simplex n (x₀ - τ') := by
    ext β; simp only [Set.mem_sep_iff, Set.mem_image]; constructor
    · rintro ⟨hβ, hτb⟩
      exact ⟨fun i ↦ β i - τ', ⟨fun i ↦ ⟨sub_nonneg.mpr
        (hτb.trans (hβ.2 (Fin.mk_le_mk.mpr (by omega)))), by linarith [(hβ.1 i).2]⟩,
        fun a b hab ↦ by linarith [hβ.2 hab]⟩, by ext i; dsimp [ψ]; ring⟩
    · rintro ⟨η, hη, rfl⟩
      exact ⟨⟨fun i ↦ ⟨by dsimp [ψ]; linarith [(hη.1 i).1, hτ'],
        by dsimp [ψ]; linarith [(hη.1 i).2]⟩, fun a b hab ↦ by dsimp [ψ]; linarith [hη.2 hab]⟩,
        by dsimp [ψ]; linarith [(hη.1 ⟨n - 1, by omega⟩).1]⟩
  have hpre : ψ ⁻¹' (ψ '' simplex n (x₀ - τ')) = simplex n (x₀ - τ') :=
    Set.preimage_image_eq _ ψ.injective
  have hmp := measurePreserving_add_right (volume : Measure (Fin n → ℝ)) (fun _ : Fin n ↦ τ')
  have hint : IntegrableOn (fun β ↦ φ (fun i ↦ β i - τ')) (ψ '' simplex n (x₀ - τ')) volume := by
    refine (hmp.integrableOn_comp_preimage ψ.measurableEmbedding
      (s := ψ '' simplex n (x₀ - τ')) (f := fun β ↦ φ (fun i ↦ β i - τ'))).mp ?_
    change IntegrableOn ((fun β ↦ φ (fun i ↦ β i - τ')) ∘ ψ) (ψ ⁻¹' (ψ '' simplex n (x₀ - τ')))
      volume
    rw [hpre]; exact hφ.congr_fun (fun η _ ↦ by dsimp [Function.comp, ψ]; congr 1; ext i; ring)
      (measurableSet_simplex n (x₀ - τ'))
  have hset := hmp.setIntegral_preimage_emb ψ.measurableEmbedding (fun β ↦ φ (fun i ↦ β i - τ'))
    (ψ '' simplex n (x₀ - τ'))
  change (∫ x in ψ ⁻¹' (ψ '' simplex n (x₀ - τ')), φ fun i ↦ ψ x i - τ') =
    ∫ y in ψ '' simplex n (x₀ - τ'), φ fun i ↦ y i - τ' at hset
  rw [hpre, show (fun η : Fin n → ℝ ↦ φ (fun i ↦ ψ η i - τ')) = φ from
    funext fun η ↦ congrArg φ (funext fun i ↦ by dsimp [ψ]; ring)] at hset
  rw [himg]; exact ⟨hint, hset.symm⟩

private lemma rawKernelOp_eq_sub_sum_local (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) {n : ℕ}
    (hn : 2 ≤ n) (y : ℝ) :
    rawKernelOp f n y = fun ξ ↦ f n y ξ - ∑ m ∈ Finset.Icc 2 (n - 1),
      couplingOp n m (controllerKernel f (n - m + 1)) (f m) y ξ := by
  by_cases hn3 : 3 ≤ n
  · exact funext (rawKernelOp_succ_eq f hn3 y)
  · rcases n with _ | _ | k <;> [omega; omega; skip]
    have hk0 : k = 0 := by omega
    subst hk0; ext ξ; simp [rawKernelOp_two_eq]

private lemma simplexL2Norm_sum_prod_erase_le {n : ℕ} {y r : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) {v : ℝ → ℝ} (hv : MemL201 v) (hvr : l2Norm v ≤ r) :
    MemLp (fun η : Fin n → ℝ ↦ ∑ j : Fin n, ∏ i ∈ Finset.univ.erase j, |v (η i)|)
      2 (simplexMeasure n y) ∧
    simplexL2Norm n y
        (fun η : Fin n → ℝ ↦ ∑ j : Fin n, ∏ i ∈ Finset.univ.erase j, |v (η i)|) ≤
      (n : ℝ) * r ^ (n - 1) / Real.sqrt (n.factorial : ℝ) := by
  obtain ⟨hv_abs, hv_abs_norm⟩ := memL201_abs_local hv
  let vabs : ℝ → ℝ := fun s ↦ |v s|; have hr0 : 0 ≤ r := (l2Norm_nonneg v).trans hvr
  have hv_sq_int : IntegrableOn (fun s ↦ |vabs s| ^ 2) (Set.Icc 0 y) volume :=
    (by simpa [IntegrableOn, unitIntervalMeasure_def, sq_abs, vabs] using
      ((memL201_def _).mp hv_abs).integrable_sq :
      IntegrableOn (fun s ↦ |vabs s| ^ 2) (Set.Icc 0 1) volume).mono_set
      (Set.Icc_subset_Icc_right hy.2)
  have hsq_le : (∫ s in Set.Icc 0 y, |vabs s| ^ 2) ≤ r ^ 2 :=
    (setIntegral_abs_sq_le_l2Norm_sq hv_abs hy).trans
      (by rw [hv_abs_norm]; exact pow_le_pow_left₀ (l2Norm_nonneg v) hvr 2)
  have hv_one : IntegrableOn vabs (Set.Icc 0 y) volume :=
    IntegrableOn.mono_set (memLp_one_iff_integrable.mp (memL101_of_memL201 hv_abs))
      (Set.Icc_subset_Icc_right hy.2)
  let h : Fin n → (Fin n → ℝ) → ℝ := fun j η ↦ ∏ i ∈ Finset.univ.erase j, vabs (η i)
  let g : Bool → Fin n → Fin n → ℝ → ℝ := fun b j i s ↦
    if i = j then 1 else cond b (|vabs s| ^ 2) (vabs s)
  have hh_eq : ∀ j : Fin n, h j = fun η ↦ ∏ i : Fin n, g false j i (η i) := fun j ↦ by
    ext η; dsimp only [h, g, cond]
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ if i = j then (1 : ℝ) else vabs (η i))
      (Finset.mem_univ j), ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul]
    exact Finset.prod_congr rfl fun i hi ↦
      (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)).symm
  have hh_sq : ∀ j : Fin n, (fun η : Fin n → ℝ ↦ |h j η| ^ 2) =
      fun η ↦ ∏ i : Fin n, g true j i (η i) := fun j ↦ by
    ext η; rw [hh_eq j, Finset.abs_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ by dsimp only [g, cond]; split_ifs <;> simp
  have hcube_sq : ∀ j : Fin n, IntegrableOn (fun η ↦ |h j η| ^ 2) (cube n y) volume := fun j ↦ by
    rw [hh_sq j]; exact integrableOn_prod_cube fun i ↦ by
      dsimp only [g, cond]; split_ifs
      exacts [integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne), hv_sq_int]
  have hh_aesm : ∀ j : Fin n, AEStronglyMeasurable (h j) (volume.restrict (cube n y)) := fun j ↦ by
    rw [hh_eq j]; exact (integrableOn_prod_cube fun i ↦ by
      dsimp only [g, cond]; split_ifs
      exacts [integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne),
        hv_one]).aestronglyMeasurable
  let F : (Fin n → ℝ) → ℝ := fun η ↦ ∑ j : Fin n, h j η
  have hF_lp : MemLp F 2 (simplexMeasure n y) := memLp_finsetSum Finset.univ fun j _ ↦ by
    rw [simplexMeasure_def, memLp_two_iff_integrable_sq ((hh_aesm j).mono_set
      (simplex_subset_cube n y))]
    exact ((hcube_sq j).mono_set (simplex_subset_cube n y)).congr_fun
      (fun η _ ↦ by dsimp only; rw [sq_abs]) (measurableSet_simplex n y)
  refine ⟨hF_lp, ?_⟩
  have hcube_le : ∀ j : Fin n, (∫ η in cube n y, |h j η| ^ 2) ≤ r ^ (2 * (n - 1)) := fun j ↦ by
    rw [hh_sq j, integral_prod_over_cube, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      Finset.prod_congr rfl (g := fun _ ↦ ∫ s in Set.Icc 0 y, |vabs s| ^ 2)
        fun i hi ↦ by simp [g, Finset.ne_of_mem_erase hi], Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    simp only [g, ↓reduceIte, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hy.1]
    exact (mul_le_mul hy.2 (pow_le_pow_left₀ (integral_nonneg fun _ ↦ sq_nonneg _) hsq_le _)
      (pow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _) zero_le_one).trans_eq
      (by rw [one_mul, ← pow_mul, mul_comm 2 (n - 1)])
  have hF_sym : ∀ (σ : Equiv.Perm (Fin n)) (η : Fin n → ℝ), |F (η ∘ σ)| ^ 2 = |F η| ^ 2 :=
    fun σ η ↦ congrArg (|·| ^ 2) <| Finset.sum_equiv σ (fun _ ↦ by simp) fun j _ ↦ by
      dsimp only [h]; exact Finset.prod_bij (fun i _ ↦ σ i)
        (fun i hi ↦ Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_erase.mp hi).1
          (σ.injective heq), Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ σ.injective h)
        (fun k hk ↦ ⟨σ.symm k, Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_erase.mp hk).1
          (by rw [← heq, σ.apply_symm_apply]), Finset.mem_univ _⟩, σ.apply_symm_apply k⟩)
        (fun _ _ ↦ rfl)
  have hsq_sum_bd : ∀ η : Fin n → ℝ, |F η| ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, |h j η| ^ 2 := fun η ↦ by
    simpa [F, sq_abs, Finset.card_univ, Fintype.card_fin] using Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin n)) (fun _ ↦ (1 : ℝ)) (fun j ↦ h j η)
  have hF_cube_int : IntegrableOn (fun η ↦ |F η| ^ 2) (cube n y) volume :=
    Integrable.mono' ((integrable_finsetSum Finset.univ fun j _ ↦ hcube_sq j).const_mul n)
      ((((Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦ hh_aesm j).congr
        (Eventually.of_forall fun η ↦ Finset.sum_apply η Finset.univ h)).norm.pow 2).congr
        (Eventually.of_forall fun η ↦ congrArg (· ^ 2) (Real.norm_eq_abs _)))
      (Eventually.of_forall fun η ↦ (Real.norm_eq_abs _).trans_le
        ((abs_of_nonneg (sq_nonneg _)).trans_le (hsq_sum_bd η)))
  refine (sq_le_sq₀ (simplexL2Norm_nonneg n y F) (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg hr0 _)) (Real.sqrt_nonneg _))).mp ?_
  rw [simplexL2Norm_sq_eq_integral hF_lp, integral_symmetrization_simplex hF_cube_int hF_sym,
    div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_div, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((setIntegral_mono_on hF_cube_int
    ((integrable_finsetSum Finset.univ fun j _ ↦ hcube_sq j).const_mul n)
    (measurableSet_cube n y) fun η _ ↦ hsq_sum_bd η).trans ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hcube_sq j]
  exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (s := Finset.univ)
    fun j _ ↦ hcube_le j).trans_eq (by rw [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul])) (Nat.cast_nonneg n)).trans_eq
    (by rw [← pow_mul, mul_comm (n - 1) 2]; ring)

private lemma integral_sum_prod_erase_le {n : ℕ} {y r : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    {v : ℝ → ℝ} (hv : MemL201 v) (hvr : l2Norm v ≤ r) :
    (∫ η in simplex n y, ∑ j : Fin n, ∏ i ∈ Finset.univ.erase j, |v (η i)|) ≤
      (n : ℝ) * r ^ (n - 1) := by
  obtain ⟨hH_lp, hH_s2⟩ := simplexL2Norm_sum_prod_erase_le (n := n) hy hv hvr
  have h1_lp : MemLp (fun _ : Fin n → ℝ ↦ (1 : ℝ)) 2 (simplexMeasure n y) := memLp_const 1
  have h1_s2 : simplexL2Norm n y (fun _ : Fin n → ℝ ↦ (1 : ℝ)) ≤ Real.sqrt (n.factorial : ℝ) :=
    (sq_le_sq₀ (simplexL2Norm_nonneg _ _ _) (Real.sqrt_nonneg _)).mp <| by
      rw [simplexL2Norm_sq_eq_integral h1_lp, Real.sq_sqrt (Nat.cast_nonneg _)]
      simp only [abs_one, one_pow, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
        volume_simplex hy.1, ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hy.1 n)
          (Nat.cast_nonneg _))]
      exact (div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos n))).mpr
        ((pow_le_one₀ hy.1 hy.2).trans (by exact_mod_cast Nat.factorial_pos n)) |>.trans
        (by exact_mod_cast Nat.factorial_pos n)
  rw [setIntegral_congr_fun (measurableSet_simplex _ _) fun _ _ ↦ (one_mul _).symm,
    ← simplexMeasure_def]
  exact (integral_mul_le_simplexL2Norm_mul_simplexL2Norm h1_lp hH_lp).trans
    ((mul_le_mul h1_s2 hH_s2 (simplexL2Norm_nonneg _ _ _) (Real.sqrt_nonneg _)).trans_eq
      (by have hne : Real.sqrt (n.factorial : ℝ) ≠ 0 :=
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne'; field_simp [hne]))

private lemma integrableOn_and_abs_controllerKernel_erase_sum_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r Mg : ℝ}
    (hf : PlantAssump f D_f rho_f) {p : ℕ} (hp : 2 ≤ p) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    {v g : ℝ → ℝ} (hv : MemL201 v) (hvr : l2Norm v ≤ r)
    (hg_m : Measurable (fun s ↦ if s ∈ Set.Icc (0 : ℝ) 1 then g s else 0))
    (hMg0 : 0 ≤ Mg) (hg_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, |g s| ≤ Mg) :
    IntegrableOn (fun η : Fin p → ℝ ↦ controllerKernel f p y η *
        ∑ j : Fin p, g (η j) * ∏ i ∈ Finset.univ.erase j, v (η i)) (simplex p y) volume ∧
      |∫ η in simplex p y, controllerKernel f p y η *
          ∑ j : Fin p, g (η j) * ∏ i ∈ Finset.univ.erase j, v (η i)| ≤
        Mg * (controllerDK D_f * Real.exp controllerUpsilonK *
          controllerCK D_f rho_f ^ (p - 1) * (p : ℝ) * r ^ (p - 1)) := by
  classical
  obtain ⟨hsum_lp, hsum_le⟩ := simplexL2Norm_sum_prod_erase_le (n := p) hy hv hvr
  let H_abs : (Fin p → ℝ) → ℝ := fun η ↦ ∑ j : Fin p, ∏ i ∈ Finset.univ.erase j, |v (η i)|
  have h_aesm : AEStronglyMeasurable (fun η : Fin p → ℝ ↦
      ∑ j : Fin p, g (η j) * ∏ i ∈ Finset.univ.erase j, v (η i)) (simplexMeasure p y) := by
    have hsm : AEStronglyMeasurable (fun η : Fin p → ℝ ↦
        ∑ j : Fin p, (if η j ∈ Set.Icc (0 : ℝ) 1 then g (η j) else 0) *
          ∏ i ∈ Finset.univ.erase j, v (η i)) (simplexMeasure p y) :=
      (Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦
        (hg_m.comp (measurable_pi_apply j)).aestronglyMeasurable.mul
          (integrableOn_prod_erase_simplex j (memL101_of_memL201 hv) hy).aestronglyMeasurable).congr
        (Eventually.of_forall fun η ↦ by simp)
    refine hsm.congr ?_; rw [simplexMeasure_def]
    exact ae_restrict_of_forall_mem (measurableSet_simplex p y) fun η hη ↦
      Finset.sum_congr rfl fun j _ ↦ by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨(hη.1 j).1, (hη.1 j).2.trans hy.2⟩ h]
  have h_dom_ae : ∀ᵐ η ∂simplexMeasure p y,
      ‖∑ j : Fin p, g (η j) * ∏ i ∈ Finset.univ.erase j, v (η i)‖ ≤ Mg * H_abs η := by
    rw [simplexMeasure_def]
    filter_upwards [self_mem_ae_restrict (measurableSet_simplex p y)] with η hη
    rw [Real.norm_eq_abs]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_; rw [abs_mul, Finset.abs_prod]
    exact mul_le_mul (hg_bd _ ⟨(hη.1 j).1, (hη.1 j).2.trans hy.2⟩) le_rfl
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hMg0
  have hprod_int : Integrable (fun η : Fin p → ℝ ↦ controllerKernel f p y η *
      ∑ j : Fin p, g (η j) * ∏ i ∈ Finset.univ.erase j, v (η i)) (simplexMeasure p y) :=
    (controllerKernel_memLp_two hf p hy).integrable_mul (hsum_lp.const_mul Mg |>.mono' h_aesm
      h_dom_ae)
  refine ⟨by rwa [IntegrableOn, ← simplexMeasure_def], abs_integral_le_integral_abs.trans ?_⟩
  have habs_le : (∫ η in simplex p y, |controllerKernel f p y η *
        ∑ j : Fin p, g (η j) * ∏ i ∈ Finset.univ.erase j, v (η i)|) ≤
      ∫ η in simplex p y, |controllerKernel f p y η| * (Mg * H_abs η) := by
    rw [← simplexMeasure_def]
    refine integral_mono_ae hprod_int.abs (((controllerKernel_memLp_two hf p
      hy).norm.integrable_mul (hsum_lp.const_mul Mg)).congr (Eventually.of_forall fun η ↦ by
        change ‖controllerKernel f p y η‖ * (Mg * H_abs η) = _; rw [Real.norm_eq_abs])) ?_
    filter_upwards [h_dom_ae] with η hη
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by rwa [← Real.norm_eq_abs]) (abs_nonneg _)
  have hK_lp : MemLp (fun η ↦ |controllerKernel f p y η|) 2 (simplexMeasure p y) :=
    (controllerKernel_memLp_two hf p hy).norm.ae_eq
      (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _)
  have hK_eq : simplexL2Norm p y (fun η ↦ |controllerKernel f p y η|) =
      simplexL2Norm p y (controllerKernel f p y) := by
    rw [simplexL2Norm_def, simplexL2Norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae hK_lp.aestronglyMeasurable
      (controllerKernel_memLp_two hf p hy).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs]))
  have hH_mul : simplexL2Norm p y (fun η ↦ Mg * H_abs η) = Mg * simplexL2Norm p y H_abs := by
    rw [simplexL2Norm_def, simplexL2Norm_def, show (fun η ↦ Mg * H_abs η) = Mg • H_abs from rfl,
      eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_of_nonneg hMg0]
  have hCK_s2 : simplexL2Norm p y (controllerKernel f p y) ≤
      Real.sqrt (p.factorial : ℝ) * controllerDK D_f * controllerCK D_f rho_f ^ (p - 1) *
        Real.exp controllerUpsilonK := by
    refine (controllerKernel_simplexL2Norm_le hf hp hy).trans ?_
    have hbase : 0 ≤ Real.sqrt (p.factorial : ℝ) * controllerDK D_f *
        controllerCK D_f rho_f ^ (p - 1) := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      hf.controllerDK_pos.le) (pow_nonneg hf.controllerCK_pos.le _)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr (pow_le_one₀ hy.1 hy.2))
      hbase) (Real.exp_le_exp.mpr (mul_le_of_le_one_right controllerUpsilonK_pos.le hy.2))
      (Real.exp_nonneg _) (mul_nonneg hbase zero_le_one)).trans_eq (by ring)
  have hcs := integral_mul_le_simplexL2Norm_mul_simplexL2Norm hK_lp (hsum_lp.const_mul Mg)
  rw [hK_eq, hH_mul] at hcs
  have hfac_ne : Real.sqrt (p.factorial : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos p))).ne'
  exact habs_le.trans ((hcs.trans (mul_le_mul hCK_s2 (mul_le_mul_of_nonneg_left hsum_le hMg0)
    (mul_nonneg hMg0 (simplexL2Norm_nonneg _ _ _)) (mul_nonneg (mul_nonneg (mul_nonneg
      (Real.sqrt_nonneg _) hf.controllerDK_pos.le) (pow_nonneg hf.controllerCK_pos.le _))
      (Real.exp_nonneg _)))).trans_eq (by field_simp [hfac_ne]))

private lemma measurable_erase_sum_slice {p : ℕ} {G : ℝ → ℝ → ℝ}
    (hG : Measurable (fun q : ℝ × ℝ ↦ G q.1 q.2))
    {w : ℝ → ℝ → ℝ} (hw : Measurable (Function.uncurry w)) :
    Measurable (fun q : ℝ × (Fin p → ℝ) ↦
      ∑ j : Fin p, G q.1 (q.2 j) * ∏ i ∈ Finset.univ.erase j, w q.1 (q.2 i)) :=
  Finset.measurable_sum _ fun j _ ↦
    (hG.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).mul
      (Finset.measurable_prod _ fun i _ ↦
        hw.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

private lemma integrableOn_Icc_controllerKernel_erase_sum
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r x₀ Δ MG : ℝ}
    (hf : PlantAssump f D_f rho_f) {p : ℕ} (hp : 2 ≤ p) (hΔx : Δ ≤ x₀) (hx₀ : x₀ ≤ 1)
    {w : ℝ → ℝ → ℝ} (hw_meas : Measurable (Function.uncurry w))
    (hw_l2 : ∀ σ ∈ Set.Icc 0 Δ, MemL201 (w σ) ∧ l2Norm (w σ) ≤ r)
    {G : ℝ → ℝ → ℝ} (hG_m : Measurable (fun q : ℝ × ℝ ↦
      if q ∈ Set.Icc 0 Δ ×ˢ Set.Icc (0 : ℝ) 1 then G q.1 q.2 else 0))
    (hMG0 : 0 ≤ MG) (hG_bd : ∀ τ' ∈ Set.Icc 0 Δ, ∀ y ∈ Set.Icc (0 : ℝ) 1, |G τ' y| ≤ MG) :
    IntegrableOn (fun τ' ↦ ∫ η in simplex p (x₀ - τ'), controllerKernel f p (x₀ - τ') η *
      ∑ j : Fin p, G τ' (η j) * ∏ i ∈ Finset.univ.erase j, w τ' (η i)) (Set.Icc 0 Δ) volume := by
  let Gcut : ℝ → ℝ → ℝ := fun a b ↦
    if (a, b) ∈ Set.Icc 0 Δ ×ˢ Set.Icc (0 : ℝ) 1 then G a b else 0
  have hcongr : ∀ τ' ∈ Set.Icc 0 Δ, (∫ η in simplex p (x₀ - τ'),
      controllerKernel f p (x₀ - τ') η *
        ∑ j : Fin p, Gcut τ' (η j) * ∏ i ∈ Finset.univ.erase j, w τ' (η i)) =
      ∫ η in simplex p (x₀ - τ'), controllerKernel f p (x₀ - τ') η *
        ∑ j : Fin p, G τ' (η j) * ∏ i ∈ Finset.univ.erase j, w τ' (η i) := fun τ' hτ' ↦
    setIntegral_congr_fun (measurableSet_simplex p _) fun η hη ↦ congrArg _
      (Finset.sum_congr rfl fun j _ ↦ by
        simp only [Gcut, show (τ', η j) ∈ Set.Icc 0 Δ ×ˢ Set.Icc (0 : ℝ) 1 from
          ⟨hτ', ⟨(hη.1 j).1, (hη.1 j).2.trans (by linarith [hτ'.1, hx₀])⟩⟩, ↓reduceIte])
  refine (integrable_Icc_of_meas_bd (measurable_simplex_integral_param
    (measurable_id.const_sub x₀) (((measurable_controllerKernel hf p).comp
      ((measurable_id.const_sub x₀).comp measurable_fst |>.prodMk measurable_snd)).mul
      (measurable_erase_sum_slice (G := Gcut) hG_m hw_meas)))
    (M := MG * (controllerDK D_f * Real.exp controllerUpsilonK *
      controllerCK D_f rho_f ^ (p - 1) * (p : ℝ) * r ^ (p - 1))) fun τ' hτ' ↦
    (integrableOn_and_abs_controllerKernel_erase_sum_le hf hp (y := x₀ - τ')
      ⟨by linarith [hτ'.2, hΔx], by linarith [hτ'.1, hx₀]⟩
      (hw_l2 τ' hτ').1 (hw_l2 τ' hτ').2 (measurable_slice_Icc_of_prod G hG_m hτ') hMG0
      (hG_bd τ' hτ')).2.trans_eq' (congrArg (|·|) (hcongr τ' hτ').symm)).congr_fun
    hcongr measurableSet_Icc

private lemma integrableOn_maj_shifted_S' {n : ℕ} {x₀ Δ r MG MKMF : ℝ}
    (hΔx : Δ ≤ x₀) (hx₀ : x₀ ≤ 1) (hn : 1 ≤ n) (hMG0 : 0 ≤ MG) (hMKMF : 0 ≤ MKMF)
    {w : ℝ → ℝ → ℝ} (hw_meas : Measurable (Function.uncurry w))
    (hw_l2 : ∀ σ ∈ Set.Icc 0 Δ, MemL201 (w σ) ∧ l2Norm (w σ) ≤ r) :
    IntegrableOn (fun q : ℝ × (Fin n → ℝ) ↦
      MG * tensorProd n (fun s ↦ |w q.1 s|) (fun i ↦ q.2 i - q.1) +
        MKMF * ∑ j : Fin n, ∏ i ∈ Finset.univ.erase j, |w q.1 (q.2 i - q.1)|)
      {q : ℝ × (Fin n → ℝ) | q.1 ∈ Set.Icc 0 Δ ∧ q.2 ∈ simplex n x₀ ∧ q.1 ≤ q.2 ⟨n - 1, by omega⟩}
      volume := by
  let S' : Set (ℝ × (Fin n → ℝ)) :=
    {q | q.1 ∈ Set.Icc 0 Δ ∧ q.2 ∈ simplex n x₀ ∧ q.1 ≤ q.2 ⟨n - 1, by omega⟩}
  let maj : ℝ × (Fin n → ℝ) → ℝ := fun q ↦
    MG * tensorProd n (fun s ↦ |w q.1 s|) (fun i ↦ q.2 i - q.1) +
      MKMF * ∑ j : Fin n, ∏ i ∈ Finset.univ.erase j, |w q.1 (q.2 i - q.1)|
  have hS'_m : MeasurableSet S' :=
    (measurableSet_Icc.preimage measurable_fst :
      MeasurableSet {q : ℝ × (Fin n → ℝ) | q.1 ∈ Set.Icc 0 Δ}).inter
    (((measurableSet_simplex n x₀).preimage measurable_snd).inter
      (measurableSet_le measurable_fst ((measurable_pi_apply (⟨n - 1, by omega⟩ : Fin n)).comp
        measurable_snd)))
  have hGabs_m : Measurable (fun p : ℝ × ℝ ↦ |w p.1 p.2|) := continuous_abs.measurable.comp hw_meas
  have hsub_m : ∀ i : Fin n, Measurable (fun q : ℝ × (Fin n → ℝ) ↦ q.2 i - q.1) := fun i ↦
    ((measurable_pi_apply i).comp measurable_snd).sub measurable_fst
  have hmaj_m : Measurable maj :=
    ((Finset.measurable_prod Finset.univ fun i _ ↦ hGabs_m.comp (measurable_fst.prodMk
      (hsub_m i))).const_mul MG).add
      ((Finset.measurable_sum Finset.univ fun _ _ ↦ Finset.measurable_prod _ fun i _ ↦
        hGabs_m.comp (measurable_fst.prodMk (hsub_m i))).const_mul MKMF)
  let C_maj : ℝ := MG * (r ^ n / (n.factorial : ℝ)) + MKMF * ((n : ℝ) * r ^ (n - 1))
  rw [← integrable_indicator_iff hS'_m, Measure.volume_eq_prod,
    integrable_prod_iff (hmaj_m.indicator hS'_m).aestronglyMeasurable]
  have hfib : ∀ τ' ∈ Set.Icc 0 Δ, Integrable (fun β ↦ S'.indicator maj (τ', β)) volume ∧
      (∫ β, ‖S'.indicator maj (τ', β)‖) ≤ C_maj := fun τ' hτ' ↦ by
    have hxt01 : x₀ - τ' ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hτ'.2, hΔx], by linarith [hτ'.1, hx₀]⟩
    have hGl1 : MemL101 (fun s ↦ |w τ' s|) :=
      memL101_of_memL201 (memL201_abs_local (hw_l2 τ' hτ').1).1
    have htp := integrableOn_tensorProd_simplex (n := n) hGl1 hxt01
    have hsm : IntegrableOn (fun η ↦ ∑ j : Fin n, ∏ i ∈ Finset.univ.erase j, |w τ' (η i)|)
        (simplex n (x₀ - τ')) volume :=
      integrable_finsetSum _ fun j _ ↦ integrableOn_prod_erase_simplex j hGl1 hxt01
    obtain ⟨hsh_int, hsh_eq⟩ := integrableOn_shifted_simplex_int
      ((htp.const_mul MG).add (hsm.const_mul MKMF)) hτ'.1 hn
    let Ssl : Set (Fin n → ℝ) := {β ∈ simplex n x₀ | τ' ≤ β ⟨n - 1, by omega⟩}
    have hSsl_m : MeasurableSet Ssl := (measurableSet_simplex n x₀).inter
      (measurableSet_le measurable_const (measurable_pi_apply _))
    have hind : (fun β ↦ S'.indicator maj (τ', β)) = Ssl.indicator (fun β ↦ maj (τ', β)) := by
      ext β; by_cases hb : (τ', β) ∈ S'
      · rw [Set.indicator_of_mem hb, Set.indicator_of_mem (⟨hb.2.1, hb.2.2⟩ : β ∈ Ssl)]
      · rw [Set.indicator_of_notMem hb,
          Set.indicator_of_notMem fun h : β ∈ Ssl ↦ hb ⟨hτ', h.1, h.2⟩]
    refine ⟨((integrable_indicator_iff hSsl_m).mpr hsh_int).congr
      (Eventually.of_forall fun β ↦ congrFun hind.symm β), ?_⟩
    rw [show (fun β ↦ ‖S'.indicator maj (τ', β)‖) = Ssl.indicator (fun β ↦ maj (τ', β)) by
      ext β; rw [congrFun hind β, Real.norm_eq_abs]; by_cases hb : β ∈ Ssl
      · rw [Set.indicator_of_mem hb, abs_of_nonneg (add_nonneg (mul_nonneg hMG0
          (by rw [tensorProd_apply]; exact Finset.prod_nonneg fun _ _ ↦ abs_nonneg _))
          (mul_nonneg hMKMF
            (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)))]
      · rw [Set.indicator_of_notMem hb, abs_zero],
      integral_indicator hSsl_m, show (∫ β in Ssl, maj (τ', β)) = ∫ η in simplex n (x₀ - τ'),
        (MG * tensorProd n (fun s ↦ |w τ' s|) η +
          MKMF * ∑ j : Fin n, ∏ i ∈ Finset.univ.erase j, |w τ' (η i)|) from hsh_eq,
      integral_add (htp.const_mul MG) (hsm.const_mul MKMF), integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (integral_tensorProd_abs_le hxt01 (hw_l2 τ' hτ').1 (hw_l2 τ' hτ').2) hMG0)
      (mul_le_mul_of_nonneg_left
        (integral_sum_prod_erase_le hxt01 (hw_l2 τ' hτ').1 (hw_l2 τ' hτ').2) hMKMF)
  refine ⟨Eventually.of_forall fun τ' ↦ ?_, ?_⟩
  · by_cases hτ' : τ' ∈ Set.Icc 0 Δ
    · exact (hfib τ' hτ').1
    · rw [show (fun β ↦ S'.indicator maj (τ', β)) = 0 from
        funext fun β ↦ Set.indicator_of_notMem (fun (h : (τ', β) ∈ S') ↦ hτ' h.1) _]
      exact integrable_zero _ _ _
  · have hIcc := integrable_Icc_of_meas_bd (a := 0) (b := Δ) (M := C_maj)
      ((hmaj_m.indicator hS'_m).norm.stronglyMeasurable (β := ℝ)
        |>.integral_prod_right (f := fun τ' β ↦ ‖S'.indicator maj (τ', β)‖)).measurable
      fun τ' hτ' ↦ (abs_of_nonneg (integral_nonneg
        (f := fun β ↦ ‖S'.indicator maj (τ', β)‖) fun _ ↦ norm_nonneg _)).symm ▸ (hfib τ' hτ').2
    rw [← integrable_indicator_iff measurableSet_Icc] at hIcc
    exact hIcc.congr (Eventually.of_forall fun τ' ↦ by
      by_cases hτ' : τ' ∈ Set.Icc 0 Δ
      · rw [Set.indicator_of_mem hτ']
      · simp [Set.indicator_of_notMem hτ',
          Set.indicator_of_notMem (fun h : (τ', _) ∈ S' ↦ hτ' h.1)])

private theorem volterraTerm_char_diff
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r : ℝ} (hf : PlantAssump f D_f rho_f)
    {n : ℕ} (hn : 2 ≤ n) {x₀ Δ : ℝ} (hΔ : 0 ≤ Δ) (hΔx : Δ ≤ x₀) (hx₀ : x₀ ≤ 1)
    {w : ℝ → ℝ → ℝ} (hw_meas : Measurable (Function.uncurry w))
    (hw_l2 : ∀ σ ∈ Set.Icc 0 Δ, MemL201 (w σ) ∧ l2Norm (w σ) ≤ r) (hr_rho : r < rho_f)
    (hw_char : ∀ β ∈ Set.Icc 0 x₀, ∀ σ ∈ Set.Icc 0 (min β Δ),
      w σ (β - σ) = w 0 β + ∫ τ' in Set.Icc 0 σ, plantF f (w τ') (β - τ')) :
    volterraTerm n (controllerKernel f n) (w Δ) (x₀ - Δ) -
        volterraTerm n (controllerKernel f n) (w 0) x₀ =
      ∫ τ' in Set.Icc 0 Δ,
        ((∫ η in simplex n (x₀ - τ'), rawKernelOp f n (x₀ - τ') η * tensorProd n (w τ') η) +
          ∫ η in simplex n (x₀ - τ'), controllerKernel f n (x₀ - τ') η *
            ∑ j : Fin n, plantF f (w τ') (η j) * ∏ i ∈ Finset.univ.erase j, w τ' (η i)) := by
  classical
  have hxd01 : x₀ - Δ ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hΔx, by linarith⟩
  have hx₀01 : x₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hΔ.trans hΔx, hx₀⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 Δ := ⟨le_rfl, hΔ⟩
  have hr0 : 0 ≤ r := (l2Norm_nonneg _).trans (hw_l2 0 h0_mem).2
  let MF : ℝ := plantBoundMF D_f rho_f r
  have hMFbd : ∀ τ' ∈ Set.Icc 0 Δ, ∀ y ∈ Set.Icc (0 : ℝ) 1, |plantF f (w τ') y| ≤ MF :=
    fun τ' hτ' y hy ↦ abs_plantF_le_of_l2Norm hf ⟨hr0, hr_rho⟩ (hw_l2 τ' hτ').1 (hw_l2 τ' hτ').2 hy
  have hMF0 : 0 ≤ MF := (abs_nonneg _).trans (hMFbd 0 h0_mem 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨MG, hMG0, hGbd⟩ := rawKernelOp_bounded hf n
  obtain ⟨MK, hMK0, hKbd⟩ := controllerKernel_bounded hf n
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  let Fcut : ℝ × ℝ → ℝ := fun p ↦
    if p ∈ Set.Icc 0 Δ ×ˢ Set.Icc (0 : ℝ) 1 then plantF f (w p.1) p.2 else 0
  have hFcut_meas : Measurable Fcut := measurable_plantF_on_Icc hf hr_rho hw_meas hw_l2
  have hFcut_bd : ∀ p : ℝ × ℝ, |Fcut p| ≤ MF := fun p ↦ by
    dsimp only [Fcut]; split_ifs with hp
    · exact hMFbd p.1 hp.1 p.2 hp.2
    · simpa only [abs_zero] using hMF0
  let LhsPt : (Fin n → ℝ) → ℝ := fun β ↦
    controllerKernel f n (x₀ - min (β lastIdx) Δ) (fun i ↦ β i - min (β lastIdx) Δ) *
      (∏ i : Fin n, w (min (β lastIdx) Δ) (β i - min (β lastIdx) Δ)) -
      controllerKernel f n x₀ β * tensorProd n (w 0) β
  let SliceFun : ℝ → (Fin n → ℝ) → ℝ := fun τ' η ↦
    rawKernelOp f n (x₀ - τ') η * tensorProd n (w τ') η +
      controllerKernel f n (x₀ - τ') η *
        ∑ j : Fin n, Fcut (τ', η j) * ∏ i ∈ Finset.univ.erase j, w τ' (η i)
  let Integrand : (Fin n → ℝ) × ℝ → ℝ := fun p ↦ SliceFun p.2 (fun i ↦ p.1 i - p.2)
  have hpt_id : ∀ β ∈ simplex n x₀, LhsPt β =
      ∫ τ' in Set.Icc 0 (min (β lastIdx) Δ), Integrand (β, τ') := fun β hβ ↦ by
    simpa [LhsPt, Integrand, SliceFun, tensorProd_apply] using integral_prod_rule_kernel_mul_prod
      (K := fun σ ↦ controllerKernel f n (x₀ - σ) (fun i ↦ β i - σ))
      (dK := fun τ' ↦ rawKernelOp f n (x₀ - τ') (fun i ↦ β i - τ'))
      (K0 := controllerKernel f n x₀ β) (A := fun i σ ↦ w σ (β i - σ))
      (da := fun i τ' ↦ Fcut (τ', β i - τ')) (A0 := fun i ↦ w 0 (β i))
      (le_min (hβ.1 _).1 hΔ) ((rawKernelOp_measurable hf n).comp ((measurable_id.const_sub
        x₀).prodMk (Measurable.of_eval fun i ↦ measurable_id.const_sub (β i))))
      (fun i ↦ hFcut_meas.comp (measurable_id.prodMk (measurable_id.const_sub (β i))))
      hMG0 hMF0 (fun τ' hτ' ↦ hGbd (x₀ - τ') ⟨by linarith [hτ'.2, min_le_left (β lastIdx) Δ,
        (hβ.1 lastIdx).2], by linarith [hτ'.1, hx₀]⟩ (fun i ↦ β i - τ')
        ⟨fun i ↦ ⟨by linarith [hβ.2 (show i ≤ lastIdx from Fin.mk_le_mk.mpr (by omega)),
          hτ'.2, min_le_left (β lastIdx) Δ], by linarith [(hβ.1 i).2, hτ'.1]⟩,
          fun a b hab ↦ by linarith [hβ.2 hab]⟩) (fun i τ' _ ↦ hFcut_bd (τ', β i - τ'))
      (fun σ hσ ↦ controllerKernel_char_integral_eq hf hn hx₀ hβ hσ.1 hσ.2)
      (fun i σ hσ ↦ by
        rw [hw_char (β i) (hβ.1 i) σ
          ⟨hσ.1, hσ.2.trans (min_le_min (hβ.2 (Fin.mk_le_mk.mpr (by omega))) le_rfl)⟩]
        congr 1; exact setIntegral_congr_fun measurableSet_Icc fun τ' hτ' ↦ by
          simp only [Fcut, show (τ', β i - τ') ∈ Set.Icc 0 Δ ×ˢ Set.Icc (0 : ℝ) 1 from
            ⟨⟨hτ'.1, (hτ'.2.trans hσ.2).trans (min_le_right _ _)⟩,
              ⟨by linarith [hβ.2 (show i ≤ lastIdx from Fin.mk_le_mk.mpr (by omega)),
                hτ'.2, hσ.2, min_le_left (β lastIdx) Δ],
                (by linarith [(hβ.1 i).2, hτ'.1] : β i - τ' ≤ x₀).trans hx₀⟩⟩, ↓reduceIte])
  let S : Set ((Fin n → ℝ) × ℝ) :=
    {p | p.1 ∈ simplex n x₀ ∧ p.2 ∈ Set.Icc 0 (min (p.1 lastIdx) Δ)}
  let S' : Set (ℝ × (Fin n → ℝ)) :=
    {q | q.1 ∈ Set.Icc 0 Δ ∧ q.2 ∈ simplex n x₀ ∧ q.1 ≤ q.2 lastIdx}
  have hS_m : MeasurableSet S := ((measurableSet_simplex n x₀).preimage measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_snd
      (((measurable_pi_apply lastIdx).comp measurable_fst).min measurable_const)))
  have hS'_m : MeasurableSet S' := (measurableSet_Icc.preimage measurable_fst).inter
    (((measurableSet_simplex n x₀).preimage measurable_snd).inter
      (measurableSet_le measurable_fst ((measurable_pi_apply lastIdx).comp measurable_snd)))
  have hS_pre : (MeasurableEquiv.prodComm : (Fin n → ℝ) × ℝ ≃ᵐ ℝ × (Fin n → ℝ)) ⁻¹' S' = S := by
    ext ⟨β, τ'⟩; simp only [S, S', Set.mem_preimage, Set.mem_Icc, le_min_iff]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1.1, h3, h1.2⟩,
      fun ⟨h1, h20, h2b, h2d⟩ ↦ ⟨⟨h20, h2d⟩, h1, h2b⟩⟩
  have hmp_swap : MeasurePreserving
      (MeasurableEquiv.prodComm : (Fin n → ℝ) × ℝ ≃ᵐ ℝ × (Fin n → ℝ)) volume volume := by
    rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  have hIntegrand_meas : Measurable Integrand :=
    ((((rawKernelOp_measurable hf n).comp ((measurable_id.const_sub x₀).comp measurable_fst
      |>.prodMk measurable_snd)).mul (Finset.measurable_prod Finset.univ fun i _ ↦ hw_meas.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))).add
      (((measurable_controllerKernel hf n).comp ((measurable_id.const_sub x₀).comp
        measurable_fst |>.prodMk measurable_snd)).mul (measurable_erase_sum_slice
        (G := fun a b ↦ Fcut (a, b)) hFcut_meas hw_meas))).comp (measurable_snd.prodMk
      (Measurable.of_eval fun i ↦ ((measurable_pi_apply i).comp measurable_fst).sub measurable_snd))
  have hIntegrand_S'_int :
      IntegrableOn (fun q : ℝ × (Fin n → ℝ) ↦ Integrand (q.2, q.1)) S' volume := by
    refine Integrable.mono' (integrableOn_maj_shifted_S' hΔx hx₀ (by omega) hMG0
      (mul_nonneg hMK0 hMF0) hw_meas hw_l2)
      (hIntegrand_meas.comp measurable_swap).aestronglyMeasurable ?_
    rw [ae_restrict_iff' hS'_m]; refine Eventually.of_forall fun q hq ↦ ?_
    have hq_base : x₀ - q.1 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hq.1.2, hΔx], by linarith [hq.1.1, hx₀]⟩
    have hq_simp : (fun i : Fin n ↦ q.2 i - q.1) ∈ simplex n (x₀ - q.1) :=
      ⟨fun i ↦ ⟨sub_nonneg.mpr
        (hq.2.2.trans (hq.2.1.2 (Fin.mk_le_mk.mpr (by omega : i.1 ≤ n - 1)))),
        by linarith [(hq.2.1.1 i).2]⟩, fun a b hab ↦ by linarith [hq.2.1.2 hab]⟩
    rw [Real.norm_eq_abs]; dsimp only [Integrand, SliceFun]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_tensorProd, tensorProd_apply]
      exact mul_le_mul (hGbd _ hq_base _ hq_simp) le_rfl
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hMG0
    · rw [abs_mul, mul_assoc]; refine mul_le_mul (hKbd _ hq_base _ hq_simp) ?_ (abs_nonneg _) hMK0
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_; rw [abs_mul, Finset.abs_prod]
      exact mul_le_mul (hFcut_bd _) le_rfl (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hMF0
  have hIntegrand_int : IntegrableOn Integrand S volume := by
    have h := hmp_swap.integrableOn_comp_preimage (MeasurableEquiv.prodComm :
      (Fin n → ℝ) × ℝ ≃ᵐ ℝ × (Fin n → ℝ)).measurableEmbedding (s := S')
      (f := fun q ↦ Integrand (q.2, q.1))
    rw [hS_pre] at h; exact h.mpr hIntegrand_S'_int
  have hFub_eq : (∫ β in simplex n x₀, ∫ τ' in Set.Icc 0 (min (β lastIdx) Δ), Integrand (β, τ')) =
      ∫ τ' in Set.Icc 0 Δ, ∫ β in {β ∈ simplex n x₀ | τ' ≤ β lastIdx}, Integrand (β, τ') := by
    rw [← fiber_fubini_local (simplex n x₀) (fun β ↦ Set.Icc 0 (min (β lastIdx) Δ))
      (measurableSet_simplex n x₀) (fun _ ↦ measurableSet_Icc) rfl hS_m hIntegrand_int,
      ← fiber_fubini_local (Set.Icc 0 Δ) (fun τ' ↦ {β ∈ simplex n x₀ | τ' ≤ β lastIdx})
        measurableSet_Icc (fun _ ↦ (measurableSet_simplex n x₀).inter
          (measurableSet_le measurable_const (measurable_pi_apply lastIdx)))
        (by ext q; simp [S']) hS'_m hIntegrand_S'_int]
    have hswap := hmp_swap.setIntegral_preimage_emb (MeasurableEquiv.prodComm :
      (Fin n → ℝ) × ℝ ≃ᵐ ℝ × (Fin n → ℝ)).measurableEmbedding (fun q ↦ Integrand (q.2, q.1)) S'
    rw [hS_pre] at hswap
    exact hswap
  have hLhs_eq : (∫ β in simplex n x₀, LhsPt β) =
      volterraTerm n (controllerKernel f n) (w Δ) (x₀ - Δ) -
        volterraTerm n (controllerKernel f n) (w 0) x₀ := by
    let Sge : Set (Fin n → ℝ) := {β ∈ simplex n x₀ | Δ ≤ β lastIdx}
    have hSge_m : MeasurableSet Sge := (measurableSet_simplex n x₀).inter
      (measurableSet_le measurable_const (measurable_pi_apply lastIdx))
    let T1 : (Fin n → ℝ) → ℝ := fun β ↦
      controllerKernel f n (x₀ - min (β lastIdx) Δ) (fun i ↦ β i - min (β lastIdx) Δ) *
        (∏ i : Fin n, w (min (β lastIdx) Δ) (β i - min (β lastIdx) Δ))
    obtain ⟨hF1sh_int, hF1sh_eq⟩ := integrableOn_shifted_simplex_int (by
      rw [IntegrableOn, ← simplexMeasure_def]
      exact (controllerKernel_memLp_two hf n hxd01).integrable_mul
        (memLp_tensorProd_simplex (hw_l2 Δ ⟨hΔ, le_rfl⟩).1 hxd01) :
      IntegrableOn (fun η ↦ controllerKernel f n (x₀ - Δ) η * tensorProd n (w Δ) η)
        (simplex n (x₀ - Δ)) volume) hΔ (by omega)
    have hSge_congr : Set.EqOn (fun β ↦ controllerKernel f n (x₀ - Δ) (fun i ↦ β i - Δ) *
        tensorProd n (w Δ) (fun i ↦ β i - Δ)) T1 Sge := fun β hβ ↦ by
      simp only [T1, min_eq_right hβ.2, tensorProd_apply]
    have hT1_int : IntegrableOn T1 (simplex n x₀) volume :=
      Set.union_sdiff_cancel (fun _ (h : _ ∈ Sge) ↦ h.1) ▸
        (hF1sh_int.congr_fun hSge_congr hSge_m).union
          (integrableOn_zero.congr_fun (fun β ⟨hβ, hnot⟩ ↦ by
            dsimp only [T1]; rw [min_eq_left (lt_of_not_ge fun hle ↦ hnot ⟨hβ, hle⟩).le,
              controllerKernel_char_vanish_of_lt hn x₀, zero_mul])
            ((measurableSet_simplex n x₀).diff hSge_m))
    have hT2_int : IntegrableOn (fun β ↦ controllerKernel f n x₀ β * tensorProd n (w 0) β)
        (simplex n x₀) volume := by
      rw [IntegrableOn, ← simplexMeasure_def]
      exact (controllerKernel_memLp_two hf n hx₀01).integrable_mul
        (memLp_tensorProd_simplex (hw_l2 0 h0_mem).1 hx₀01)
    have hT1_eq : (∫ β in simplex n x₀, T1 β) =
        ∫ η in simplex n (x₀ - Δ), controllerKernel f n (x₀ - Δ) η * tensorProd n (w Δ) η := by
      rw [← Set.union_sdiff_cancel (fun _ (h : _ ∈ Sge) ↦ h.1),
        setIntegral_union (show Disjoint Sge (simplex n x₀ \ Sge) from disjoint_sdiff_self_right)
          ((measurableSet_simplex n x₀).diff hSge_m)
          (hT1_int.mono_set fun _ h ↦ h.1) (hT1_int.mono_set fun _ h ↦ h.1),
        setIntegral_eq_zero_of_forall_eq_zero (fun β (hβ : β ∈ simplex n x₀ \ Sge) ↦ by
          dsimp only [T1]; rw [min_eq_left (lt_of_not_ge fun hle ↦ hβ.2 ⟨hβ.1, hle⟩).le,
            controllerKernel_char_vanish_of_lt hn x₀, zero_mul]),
        add_zero, ← setIntegral_congr_fun hSge_m hSge_congr, hF1sh_eq]
    rw [integral_sub hT1_int hT2_int, hT1_eq, volterraTerm_apply, volterraTerm_apply]
  rw [← hLhs_eq, setIntegral_congr_fun (measurableSet_simplex n x₀) hpt_id, hFub_eq]
  refine setIntegral_congr_fun measurableSet_Icc fun τ' hτ' ↦ ?_
  have hxt01 : x₀ - τ' ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hτ'.2, hΔx], by linarith [hτ'.1, hx₀]⟩
  have hterm1_int : IntegrableOn
      (fun η : Fin n → ℝ ↦ rawKernelOp f n (x₀ - τ') η * tensorProd n (w τ') η)
      (simplex n (x₀ - τ')) volume := by
    rw [IntegrableOn, ← simplexMeasure_def]
    exact (rawKernelOp_memLp_two hf n hxt01).integrable_mul
      (memLp_tensorProd_simplex (hw_l2 τ' hτ').1 hxt01)
  have hterm2_int : IntegrableOn
      (fun η : Fin n → ℝ ↦ controllerKernel f n (x₀ - τ') η *
        ∑ j : Fin n, plantF f (w τ') (η j) * ∏ i ∈ Finset.univ.erase j, w τ' (η i))
      (simplex n (x₀ - τ')) volume :=
    (integrableOn_and_abs_controllerKernel_erase_sum_le hf hn hxt01 (hw_l2 τ' hτ').1
      (hw_l2 τ' hτ').2 (measurable_slice_Icc_of_prod (fun a b ↦ plantF f (w a) b) hFcut_meas hτ')
      hMF0 (hMFbd τ' hτ')).1
  have hcongr_sl : Set.EqOn (SliceFun τ') (fun η ↦ rawKernelOp f n (x₀ - τ') η *
      tensorProd n (w τ') η + controllerKernel f n (x₀ - τ') η *
      ∑ j : Fin n, plantF f (w τ') (η j) * ∏ i ∈ Finset.univ.erase j, w τ' (η i))
      (simplex n (x₀ - τ')) := fun η hη ↦ by
    dsimp only [SliceFun]; congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fcut, show (τ', η j) ∈ Set.Icc 0 Δ ×ˢ Set.Icc (0 : ℝ) 1 from
      ⟨hτ', ⟨(hη.1 j).1, (hη.1 j).2.trans hxt01.2⟩⟩, ↓reduceIte]
  rw [(integrableOn_shifted_simplex_int ((hterm1_int.add hterm2_int).congr_fun hcongr_sl.symm
    (measurableSet_simplex n _)) hτ'.1 (by omega)).2, ← integral_add hterm1_int hterm2_int]
  exact setIntegral_congr_fun (measurableSet_simplex n (x₀ - τ')) hcongr_sl

private lemma sum_Icc_reindex_shuffle (T : ℕ → ℕ → ℝ) (M : ℕ) :
    (∑ n ∈ Finset.Icc 2 M, ∑ m ∈ Finset.Icc 2 (n - 1), T (n - m + 1) m) =
      ∑ p ∈ Finset.Icc 2 M, ∑ m ∈ Finset.Icc 2 (M - p + 1), T p m := by
  induction M with
  | zero => simp
  | succ M ih =>
    rcases le_or_gt M 1 with hM | hM
    · have hM' : M = 0 ∨ M = 1 := by omega
      rcases hM' with rfl | rfl <;> simp [Finset.Icc_self]
    · rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ M + 1), ih, Nat.add_sub_cancel]
      have htop : (∑ m ∈ Finset.Icc 2 M, T (M + 1 - m + 1) m) =
          ∑ p ∈ Finset.Icc 2 M, T p (M + 2 - p) :=
        Finset.sum_bij (fun m _ ↦ M + 2 - m)
          (fun m hm ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hm; omega))
          (fun m₁ hm₁ m₂ hm₂ heq ↦ by
            have := Finset.mem_Icc.mp hm₁; have := Finset.mem_Icc.mp hm₂; omega)
          (fun p hp ↦ ⟨M + 2 - p, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hp; omega),
            by have := Finset.mem_Icc.mp hp; omega⟩)
          (fun m hm ↦ by have := Finset.mem_Icc.mp hm; congr 1 <;> omega)
      have hlast : (∑ m ∈ Finset.Icc 2 (M + 1 - (M + 1) + 1), T (M + 1) m) = 0 := by
        rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]
      rw [htop, Finset.sum_Icc_succ_top (by omega : 2 ≤ M + 1), hlast, add_zero,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp' := Finset.mem_Icc.mp hp
      rw [show M + 1 - p + 1 = (M - p + 1) + 1 by omega,
        Finset.sum_Icc_succ_top (by omega : 2 ≤ M - p + 1 + 1),
        show M + 2 - p = M - p + 1 + 1 by omega]

private lemma abs_volterraTerm_plant_bd {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ}
    {D_f rho_f r : ℝ} (hf : PlantAssump f D_f rho_f) {m : ℕ} (hm : 2 ≤ m) {v : ℝ → ℝ}
    (hv : MemL201 v) (hvr : l2Norm v ≤ r) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |volterraTerm m (f m) v y| ≤ (D_f * rho_f) * (r / rho_f) ^ m := by
  have hM : 0 ≤ (m.factorial : ℝ) * D_f / rho_f ^ (m - 1) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hf.D_f_pos.le) (pow_nonneg hf.rho_f_pos.le _)
  rw [volterraTerm_apply]
  refine ((abs_integral_mul_simplex_le (hf.measurable_slice m y) hM (fun _ hξ ↦ hf.bound hm hy hξ)
    (integrableOn_tensorProd_simplex (memL101_of_memL201 hv) hy)).2.trans
    (mul_le_mul_of_nonneg_left (simplexL1Norm_tensorProd_le_l2Norm hv hy) hM)).trans ?_
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow : rho_f ^ m = rho_f ^ (m - 1) * rho_f := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [show (m.factorial : ℝ) * D_f / rho_f ^ (m - 1) * (l2Norm v ^ m / (m.factorial : ℝ)) =
      (D_f * rho_f) * (l2Norm v / rho_f) ^ m by
    rw [div_pow, hpow]; field_simp [hfac, hf.rho_f_pos.ne']]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (l2Norm_nonneg _)
    hf.rho_f_pos.le) (div_le_div_of_nonneg_right hvr hf.rho_f_pos.le) m)
    (mul_nonneg hf.D_f_pos.le hf.rho_f_pos.le)

private lemma plantF_trunc_tail_bound {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ}
    {D_f rho_f r : ℝ} (hf : PlantAssump f D_f rho_f) (hr0 : 0 ≤ r) (hr_rho : r < rho_f)
    {v : ℝ → ℝ} (hv : MemL201 v) (hvr : l2Norm v ≤ r) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun k : ℕ ↦ volterraTerm (k + 2) (f (k + 2)) v y) ∧
    ∀ p M : ℕ, |plantF f v y - ∑ m ∈ Finset.Icc 2 (M - p + 1), volterraTerm m (f m) v y| ≤
      (D_f * rho_f / (1 - r / rho_f)) * (r / rho_f) ^ (M - p + 2) := by
  let qF := r / rho_f; have hqF0 : 0 ≤ qF := div_nonneg hr0 hf.rho_f_pos.le
  have hqF1 : qF < 1 := (div_lt_one hf.rho_f_pos).mpr hr_rho
  have hsum : Summable (fun k : ℕ ↦ volterraTerm (k + 2) (f (k + 2)) v y) :=
    Summable.of_norm_bounded (((summable_geometric_of_lt_one hqF0 hqF1).mul_left
      ((D_f * rho_f) * qF ^ 2)).congr fun k ↦ by rw [mul_assoc, ← pow_add, add_comm 2 k])
      fun k ↦ by rw [Real.norm_eq_abs]; exact abs_volterraTerm_plant_bd hf (by omega) hv hvr hy
  refine ⟨hsum, fun p M ↦ ?_⟩; let K := M - p
  have hK_eq : ∑ m ∈ Finset.Icc 2 (M - p + 1), volterraTerm m (f m) v y =
      ∑ k ∈ Finset.range K, volterraTerm (k + 2) (f (k + 2)) v y := by
    rcases eq_or_ne K 0 with hK0 | hKpos
    · rw [hK0, Finset.range_zero, Finset.sum_empty,
        Finset.Icc_eq_empty_of_lt (show M - p + 1 < 2 by omega), Finset.sum_empty]
    · rw [sum_Icc_two_eq_range _ (by omega : 2 ≤ M - p + 1), show M - p + 1 - 1 = K by omega]
  rw [plantF_def, hK_eq, ← hsum.sum_add_tsum_nat_add K, add_sub_cancel_left]
  have hmaj : HasSum (fun k : ℕ ↦ (D_f * rho_f) * qF ^ (k + K + 2))
      ((D_f * rho_f / (1 - qF)) * qF ^ (M - p + 2)) := by
    rw [show (D_f * rho_f / (1 - qF)) * qF ^ (M - p + 2) =
        (D_f * rho_f) * qF ^ (K + 2) * (1 - qF)⁻¹ by dsimp [K]; rw [div_eq_mul_inv]; ring]
    exact ((hasSum_geometric_of_lt_one hqF0 hqF1).mul_left ((D_f * rho_f) * qF ^ (K + 2))).congr_fun
      fun k ↦ by rw [show k + K + 2 = (K + 2) + k by omega, pow_add]; ring
  have hnorm : Summable (fun k : ℕ ↦ ‖volterraTerm (k + K + 2) (f (k + K + 2)) v y‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      simpa only [Real.norm_eq_abs] using abs_volterraTerm_plant_bd hf (by omega) hv hvr hy)
      hmaj.summable
  exact (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hnorm).trans
    ((hnorm.tsum_le_tsum (fun k ↦ by
      simpa only [Real.norm_eq_abs] using abs_volterraTerm_plant_bd hf (by omega) hv hvr hy)
      hmaj.summable).trans_eq hmaj.tsum_eq)

private theorem backsteppingT_characteristic_const
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r : ℝ} (hf : PlantAssump f D_f rho_f)
    {x₀ Δ : ℝ} (hΔ : 0 ≤ Δ) (hΔx : Δ ≤ x₀) (hx₀ : x₀ ≤ 1)
    {w : ℝ → ℝ → ℝ} (hw_meas : Measurable (Function.uncurry w))
    (hw_l2 : ∀ σ ∈ Set.Icc 0 Δ, MemL201 (w σ) ∧ l2Norm (w σ) ≤ r)
    (hr_ck : r < 1 / controllerCK D_f rho_f) (hr_rho : r < rho_f)
    (hw_char : ∀ β ∈ Set.Icc 0 x₀, ∀ σ ∈ Set.Icc 0 (min β Δ),
      w σ (β - σ) = w 0 β + ∫ τ' in Set.Icc 0 σ, plantF f (w τ') (β - τ')) :
    backsteppingT f (w Δ) (x₀ - Δ) = backsteppingT f (w 0) x₀ := by
  classical
  have hxd01 : x₀ - Δ ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hΔx, by linarith⟩
  have hx₀01 : x₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hΔ.trans hΔx, hx₀⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 Δ := ⟨le_rfl, hΔ⟩
  have hr0 : 0 ≤ r := (l2Norm_nonneg _).trans (hw_l2 0 h0_mem).2
  let CK := controllerCK D_f rho_f; let DK := controllerDK D_f; let U := controllerUpsilonK
  let qK := CK * r; let qF := r / rho_f; let q := max qK qF
  have hCK_pos := hf.controllerCK_pos; have hDK_pos := hf.controllerDK_pos
  have hrho_pos := hf.rho_f_pos; have hDf_pos := hf.D_f_pos
  have hqK0 : 0 ≤ qK := mul_nonneg hCK_pos.le hr0
  have hqF0 : 0 ≤ qF := div_nonneg hr0 hrho_pos.le
  have hq0 : 0 ≤ q := le_max_of_le_left hqK0
  have hqF1 : qF < 1 := (div_lt_one hrho_pos).mpr hr_rho
  have hq1 : q < 1 := max_lt ((lt_div_iff₀' hCK_pos).mp hr_ck) hqF1
  have hqF_den : 0 ≤ D_f * rho_f / (1 - qF) :=
    div_nonneg (mul_nonneg hDf_pos.le hrho_pos.le) (sub_pos.mpr hqF1).le
  let MF : ℝ := plantBoundMF D_f rho_f r
  have hMFbd : ∀ τ' ∈ Set.Icc 0 Δ, ∀ y ∈ Set.Icc (0 : ℝ) 1, |plantF f (w τ') y| ≤ MF :=
    fun τ' hτ' y hy ↦ abs_plantF_le_of_l2Norm hf ⟨hr0, hr_rho⟩ (hw_l2 τ' hτ').1
      (hw_l2 τ' hτ').2 hy
  have hMF0 : 0 ≤ MF := (abs_nonneg _).trans (hMFbd 0 h0_mem 0 ⟨le_rfl, zero_le_one⟩)
  have hxt_mem : ∀ {τ' : ℝ}, τ' ∈ Set.Icc 0 Δ → x₀ - τ' ∈ Set.Icc (0 : ℝ) 1 := fun hτ' ↦
    ⟨by linarith [hτ'.2, hΔx], by linarith [hτ'.1, hx₀]⟩
  have hterm1_int : ∀ n ≥ 2, IntegrableOn (fun τ' ↦ ∫ η in simplex n (x₀ - τ'),
      rawKernelOp f n (x₀ - τ') η * tensorProd n (w τ') η) (Set.Icc 0 Δ) volume := fun n _ ↦ by
    obtain ⟨MG, hMG0, hGbd⟩ := rawKernelOp_bounded hf n
    refine integrable_Icc_of_meas_bd (measurable_simplex_integral_param
      (measurable_id.const_sub x₀) (((rawKernelOp_measurable hf n).comp
        ((measurable_id.const_sub x₀).comp measurable_fst |>.prodMk measurable_snd)).mul
        (Finset.measurable_prod _ fun i _ ↦ hw_meas.comp
          (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))))
      (M := MG * (r ^ n / (n.factorial : ℝ))) fun τ' hτ' ↦ ?_
    have hxt01 := hxt_mem hτ'
    exact (abs_integral_mul_simplex_le ((rawKernelOp_measurable hf n).comp
      (measurable_const.prodMk measurable_id)) hMG0 (hGbd _ hxt01)
      (integrableOn_tensorProd_simplex (memL101_of_memL201 (hw_l2 τ' hτ').1) hxt01)).2.trans
      (mul_le_mul_of_nonneg_left ((simplexL1Norm_tensorProd_le_l2Norm (hw_l2 τ' hτ').1 hxt01).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (l2Norm_nonneg _) (hw_l2 τ' hτ').2 n)
          (Nat.cast_nonneg _))) hMG0)
  let GcutM : ℕ → ℕ → ℝ → ℝ → ℝ := fun M p τ' y ↦
    plantF f (w τ') y - ∑ m ∈ Finset.Icc 2 (M - p + 1), volterraTerm m (f m) (w τ') y
  have hGp_meas : ∀ M p : ℕ, Measurable (fun q : ℝ × ℝ ↦
      if q ∈ Set.Icc 0 Δ ×ˢ Set.Icc (0 : ℝ) 1 then GcutM M p q.1 q.2 else 0) := fun M p ↦
    (show (fun q : ℝ × ℝ ↦
          if q ∈ Set.Icc 0 Δ ×ˢ Set.Icc (0 : ℝ) 1 then GcutM M p q.1 q.2 else 0) =
        fun q ↦ (if q ∈ Set.Icc 0 Δ ×ˢ Set.Icc (0 : ℝ) 1 then plantF f (w q.1) q.2 else 0) -
          (if q ∈ Set.Icc 0 Δ ×ˢ Set.Icc (0 : ℝ) 1 then
            ∑ m ∈ Finset.Icc 2 (M - p + 1), volterraTerm m (f m) (w q.1) q.2 else 0) by
      ext q; split_ifs <;> simp [GcutM]) ▸
      (measurable_plantF_on_Icc hf hr_rho hw_meas hw_l2).sub (Measurable.ite
        (measurableSet_Icc.prod measurableSet_Icc) (Finset.measurable_sum _ fun m _ ↦
          measurable_uncurry_volterraTerm_param (hf.measurable_uncurry m) hw_meas) measurable_const)
  have hGcut_bd : ∀ τ' ∈ Set.Icc 0 Δ, ∀ M p : ℕ, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |GcutM M p τ' y| ≤ (D_f * rho_f / (1 - qF)) * qF ^ (M - p + 2) := fun τ' hτ' M p y hy ↦
    (plantF_trunc_tail_bound hf hr0 hr_rho (hw_l2 τ' hτ').1 (hw_l2 τ' hτ').2 hy).2 p M
  have hstepM : ∀ M : ℕ, 2 ≤ M →
      (∑ n ∈ Finset.Icc 2 M, (volterraTerm n (controllerKernel f n) (w Δ) (x₀ - Δ) -
        volterraTerm n (controllerKernel f n) (w 0) x₀)) =
      (∫ τ' in Set.Icc 0 Δ, ∑ p ∈ Finset.Icc 2 M, volterraTerm p (f p) (w τ') (x₀ - τ')) +
      ∫ τ' in Set.Icc 0 Δ, ∑ p ∈ Finset.Icc 2 M, ∫ η in simplex p (x₀ - τ'),
        controllerKernel f p (x₀ - τ') η *
          ∑ j : Fin p, GcutM M p τ' (η j) * ∏ i ∈ Finset.univ.erase j, w τ' (η i) := by
    intro M _
    have hdiff_sum : (∑ n ∈ Finset.Icc 2 M,
        (volterraTerm n (controllerKernel f n) (w Δ) (x₀ - Δ) -
          volterraTerm n (controllerKernel f n) (w 0) x₀)) =
        ∫ τ' in Set.Icc 0 Δ, ∑ n ∈ Finset.Icc 2 M,
          ((∫ η in simplex n (x₀ - τ'), rawKernelOp f n (x₀ - τ') η * tensorProd n (w τ') η) +
          ∫ η in simplex n (x₀ - τ'), controllerKernel f n (x₀ - τ') η *
            ∑ j : Fin n, plantF f (w τ') (η j) * ∏ i ∈ Finset.univ.erase j, w τ' (η i)) := by
      rw [Finset.sum_congr rfl fun n hn ↦ volterraTerm_char_diff hf (Finset.mem_Icc.mp hn).1
        hΔ hΔx hx₀ hw_meas hw_l2 hr_rho hw_char]
      exact (integral_finsetSum (Finset.Icc 2 M) (μ := volume.restrict (Set.Icc 0 Δ))
        (f := fun n τ' ↦ (∫ η in simplex n (x₀ - τ'),
            rawKernelOp f n (x₀ - τ') η * tensorProd n (w τ') η) +
          ∫ η in simplex n (x₀ - τ'), controllerKernel f n (x₀ - τ') η *
            ∑ j : Fin n, plantF f (w τ') (η j) * ∏ i ∈ Finset.univ.erase j, w τ' (η i))
        fun n hn ↦ (hterm1_int n (Finset.mem_Icc.mp hn).1).add
          (integrableOn_Icc_controllerKernel_erase_sum hf (Finset.mem_Icc.mp hn).1 hΔx hx₀
            hw_meas hw_l2 (measurable_plantF_on_Icc hf hr_rho hw_meas hw_l2) hMF0 hMFbd)).symm
    have hcongr_τ : ∀ τ' ∈ Set.Icc 0 Δ,
        (∑ n ∈ Finset.Icc 2 M,
          ((∫ η in simplex n (x₀ - τ'), rawKernelOp f n (x₀ - τ') η * tensorProd n (w τ') η) +
            ∫ η in simplex n (x₀ - τ'), controllerKernel f n (x₀ - τ') η *
              ∑ j : Fin n, plantF f (w τ') (η j) * ∏ i ∈ Finset.univ.erase j, w τ' (η i))) =
        (∑ p ∈ Finset.Icc 2 M, volterraTerm p (f p) (w τ') (x₀ - τ')) +
        ∑ p ∈ Finset.Icc 2 M, ∫ η in simplex p (x₀ - τ'), controllerKernel f p (x₀ - τ') η *
          ∑ j : Fin p, GcutM M p τ' (η j) * ∏ i ∈ Finset.univ.erase j, w τ' (η i) := by
      intro τ' hτ'; have hxt01 := hxt_mem hτ'
      have hwτ_m : Measurable (w τ') := hw_meas.comp (measurable_const.prodMk measurable_id)
      have hwτ_l1 : MemL101 (w τ') := memL101_of_memL201 (hw_l2 τ' hτ').1
      have hraw_int : ∀ n ≥ 2, (∫ η in simplex n (x₀ - τ'),
          rawKernelOp f n (x₀ - τ') η * tensorProd n (w τ') η) =
          volterraTerm n (f n) (w τ') (x₀ - τ') - ∑ m ∈ Finset.Icc 2 (n - 1),
            ∑ j : Fin (n - m + 1), ∫ η in simplex (n - m + 1) (x₀ - τ'),
              controllerKernel f (n - m + 1) (x₀ - τ') η *
                (∏ i ∈ Finset.univ.erase j, w τ' (η i)) *
                volterraTerm m (f m) (w τ') (η j) := fun n hn ↦ by
        have hf_int : IntegrableOn (fun η ↦ f n (x₀ - τ') η * tensorProd n (w τ') η)
            (simplex n (x₀ - τ')) volume := by
          rw [IntegrableOn, ← simplexMeasure_def]
          exact (hf.memLp_two_slice hn hxt01).integrable_mul
            (memLp_tensorProd_simplex (hw_l2 τ' hτ').1 hxt01)
        have hcop_int : ∀ m ∈ Finset.Icc 2 (n - 1), IntegrableOn (fun η ↦
            couplingOp n m (controllerKernel f (n - m + 1)) (f m) (x₀ - τ') η *
              tensorProd n (w τ') η) (simplex n (x₀ - τ')) volume := fun m hm ↦ by
          obtain ⟨Mk, hMk, hkbd⟩ := controllerKernel_bounded hf (n - m + 1)
          obtain ⟨hc_m, Mc, _, hcbd⟩ := couplingOp_slice_measurable_and_bdd
            (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
            (measurable_controllerKernel hf _) (hf.measurable_uncurry m) hMk
            (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hDf_pos.le) (pow_nonneg hrho_pos.le _))
            hkbd (fun s hs ζ hζ ↦ hf.bound (Finset.mem_Icc.mp hm).1 hs hζ) hxt01
          refine (integrableOn_tensorProd_simplex hwτ_l1 hxt01).bdd_mul hc_m.aestronglyMeasurable
            (c := Mc) ?_
          rw [ae_restrict_iff' (measurableSet_simplex n _)]
          exact Eventually.of_forall fun η hη ↦ by rw [Real.norm_eq_abs]; exact hcbd η hη
        rw [setIntegral_congr_fun (measurableSet_simplex n _) (fun η _ ↦ by
            rw [rawKernelOp_eq_sub_sum_local f hn, sub_mul, Finset.sum_mul]),
          integral_sub hf_int (integrable_finsetSum _ hcop_int),
          integral_finsetSum _ hcop_int, ← volterraTerm_apply]
        congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
        obtain ⟨Mk, hMk, hkbd⟩ := controllerKernel_bounded hf (n - m + 1)
        simpa only [volterraTerm_apply] using integral_couplingOp_mul_tensorProd_memL101
          (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
          (measurable_controllerKernel hf _) (hf.measurable_uncurry m) ⟨Mk, hMk, hkbd⟩
          ⟨_, div_nonneg (mul_nonneg (Nat.cast_nonneg _) hDf_pos.le) (pow_nonneg hrho_pos.le _),
            fun s hs ζ hζ ↦ hf.bound (Finset.mem_Icc.mp hm).1 hs hζ⟩ hwτ_m hwτ_l1 hxt01
      let T : ℕ → ℕ → ℝ := fun p m ↦ ∑ j : Fin p, ∫ η in simplex p (x₀ - τ'),
        controllerKernel f p (x₀ - τ') η * (∏ i ∈ Finset.univ.erase j, w τ' (η i)) *
          volterraTerm m (f m) (w τ') (η j)
      have hT_int_part : ∀ p ≥ 2, ∀ m ≥ 2, IntegrableOn (fun η : Fin p → ℝ ↦
          controllerKernel f p (x₀ - τ') η * ∑ j : Fin p, volterraTerm m (f m) (w τ') (η j) *
            ∏ i ∈ Finset.univ.erase j, w τ' (η i)) (simplex p (x₀ - τ')) volume := fun p hp m hm ↦
        (integrableOn_and_abs_controllerKernel_erase_sum_le hf hp hxt01 (hw_l2 τ' hτ').1
          (hw_l2 τ' hτ').2 (Measurable.ite measurableSet_Icc (measurable_volterraTerm
            (hf.measurable_uncurry m) hwτ_m) measurable_const)
          (mul_nonneg (mul_nonneg hDf_pos.le hrho_pos.le) (pow_nonneg hqF0 m))
          (fun _ hy ↦ abs_volterraTerm_plant_bd hf hm (hw_l2 τ' hτ').1 (hw_l2 τ' hτ').2 hy)).1
      have hT_eq : ∀ p ≥ 2, ∀ m ≥ 2, T p m = ∫ η in simplex p (x₀ - τ'),
          controllerKernel f p (x₀ - τ') η * ∑ j : Fin p,
            volterraTerm m (f m) (w τ') (η j) * ∏ i ∈ Finset.univ.erase j, w τ' (η i) := by
        intro p _ m hm; obtain ⟨MK, _, hKbd⟩ := controllerKernel_bounded hf p
        have hj_int : ∀ j : Fin p, IntegrableOn (fun η ↦ controllerKernel f p (x₀ - τ') η *
            (∏ i ∈ Finset.univ.erase j, w τ' (η i)) * volterraTerm m (f m) (w τ') (η j))
            (simplex p (x₀ - τ')) volume := fun j ↦
          ((integrableOn_prod_erase_simplex j hwτ_l1 hxt01).bdd_mul ((measurable_controllerKernel
            hf p).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (c := MK) (by
              rw [ae_restrict_iff' (measurableSet_simplex p _)]
              exact Eventually.of_forall fun η hη ↦ by
                rw [Real.norm_eq_abs]; exact hKbd _ hxt01 η hη)).mul_bdd
            ((measurable_volterraTerm (hf.measurable_uncurry m) hwτ_m).comp
              (measurable_pi_apply j)).aestronglyMeasurable (c := (D_f * rho_f) * qF ^ m) (by
              rw [ae_restrict_iff' (measurableSet_simplex p _)]
              exact Eventually.of_forall fun η hη ↦ by
                rw [Real.norm_eq_abs]; exact abs_volterraTerm_plant_bd hf hm (hw_l2 τ' hτ').1
                  (hw_l2 τ' hτ').2 ⟨(hη.1 j).1, (hη.1 j).2.trans hxt01.2⟩)
        change ∑ j : Fin p, ∫ η in simplex p (x₀ - τ'), _ = _
        rw [← integral_finsetSum Finset.univ (fun j _ ↦ hj_int j)]
        exact setIntegral_congr_fun (measurableSet_simplex p _) fun η _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hcomb : ∀ p ∈ Finset.Icc 2 M,
          (∫ η in simplex p (x₀ - τ'), controllerKernel f p (x₀ - τ') η * ∑ j : Fin p,
            plantF f (w τ') (η j) * ∏ i ∈ Finset.univ.erase j, w τ' (η i)) -
          (∑ m ∈ Finset.Icc 2 (M - p + 1), T p m) =
          ∫ η in simplex p (x₀ - τ'), controllerKernel f p (x₀ - τ') η *
            ∑ j : Fin p, GcutM M p τ' (η j) * ∏ i ∈ Finset.univ.erase j, w τ' (η i) := by
        intro p hp; have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
        have hpf_int := (integrableOn_and_abs_controllerKernel_erase_sum_le hf hp2 hxt01
          (hw_l2 τ' hτ').1 (hw_l2 τ' hτ').2 (measurable_slice_Icc_of_prod
            (fun a b ↦ plantF f (w a) b) (measurable_plantF_on_Icc hf hr_rho hw_meas hw_l2) hτ')
          hMF0 (hMFbd τ' hτ')).1
        have hsum_int : IntegrableOn (fun η ↦ ∑ m ∈ Finset.Icc 2 (M - p + 1),
            controllerKernel f p (x₀ - τ') η * ∑ j : Fin p,
              volterraTerm m (f m) (w τ') (η j) * ∏ i ∈ Finset.univ.erase j, w τ' (η i))
            (simplex p (x₀ - τ')) volume :=
          integrable_finsetSum _ fun m hm ↦ hT_int_part p hp2 m (Finset.mem_Icc.mp hm).1
        rw [Finset.sum_congr rfl (fun m hm ↦ hT_eq p hp2 m (Finset.mem_Icc.mp hm).1),
          ← integral_finsetSum _ fun m hm ↦ hT_int_part p hp2 m (Finset.mem_Icc.mp hm).1,
          ← integral_sub hpf_int hsum_int]
        refine setIntegral_congr_fun (measurableSet_simplex p _) fun η _ ↦ ?_
        dsimp only [GcutM]; rw [← Finset.mul_sum, ← mul_sub]; congr 1
        rw [Finset.sum_comm (s := Finset.Icc 2 (M - p + 1)), ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, sub_mul]
      rw [Finset.sum_add_distrib,
        Finset.sum_congr rfl (fun n hn ↦ hraw_int n (Finset.mem_Icc.mp hn).1),
        Finset.sum_sub_distrib, sum_Icc_reindex_shuffle T M, sub_add_eq_add_sub, add_sub_assoc,
        ← Finset.sum_sub_distrib, Finset.sum_congr rfl hcomb]
    rw [hdiff_sum, setIntegral_congr_fun measurableSet_Icc hcongr_τ]
    exact integral_add (integrable_finsetSum _ fun p hp ↦
        integrable_Icc_of_meas_bd ((measurable_uncurry_volterraTerm_param
          (hf.measurable_uncurry p) hw_meas).comp (measurable_id.prodMk
          (measurable_id.const_sub x₀))) (M := (D_f * rho_f) * qF ^ p) fun τ' hτ' ↦
          abs_volterraTerm_plant_bd hf (Finset.mem_Icc.mp hp).1 (hw_l2 τ' hτ').1
            (hw_l2 τ' hτ').2 (hxt_mem hτ'))
      (integrable_finsetSum _ fun p hp ↦ integrableOn_Icc_controllerKernel_erase_sum hf
        (Finset.mem_Icc.mp hp).1 hΔx hx₀ hw_meas hw_l2 (hGp_meas M p)
        (mul_nonneg hqF_den (pow_nonneg hqF0 _)) (fun τ' hτ' y hy ↦ hGcut_bd τ' hτ' M p y hy))
  let SK : ℕ → ℝ := fun M ↦ ∑ n ∈ Finset.Icc 2 M,
    (volterraTerm n (controllerKernel f n) (w Δ) (x₀ - Δ) -
      volterraTerm n (controllerKernel f n) (w 0) x₀)
  let SF : ℕ → ℝ := fun M ↦
    ∫ τ' in Set.Icc 0 Δ, ∑ p ∈ Finset.Icc 2 M, volterraTerm p (f p) (w τ') (x₀ - τ')
  let Rem : ℕ → ℝ := fun M ↦ ∫ τ' in Set.Icc 0 Δ, ∑ p ∈ Finset.Icc 2 M,
    ∫ η in simplex p (x₀ - τ'), controllerKernel f p (x₀ - τ') η *
      ∑ j : Fin p, GcutM M p τ' (η j) * ∏ i ∈ Finset.univ.erase j, w τ' (η i)
  have hSK_lim : Tendsto SK Filter.atTop
      (nhds (volterraK f (w Δ) (x₀ - Δ) - volterraK f (w 0) x₀)) := by
    have hsum_d := summable_volterraTerm_controllerKernel_of_l2Norm_lt hf (hw_l2 Δ ⟨hΔ, le_rfl⟩).1
      ((hw_l2 Δ ⟨hΔ, le_rfl⟩).2.trans_lt hr_ck) hxd01
    have hsum_0 := summable_volterraTerm_controllerKernel_of_l2Norm_lt hf (hw_l2 0 h0_mem).1
      ((hw_l2 0 h0_mem).2.trans_lt hr_ck) hx₀01
    simpa only [volterraK_def] using ((hsum_d.hasSum.tendsto_sum_nat.sub
      hsum_0.hasSum.tendsto_sum_nat).comp (tendsto_sub_atTop_nat 1)).congr'
      ((Filter.eventually_ge_atTop 2).mono fun M hM ↦ by
        dsimp [SK]; rw [Finset.sum_sub_distrib, sum_Icc_two_eq_range _ hM,
          sum_Icc_two_eq_range _ hM])
  have hSF_lim : Tendsto SF Filter.atTop (nhds (∫ τ' in Set.Icc 0 Δ, plantF f (w τ') (x₀ - τ'))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ D_f * rho_f / (1 - qF))
      (fun M ↦ (Finset.measurable_sum _ fun p _ ↦
        (measurable_uncurry_volterraTerm_param (hf.measurable_uncurry p) hw_meas).comp
          (measurable_id.prodMk (measurable_id.const_sub x₀))).aestronglyMeasurable)
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) (fun M ↦ by
        rw [ae_restrict_iff' measurableSet_Icc]; refine Eventually.of_forall fun τ' hτ' ↦ ?_
        rw [Real.norm_eq_abs]
        refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦
          abs_volterraTerm_plant_bd hf (Finset.mem_Icc.mp hp).1 (hw_l2 τ' hτ').1
            (hw_l2 τ' hτ').2 (hxt_mem hτ'))).trans ?_
        rcases lt_or_ge M 2 with hM2 | hM2
        · rw [Finset.Icc_eq_empty_of_lt hM2, Finset.sum_empty]; exact hqF_den
        · rw [sum_Icc_two_eq_range _ hM2, ← Finset.mul_sum]
          have hmaj : HasSum (fun k : ℕ ↦ qF ^ (k + 2)) (qF ^ 2 / (1 - qF)) :=
            ((hasSum_geometric_of_lt_one hqF0 hqF1).mul_left (qF ^ 2)).congr_fun
              (fun k ↦ by rw [pow_add]; ring) |>.trans_eq (by ring_nf)
          exact (mul_le_mul_of_nonneg_left ((hmaj.summable.sum_le_tsum _ fun _ _ ↦
            pow_nonneg hqF0 _).trans (hmaj.tsum_eq ▸ div_le_div_of_nonneg_right
            (pow_le_one₀ hqF0 hqF1.le) (sub_pos.mpr hqF1).le))
            (mul_nonneg hDf_pos.le hrho_pos.le)).trans_eq (by ring)) (by
        rw [ae_restrict_iff' measurableSet_Icc]; refine Eventually.of_forall fun τ' hτ' ↦ ?_
        rw [plantF_def]
        exact ((plantF_trunc_tail_bound hf hr0 hr_rho (hw_l2 τ' hτ').1 (hw_l2 τ' hτ').2
          (hxt_mem hτ')).1.hasSum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat 1)).congr'
          ((Filter.eventually_ge_atTop 2).mono fun M hM ↦ (sum_Icc_two_eq_range _ hM).symm))
  have hRem_lim : Tendsto Rem Filter.atTop (nhds 0) := by
    let C_rem : ℝ := (D_f * rho_f / (1 - qF)) * (DK * Real.exp U)
    have hC_rem0 : 0 ≤ C_rem := mul_nonneg hqF_den (mul_nonneg hDK_pos.le (Real.exp_nonneg _))
    refine squeeze_zero_norm' ((Filter.eventually_ge_atTop 2).mono fun M hM ↦ ?_) (by
      simpa using
        ((tendsto_pow_const_mul_const_pow_of_lt_one 2 hq0 hq1).const_mul C_rem).const_mul Δ)
    rw [Real.norm_eq_abs]; have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hslice_bd : ∀ τ' ∈ Set.Icc 0 Δ, ∀ p ∈ Finset.Icc 2 M,
        |∫ η in simplex p (x₀ - τ'), controllerKernel f p (x₀ - τ') η *
          ∑ j : Fin p, GcutM M p τ' (η j) * ∏ i ∈ Finset.univ.erase j, w τ' (η i)| ≤
        C_rem * ((M : ℝ) * q ^ (M + 1)) := fun τ' hτ' p hp ↦ by
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
      have hpM : p ≤ M := (Finset.mem_Icc.mp hp).2
      have hpow_q : qK ^ (p - 1) * qF ^ (M - p + 2) ≤ q ^ (M + 1) :=
        (mul_le_mul (pow_le_pow_left₀ hqK0 (le_max_left qK qF) _) (pow_le_pow_left₀ hqF0
          (le_max_right qK qF) _) (pow_nonneg hqF0 _) (pow_nonneg hq0 _)).trans_eq
          (by rw [show max qK qF = q from rfl, ← pow_add,
            show (p - 1) + (M - p + 2) = M + 1 by omega])
      refine (integrableOn_and_abs_controllerKernel_erase_sum_le hf hp2 (hxt_mem hτ')
        (hw_l2 τ' hτ').1 (hw_l2 τ' hτ').2 (measurable_slice_Icc_of_prod (GcutM M p)
          (hGp_meas M p) hτ') (mul_nonneg hqF_den (pow_nonneg hqF0 _))
        (fun y hy ↦ hGcut_bd τ' hτ' M p y hy)).2.trans ?_
      rw [show (D_f * rho_f / (1 - qF) * qF ^ (M - p + 2)) * (DK * Real.exp U * CK ^ (p - 1) *
          (p : ℝ) * r ^ (p - 1)) = C_rem * ((p : ℝ) * (qK ^ (p - 1) * qF ^ (M - p + 2))) by
        dsimp only [C_rem, qK, DK, CK, U]; rw [mul_pow]; ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (Nat.cast_le.mpr hpM) hpow_q
        (mul_nonneg (pow_nonneg hqK0 _) (pow_nonneg hqF0 _)) hM_nn) hC_rem0
    refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on (integrable_finsetSum _
      fun p hp ↦ integrableOn_Icc_controllerKernel_erase_sum hf (Finset.mem_Icc.mp hp).1 hΔx hx₀
        hw_meas hw_l2 (hGp_meas M p) (mul_nonneg hqF_den (pow_nonneg hqF0 _))
        (fun τ' hτ' y hy ↦ hGcut_bd τ' hτ' M p y hy)).abs
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc
      (g := fun _ ↦ C_rem * ((M : ℝ) ^ 2 * q ^ M)) fun τ' hτ' ↦ by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
          (g := fun _ ↦ C_rem * ((M : ℝ) * q ^ (M + 1))) fun p hp ↦
            hslice_bd τ' hτ' p hp).trans ?_)
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hqpow : q ^ (M + 1) ≤ q ^ M :=
          (pow_succ q M).symm ▸ mul_le_of_le_one_right (pow_nonneg hq0 M) hq1.le
        exact (mul_le_mul (Nat.cast_le.mpr (by omega : M + 1 - 2 ≤ M))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqpow hM_nn) hC_rem0)
          (mul_nonneg hC_rem0 (mul_nonneg hM_nn (pow_nonneg hq0 _))) hM_nn).trans_eq
          (by ring)).trans_eq (by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal hΔ]))
  have hK_eq_F : volterraK f (w Δ) (x₀ - Δ) - volterraK f (w 0) x₀ =
      ∫ τ' in Set.Icc 0 Δ, plantF f (w τ') (x₀ - τ') :=
    tendsto_nhds_unique hSK_lim (((hSF_lim.add hRem_lim).congr' ((Filter.eventually_ge_atTop 2).mono
      fun M hM ↦ (hstepM M hM).symm)).trans_eq (by rw [add_zero]))
  have hw0_char := hw_char x₀ ⟨hΔ.trans hΔx, le_rfl⟩ Δ ⟨hΔ, le_min hΔx le_rfl⟩
  rw [backsteppingT_def, backsteppingT_def, hw0_char]; linarith

private lemma measurable_mildOp_local {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) (N : ℕ) {u0 : ℝ → ℝ} (hu0 : Measurable u0)
    {v : ℝ → ℝ → ℝ} (hv_meas : Measurable (Function.uncurry v)) :
    Measurable (Function.uncurry (mildOp f N u0 v)) := by
  have hF := measurable_uncurry_plantF_param hf hv_meas
  have hKN : Measurable fun p : ℝ × ℝ ↦ truncVolterraK f N (v p.1) p.2 :=
    (funext fun p ↦ truncVolterraK_def f N (v p.1) p.2 :
      (fun p : ℝ × ℝ ↦ truncVolterraK f N (v p.1) p.2) =
        fun p ↦ ∑ n ∈ Finset.Icc 2 N, volterraTerm n (controllerKernel f n) (v p.1) p.2) ▸
      Finset.measurable_sum _ fun n _ ↦
        measurable_uncurry_volterraTerm_param (measurable_controllerKernel hf n) hv_meas
  have hI : ∀ {lo hi : ℝ × ℝ → ℝ}, Measurable lo → Measurable hi → Measurable fun p : ℝ × ℝ ↦
      ∫ s in Set.Icc (lo p) (hi p), plantF f (v s) (p.2 + p.1 - s) := fun hlo hhi ↦
    measurable_setIntegral_Icc_local hlo hhi (hF.comp (measurable_snd.prodMk
      (((measurable_snd.comp measurable_fst).add (measurable_fst.comp measurable_fst)).sub
        measurable_snd)))
  have hsh : Measurable fun p : ℝ × ℝ ↦ p.1 - (1 - p.2) :=
    measurable_fst.sub (measurable_const.sub measurable_snd)
  rw [show Function.uncurry (mildOp f N u0 v) = fun p : ℝ × ℝ ↦ if p.2 + p.1 ≤ 1 then
      u0 (p.2 + p.1) + ∫ s in Set.Icc 0 p.1, plantF f (v s) (p.2 + p.1 - s) else
      truncVolterraK f N (v (p.1 - (1 - p.2))) 1 +
        ∫ s in Set.Icc (p.1 - (1 - p.2)) p.1, plantF f (v s) (p.2 + p.1 - s) from
    funext fun p ↦ mildOp_def f N u0 v p.1 p.2]
  exact Measurable.ite (measurableSet_le (measurable_snd.add measurable_fst) measurable_const)
    ((hu0.comp (measurable_snd.add measurable_fst)).add (hI measurable_const measurable_fst))
    ((hKN.comp (hsh.prodMk measurable_const)).add (hI hsh measurable_fst))

private lemma mildOp_characteristic_identity {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ}
    {D_f rho_f r τ : ℝ} (hf : PlantAssump f D_f rho_f) (N : ℕ) (hτ : 0 ≤ τ)
    (hr_rho : r < rho_f) {u0 : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hv_meas : Measurable (Function.uncurry v))
    (hv_l2 : ∀ s ∈ Set.Icc 0 τ, MemL201 (v s) ∧ l2Norm (v s) ≤ r)
    (hv_ae_mild : ∀ s ∈ Set.Icc 0 τ, v s =ᵐ[unitIntervalMeasure] mildOp f N u0 v s) :
    let u_tilde := mildOp f N u0 v
    (∀ {t x : ℝ}, t ∈ Set.Icc 0 τ → x ∈ Set.Icc (0 : ℝ) 1 → x + t ≤ 1 →
      ∀ β ∈ Set.Icc 0 (x + t), ∀ σ ∈ Set.Icc 0 (min β t),
        u_tilde σ (β - σ) = u_tilde 0 β + ∫ τ' in Set.Icc 0 σ, plantF f (u_tilde τ') (β - τ')) ∧
    (∀ {t x : ℝ}, t ∈ Set.Icc 0 τ → x ∈ Set.Icc (0 : ℝ) 1 → 1 < x + t →
      let t0 := t - (1 - x)
      let w : ℝ → ℝ → ℝ := fun σ ξ ↦ u_tilde (t0 + σ) ξ
      ∀ β ∈ Set.Icc 0 (1 : ℝ), ∀ σ ∈ Set.Icc 0 (min β (1 - x)),
        w σ (β - σ) = w 0 β + ∫ τ' in Set.Icc 0 σ, plantF f (w τ') (β - τ')) := by
  intro u_tilde
  have hF_eq : ∀ s ∈ Set.Icc 0 τ, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      plantF f (u_tilde s) y = plantF f (v s) y := fun s hs y hy ↦
    plantF_congr_ae f (hv_ae_mild s hs).symm hy
  have hF_int : ∀ {a b β : ℝ}, 0 ≤ a → b ≤ τ → a ≤ b → b ≤ β → β - a ≤ 1 →
      IntegrableOn (fun s ↦ plantF f (v s) (β - s)) (Set.Icc a b) volume :=
    fun {a b β} ha hb _ hbβ hβa ↦ integrable_Icc_of_meas_bd (M := plantBoundMF D_f rho_f r)
      ((measurable_uncurry_plantF_param hf hv_meas).comp
        (measurable_id.prodMk (measurable_id.const_sub β)))
      fun s hs ↦ abs_plantF_le_of_l2Norm hf ⟨(l2Norm_nonneg _).trans (hv_l2 0 ⟨le_rfl, hτ⟩).2,
        hr_rho⟩ (hv_l2 s ⟨ha.trans hs.1, hs.2.trans hb⟩).1
        (hv_l2 s ⟨ha.trans hs.1, hs.2.trans hb⟩).2
        ⟨by linarith [hs.2, hbβ], by linarith [hs.1, hβa]⟩
  refine ⟨fun {t x} ht _ hxt β hβ σ hσ ↦ ?_, fun {t x} ht hx _ β hβ σ hσ ↦ ?_⟩
  · have hστ : σ ≤ τ := (hσ.2.trans (min_le_right _ _)).trans ht.2
    have hσβ : σ ≤ β := hσ.2.trans (min_le_left _ _)
    have hβ1 : β ≤ 1 := hβ.2.trans hxt
    dsimp only [u_tilde]
    rw [mildOp_of_le f N u0 v (by linarith [hβ1] : β - σ + σ ≤ 1), sub_add_cancel,
      mildOp_of_le f N u0 v (by linarith [hβ1] : β + 0 ≤ 1), add_zero, Set.Icc_self,
      setIntegral_measure_zero _ Real.volume_singleton, add_zero]
    exact congrArg (u0 β + ·) (setIntegral_congr_fun measurableSet_Icc fun τ' hτ' ↦
      (hF_eq τ' ⟨hτ'.1, hτ'.2.trans hστ⟩ (β - τ')
        ⟨by linarith [hτ'.2, hσβ], by linarith [hτ'.1, hβ1]⟩).symm)
  · dsimp only; set t0 := t - (1 - x); let w : ℝ → ℝ → ℝ := fun σ ξ ↦ u_tilde (t0 + σ) ξ
    have ht00 : 0 ≤ t0 := by dsimp only [t0]; linarith [hx.2]
    have ht0σ : t0 + σ ≤ τ := by
      have : σ ≤ 1 - x := hσ.2.trans (min_le_right _ _); dsimp only [t0]; linarith [ht.2]
    have hσβ : σ ≤ β := hσ.2.trans (min_le_left _ _)
    have hcongr_w : (∫ τ' in Set.Icc 0 σ, plantF f (w τ') (β - τ')) =
        ∫ s in Set.Icc t0 (t0 + σ), plantF f (v s) (β + t0 - s) := by
      have hsub := integral_add_right_eq_self (fun s ↦
        (Set.Icc t0 (t0 + σ)).indicator (fun s ↦ plantF f (v s) (β + t0 - s)) s)
        (μ := (volume : Measure ℝ)) t0
      rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
      refine Eq.trans ?_ hsub; congr 1; ext τ'; by_cases hτ' : τ' ∈ Set.Icc 0 σ
      · rw [Set.indicator_of_mem hτ', Set.indicator_of_mem (⟨by linarith [hτ'.1],
          by linarith [hτ'.2]⟩ : τ' + t0 ∈ Set.Icc t0 (t0 + σ))]
        dsimp only [w]
        rw [hF_eq (t0 + τ') ⟨by linarith [ht00, hτ'.1], by linarith [ht0σ, hτ'.2]⟩ (β - τ')
          ⟨by linarith [hτ'.2, hσβ], by linarith [hτ'.1, hβ.2]⟩,
          show t0 + τ' = τ' + t0 by ring, show β + t0 - (τ' + t0) = β - τ' by ring]
      · rw [Set.indicator_of_notMem hτ', Set.indicator_of_notMem
          (fun h : τ' + t0 ∈ Set.Icc t0 (t0 + σ) ↦ hτ' ⟨by linarith [h.1], by linarith [h.2]⟩)]
    rw [hcongr_w]; dsimp only [w, u_tilde]
    by_cases hle0 : β + t0 ≤ 1
    · have hsp := integral_Icc_split ht00 (by linarith [hσ.1])
        (hF_int (β := β + t0) le_rfl ht0σ (by linarith [ht00, hσ.1]) (by linarith [hσβ])
          (by linarith [hle0]))
      rw [mildOp_of_le f N u0 v (by linarith : (β - σ) + (t0 + σ) ≤ 1),
        mildOp_of_le f N u0 v (by linarith : β + (t0 + 0) ≤ 1), add_zero,
        show (β - σ) + (t0 + σ) = β + t0 by ring, hsp]; ring
    · have hgt0 : 1 < β + t0 := lt_of_not_ge hle0
      have hsp := integral_Icc_split (by linarith [hβ.2] : t0 - (1 - β) ≤ t0)
        (by linarith [hσ.1]) (hF_int (β := β + t0) (by linarith [hgt0]) ht0σ
          (by linarith [hβ.2, hσ.1]) (by linarith [hσβ]) (by linarith))
      rw [mildOp_of_gt f N u0 v (by linarith : 1 < (β - σ) + (t0 + σ)),
        mildOp_of_gt f N u0 v (by linarith : 1 < β + (t0 + 0)), add_zero,
        show (β - σ) + (t0 + σ) = β + t0 by ring,
        show (t0 + σ) - (1 - (β - σ)) = t0 - (1 - β) by ring, hsp]; ring

private lemma ae_shift_eq_of_ae_unitInterval {u0 u0' : ℝ → ℝ}
    (hu0 : u0 =ᵐ[unitIntervalMeasure] u0') {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ x ∂unitIntervalMeasure, x + s ≤ 1 → u0 (x + s) = u0' (x + s) := by
  have hnull : volume {y ∈ Set.Icc (0 : ℝ) 1 | u0 y ≠ u0' y} = 0 := by
    rw [Filter.EventuallyEq, unitIntervalMeasure_def, ae_iff,
      Measure.restrict_apply' measurableSet_Icc] at hu0
    rwa [show {y | u0 y ≠ u0' y} ∩ Set.Icc (0 : ℝ) 1 = {y ∈ Set.Icc (0 : ℝ) 1 | u0 y ≠ u0' y} by
      ext y; simp [and_comm]] at hu0
  have hae : ∀ᵐ x ∂unitIntervalMeasure, x ∈ Set.Icc (0 : ℝ) 1 ∧
      x ∉ (fun y ↦ y + s) ⁻¹' {y ∈ Set.Icc (0 : ℝ) 1 | u0 y ≠ u0' y} := by
    rw [unitIntervalMeasure_def]
    refine Filter.Eventually.and (self_mem_ae_restrict measurableSet_Icc)
      ((ae_iff.mpr ?_).filter_mono (ae_mono Measure.restrict_le_self))
    simpa only [Set.preimage_ofPred_eq, Set.mem_ofPred_eq, ne_eq, not_not, and_assoc] using
      (measurePreserving_add_right volume s).quasiMeasurePreserving.preimage_null hnull
  filter_upwards [hae] with x ⟨hx, hxnot⟩ hxs
  by_contra hne; exact hxnot ⟨⟨by linarith [hx.1, hs], hxs⟩, hne⟩

private lemma backsteppingT_mildOp_rep_identity {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ}
    {D_f rho_f τ r : ℝ} (hf : PlantAssump f D_f rho_f) (N : ℕ) (hτ : 0 ≤ τ)
    {u0 : ℝ → ℝ} (hu0 : MemL201 u0)
    (hr_ck : r < 1 / controllerCK D_f rho_f) (hr_rho : r < rho_f)
    {u : ℝ → ℝ → ℝ} (hu : IsL2CanonicalMildSolOn f N u0 τ u)
    (hub : ∀ t ∈ Set.Icc 0 τ, l2Norm (u t) ≤ r) :
    ∃ u0' : ℝ → ℝ, ∃ u_tilde : ℝ → ℝ → ℝ,
      u_tilde 0 =ᵐ[unitIntervalMeasure] u0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, u_tilde 0 x = u0' x) ∧
      (∀ s ∈ Set.Icc 0 τ, u s =ᵐ[unitIntervalMeasure] u_tilde s) ∧
      (∀ s ∈ Set.Icc 0 τ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        (x + s ≤ 1 → mildOp f N u0 u s x - u0 (x + s) = u_tilde s x - u0' (x + s)) ∧
        (1 < x + s → mildOp f N u0 u s x = u_tilde s x)) ∧
      (∀ {t x : ℝ}, t ∈ Set.Icc 0 τ → x ∈ Set.Icc (0 : ℝ) 1 → x + t ≤ 1 →
        backsteppingT f (u_tilde t) x = backsteppingT f (u_tilde 0) (x + t)) ∧
      (∀ {t x : ℝ}, t ∈ Set.Icc 0 τ → x ∈ Set.Icc (0 : ℝ) 1 → 1 < x + t →
        backsteppingT f (u_tilde t) x =
          truncVolterraK f N (u (t - (1 - x))) 1 - volterraK f (u (t - (1 - x))) 1) := by
  obtain ⟨v, hv_meas, hv_ae⟩ := hu.measurable_rep
  let u0' : ℝ → ℝ := ((memL201_def u0).mp hu0).aestronglyMeasurable.mk u0
  have hu0'_ae : u0 =ᵐ[unitIntervalMeasure] u0' :=
    ((memL201_def u0).mp hu0).aestronglyMeasurable.ae_eq_mk
  let u_tilde : ℝ → ℝ → ℝ := mildOp f N u0' v
  have hut_meas : Measurable (Function.uncurry u_tilde) :=
    measurable_mildOp_local hf N ((memL201_def u0).mp hu0).aestronglyMeasurable.measurable_mk
      hv_meas
  have hv_l2 : ∀ s ∈ Set.Icc 0 τ, MemL201 (v s) ∧ l2Norm (v s) ≤ r := fun s hs ↦
    ⟨(memL201_def _).mpr ((hu.memL201 hs).ae_eq (hv_ae s hs)),
      (by rw [l2Norm_def, l2Norm_def, eLpNorm_congr_ae (hv_ae s hs).symm] :
        l2Norm (v s) = l2Norm (u s)).trans_le (hub s hs)⟩
  have hpt_mild : ∀ s ∈ Set.Icc 0 τ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (x + s ≤ 1 → mildOp f N u0 u s x - u0 (x + s) = u_tilde s x - u0' (x + s)) ∧
      (1 < x + s → mildOp f N u0 u s x = u_tilde s x) := fun s hs x hx ↦
    ⟨fun hxs ↦ by
      dsimp only [u_tilde]; rw [mildOp_of_le f N u0 u hxs, mildOp_of_le f N u0' v hxs,
        setIntegral_congr_fun measurableSet_Icc fun τ' hτ' ↦
          plantF_congr_ae f (hv_ae τ' ⟨hτ'.1, hτ'.2.trans hs.2⟩)
            ⟨by linarith [hx.1, hτ'.2], by linarith [hxs, hτ'.1]⟩]; ring,
    fun hgt ↦ by
      dsimp only [u_tilde]; rw [mildOp_of_gt f N u0 u hgt, mildOp_of_gt f N u0' v hgt]
      exact congrArg₂ (· + ·) (truncVolterraK_congr_ae f N
          (hv_ae (s - (1 - x)) ⟨by linarith, by linarith [hx.2, hs.2]⟩) ⟨zero_le_one, le_rfl⟩)
        (setIntegral_congr_fun measurableSet_Icc fun τ' hτ' ↦
          plantF_congr_ae f (hv_ae τ' ⟨by linarith [hτ'.1], hτ'.2.trans hs.2⟩)
            ⟨by linarith [hx.1, hτ'.2], by linarith [hτ'.1]⟩)⟩
  have hu_tilde_ae : ∀ s ∈ Set.Icc 0 τ, u s =ᵐ[unitIntervalMeasure] u_tilde s := fun s hs ↦
    (hu.ae_eq_mildOp hs).trans (by
      filter_upwards [ae_shift_eq_of_ae_unitInterval hu0'_ae hs.1, ae_mem_Icc01] with x hx_sh hx01
      by_cases hxs : x + s ≤ 1
      · have := (hpt_mild s hs x hx01).1 hxs; have := hx_sh hxs; linarith
      · exact (hpt_mild s hs x hx01).2 (lt_of_not_ge hxs))
  have hut_l2 : ∀ s ∈ Set.Icc 0 τ, MemL201 (u_tilde s) ∧ l2Norm (u_tilde s) ≤ r := fun s hs ↦
    ⟨(memL201_def _).mpr ((hu.memL201 hs).ae_eq (hu_tilde_ae s hs)),
      (by rw [l2Norm_def, l2Norm_def, eLpNorm_congr_ae (hu_tilde_ae s hs).symm] :
        l2Norm (u_tilde s) = l2Norm (u s)).trans_le (hub s hs)⟩
  obtain ⟨hchar1, hchar2⟩ := mildOp_characteristic_identity hf N hτ hr_rho hv_meas hv_l2
    (fun s hs ↦ (hv_ae s hs).symm.trans (hu_tilde_ae s hs))
  have hut0_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, u_tilde 0 x = u0' x :=
    fun _ hx ↦ mildOp_zero_time f N u0' v hx.2
  have hut_0_ae : u_tilde 0 =ᵐ[unitIntervalMeasure] u0 := by
    filter_upwards [ae_mem_Icc01, hu0'_ae] with x hx hu0x; rw [hut0_eq x hx, ← hu0x]
  refine ⟨u0', u_tilde, hut_0_ae, hut0_eq, hu_tilde_ae, hpt_mild, ?_, ?_⟩
  · intro t x ht hx hxt
    simpa only [show x + t - t = x by ring] using backsteppingT_characteristic_const hf ht.1
      (by linarith [hx.1]) hxt hut_meas (fun σ hσ ↦ hut_l2 σ ⟨hσ.1, hσ.2.trans ht.2⟩)
      hr_ck hr_rho (hchar1 ht hx hxt)
  · intro t x ht hx hgt
    let t0 : ℝ := t - (1 - x)
    have ht0_mem : t0 ∈ Set.Icc 0 τ :=
      ⟨by dsimp [t0]; linarith, by dsimp [t0]; linarith [hx.2, ht.2]⟩
    have hres := backsteppingT_characteristic_const hf (w := fun σ ξ ↦ u_tilde (t0 + σ) ξ)
      (x₀ := 1) (Δ := 1 - x) (by linarith [hx.2]) (by linarith [hx.1]) le_rfl
      (hut_meas.comp ((measurable_const.add measurable_fst).prodMk measurable_snd))
      (fun σ hσ ↦ hut_l2 (t0 + σ)
        ⟨by linarith [ht0_mem.1, hσ.1], by dsimp [t0]; linarith [hσ.2, ht.2]⟩)
      hr_ck hr_rho (hchar2 ht hx hgt)
    rw [show t0 + (1 - x) = t by dsimp [t0]; ring, show (1 : ℝ) - (1 - x) = x by ring,
      add_zero t0] at hres
    have hut_t0_1 : u_tilde t0 1 = truncVolterraK f N (u t0) 1 := by
      dsimp only [u_tilde]
      rw [mildOp_of_gt f N u0' v (by dsimp [t0]; linarith : 1 < (1 : ℝ) + t0), sub_self,
        sub_zero, Set.Icc_self, setIntegral_measure_zero _ Real.volume_singleton, add_zero]
      exact truncVolterraK_congr_ae f N (hv_ae t0 ht0_mem).symm ⟨zero_le_one, le_rfl⟩
    rw [hres, backsteppingT_def, hut_t0_1,
      volterraK_congr_ae f (hu_tilde_ae t0 ht0_mem).symm ⟨zero_le_one, le_rfl⟩]

/-- Almost-everywhere mild-level backstepping target-system identity on `[0, τ] × [0, 1]` for any
$L^2$ canonical mild solution remaining inside the convergence ball $\min(1/C_K, \rho_f)$. -/
theorem backsteppingT_ae_eq_transportSol
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f τ r : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hf : PlantAssump f D_f rho_f) (_hN : 2 ≤ N) (hτ : 0 ≤ τ)
    (hu0 : MemL201 u0)
    (hr_ck : r < 1 / controllerCK D_f rho_f) (hr_rho : r < rho_f)
    (hu : IsL2CanonicalMildSolOn f N u0 τ u)
    (hub : ∀ t ∈ Set.Icc 0 τ, l2Norm (u t) ≤ r)
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    backsteppingT f (u t) =ᵐ[unitIntervalMeasure]
      transportSol (backsteppingT f u0) (closedLoopResidualOn f N τ u) t := by
  obtain ⟨_, u_tilde, hut_0_ae, _, hu_tilde_ae, _, hchar1, hchar2⟩ :=
    backsteppingT_mildOp_rep_identity hf N hτ hu0 hr_ck hr_rho hu hub
  filter_upwards [ae_mem_Icc01, hu_tilde_ae t ht, ae_shift_eq_of_ae_unitInterval hut_0_ae ht.1]
    with x hx hux hut0x
  by_cases hxt : x + t ≤ 1
  · rw [backsteppingT_def, hux, volterraK_congr_ae f (hu_tilde_ae t ht) hx, ← backsteppingT_def,
      hchar1 ht hx hxt, transportSol_of_le _ _ hxt, backsteppingT_def, backsteppingT_def,
      hut0x hxt, volterraK_congr_ae f hut_0_ae ⟨by linarith [hx.1, ht.1], hxt⟩]
  · have hgt : 1 < x + t := lt_of_not_ge hxt
    rw [backsteppingT_def, hux, volterraK_congr_ae f (hu_tilde_ae t ht) hx, ← backsteppingT_def,
      hchar2 ht hx hgt, transportSol_of_gt _ _ hgt, closedLoopResidualOn_of_mem f N u
      ⟨by linarith, by linarith [hx.2, ht.2]⟩, closedLoopResidual_def]

/-- Pointwise mild-level backstepping target-system identity on $[0, \tau] \times [0, 1]$ for any
$L^\infty$ canonical mild solution remaining inside the convergence ball $\min(1/C_K, \rho_f)$. -/
theorem backsteppingT_eq_transportSol
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f τ r : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hf : PlantAssump f D_f rho_f) (_hN : 2 ≤ N) (hτ : 0 ≤ τ)
    (hu0 : MemLinf01 u0)
    (hr_ck : r < 1 / controllerCK D_f rho_f) (hr_rho : r < rho_f)
    (hu : IsCanonicalMildSolOn f N u0 τ u)
    (hub : ∀ t ∈ Set.Icc 0 τ, linfNorm (u t) ≤ r)
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    backsteppingT f (u t) x =
      transportSol (backsteppingT f u0) (closedLoopResidualOn f N τ u) t x := by
  obtain ⟨u0', u_tilde, hut_0_ae, hut0_eq, hu_tilde_ae, hpt_mild, hchar1, hchar2⟩ :=
    backsteppingT_mildOp_rep_identity hf N hτ (memL201_of_memLinf01 hu0) hr_ck hr_rho hu.to_L2
      fun s hs ↦ (l2Norm_le_linfNorm (hu.memLinf01 hs)).trans (hub s hs)
  have hu_eq := hu.eq_mildOp ht hx
  by_cases hxt : x + t ≤ 1
  · have hchar := hchar1 ht hx hxt
    have hx_le : x + t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1, ht.1], hxt⟩
    have hdiff := (hpt_mild t ht x hx).1 hxt
    rw [← hu_eq] at hdiff
    rw [backsteppingT_def, volterraK_congr_ae f (hu_tilde_ae t ht) hx, transportSol_of_le _ _ hxt,
      backsteppingT_def]
    rw [backsteppingT_def, backsteppingT_def, hut0_eq (x + t) hx_le,
      volterraK_congr_ae f hut_0_ae hx_le] at hchar; linarith
  · have hgt : 1 < x + t := lt_of_not_ge hxt
    rw [backsteppingT_def, hu_eq.trans ((hpt_mild t ht x hx).2 hgt),
      volterraK_congr_ae f (hu_tilde_ae t ht) hx, ← backsteppingT_def, hchar2 ht hx hgt,
      transportSol_of_gt _ _ hgt, closedLoopResidualOn_of_mem f N u
      ⟨by linarith, by linarith [hx.2, ht.2]⟩, closedLoopResidual_def]

end Papers.arxiv_2607_04361
