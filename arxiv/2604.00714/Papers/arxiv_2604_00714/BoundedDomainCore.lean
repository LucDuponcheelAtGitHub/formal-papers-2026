module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Marc Jornet,
   "Characterizations of fractional operators via integral transforms", arXiv:2604.00714,
   https://arxiv.org/abs/2604.00714. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2604_00714.BoxConvPowerRoot
public import Papers.arxiv_2604_00714.MultidimBoxKernel
public import Papers.arxiv_2604_00714.MultidimRLCont
public import Papers.arxiv_2604_00714.MultidimRLLp
public import Papers.arxiv_2604_00714.MultidimRLLpSpectral

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Core Zero-Box Multidimensional Semigroup Characterization and Theorem 3.1

Intrinsic bounded-domain uniqueness engine for multidimensional Riemann–Liouville semigroups on
$L^p((0, T))$ ($1 \le p < \infty$) and $C([0, T], \mathbb{R})$, together with the several-variable
Cartwright–McMullen theorem on $[0, 1]^n$ (`theorem_3_1_cartwrightMcMullen_several_Lp`,
`theorem_3_1_cartwrightMcMullen_several_cont`) from *Characterizations of fractional operators via
integral transforms* (`arXiv:2604.00714v2`) by Daniel Cao Labora and Marc Jornet, proved under
standard Lean axioms.

## Source correspondence

* Section 3, Theorem 3.1 (`\label{CartMc_several}`, `main.tex` lines 251–271):
  `theorem_3_1_cartwrightMcMullen_several_Lp`, `theorem_3_1_cartwrightMcMullen_several_cont`.
* Zero-box core shared by Sections 2, 3, 4.2, and 5.2:
  `multidimRLLp_eq_on_dyadic_zero_box`, `multidimRLLp_characterization_zero_box`,
  `multidimRLLp_weak_hausdorff_zero_box`, `multidimRLCont_eq_on_dyadic_zero_box`,
  `multidimRLCont_characterization_zero_box`, `multidimRLCont_weak_hausdorff_zero_box`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2604_00714

/-! ### 1. Basic Zero-Box Positivity, Injectivity, and Dyadic Approximation -/

/-- Injectivity of `multidimRLCont` on $C([0, T], \mathbb{R})$ for every
$\alpha \in [0, \infty)^n$. -/
theorem multidimRLCont_injective {n : ℕ} {T : Fin n → ℝ} (hT : ∀ j, (0 : Fin n → ℝ) j < T j)
    {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) :
    Function.Injective (multidimRLCont hT α hα) := by
  intro f g hfg
  apply contToLp_injective hT 1
  apply multidimRLLp_injective hT ENNReal.one_ne_top hα
  rw [multidimRLLp_contToLp, multidimRLLp_contToLp, hfg]

/-- Nonnegativity of standard basis vectors in $\mathbb{R}^n$. -/
lemma stdBasisVec_nonneg {n : ℕ} (i : Fin n) : ∀ j, 0 ≤ stdBasisVec i j := fun j ↦ by
  simp only [stdBasisVec_apply]; split_ifs <;> norm_num

/-- Nonnegativity of the all-ones vector in $\mathbb{R}^n$. -/
lemma onesVec_nonneg (n : ℕ) : ∀ j, 0 ≤ onesVec n j := fun _ ↦ by
  simp only [onesVec_apply]; exact zero_le_one

/-- Strict positivity of the all-ones vector in $\mathbb{R}^n$. -/
lemma onesVec_pos (n : ℕ) : ∀ j, 0 < onesVec n j := fun _ ↦ by
  simp only [onesVec_apply]; exact zero_lt_one

/-- Membership of the all-ones vector in the open positive orthant. -/
lemma onesVec_mem_posOrthant (n : ℕ) : onesVec n ∈ posOrthant n :=
  mem_posOrthant_iff.mpr (onesVec_pos n)

/-- Every point $\alpha \in (0, \infty)^n$ is the limit of a strictly lower sequence of positive
dyadic multiorders $m_k / 2^{k + K_0}$. -/
theorem exists_dyadic_seq_lt_tendsto {n : ℕ} {α : Fin n → ℝ} (hα : α ∈ posOrthant n) :
    ∃ (K₀ : ℕ) (m : ℕ → Fin n → ℕ),
      (∀ k i, 0 < m k i) ∧ (∀ k i, (m k i : ℝ) / (2 : ℝ) ^ (k + K₀) < α i) ∧
      Tendsto (fun k i ↦ (m k i : ℝ) / (2 : ℝ) ^ (k + K₀)) atTop (𝓝 α) := by
  let K₀ : ℕ := ∑ i : Fin n, (Nat.floor (2 / α i) + 2)
  have hK₀_gt : ∀ i : Fin n, 2 < (2 : ℝ) ^ K₀ * α i := fun i ↦ by
    have hαi : 0 < α i := mem_posOrthant_iff.mp hα i
    have hle : Nat.floor (2 / α i) + 2 ≤ K₀ :=
      Finset.single_le_sum (f := fun j ↦ Nat.floor (2 / α j) + 2)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have h1 : 2 / α i < (K₀ : ℝ) := (Nat.lt_floor_add_one (2 / α i)).trans_le
      (by exact_mod_cast (by omega : Nat.floor (2 / α i) + 1 ≤ K₀))
    have h2 : (K₀ : ℝ) ≤ (2 : ℝ) ^ K₀ := by
      have := Nat.lt_two_pow_self (n := K₀); exact_mod_cast this.le
    calc (2 : ℝ) = (2 / α i) * α i := by field_simp [hαi.ne']
      _ < (2 : ℝ) ^ K₀ * α i := mul_lt_mul_of_pos_right (h1.trans_le h2) hαi
  let m : ℕ → Fin n → ℕ := fun k i ↦ ⌈α i * (2 : ℝ) ^ (k + K₀)⌉₊ - 1
  have hceil_ge3 : ∀ k i, 3 ≤ ⌈α i * (2 : ℝ) ^ (k + K₀)⌉₊ := fun k i ↦ by
    have hαi : 0 < α i := mem_posOrthant_iff.mp hα i
    have hpow_ge : (2 : ℝ) ^ K₀ ≤ (2 : ℝ) ^ (k + K₀) :=
      pow_le_pow_right₀ one_le_two (Nat.le_add_left K₀ k)
    have hgt2 : 2 < α i * (2 : ℝ) ^ (k + K₀) := by have := hK₀_gt i; nlinarith
    exact Nat.succ_le_iff.mpr (by exact_mod_cast hgt2.trans_le (Nat.le_ceil _))
  have hm_cast : ∀ k i, (m k i : ℝ) = (⌈α i * (2 : ℝ) ^ (k + K₀)⌉₊ : ℝ) - 1 := fun k i ↦ by
    have h3 := hceil_ge3 k i
    dsimp [m]; rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h_pos_lt : ∀ k i, 0 < m k i ∧ (m k i : ℝ) / (2 : ℝ) ^ (k + K₀) < α i := fun k i ↦ by
    have hαi : 0 < α i := mem_posOrthant_iff.mp hα i
    have h3 := hceil_ge3 k i
    refine ⟨by dsimp [m]; omega, ?_⟩
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ α i * (2 : ℝ) ^ (k + K₀))
    rw [div_lt_iff₀ (by positivity), hm_cast k i]; linarith
  refine ⟨K₀, m, fun k i ↦ (h_pos_lt k i).1, fun k i ↦ (h_pos_lt k i).2,
    tendsto_pi_nhds.mpr fun i ↦ ?_⟩
  have hlow : ∀ k : ℕ, α i - 1 / (2 : ℝ) ^ (k + K₀) ≤ (m k i : ℝ) / (2 : ℝ) ^ (k + K₀) :=
    fun k ↦ by
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + K₀) := by positivity
      rw [hm_cast k i, sub_div]
      exact sub_le_sub_right ((le_div_iff₀ hpow_pos).mpr (Nat.le_ceil _)) _
  have hpow_top : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (k + K₀)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat K₀)
  have hlow_tend : Tendsto (fun k : ℕ ↦ α i - 1 / (2 : ℝ) ^ (k + K₀)) atTop (𝓝 (α i)) := by
    have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (k + K₀)) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds hpow_top
    simpa using (tendsto_const_nhds (x := α i)).sub hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_tend tendsto_const_nhds hlow
    fun k ↦ (h_pos_lt k i).2.le

/-! ### 2. Abstract Zero-Box Semigroup Characterization Engine -/

private lemma clm_eq_on_nat_of_basis {n : ℕ} (hn : 1 ≤ n) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I_op : ∀ α : Fin n → ℝ, (∀ j, 0 ≤ α j) → (E →L[ℝ] E))
    (hI_zero : I_op 0 (fun _ ↦ le_rfl) = ContinuousLinearMap.id ℝ E)
    (hI_comp : ∀ {α β : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ β j),
      (I_op α hα).comp (I_op β hβ) = I_op (α + β) fun j ↦ add_nonneg (hα j) (hβ j))
    (hI_inj1 : Function.Injective (I_op (onesVec n) (onesVec_nonneg n)))
    (J : (Fin n → ℝ) → (E →L[ℝ] E))
    (h_basis : ∀ i : Fin n, J (stdBasisVec i) = I_op (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β)) :
    ∀ m : Fin n → ℕ,
      J (fun i ↦ (m i : ℝ)) = I_op (fun i ↦ (m i : ℝ)) (fun _ ↦ Nat.cast_nonneg _) := by
  have hI_congr : ∀ {α β : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ β j),
      α = β → I_op α hα = I_op β hβ := fun _ _ h ↦ by subst h; rfl
  have hsum_nn : ∀ (s : Finset (Fin n)) (j : Fin n), 0 ≤ (∑ i ∈ s, stdBasisVec i) j :=
    fun s j ↦ by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun i _ ↦ stdBasisVec_nonneg i j
  have hJ_ones : J (onesVec n) = I_op (onesVec n) (onesVec_nonneg n) := by
    have h_ne : ∀ s : Finset (Fin n), s.Nonempty →
        J (∑ i ∈ s, stdBasisVec i) = I_op (∑ i ∈ s, stdBasisVec i) (hsum_nn s) := by
      intro s hs; induction hs using Finset.Nonempty.cons_induction with
      | singleton i => simp only [Finset.sum_singleton, h_basis i]
      | cons i s hi _ ih =>
        calc J (∑ k ∈ Finset.cons i s hi, stdBasisVec k)
            = J (stdBasisVec i + ∑ k ∈ s, stdBasisVec k) := congrArg J (Finset.sum_cons hi)
          _ = (J (stdBasisVec i)).comp (J (∑ k ∈ s, stdBasisVec k)) :=
              h_add (stdBasisVec i) (mem_nonnegOrthant_iff.mpr (stdBasisVec_nonneg i))
                (∑ k ∈ s, stdBasisVec k) (mem_nonnegOrthant_iff.mpr (hsum_nn s))
          _ = (I_op (stdBasisVec i) (stdBasisVec_nonneg i)).comp
                (I_op (∑ k ∈ s, stdBasisVec k) (hsum_nn s)) := by rw [h_basis i, ih]
          _ = I_op (stdBasisVec i + ∑ k ∈ s, stdBasisVec k) _ := hI_comp _ _
          _ = I_op (∑ k ∈ Finset.cons i s hi, stdBasisVec k) (hsum_nn _) :=
              hI_congr _ _ (Finset.sum_cons hi).symm
    have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
    calc J (onesVec n)
        = J (∑ i : Fin n, stdBasisVec i) := congrArg J (onesVec_eq_sum_stdBasisVec n)
      _ = I_op (∑ i : Fin n, stdBasisVec i) (hsum_nn Finset.univ) := h_ne Finset.univ huniv_ne
      _ = I_op (onesVec n) (onesVec_nonneg n) := hI_congr _ _ (onesVec_eq_sum_stdBasisVec n).symm
  have hJ0 : J 0 = ContinuousLinearMap.id ℝ E := by
    have hcomp := h_add (onesVec n) (mem_nonnegOrthant_iff.mpr (onesVec_nonneg n))
      0 (mem_nonnegOrthant_iff.mpr fun _ ↦ le_rfl)
    rw [add_zero, hJ_ones] at hcomp
    refine ContinuousLinearMap.ext fun f ↦ hI_inj1 ?_
    simpa [ContinuousLinearMap.comp_apply] using (congrArg (fun L : E →L[ℝ] E ↦ L f) hcomp).symm
  intro m; generalize hsum : ∑ i : Fin n, m i = S
  induction S generalizing m with
  | zero =>
    have hm0 : m = 0 := by ext i; exact Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
    subst hm0; have h0 : (fun i : Fin n ↦ ((0 : Fin n → ℕ) i : ℝ)) = 0 := by ext; simp
    calc J (fun i ↦ ((0 : Fin n → ℕ) i : ℝ))
        = J 0 := congrArg J h0
      _ = ContinuousLinearMap.id ℝ E := hJ0
      _ = I_op 0 (fun _ ↦ le_rfl) := hI_zero.symm
      _ = I_op (fun i ↦ ((0 : Fin n → ℕ) i : ℝ)) _ := hI_congr _ _ h0.symm
  | succ S ih =>
    have hex : ∃ i : Fin n, 0 < m i := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : Fin n, m i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
      omega
    obtain ⟨i, hi⟩ := hex
    let m' : Fin n → ℕ := Function.update m i (m i - 1)
    have hsum' : ∑ j : Fin n, m' j = S := by
      rw [← Finset.add_sum_erase Finset.univ m' (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ m (Finset.mem_univ i)] at *
      have heq_rest : ∑ j ∈ Finset.univ.erase i, m' j = ∑ j ∈ Finset.univ.erase i, m j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [m', (Finset.mem_erase.mp hj).1]
      have hmi' : m' i = m i - 1 := by simp [m']
      omega
    have hvec : stdBasisVec i + (fun j ↦ (m' j : ℝ)) = fun j ↦ (m j : ℝ) := by
      ext j; by_cases hji : j = i
      · subst hji; simp only [Pi.add_apply, stdBasisVec_apply, ↓reduceIte, m', Function.update_self]
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hi.ne'), Nat.cast_one]; ring
      · simp [stdBasisVec_apply, hji, m']
    calc J (fun j ↦ (m j : ℝ))
        = J (stdBasisVec i + fun j ↦ (m' j : ℝ)) := congrArg J hvec.symm
      _ = (J (stdBasisVec i)).comp (J (fun j ↦ (m' j : ℝ))) :=
          h_add (stdBasisVec i) (mem_nonnegOrthant_iff.mpr (stdBasisVec_nonneg i))
            (fun j ↦ (m' j : ℝ)) (mem_nonnegOrthant_iff.mpr fun _ ↦ Nat.cast_nonneg _)
      _ = (I_op (stdBasisVec i) (stdBasisVec_nonneg i)).comp
            (I_op (fun j ↦ (m' j : ℝ)) (fun _ ↦ Nat.cast_nonneg _)) := by
          rw [h_basis i, ih m' hsum']
      _ = I_op (stdBasisVec i + fun j ↦ (m' j : ℝ)) _ := hI_comp _ _
      _ = I_op (fun j ↦ (m j : ℝ)) (fun _ ↦ Nat.cast_nonneg _) := hI_congr _ _ hvec

private noncomputable def boxConvOpL1 {n : ℕ} {T : Fin n → ℝ} {K : (Fin n → ℝ) → ℝ}
    (hK : IntegrableOn K (openBox 0 T) volume) :
    Lp ℝ 1 (volume.restrict (openBox 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (openBox 0 T)) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦
        (memLp_one_iff_integrable.mpr (integrableOn_boxConv_zero hK (L1.integrable_coeFn h))).toLp
          (boxConv 0 K (h : (Fin n → ℝ) → ℝ))
      map_add' := fun h₁ h₂ ↦ by
        let g₁ := (memLp_one_iff_integrable.mpr
          (integrableOn_boxConv_zero hK (L1.integrable_coeFn h₁))).toLp
          (boxConv 0 K (h₁ : (Fin n → ℝ) → ℝ))
        let g₂ := (memLp_one_iff_integrable.mpr
          (integrableOn_boxConv_zero hK (L1.integrable_coeFn h₂))).toLp
          (boxConv 0 K (h₂ : (Fin n → ℝ) → ℝ))
        rw [Lp.ext_iff]
        filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T),
          (memLp_one_iff_integrable.mpr
            (integrableOn_boxConv_zero hK (L1.integrable_coeFn (h₁ + h₂)))).coeFn_toLp,
          (memLp_one_iff_integrable.mpr
            (integrableOn_boxConv_zero hK (L1.integrable_coeFn h₁))).coeFn_toLp,
          (memLp_one_iff_integrable.mpr
            (integrableOn_boxConv_zero hK (L1.integrable_coeFn h₂))).coeFn_toLp,
          Lp.coeFn_add g₁ g₂,
          ae_integrableOn_boxConv_integrand hK (L1.integrable_coeFn h₁),
          ae_integrableOn_boxConv_integrand hK (L1.integrable_coeFn h₂)]
          with t ht ha12 ha1 ha2 hadd_lp hi1 hi2
        rw [ha12, hadd_lp, Pi.add_apply, ha1, ha2, boxConv_apply, boxConv_apply, boxConv_apply,
          ← integral_add hi1 hi2]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun s hs ↦ mem_openBox_iff.mpr fun i ↦
          ⟨(mem_openBox_iff.mp hs i).1,
            (mem_openBox_iff.mp hs i).2.trans (mem_openBox_iff.mp ht i).2⟩)
          (Lp.coeFn_add h₁ h₂)] with _ hs
        rw [hs, Pi.add_apply]; ring
      map_smul' := fun c h₁ ↦ by
        let g₁ := (memLp_one_iff_integrable.mpr
          (integrableOn_boxConv_zero hK (L1.integrable_coeFn h₁))).toLp
          (boxConv 0 K (h₁ : (Fin n → ℝ) → ℝ))
        rw [Lp.ext_iff]
        filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T),
          (memLp_one_iff_integrable.mpr
            (integrableOn_boxConv_zero hK (L1.integrable_coeFn (c • h₁)))).coeFn_toLp,
          (memLp_one_iff_integrable.mpr
            (integrableOn_boxConv_zero hK (L1.integrable_coeFn h₁))).coeFn_toLp,
          Lp.coeFn_smul c g₁] with t ht hac ha1 hsm_lp
        change (MemLp.toLp (boxConv 0 K ↑(c • h₁)) _ : (Fin n → ℝ) → ℝ) t =
          ((c • g₁ : Lp ℝ 1 (volume.restrict (openBox 0 T))) : (Fin n → ℝ) → ℝ) t
        rw [hac, hsm_lp, Pi.smul_apply, smul_eq_mul, ha1, boxConv_apply, boxConv_apply,
          ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun s hs ↦ mem_openBox_iff.mpr fun i ↦
          ⟨(mem_openBox_iff.mp hs i).1,
            (mem_openBox_iff.mp hs i).2.trans (mem_openBox_iff.mp ht i).2⟩)
          (Lp.coeFn_smul c h₁)] with _ hs
        rw [hs, Pi.smul_apply, smul_eq_mul]; ring }
    (∫ s in openBox 0 T, |K s|) fun h₁ ↦ by
      change ‖(memLp_one_iff_integrable.mpr
        (integrableOn_boxConv_zero hK (L1.integrable_coeFn h₁))).toLp
        (boxConv 0 K (h₁ : (Fin n → ℝ) → ℝ))‖ ≤ _
      rw [L1.norm_eq_integral_norm,
        integral_congr_ae ((memLp_one_iff_integrable.mpr
          (integrableOn_boxConv_zero hK (L1.integrable_coeFn h₁))).coeFn_toLp.mono
          fun _ hx ↦ by rw [hx]),
        L1.norm_eq_integral_norm]
      simpa [Real.norm_eq_abs] using integral_abs_boxConv_zero_le hK (L1.integrable_coeFn h₁)

private lemma boxConvOpL1_ae {n : ℕ} {T : Fin n → ℝ} {K : (Fin n → ℝ) → ℝ}
    (hK : IntegrableOn K (openBox 0 T) volume) (h : Lp ℝ 1 (volume.restrict (openBox 0 T))) :
    (boxConvOpL1 hK h : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (openBox 0 T)]
      boxConv 0 K (h : (Fin n → ℝ) → ℝ) :=
  (memLp_one_iff_integrable.mpr (integrableOn_boxConv_zero hK (L1.integrable_coeFn h))).coeFn_toLp

private lemma semigroup_conv_core {n : ℕ} (hn : 1 ≤ n)
    {T : Fin n → ℝ} (_hT : ∀ j, (0 : Fin n → ℝ) j < T j)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u₁ : E) (I_op : ∀ α : Fin n → ℝ, (∀ j, 0 ≤ α j) → (E →L[ℝ] E))
    (ker : E → (Fin n → ℝ) → ℝ)
    (kerL1 : E →L[ℝ] Lp ℝ 1 (volume.restrict (openBox 0 T)))
    (hker_ae : ∀ f : E, (kerL1 f : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (openBox 0 T)] ker f)
    (hker_inj : ∀ f g : E, ker f =ᵐ[volume.restrict (openBox 0 T)] ker g → f = g)
    (hI_zero : I_op 0 (fun _ ↦ le_rfl) = ContinuousLinearMap.id ℝ E)
    (hI_comp : ∀ {α β : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ β j),
      (I_op α hα).comp (I_op β hβ) = I_op (α + β) fun j ↦ add_nonneg (hα j) (hβ j))
    (hI_inj : ∀ {α : Fin n → ℝ} (hα : ∀ j, 0 < α j),
      Function.Injective (I_op α fun j ↦ (hα j).le))
    (hI_one_ker : ∀ {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j),
      ker (I_op α hα u₁) =ᵐ[volume.restrict (openBox 0 T)] multidimRLKernel (onesVec n + α))
    (hI_conv : ∀ {α : Fin n → ℝ} (hα : ∀ j, 0 < α j) (f : E),
      ker (I_op α (fun j ↦ (hα j).le) f) =ᵐ[volume.restrict (openBox 0 T)]
        boxConv 0 (multidimRLKernel α) (ker f))
    (mon : (Fin n → ℕ) → E)
    (hmon_rep : ∀ m : Fin n → ℕ, mon m = I_op (fun i ↦ (m i : ℝ)) (fun _ ↦ Nat.cast_nonneg _) u₁)
    (hmon_ker : ∀ m : Fin n → ℕ,
      ker (mon m) =ᵐ[volume.restrict (openBox 0 T)] multidimRLKernel (fun i ↦ (m i : ℝ) + 1))
    (hmon_dense : (Submodule.span ℝ (Set.range mon)).topologicalClosure = ⊤)
    (J : (Fin n → ℝ) → (E →L[ℝ] E))
    (h_basis : ∀ i : Fin n, J (stdBasisVec i) = I_op (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β)) :
    (∀ {α : Fin n → ℝ} (hα : α ∈ posOrthant n),
      J α u₁ = I_op α (fun i ↦ (mem_posOrthant_iff.mp hα i).le) u₁ →
      J α = I_op α (fun i ↦ (mem_posOrthant_iff.mp hα i).le)) ∧
    (∀ (D : ℕ) (m : Fin n → ℕ), 2 ≤ D → (∀ i, 0 < m i) →
      let β : Fin n → ℝ := fun i ↦ (m i : ℝ) / (D : ℝ)
      boxConvPow0 (ker (J β u₁)) D =ᵐ[volume.restrict (openBox 0 T)]
        multidimRLKernel ((D : ℝ) • (onesVec n + β)) ∧
      ((ker (J β u₁) =ᵐ[volume.restrict (openBox 0 T)] multidimRLKernel (onesVec n + β) ∨
        ker (J β u₁) =ᵐ[volume.restrict (openBox 0 T)] -multidimRLKernel (onesVec n + β)) →
        J (β + β) = I_op (β + β) (fun _ ↦ by simp only [Pi.add_apply, β]; positivity))) := by
  let μ := volume.restrict (openBox 0 T)
  have hker_int : ∀ f : E, IntegrableOn (ker f) (openBox 0 T) volume := fun f ↦
    (L1.integrable_coeFn (kerL1 f)).congr (hker_ae f)
  have hI_congr : ∀ {α β : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ β j),
      α = β → I_op α hα = I_op β hβ := fun _ _ h ↦ by subst h; rfl
  have hJ_nat := clm_eq_on_nat_of_basis hn I_op hI_zero hI_comp
    (hI_inj (onesVec_pos n)) J h_basis h_add
  have hJ_conv : ∀ {α : Fin n → ℝ}, α ∈ nonnegOrthant n → ∀ f : E,
      ker (I_op (onesVec n) (onesVec_nonneg n) (J α f)) =ᵐ[μ]
        boxConv 0 (ker (J α u₁)) (ker f) := by
    intro α hα f
    let T_lhs : E →L[ℝ] Lp ℝ 1 μ :=
      kerL1.comp ((I_op (onesVec n) (onesVec_nonneg n)).comp (J α))
    let T_rhs : E →L[ℝ] Lp ℝ 1 μ := (boxConvOpL1 (hker_int (J α u₁))).comp kerL1
    have hT_eq : T_lhs = T_rhs := by
      have hmon_eq : ∀ m : Fin n → ℕ, T_lhs (mon m) = T_rhs (mon m) := fun m ↦ by
        have hm_mem : (fun i : Fin n ↦ (m i : ℝ)) ∈ nonnegOrthant n :=
          mem_nonnegOrthant_iff.mpr fun _ ↦ Nat.cast_nonneg _
        have hcomm : J α (mon m) =
            I_op (fun i ↦ (m i : ℝ)) (fun _ ↦ Nat.cast_nonneg _) (J α u₁) := by
          rw [hmon_rep m, ← hJ_nat m, ← ContinuousLinearMap.comp_apply,
            ← ContinuousLinearMap.comp_apply, ← h_add α hα _ hm_mem, ← h_add _ hm_mem α hα,
            add_comm]
        have hcomp1 : (I_op (onesVec n) (onesVec_nonneg n)).comp
            (I_op (fun i ↦ (m i : ℝ)) (fun _ ↦ Nat.cast_nonneg _)) =
            I_op (fun i ↦ (m i : ℝ) + 1) (fun _ ↦ by positivity) := by
          rw [hI_comp]; exact hI_congr _ _ (funext fun i ↦ by simp [onesVec_apply, add_comm])
        rw [Lp.ext_iff]
        filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T),
          hker_ae ((I_op (onesVec n) (onesVec_nonneg n)) (J α (mon m))),
          boxConvOpL1_ae (hker_int (J α u₁)) (kerL1 (mon m)),
          hI_conv (α := fun i ↦ (m i : ℝ) + 1) (fun _ ↦ by positivity) (J α u₁)]
          with t ht hl hr hI_t
        have hl' : (T_lhs (mon m) : (Fin n → ℝ) → ℝ) t =
            boxConv 0 (multidimRLKernel (fun i ↦ (m i : ℝ) + 1)) (ker (J α u₁)) t := by
          dsimp only [T_lhs, ContinuousLinearMap.comp_apply]
          rw [hl, hcomm, ← ContinuousLinearMap.comp_apply, hcomp1, hI_t]
        dsimp only [T_rhs, ContinuousLinearMap.comp_apply]
        rw [hl', hr, boxConv_zero_comm _ (ker (J α u₁)) t]
        exact boxConv_zero_congr_ae_openBox EventuallyEq.rfl
          ((hker_ae (mon m)).trans (hmon_ker m)).symm ht
      have h_on_span : Set.EqOn T_lhs T_rhs (Submodule.span ℝ (Set.range mon)) := by
        intro x hx; induction hx using Submodule.span_induction with
        | mem _ h => rcases h with ⟨m, rfl⟩; exact hmon_eq m
        | zero => simp
        | add u v _ _ ihu ihv => simp [map_add, ihu, ihv]
        | smul c u _ ihu => simp [map_smul, ihu]
      refine ContinuousLinearMap.ext fun g ↦
        h_on_span.closure T_lhs.continuous T_rhs.continuous ?_
      have hg : g ∈ (Submodule.span ℝ (Set.range mon)).topologicalClosure := by
        rw [hmon_dense]; exact Submodule.mem_top
      exact hg
    filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T),
      hker_ae ((I_op (onesVec n) (onesVec_nonneg n)) (J α f)),
      Lp.ext_iff.mp (congrArg (fun L : E →L[ℝ] Lp ℝ 1 μ ↦ L f) hT_eq),
      boxConvOpL1_ae (hker_int (J α u₁)) (kerL1 f)] with t ht h1 h0 h2
    dsimp only [T_lhs, T_rhs, ContinuousLinearMap.comp_apply] at h0
    rw [← h1, h0, h2]; exact boxConv_zero_congr_ae_openBox EventuallyEq.rfl (hker_ae f) ht
  have hop_of_one : ∀ {α : Fin n → ℝ} (hα : α ∈ posOrthant n),
      J α u₁ = I_op α (fun i ↦ (mem_posOrthant_iff.mp hα i).le) u₁ →
      J α = I_op α (fun i ↦ (mem_posOrthant_iff.mp hα i).le) := by
    intro α hα h1_eq
    have hα_pos : ∀ i, 0 < α i := mem_posOrthant_iff.mp hα
    refine ContinuousLinearMap.ext fun f ↦ hI_inj (onesVec_pos n) (hker_inj _ _ ?_)
    have hass := boxConv_zero_assoc_ae
      (integrableOn_multidimRLKernel (onesVec_pos n)) (integrableOn_multidimRLKernel hα_pos)
      (hker_int f)
    have hI_iter := hI_conv (onesVec_pos n) (I_op α (fun i ↦ (hα_pos i).le) f)
    have hker_one_α : boxConv 0 (multidimRLKernel (onesVec n)) (multidimRLKernel α)
        =ᵐ[μ] multidimRLKernel (onesVec n + α) := by
      filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T)] with w hw
      exact boxConv_zero_multidimRLKernel (onesVec_pos n) hα_pos
        fun i ↦ (mem_openBox_iff.mp hw i).1
    filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T),
      hJ_conv (mem_nonnegOrthant_iff.mpr fun i ↦ (hα_pos i).le) f,
      hI_iter, hass] with t ht hJ_t hI1 hass_t
    rw [hJ_t, h1_eq, hI1, boxConv_zero_congr_ae_openBox EventuallyEq.rfl (hI_conv hα_pos f) ht,
      ← hass_t, boxConv_zero_congr_ae_openBox hker_one_α EventuallyEq.rfl ht,
      boxConv_zero_congr_ae_openBox (hI_one_ker (fun i ↦ (hα_pos i).le)) EventuallyEq.rfl ht]
  refine ⟨hop_of_one, fun D m hD2 hm ↦ ?_⟩
  let β : Fin n → ℝ := fun i ↦ (m i : ℝ) / (D : ℝ)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ_pos : ∀ i, 0 < β i := fun i ↦ div_pos (Nat.cast_pos.mpr (hm i)) hD_pos
  have hβ_mem : β ∈ nonnegOrthant n := mem_nonnegOrthant_iff.mpr fun i ↦ (hβ_pos i).le
  have hDβ_eq : (D : ℝ) • β = fun i ↦ (m i : ℝ) := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, β]; field_simp [hD_pos.ne']
  have hJ_pow : ∀ {k : ℕ}, 2 ≤ k →
      boxConv 0 (multidimRLKernel (((k - 1 : ℕ) : ℝ) • onesVec n)) (ker (J ((k : ℝ) • β) u₁))
        =ᵐ[μ] boxConvPow0 (ker (J β u₁)) k := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk with h2 | hk2
      · obtain rfl : k = 1 := by omega
        have hadd2 : ((2 : ℕ) : ℝ) • β = β + β := by
          ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; norm_num; ring
        rw [hadd2, show (((2 - 1 : ℕ) : ℝ) • onesVec n) = onesVec n by simp,
          h_add β hβ_mem β hβ_mem, ContinuousLinearMap.comp_apply]
        filter_upwards [hI_conv (onesVec_pos n) (J β (J β u₁)),
          hJ_conv hβ_mem (J β u₁)] with _ h1 h2
        rw [boxConvPow0_succ _ (by omega : 1 ≤ 1), boxConvPow0_one]
        exact h1.symm.trans h2
      · have hadd_smul : ((k + 1 : ℕ) : ℝ) • β = β + ((k : ℝ) • β) := by
          ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; push_cast; ring
        have hkβ_mem : (k : ℝ) • β ∈ nonnegOrthant n :=
          mem_nonnegOrthant_iff.mpr fun i ↦ mul_nonneg (Nat.cast_nonneg _) (hβ_pos i).le
        have hγ_pos : ∀ i, 0 < (((k - 1 : ℕ) : ℝ) • onesVec n) i := fun i ↦ by
          simp only [Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one]
          exact Nat.cast_pos.mpr (by omega)
        have hγ_add : (((k + 1 - 1 : ℕ) : ℝ) • onesVec n) =
            (((k - 1 : ℕ) : ℝ) • onesVec n) + onesVec n := by
          ext i; simp only [Pi.smul_apply, Pi.add_apply, onesVec_apply, smul_eq_mul, mul_one]
          rw [show (k + 1 - 1 : ℕ) = (k - 1) + 1 by omega, Nat.cast_add, Nat.cast_one]
        rw [hadd_smul, h_add β hβ_mem _ hkβ_mem, ContinuousLinearMap.comp_apply,
          hγ_add, boxConvPow0_succ _ (by omega : 1 ≤ k)]
        have hker_split : boxConv 0 (multidimRLKernel (((k - 1 : ℕ) : ℝ) • onesVec n))
            (multidimRLKernel (onesVec n)) =ᵐ[μ]
            multidimRLKernel ((((k - 1 : ℕ) : ℝ) • onesVec n) + onesVec n) := by
          filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T)] with w hw
          exact boxConv_zero_multidimRLKernel hγ_pos (onesVec_pos n)
            fun i ↦ (mem_openBox_iff.mp hw i).1
        have h12 : boxConv 0 (multidimRLKernel (onesVec n)) (ker (J β (J ((k : ℝ) • β) u₁)))
            =ᵐ[μ] boxConv 0 (ker (J β u₁)) (ker (J ((k : ℝ) • β) u₁)) :=
          (hI_conv (onesVec_pos n) (J β (J ((k : ℝ) • β) u₁))).symm.trans
            (hJ_conv hβ_mem (J ((k : ℝ) • β) u₁))
        have hcomm_MA :
            boxConv 0 (multidimRLKernel (((k - 1 : ℕ) : ℝ) • onesVec n)) (ker (J β u₁)) =
              boxConv 0 (ker (J β u₁)) (multidimRLKernel (((k - 1 : ℕ) : ℝ) • onesVec n)) :=
          funext fun w ↦ boxConv_zero_comm _ _ w
        filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T),
          boxConv_zero_assoc_ae (integrableOn_multidimRLKernel hγ_pos)
            (integrableOn_multidimRLKernel (onesVec_pos n)) (hker_int (J β (J ((k : ℝ) • β) u₁))),
          boxConv_zero_assoc_ae (integrableOn_multidimRLKernel hγ_pos)
            (hker_int (J β u₁)) (hker_int (J ((k : ℝ) • β) u₁)),
          boxConv_zero_assoc_ae (hker_int (J β u₁))
            (integrableOn_multidimRLKernel hγ_pos) (hker_int (J ((k : ℝ) • β) u₁))]
          with t ht ha1 ha2 ha3
        rw [← boxConv_zero_congr_ae_openBox hker_split EventuallyEq.rfl ht, ha1,
          boxConv_zero_congr_ae_openBox EventuallyEq.rfl h12 ht, ← ha2, hcomm_MA, ha3,
          boxConv_zero_congr_ae_openBox EventuallyEq.rfl (ih (by omega)) ht]
  refine ⟨?_, ?_⟩
  · have hD1_pos : ∀ i, 0 < (((D - 1 : ℕ) : ℝ) • onesVec n) i := fun i ↦ by
      simp only [Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one]
      exact Nat.cast_pos.mpr (by omega)
    have h1m_pos : ∀ i, 0 < (onesVec n + fun j ↦ (m j : ℝ)) i := fun i ↦ by
      simp only [Pi.add_apply, onesVec_apply]; positivity
    have hsum_ord : (((D - 1 : ℕ) : ℝ) • onesVec n) + (onesVec n + fun j ↦ (m j : ℝ)) =
        (D : ℝ) • (onesVec n + β) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one, β]
      rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]; field_simp [hD_pos.ne']; ring
    have hker_D : ker (J ((D : ℝ) • β) u₁) =ᵐ[μ]
        multidimRLKernel (onesVec n + fun j ↦ (m j : ℝ)) := by
      rw [hDβ_eq, hJ_nat m]; exact hI_one_ker (fun _ ↦ Nat.cast_nonneg _)
    filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T), hJ_pow hD2] with t ht hpow_t
    rw [← hpow_t, boxConv_zero_congr_ae_openBox EventuallyEq.rfl hker_D ht,
      boxConv_zero_multidimRLKernel hD1_pos h1m_pos (fun i ↦ (mem_openBox_iff.mp ht i).1),
      hsum_ord]
  · intro h_pm
    have h2β_pos : β + β ∈ posOrthant n :=
      mem_posOrthant_iff.mpr fun i ↦ add_pos (hβ_pos i) (hβ_pos i)
    have h2β_nn : ∀ i, 0 ≤ (β + β) i := fun i ↦ (mem_posOrthant_iff.mp h2β_pos i).le
    have hβ1_pos : ∀ i, 0 < (onesVec n + β) i := fun i ↦ by
      simp only [Pi.add_apply, onesVec_apply]; linarith [hβ_pos i]
    have hord2 : (onesVec n + β) + (onesVec n + β) = onesVec n + (onesVec n + (β + β)) := by
      ext i; simp only [Pi.add_apply]; ring
    have hsq_eq : J (β + β) u₁ = I_op (β + β) h2β_nn u₁ := by
      apply hI_inj (onesVec_pos n); apply hker_inj
      have hI2 : ker (I_op (onesVec n) (onesVec_nonneg n) (I_op (β + β) h2β_nn u₁)) =ᵐ[μ]
          multidimRLKernel (onesVec n + (onesVec n + (β + β))) := by
        rw [← ContinuousLinearMap.comp_apply, hI_comp]
        exact hI_one_ker fun j ↦ add_nonneg (onesVec_nonneg n j) (h2β_nn j)
      have hJ2 : ker (I_op (onesVec n) (onesVec_nonneg n) (J (β + β) u₁)) =ᵐ[μ]
          boxConv 0 (ker (J β u₁)) (ker (J β u₁)) := by
        rw [h_add β hβ_mem β hβ_mem, ContinuousLinearMap.comp_apply]
        exact hJ_conv hβ_mem (J β u₁)
      filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T), hJ2, hI2] with t ht hJ2_t hI2_t
      rw [hJ2_t, hI2_t, ← hord2,
        ← boxConv_zero_multidimRLKernel hβ1_pos hβ1_pos (fun i ↦ (mem_openBox_iff.mp ht i).1)]
      rcases h_pm with h_pos | h_neg
      · exact boxConv_zero_congr_ae_openBox h_pos h_pos ht
      · rw [boxConv_zero_congr_ae_openBox h_neg h_neg ht, boxConv_apply, boxConv_apply]
        simp only [Pi.neg_apply, neg_mul_neg]; rfl
    exact hop_of_one h2β_pos hsq_eq

private lemma semigroup_eq_on_dyadic {n : ℕ} (hn : 1 ≤ n)
    {T : Fin n → ℝ} (hT : ∀ j, (0 : Fin n → ℝ) j < T j)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u₁ : E) (I_op : ∀ α : Fin n → ℝ, (∀ j, 0 ≤ α j) → (E →L[ℝ] E))
    (ker : E → (Fin n → ℝ) → ℝ)
    (kerL1 : E →L[ℝ] Lp ℝ 1 (volume.restrict (openBox 0 T)))
    (hker_ae : ∀ f : E, (kerL1 f : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (openBox 0 T)] ker f)
    (hker_inj : ∀ f g : E, ker f =ᵐ[volume.restrict (openBox 0 T)] ker g → f = g)
    (hI_zero : I_op 0 (fun _ ↦ le_rfl) = ContinuousLinearMap.id ℝ E)
    (hI_comp : ∀ {α β : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ β j),
      (I_op α hα).comp (I_op β hβ) = I_op (α + β) fun j ↦ add_nonneg (hα j) (hβ j))
    (hI_inj : ∀ {α : Fin n → ℝ} (hα : ∀ j, 0 < α j),
      Function.Injective (I_op α fun j ↦ (hα j).le))
    (hI_one_ker : ∀ {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j),
      ker (I_op α hα u₁) =ᵐ[volume.restrict (openBox 0 T)] multidimRLKernel (onesVec n + α))
    (hI_conv : ∀ {α : Fin n → ℝ} (hα : ∀ j, 0 < α j) (f : E),
      ker (I_op α (fun j ↦ (hα j).le) f) =ᵐ[volume.restrict (openBox 0 T)]
        boxConv 0 (multidimRLKernel α) (ker f))
    (mon : (Fin n → ℕ) → E)
    (hmon_rep : ∀ m : Fin n → ℕ, mon m = I_op (fun i ↦ (m i : ℝ)) (fun _ ↦ Nat.cast_nonneg _) u₁)
    (hmon_ker : ∀ m : Fin n → ℕ,
      ker (mon m) =ᵐ[volume.restrict (openBox 0 T)] multidimRLKernel (fun i ↦ (m i : ℝ) + 1))
    (hmon_dense : (Submodule.span ℝ (Set.range mon)).topologicalClosure = ⊤)
    (J : (Fin n → ℝ) → (E →L[ℝ] E))
    (h_basis : ∀ i : Fin n, J (stdBasisVec i) = I_op (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (K : ℕ) (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    J (fun i ↦ (m i : ℝ) / (2 : ℝ) ^ K) =
      I_op (fun i ↦ (m i : ℝ) / (2 : ℝ) ^ K) (fun _ ↦ by positivity) := by
  have hcore := semigroup_conv_core hn hT u₁ I_op ker kerL1 hker_ae hker_inj hI_zero hI_comp
    hI_inj hI_one_ker hI_conv mon hmon_rep hmon_ker hmon_dense J h_basis h_add
  have hD2 : 2 ≤ 2 ^ (K + 1) :=
    (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨hpow, hsq⟩ := hcore.2 (2 ^ (K + 1)) m hD2 hm
  let β : Fin n → ℝ := fun i ↦ (m i : ℝ) / ((2 ^ (K + 1) : ℕ) : ℝ)
  have hβ₁_pos : ∀ i, 0 < (onesVec n + β) i := fun i ↦ by
    simp only [Pi.add_apply, onesVec_apply, β]
    have : 0 < (m i : ℝ) / ((2 ^ (K + 1) : ℕ) : ℝ) :=
      div_pos (Nat.cast_pos.mpr (hm i)) (by positivity)
    linarith
  have hker_int : IntegrableOn (ker (J β u₁)) (openBox 0 T) volume :=
    (L1.integrable_coeFn (kerL1 (J β u₁))).congr (hker_ae (J β u₁))
  have h_pm := ae_eq_of_boxConv_pow_eq_rlKernel_two_pow hn hT (K + 1) hβ₁_pos hker_int hpow
  have hq_eq : β + β = fun i ↦ (m i : ℝ) / (2 : ℝ) ^ K := by
    ext i; simp only [Pi.add_apply, β]; push_cast; rw [pow_succ]; field_simp; ring
  have heq := hsq h_pm
  have hI_congr : ∀ {α₁ α₂ : Fin n → ℝ} (h₁ : ∀ j, 0 ≤ α₁ j) (h₂ : ∀ j, 0 ≤ α₂ j),
      α₁ = α₂ → I_op α₁ h₁ = I_op α₂ h₂ := fun _ _ h ↦ by subst h; rfl
  exact (congrArg J hq_eq.symm).trans (heq.trans (hI_congr _ _ hq_eq))

private lemma semigroup_eq_of_basis_and_single_point {n : ℕ} (hn : 1 ≤ n)
    {T : Fin n → ℝ} (hT : ∀ j, (0 : Fin n → ℝ) j < T j)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u₁ : E) (I_op : ∀ α : Fin n → ℝ, (∀ j, 0 ≤ α j) → (E →L[ℝ] E))
    (ker : E → (Fin n → ℝ) → ℝ)
    (kerL1 : E →L[ℝ] Lp ℝ 1 (volume.restrict (openBox 0 T)))
    (hker_ae : ∀ f : E, (kerL1 f : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (openBox 0 T)] ker f)
    (hker_inj : ∀ f g : E, ker f =ᵐ[volume.restrict (openBox 0 T)] ker g → f = g)
    (hI_zero : I_op 0 (fun _ ↦ le_rfl) = ContinuousLinearMap.id ℝ E)
    (hI_comp : ∀ {α β : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ β j),
      (I_op α hα).comp (I_op β hβ) = I_op (α + β) fun j ↦ add_nonneg (hα j) (hβ j))
    (hI_inj : ∀ {α : Fin n → ℝ} (hα : ∀ j, 0 < α j),
      Function.Injective (I_op α fun j ↦ (hα j).le))
    (hI_cont : ContinuousOn
      (fun γ : Fin n → ℝ ↦ I_op (fun j ↦ max (γ j) 0) (fun _ ↦ le_max_right _ _)) (posOrthant n))
    (hI_one_ker : ∀ {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j),
      ker (I_op α hα u₁) =ᵐ[volume.restrict (openBox 0 T)] multidimRLKernel (onesVec n + α))
    (hI_conv : ∀ {α : Fin n → ℝ} (hα : ∀ j, 0 < α j) (f : E),
      ker (I_op α (fun j ↦ (hα j).le) f) =ᵐ[volume.restrict (openBox 0 T)]
        boxConv 0 (multidimRLKernel α) (ker f))
    (mon : (Fin n → ℕ) → E)
    (hmon_rep : ∀ m : Fin n → ℕ, mon m = I_op (fun i ↦ (m i : ℝ)) (fun _ ↦ Nat.cast_nonneg _) u₁)
    (hmon_ker : ∀ m : Fin n → ℕ,
      ker (mon m) =ᵐ[volume.restrict (openBox 0 T)] multidimRLKernel (fun i ↦ (m i : ℝ) + 1))
    (hmon_dense : (Submodule.span ℝ (Set.range mon)).topologicalClosure = ⊤)
    (J : (Fin n → ℝ) → (E →L[ℝ] E))
    (h_basis : ∀ i : Fin n, J (stdBasisVec i) = I_op (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (h_cont : ∃ α₀ ∈ posOrthant n, ContinuousAt (fun γ : Fin n → ℝ ↦ J γ u₁) α₀) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n), J α = I_op α (mem_nonnegOrthant_iff.mp hα) := by
  have hI_congr : ∀ {α β : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ β j),
      α = β → I_op α hα = I_op β hβ := fun _ _ h ↦ by subst h; rfl
  obtain ⟨hop_of_one, _⟩ := semigroup_conv_core hn hT u₁ I_op ker kerL1 hker_ae hker_inj hI_zero
    hI_comp hI_inj hI_one_ker hI_conv mon hmon_rep hmon_ker hmon_dense J h_basis h_add
  have hJ_dyadic := semigroup_eq_on_dyadic hn hT u₁ I_op ker kerL1 hker_ae hker_inj hI_zero hI_comp
    hI_inj hI_one_ker hI_conv mon hmon_rep hmon_ker hmon_dense J h_basis h_add
  obtain ⟨α₀, hα₀_pos, hα₀_cont⟩ := h_cont
  have hα₀_nn : ∀ i, 0 ≤ α₀ i := fun i ↦ (mem_posOrthant_iff.mp hα₀_pos i).le
  have hI_cont₀ : ContinuousAt
      (fun γ : Fin n → ℝ ↦ I_op (fun j ↦ max (γ j) 0) (fun _ ↦ le_max_right _ _) u₁) α₀ :=
    (hI_cont.continuousAt ((isOpen_posOrthant n).mem_nhds hα₀_pos)).clm_apply continuousAt_const
  have hJα₀_one : J α₀ u₁ = I_op α₀ hα₀_nn u₁ := by
    obtain ⟨K₀, q, hq_pos, _, hq_tend⟩ := exists_dyadic_seq_lt_tendsto hα₀_pos
    have hlhs : Tendsto
        (fun k ↦ I_op (fun j ↦ max ((q k j : ℝ) / (2 : ℝ) ^ (k + K₀)) 0)
          (fun _ ↦ le_max_right _ _) u₁)
        atTop (𝓝 (J α₀ u₁)) :=
      (hα₀_cont.tendsto.comp hq_tend).congr fun k ↦ by
        dsimp only [Function.comp_apply]
        rw [hJ_dyadic (k + K₀) (q k) (hq_pos k)]
        exact congrArg (fun L : E →L[ℝ] E ↦ L u₁)
          (hI_congr _ _ (funext fun j ↦ (max_eq_left (by positivity)).symm))
    exact (tendsto_nhds_unique hlhs (hI_cont₀.tendsto.comp hq_tend)).trans
      (congrArg (fun L : E →L[ℝ] E ↦ L u₁)
        (hI_congr _ _ (funext fun j ↦ max_eq_left (hα₀_nn j))))
  have hJα₀_op : J α₀ = I_op α₀ hα₀_nn := hop_of_one hα₀_pos hJα₀_one
  have hJ_pos : ∀ (α : Fin n → ℝ) (hα : α ∈ posOrthant n),
      J α = I_op α (fun i ↦ (mem_posOrthant_iff.mp hα i).le) := by
    intro α hα
    have hα_nn : ∀ i, 0 ≤ α i := fun i ↦ (mem_posOrthant_iff.mp hα i).le
    obtain ⟨K₀, r, hr_pos, hr_lt, hr_tend⟩ := exists_dyadic_seq_lt_tendsto hα
    let δ : ℕ → Fin n → ℝ := fun k i ↦ α₀ i + (α i - (r k i : ℝ) / (2 : ℝ) ^ (k + K₀))
    have hδ_nn : ∀ k i, 0 ≤ δ k i := fun k i ↦ by
      dsimp [δ]; linarith [mem_posOrthant_iff.mp hα₀_pos i, hr_lt k i]
    have hδ_tend : Tendsto δ atTop (𝓝 α₀) := tendsto_pi_nhds.mpr fun i ↦ by
      have hi := (continuous_apply i).continuousAt.tendsto.comp hr_tend
      simpa [δ] using (tendsto_const_nhds (x := α₀ i)).add ((tendsto_const_nhds (x := α i)).sub hi)
    have h_const : ∀ k : ℕ, J α₀ (J α u₁) =
        I_op (fun j ↦ max ((r k j : ℝ) / (2 : ℝ) ^ (k + K₀)) 0)
          (fun _ ↦ le_max_right _ _) (J (δ k) u₁) := fun k ↦ by
      have hsum : α₀ + α = (fun i ↦ (r k i : ℝ) / (2 : ℝ) ^ (k + K₀)) + δ k := by
        ext i; simp only [Pi.add_apply, δ]; ring
      rw [← ContinuousLinearMap.comp_apply,
        ← h_add α₀ (mem_nonnegOrthant_iff.mpr hα₀_nn) α (mem_nonnegOrthant_iff.mpr hα_nn), hsum,
        h_add _ (mem_nonnegOrthant_iff.mpr fun _ ↦ by positivity)
          (δ k) (mem_nonnegOrthant_iff.mpr (hδ_nn k)),
        ContinuousLinearMap.comp_apply, hJ_dyadic (k + K₀) (r k) (hr_pos k)]
      exact congrArg (fun L : E →L[ℝ] E ↦ L (J (δ k) u₁))
        (hI_congr _ _ (funext fun j ↦ (max_eq_left (by positivity)).symm))
    have hI_tend : Tendsto
        (fun k ↦ I_op (fun j ↦ max ((r k j : ℝ) / (2 : ℝ) ^ (k + K₀)) 0)
          (fun _ ↦ le_max_right _ _))
        atTop (𝓝 (I_op (fun j ↦ max (α j) 0) (fun _ ↦ le_max_right _ _))) :=
      (hI_cont.continuousAt ((isOpen_posOrthant n).mem_nhds hα)).tendsto.comp hr_tend
    have h_apply_tend :=
      ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.tendsto _).comp
        (hI_tend.prodMk_nhds (hα₀_cont.tendsto.comp hδ_tend))
    have h_eq_lim := tendsto_nhds_unique ((tendsto_const_nhds (x := J α₀ (J α u₁))).congr h_const)
      h_apply_tend
    have h_eq : I_op α₀ hα₀_nn (J α u₁) = I_op α₀ hα₀_nn (I_op α hα_nn u₁) := by
      calc I_op α₀ hα₀_nn (J α u₁)
          = J α₀ (J α u₁) := by rw [hJα₀_op]
        _ = I_op (fun j ↦ max (α j) 0) (fun _ ↦ le_max_right _ _) (J α₀ u₁) := h_eq_lim
        _ = I_op α hα_nn (I_op α₀ hα₀_nn u₁) := by
            rw [hI_congr _ hα_nn (funext fun j ↦ max_eq_left (hα_nn j)), hJα₀_op]
        _ = ((I_op α hα_nn).comp (I_op α₀ hα₀_nn)) u₁ := rfl
        _ = I_op (α + α₀) (fun j ↦ add_nonneg (hα_nn j) (hα₀_nn j)) u₁ := by rw [hI_comp]
        _ = I_op (α₀ + α) (fun j ↦ add_nonneg (hα₀_nn j) (hα_nn j)) u₁ :=
            congrArg (fun L : E →L[ℝ] E ↦ L u₁) (hI_congr _ _ (add_comm α α₀))
        _ = ((I_op α₀ hα₀_nn).comp (I_op α hα_nn)) u₁ := by rw [hI_comp]
        _ = I_op α₀ hα₀_nn (I_op α hα_nn u₁) := rfl
    exact hop_of_one hα (hI_inj (mem_posOrthant_iff.mp hα₀_pos) h_eq)
  intro α hα
  have h1α_pos : onesVec n + α ∈ posOrthant n := mem_posOrthant_iff.mpr fun j ↦ by
    simp only [Pi.add_apply, onesVec_apply]; linarith [mem_nonnegOrthant_iff.mp hα j]
  have hcomp : (I_op (onesVec n) (onesVec_nonneg n)).comp (J α) =
      (I_op (onesVec n) (onesVec_nonneg n)).comp (I_op α (mem_nonnegOrthant_iff.mp hα)) :=
    calc (I_op (onesVec n) (onesVec_nonneg n)).comp (J α)
        = (J (onesVec n)).comp (J α) := by rw [hJ_pos (onesVec n) (onesVec_mem_posOrthant n)]
      _ = J (onesVec n + α) :=
          (h_add _ (mem_nonnegOrthant_iff.mpr (onesVec_nonneg n)) α hα).symm
      _ = I_op (onesVec n + α) (fun j ↦ (mem_posOrthant_iff.mp h1α_pos j).le) :=
          hJ_pos (onesVec n + α) h1α_pos
      _ = (I_op (onesVec n) (onesVec_nonneg n)).comp (I_op α (mem_nonnegOrthant_iff.mp hα)) :=
          (hI_comp (onesVec_nonneg n) (mem_nonnegOrthant_iff.mp hα)).symm
  refine ContinuousLinearMap.ext fun f ↦ hI_inj (onesVec_pos n) ?_
  simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : E →L[ℝ] E ↦ L f) hcomp

private lemma semigroup_eq_of_basis_and_weak_hausdorff {n : ℕ} (hn : 1 ≤ n)
    {T : Fin n → ℝ} (hT : ∀ j, (0 : Fin n → ℝ) j < T j)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u₁ : E) (I_op : ∀ α : Fin n → ℝ, (∀ j, 0 ≤ α j) → (E →L[ℝ] E))
    (ker : E → (Fin n → ℝ) → ℝ)
    (kerL1 : E →L[ℝ] Lp ℝ 1 (volume.restrict (openBox 0 T)))
    (hker_ae : ∀ f : E, (kerL1 f : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (openBox 0 T)] ker f)
    (hker_inj : ∀ f g : E, ker f =ᵐ[volume.restrict (openBox 0 T)] ker g → f = g)
    (hI_zero : I_op 0 (fun _ ↦ le_rfl) = ContinuousLinearMap.id ℝ E)
    (hI_comp : ∀ {α β : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ β j),
      (I_op α hα).comp (I_op β hβ) = I_op (α + β) fun j ↦ add_nonneg (hα j) (hβ j))
    (hI_inj : ∀ {α : Fin n → ℝ} (hα : ∀ j, 0 < α j),
      Function.Injective (I_op α fun j ↦ (hα j).le))
    (hI_cont : ContinuousOn
      (fun γ : Fin n → ℝ ↦ I_op (fun j ↦ max (γ j) 0) (fun _ ↦ le_max_right _ _)) (posOrthant n))
    (hI_one_ker : ∀ {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j),
      ker (I_op α hα u₁) =ᵐ[volume.restrict (openBox 0 T)] multidimRLKernel (onesVec n + α))
    (hI_conv : ∀ {α : Fin n → ℝ} (hα : ∀ j, 0 < α j) (f : E),
      ker (I_op α (fun j ↦ (hα j).le) f) =ᵐ[volume.restrict (openBox 0 T)]
        boxConv 0 (multidimRLKernel α) (ker f))
    (mon : (Fin n → ℕ) → E)
    (hmon_rep : ∀ m : Fin n → ℕ, mon m = I_op (fun i ↦ (m i : ℝ)) (fun _ ↦ Nat.cast_nonneg _) u₁)
    (hmon_ker : ∀ m : Fin n → ℕ,
      ker (mon m) =ᵐ[volume.restrict (openBox 0 T)] multidimRLKernel (fun i ↦ (m i : ℝ) + 1))
    (hmon_dense : (Submodule.span ℝ (Set.range mon)).topologicalClosure = ⊤)
    (J : (Fin n → ℝ) → (E →L[ℝ] E))
    (h_basis : ∀ i : Fin n, J (stdBasisVec i) = I_op (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    {τ : TopologicalSpace (E →L[ℝ] E)}
    (hτ_le : ContinuousLinearMap.topologicalSpace ≤ τ)
    (hτ_t2 : @T2Space (E →L[ℝ] E) τ)
    (h_cont : @ContinuousOn (Fin n → ℝ) (E →L[ℝ] E) _ τ J (posOrthant n)) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n), J α = I_op α (mem_nonnegOrthant_iff.mp hα) := by
  have hI_congr : ∀ {α β : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ β j),
      α = β → I_op α hα = I_op β hβ := fun _ _ h ↦ by subst h; rfl
  have hJ_dyadic := semigroup_eq_on_dyadic hn hT u₁ I_op ker kerL1 hker_ae hker_inj hI_zero hI_comp
    hI_inj hI_one_ker hI_conv mon hmon_rep hmon_ker hmon_dense J h_basis h_add
  have hJ_pos : ∀ (α : Fin n → ℝ) (hα : α ∈ posOrthant n),
      J α = I_op α (fun i ↦ (mem_posOrthant_iff.mp hα i).le) := by
    intro α hα
    have hα_nn : ∀ i, 0 ≤ α i := fun i ↦ (mem_posOrthant_iff.mp hα i).le
    obtain ⟨K₀, q, hq_pos, _, hq_tend⟩ := exists_dyadic_seq_lt_tendsto hα
    have hJ_contAt : @ContinuousAt (Fin n → ℝ) (E →L[ℝ] E) _ τ J α :=
      @ContinuousOn.continuousAt _ _ _ τ J (posOrthant n) α h_cont
        ((isOpen_posOrthant n).mem_nhds hα)
    have hJ_tend : Tendsto (fun k ↦ J (fun i ↦ (q k i : ℝ) / (2 : ℝ) ^ (k + K₀)))
        atTop (@nhds _ τ (J α)) :=
      hJ_contAt.tendsto.comp hq_tend
    have hI_tend_norm :=
      (@ContinuousAt.tendsto _ _ _ ContinuousLinearMap.topologicalSpace _ _
        (@ContinuousOn.continuousAt _ _ _ ContinuousLinearMap.topologicalSpace _ _ _ hI_cont
          ((isOpen_posOrthant n).mem_nhds hα))).comp hq_tend
    have hI_tend_τ : Tendsto
        (fun k ↦ I_op (fun j ↦ max ((q k j : ℝ) / (2 : ℝ) ^ (k + K₀)) 0)
          (fun _ ↦ le_max_right _ _))
        atTop (@nhds _ τ (I_op (fun j ↦ max (α j) 0) (fun _ ↦ le_max_right _ _))) :=
      (@Continuous.tendsto _ _ ContinuousLinearMap.topologicalSpace τ _
        (@continuous_id_of_le _ ContinuousLinearMap.topologicalSpace τ hτ_le) _).comp hI_tend_norm
    have hJ_tend' : Tendsto
        (fun k ↦ I_op (fun j ↦ max ((q k j : ℝ) / (2 : ℝ) ^ (k + K₀)) 0)
          (fun _ ↦ le_max_right _ _))
        atTop (@nhds _ τ (J α)) :=
      hJ_tend.congr fun k ↦ by
        rw [hJ_dyadic (k + K₀) (q k) (hq_pos k)]
        exact hI_congr _ _ (funext fun j ↦ (max_eq_left (by positivity)).symm)
    have : @T2Space (E →L[ℝ] E) τ := hτ_t2
    exact (tendsto_nhds_unique hJ_tend' hI_tend_τ).trans
      (hI_congr _ _ (funext fun j ↦ max_eq_left (hα_nn j)))
  intro α hα
  have h1α_pos : onesVec n + α ∈ posOrthant n := mem_posOrthant_iff.mpr fun j ↦ by
    simp only [Pi.add_apply, onesVec_apply]; linarith [mem_nonnegOrthant_iff.mp hα j]
  have hcomp : (I_op (onesVec n) (onesVec_nonneg n)).comp (J α) =
      (I_op (onesVec n) (onesVec_nonneg n)).comp (I_op α (mem_nonnegOrthant_iff.mp hα)) :=
    calc (I_op (onesVec n) (onesVec_nonneg n)).comp (J α)
        = (J (onesVec n)).comp (J α) := by rw [hJ_pos (onesVec n) (onesVec_mem_posOrthant n)]
      _ = J (onesVec n + α) :=
          (h_add _ (mem_nonnegOrthant_iff.mpr (onesVec_nonneg n)) α hα).symm
      _ = I_op (onesVec n + α) (fun j ↦ (mem_posOrthant_iff.mp h1α_pos j).le) :=
          hJ_pos (onesVec n + α) h1α_pos
      _ = (I_op (onesVec n) (onesVec_nonneg n)).comp (I_op α (mem_nonnegOrthant_iff.mp hα)) :=
          (hI_comp (onesVec_nonneg n) (mem_nonnegOrthant_iff.mp hα)).symm
  refine ContinuousLinearMap.ext fun f ↦ hI_inj (onesVec_pos n) ?_
  simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : E →L[ℝ] E ↦ L f) hcomp

/-! ### 3. Zero-Box Specializations on $L^p((0, T))$ and $C([0, T], \mathbb{R})$ -/

private noncomputable def lpToL1ZeroBox {n : ℕ} {T : Fin n → ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Lp ℝ p (volume.restrict (openBox 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (openBox 0 T)) :=
  have h1p : (1 : ℝ≥0∞) ≤ p := Fact.out
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).mono_exponent h1p).toLp (f : (Fin n → ℝ) → ℝ)
      map_add' := fun f g ↦ by
        let f₁ := ((Lp.memLp f).mono_exponent h1p).toLp (f : (Fin n → ℝ) → ℝ)
        let g₁ := ((Lp.memLp g).mono_exponent h1p).toLp (g : (Fin n → ℝ) → ℝ)
        rw [Lp.ext_iff]
        filter_upwards [((Lp.memLp (f + g)).mono_exponent h1p).coeFn_toLp,
          ((Lp.memLp f).mono_exponent h1p).coeFn_toLp,
          ((Lp.memLp g).mono_exponent h1p).coeFn_toLp,
          Lp.coeFn_add f g, Lp.coeFn_add f₁ g₁] with _ h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h5, Pi.add_apply, h2, h3]
      map_smul' := fun c f ↦ by
        let f₁ := ((Lp.memLp f).mono_exponent h1p).toLp (f : (Fin n → ℝ) → ℝ)
        rw [Lp.ext_iff]
        filter_upwards [((Lp.memLp (c • f)).mono_exponent h1p).coeFn_toLp,
          ((Lp.memLp f).mono_exponent h1p).coeFn_toLp,
          Lp.coeFn_smul c f, Lp.coeFn_smul c f₁] with _ h1 h2 h3 h4
        change (MemLp.toLp (↑(c • f) : (Fin n → ℝ) → ℝ) _ : (Fin n → ℝ) → ℝ) _ =
          ((c • f₁ : Lp ℝ 1 (volume.restrict (openBox 0 T))) : (Fin n → ℝ) → ℝ) _
        rw [h1, h3, Pi.smul_apply, smul_eq_mul, h4, Pi.smul_apply, smul_eq_mul, h2] }
    ((volume (openBox 0 T)).toReal ^ (1 - 1 / p.toReal)) fun f ↦ by
      let μ := volume.restrict (openBox 0 T)
      have h_est := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h1p
        (Lp.aestronglyMeasurable f) (μ := μ)
      rw [Measure.restrict_apply_univ] at h_est
      have hfin : eLpNorm (f : (Fin n → ℝ) → ℝ) p μ *
          volume (openBox 0 T) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ⊤ :=
        ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) (ENNReal.rpow_ne_top_of_nonneg (by
          have hp_ge1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hp h1p
          simp only [ENNReal.toReal_one, one_div, inv_one]
          exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hp_ge1))
          ((measure_mono (openBox_subset_closedBox 0 T)).trans_lt
            (isCompact_closedBox 0 T).measure_lt_top).ne)
      have hmono := ENNReal.toReal_mono hfin h_est
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_one, one_div_one,
        ← Lp.norm_def] at hmono
      change ‖((Lp.memLp f).mono_exponent h1p).toLp (f : (Fin n → ℝ) → ℝ)‖ ≤ _
      rw [Lp.norm_def, eLpNorm_congr_ae (((Lp.memLp f).mono_exponent h1p).coeFn_toLp)]
      exact hmono.trans_eq (mul_comm _ _)

private lemma lpToL1ZeroBox_ae {n : ℕ} {T : Fin n → ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp ℝ p (volume.restrict (openBox 0 T))) :
    (lpToL1ZeroBox hp f : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (openBox 0 T)]
      (f : (Fin n → ℝ) → ℝ) :=
  ((Lp.memLp f).mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ p)).coeFn_toLp

private lemma clampToClosedBox_eq_mk {n : ℕ} {T : Fin n → ℝ}
    (hT : ∀ j, (0 : Fin n → ℝ) j < T j) {x : Fin n → ℝ} (hx : x ∈ closedBox 0 T) :
    clampToClosedBox (fun j ↦ (hT j).le) x = ⟨x, hx⟩ :=
  Subtype.ext (clampToClosedBox_eq_self (fun j ↦ (hT j).le) hx)

private lemma multidimRLLp_ae_boxConv_zero {n : ℕ} {T : Fin n → ℝ}
    (hT : ∀ j, (0 : Fin n → ℝ) j < T j) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {α : Fin n → ℝ} (hα : ∀ j, 0 < α j)
    (f : Lp ℝ p (volume.restrict (openBox 0 T))) :
    (multidimRLLp hT hp α (fun j ↦ (hα j).le) f : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (openBox 0 T)]
      boxConv 0 (multidimRLKernel α) (f : (Fin n → ℝ) → ℝ) := by
  let μ := volume.restrict (openBox 0 T)
  have htoE₁_contToLp : ∀ g : C(closedBox 0 T, ℝ),
      lpToL1ZeroBox hp (contToLp hT p g) = contToLp hT 1 g := fun g ↦ by
    rw [Lp.ext_iff]
    filter_upwards [lpToL1ZeroBox_ae hp (contToLp hT p g),
      coeFn_contToLp hT p g, coeFn_contToLp hT 1 g] with _ h1 h2 h3
    rw [h1, h2, h3]
  have htoE₁_comm : lpToL1ZeroBox hp (multidimRLLp hT hp α (fun j ↦ (hα j).le) f) =
      multidimRLLp hT ENNReal.one_ne_top α (fun j ↦ (hα j).le) (lpToL1ZeroBox hp f) := by
    refine (denseRange_contToLp hT hp).induction_on f
      (isClosed_eq ((lpToL1ZeroBox hp).continuous.comp
        (multidimRLLp hT hp α (fun j ↦ (hα j).le)).continuous)
        ((multidimRLLp hT ENNReal.one_ne_top α (fun j ↦ (hα j).le)).continuous.comp
          (lpToL1ZeroBox hp).continuous)) fun g ↦ ?_
    simp only [multidimRLLp_contToLp, htoE₁_contToLp]
  have hrl_eq : boxConvOpL1 (integrableOn_multidimRLKernel hα) =
      multidimRLLp hT ENNReal.one_ne_top α (fun i ↦ (hα i).le) := by
    refine clm_eq_of_eq_on_contToLp hT ENNReal.one_ne_top fun g ↦ ?_
    rw [Lp.ext_iff]
    filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T),
      boxConvOpL1_ae (integrableOn_multidimRLKernel hα) (contToLp hT 1 g),
      coeFn_contToLp hT 1 (multidimRLCont hT α (fun i ↦ (hα i).le) g)] with w hw h1 h2
    have hw_cl : w ∈ closedBox 0 T := openBox_subset_closedBox 0 T hw
    have hg_cl : (contToLp hT 1 g : (Fin n → ℝ) → ℝ) =ᵐ[μ] clampExtendBounded hT g := by
      filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T), coeFn_contToLp hT 1 g]
        with s hs hgs
      have hs_cl : s ∈ closedBox 0 T := openBox_subset_closedBox 0 T hs
      rw [hgs, clampToClosedBox_eq_mk hT hs_cl,
        ← clampExtendBounded_eq_on_closedBox hT g ⟨s, hs_cl⟩]
    rw [h1, show (multidimRLLp hT ENNReal.one_ne_top α (fun i ↦ (hα i).le) (contToLp hT 1 g) :
        (Fin n → ℝ) → ℝ) w =
        multidimRLCont hT α (fun i ↦ (hα i).le) g (clampToClosedBox (fun j ↦ (hT j).le) w) by
      rw [multidimRLLp_contToLp]; exact h2,
      clampToClosedBox_eq_mk hT hw_cl,
      multidimRLCont_apply_eq_boxConv hT hα g (clampExtendBounded hT g)
        (clampExtendBounded_eq_on_closedBox hT g) ⟨w, hw_cl⟩]
    exact boxConv_zero_congr_ae_openBox EventuallyEq.rfl hg_cl hw
  filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T),
    lpToL1ZeroBox_ae hp (multidimRLLp hT hp α (fun j ↦ (hα j).le) f),
    boxConvOpL1_ae (integrableOn_multidimRLKernel hα) (lpToL1ZeroBox hp f)] with t ht h1 h2
  have h1' : (lpToL1ZeroBox hp (multidimRLLp hT hp α (fun j ↦ (hα j).le) f) :
      (Fin n → ℝ) → ℝ) t =
      (boxConvOpL1 (integrableOn_multidimRLKernel hα) (lpToL1ZeroBox hp f) :
        (Fin n → ℝ) → ℝ) t := by
    rw [htoE₁_comm, ← hrl_eq]
  rw [← h1, h1', h2]
  exact boxConv_zero_congr_ae_openBox EventuallyEq.rfl (lpToL1ZeroBox_ae hp f) ht

private lemma multidimRLLp_one_ker_ae {n : ℕ} {T : Fin n → ℝ}
    (hT : ∀ j, (0 : Fin n → ℝ) j < T j) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) :
    (multidimRLLp hT hp α hα (contToLp hT p 1) : (Fin n → ℝ) → ℝ)
      =ᵐ[volume.restrict (openBox 0 T)] multidimRLKernel (onesVec n + α) := by
  filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T),
    coeFn_contToLp hT p (multidimRLCont hT α hα 1)] with t ht h1
  rw [show (multidimRLLp hT hp α hα (contToLp hT p 1) : (Fin n → ℝ) → ℝ) t =
      multidimRLCont hT α hα 1 (clampToClosedBox (fun j ↦ (hT j).le) t) by
    rw [multidimRLLp_contToLp]; exact h1,
    clampToClosedBox_eq_mk hT (openBox_subset_closedBox 0 T ht),
    multidimRLCont_one, multidimRLKernel_apply]
  exact Finset.prod_congr rfl fun i _ ↦ by
    simp only [Pi.add_apply, onesVec_apply, Pi.zero_apply, sub_zero, add_sub_cancel_left]
    rw [add_comm 1 (α i)]

private lemma multidimRLLp_mon_rep {n : ℕ} {T : Fin n → ℝ}
    (hT : ∀ j, (0 : Fin n → ℝ) j < T j) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (m : Fin n → ℕ) :
    contToLp hT p (multidimMonomialCont T m) =
      multidimRLLp hT hp (fun i ↦ (m i : ℝ)) (fun _ ↦ Nat.cast_nonneg _) (contToLp hT p 1) := by
  rw [multidimRLLp_contToLp]; congr 1; ext x
  rw [multidimMonomialCont_apply, multidimRLCont_one, multidimRLKernel_nat_add_one]
  exact Finset.prod_congr rfl fun i _ ↦ by
    simp only [Pi.zero_apply, sub_zero, Real.rpow_natCast, Real.Gamma_nat_eq_factorial]

private lemma multidimRLLp_mon_ker {n : ℕ} {T : Fin n → ℝ}
    (hT : ∀ j, (0 : Fin n → ℝ) j < T j) (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : Fin n → ℕ) :
    (contToLp hT p (multidimMonomialCont T m) : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (openBox 0 T)]
      multidimRLKernel (fun i ↦ (m i : ℝ) + 1) := by
  filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T),
    coeFn_contToLp hT p (multidimMonomialCont T m)] with w hw h1
  rw [h1, clampToClosedBox_eq_mk hT (openBox_subset_closedBox 0 T hw),
    multidimMonomialCont_apply]

/-- Convolution-power identity and sign-squaring deduction for semigroups on $L^p((0, T))$
($1 \le p < \infty$) agreeing with `multidimRLLp` on the standard basis vectors, with no
continuity assumption. -/
theorem multidimRLLp_boxConvPow0_of_nat_div_zero_box {n : ℕ} (hn : 1 ≤ n) {T : Fin n → ℝ}
    (hT : ∀ j, (0 : Fin n → ℝ) j < T j) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (J : (Fin n → ℝ) →
      (Lp ℝ p (volume.restrict (openBox 0 T)) →L[ℝ] Lp ℝ p (volume.restrict (openBox 0 T))))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) = multidimRLLp hT hp (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (D : ℕ) (m : Fin n → ℕ) (hD2 : 2 ≤ D) (hm : ∀ i, 0 < m i) :
    let β : Fin n → ℝ := fun i ↦ (m i : ℝ) / (D : ℝ)
    boxConvPow0 (J β (contToLp hT p 1) : (Fin n → ℝ) → ℝ) D =ᵐ[volume.restrict (openBox 0 T)]
      multidimRLKernel ((D : ℝ) • (onesVec n + β)) ∧
    (((J β (contToLp hT p 1) : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (openBox 0 T)]
        multidimRLKernel (onesVec n + β) ∨
      (J β (contToLp hT p 1) : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (openBox 0 T)]
        -multidimRLKernel (onesVec n + β)) →
      J (β + β) =
        multidimRLLp hT hp (β + β) (fun _ ↦ by simp only [Pi.add_apply, β]; positivity)) :=
  (semigroup_conv_core hn hT (contToLp hT p 1) (multidimRLLp hT hp)
    (fun f ↦ (f : (Fin n → ℝ) → ℝ)) (lpToL1ZeroBox hp) (lpToL1ZeroBox_ae hp)
    (fun _ _ hfg ↦ Lp.ext_iff.mpr hfg)
    (multidimRLLp_zero hT hp) (fun _ _ ↦ multidimRLLp_comp hT hp _ _)
    (fun hα ↦ multidimRLLp_injective hT hp fun j ↦ (hα j).le)
    (multidimRLLp_one_ker_ae hT hp) (multidimRLLp_ae_boxConv_zero hT hp)
    (fun m ↦ contToLp hT p (multidimMonomialCont T m))
    (multidimRLLp_mon_rep hT hp) (multidimRLLp_mon_ker hT p)
    (multidimMonomialLp_span_topologicalClosure hT hp) J h_basis h_add).2 D m hD2 hm

/-- Without any continuity hypothesis, any semigroup on $L^p((0, T))$ ($1 \le p < \infty$)
agreeing with `multidimRLLp` on the standard basis vectors agrees with `multidimRLLp` at every
positive dyadic multiorder $(m_1 / 2^K, \dots, m_n / 2^K)$. -/
theorem multidimRLLp_eq_on_dyadic_zero_box {n : ℕ} (hn : 1 ≤ n) {T : Fin n → ℝ}
    (hT : ∀ j, (0 : Fin n → ℝ) j < T j) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (J : (Fin n → ℝ) →
      (Lp ℝ p (volume.restrict (openBox 0 T)) →L[ℝ] Lp ℝ p (volume.restrict (openBox 0 T))))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) = multidimRLLp hT hp (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (K : ℕ) (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    J (fun i ↦ (m i : ℝ) / (2 : ℝ) ^ K) =
      multidimRLLp hT hp (fun i ↦ (m i : ℝ) / (2 : ℝ) ^ K) (fun _ ↦ by positivity) :=
  semigroup_eq_on_dyadic hn hT (contToLp hT p 1) (multidimRLLp hT hp)
    (fun f ↦ (f : (Fin n → ℝ) → ℝ)) (lpToL1ZeroBox hp) (lpToL1ZeroBox_ae hp)
    (fun _ _ hfg ↦ Lp.ext_iff.mpr hfg)
    (multidimRLLp_zero hT hp) (fun _ _ ↦ multidimRLLp_comp hT hp _ _)
    (fun hα ↦ multidimRLLp_injective hT hp fun j ↦ (hα j).le)
    (multidimRLLp_one_ker_ae hT hp) (multidimRLLp_ae_boxConv_zero hT hp)
    (fun m ↦ contToLp hT p (multidimMonomialCont T m))
    (multidimRLLp_mon_rep hT hp) (multidimRLLp_mon_ker hT p)
    (multidimMonomialLp_span_topologicalClosure hT hp) J h_basis h_add K m hm

/-- Bounded-domain Cartwright–McMullen characterization on $L^p((0, T))$ ($1 \le p < \infty$)
assuming single-point continuity of $\alpha \mapsto J^\alpha \mathbf{1}$ at one point
$\alpha_0 \in (0, \infty)^n$. -/
theorem multidimRLLp_characterization_zero_box {n : ℕ} (hn : 1 ≤ n) {T : Fin n → ℝ}
    (hT : ∀ j, (0 : Fin n → ℝ) j < T j) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (J : (Fin n → ℝ) →
      (Lp ℝ p (volume.restrict (openBox 0 T)) →L[ℝ] Lp ℝ p (volume.restrict (openBox 0 T))))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) = multidimRLLp hT hp (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (h_cont : ∃ α₀ ∈ posOrthant n, ContinuousAt (fun γ : Fin n → ℝ ↦ J γ (contToLp hT p 1)) α₀) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n),
      J α = multidimRLLp hT hp α (mem_nonnegOrthant_iff.mp hα) :=
  semigroup_eq_of_basis_and_single_point hn hT (contToLp hT p 1) (multidimRLLp hT hp)
    (fun f ↦ (f : (Fin n → ℝ) → ℝ)) (lpToL1ZeroBox hp) (lpToL1ZeroBox_ae hp)
    (fun _ _ hfg ↦ Lp.ext_iff.mpr hfg)
    (multidimRLLp_zero hT hp) (fun _ _ ↦ multidimRLLp_comp hT hp _ _)
    (fun hα ↦ multidimRLLp_injective hT hp fun j ↦ (hα j).le)
    (continuousOn_multidimRLLp_posOrthant hT hp)
    (multidimRLLp_one_ker_ae hT hp) (multidimRLLp_ae_boxConv_zero hT hp)
    (fun m ↦ contToLp hT p (multidimMonomialCont T m))
    (multidimRLLp_mon_rep hT hp) (multidimRLLp_mon_ker hT p)
    (multidimMonomialLp_span_topologicalClosure hT hp) J h_basis h_add h_cont

/-- Bounded-domain Cartwright–McMullen characterization on $L^p((0, T))$ ($1 \le p < \infty$)
for any Hausdorff topology $\tau$ on $\mathcal{B}(L^p((0, T)))$ weaker than the operator-norm
topology. -/
theorem multidimRLLp_weak_hausdorff_zero_box {n : ℕ} (hn : 1 ≤ n) {T : Fin n → ℝ}
    (hT : ∀ j, (0 : Fin n → ℝ) j < T j) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (J : (Fin n → ℝ) →
      (Lp ℝ p (volume.restrict (openBox 0 T)) →L[ℝ] Lp ℝ p (volume.restrict (openBox 0 T))))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) = multidimRLLp hT hp (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    {τ : TopologicalSpace
      (Lp ℝ p (volume.restrict (openBox 0 T)) →L[ℝ] Lp ℝ p (volume.restrict (openBox 0 T)))}
    (hτ_le : ContinuousLinearMap.topologicalSpace ≤ τ)
    (hτ_t2 : @T2Space
      (Lp ℝ p (volume.restrict (openBox 0 T)) →L[ℝ] Lp ℝ p (volume.restrict (openBox 0 T))) τ)
    (h_cont : @ContinuousOn (Fin n → ℝ)
      (Lp ℝ p (volume.restrict (openBox 0 T)) →L[ℝ] Lp ℝ p (volume.restrict (openBox 0 T)))
      _ τ J (posOrthant n)) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n),
      J α = multidimRLLp hT hp α (mem_nonnegOrthant_iff.mp hα) :=
  semigroup_eq_of_basis_and_weak_hausdorff hn hT (contToLp hT p 1) (multidimRLLp hT hp)
    (fun f ↦ (f : (Fin n → ℝ) → ℝ)) (lpToL1ZeroBox hp) (lpToL1ZeroBox_ae hp)
    (fun _ _ hfg ↦ Lp.ext_iff.mpr hfg)
    (multidimRLLp_zero hT hp) (fun _ _ ↦ multidimRLLp_comp hT hp _ _)
    (fun hα ↦ multidimRLLp_injective hT hp fun j ↦ (hα j).le)
    (continuousOn_multidimRLLp_posOrthant hT hp)
    (multidimRLLp_one_ker_ae hT hp) (multidimRLLp_ae_boxConv_zero hT hp)
    (fun m ↦ contToLp hT p (multidimMonomialCont T m))
    (multidimRLLp_mon_rep hT hp) (multidimRLLp_mon_ker hT p)
    (multidimMonomialLp_span_topologicalClosure hT hp) J h_basis h_add hτ_le hτ_t2 h_cont

private lemma contToLp_ae_clampExtendBounded {n : ℕ} {T : Fin n → ℝ}
    (hT : ∀ j, (0 : Fin n → ℝ) j < T j) (f : C(closedBox 0 T, ℝ)) :
    (contToLp hT 1 f : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (openBox 0 T)]
      fun x ↦ clampExtendBounded hT f x := by
  filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T), coeFn_contToLp hT 1 f] with t ht h1
  have ht_cl : t ∈ closedBox 0 T := openBox_subset_closedBox 0 T ht
  rw [h1, clampToClosedBox_eq_mk hT ht_cl, ← clampExtendBounded_eq_on_closedBox hT f ⟨t, ht_cl⟩]

private lemma clampExtendBounded_inj_ae {n : ℕ} {T : Fin n → ℝ}
    (hT : ∀ j, (0 : Fin n → ℝ) j < T j) (f g : C(closedBox 0 T, ℝ))
    (hfg : (fun x ↦ clampExtendBounded hT f x) =ᵐ[volume.restrict (openBox 0 T)]
      (fun x ↦ clampExtendBounded hT g x)) : f = g :=
  contToLp_injective hT 1 (Lp.ext_iff.mpr
    ((contToLp_ae_clampExtendBounded hT f).trans
      (hfg.trans (contToLp_ae_clampExtendBounded hT g).symm)))

private lemma multidimRLCont_one_ker_ae {n : ℕ} {T : Fin n → ℝ}
    (hT : ∀ j, (0 : Fin n → ℝ) j < T j) {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) :
    (fun x ↦ clampExtendBounded hT (multidimRLCont hT α hα 1) x)
      =ᵐ[volume.restrict (openBox 0 T)] multidimRLKernel (onesVec n + α) := by
  filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T)] with t ht
  rw [clampExtendBounded_eq_on_closedBox hT _ ⟨t, openBox_subset_closedBox 0 T ht⟩,
    multidimRLCont_one, multidimRLKernel_apply]
  exact Finset.prod_congr rfl fun i _ ↦ by
    simp only [Pi.add_apply, onesVec_apply, Pi.zero_apply, sub_zero, add_sub_cancel_left]
    rw [add_comm 1 (α i)]

private lemma multidimRLCont_ae_boxConv_zero {n : ℕ} {T : Fin n → ℝ}
    (hT : ∀ j, (0 : Fin n → ℝ) j < T j) {α : Fin n → ℝ} (hα : ∀ j, 0 < α j)
    (f : C(closedBox 0 T, ℝ)) :
    (fun x ↦ clampExtendBounded hT (multidimRLCont hT α (fun j ↦ (hα j).le) f) x)
      =ᵐ[volume.restrict (openBox 0 T)]
        boxConv 0 (multidimRLKernel α) (fun x ↦ clampExtendBounded hT f x) := by
  filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T)] with t ht
  have ht_cl : t ∈ closedBox 0 T := openBox_subset_closedBox 0 T ht
  rw [clampExtendBounded_eq_on_closedBox hT _ ⟨t, ht_cl⟩,
    multidimRLCont_apply_eq_boxConv hT hα f
      (fun x ↦ clampExtendBounded hT f x) (clampExtendBounded_eq_on_closedBox hT f) ⟨t, ht_cl⟩]

private lemma multidimRLCont_mon_rep {n : ℕ} {T : Fin n → ℝ}
    (hT : ∀ j, (0 : Fin n → ℝ) j < T j) (m : Fin n → ℕ) :
    multidimMonomialCont T m =
      multidimRLCont hT (fun i ↦ (m i : ℝ)) (fun _ ↦ Nat.cast_nonneg _) 1 := by
  ext y; rw [multidimMonomialCont_apply, multidimRLCont_one, multidimRLKernel_nat_add_one]
  exact Finset.prod_congr rfl fun i _ ↦ by
    simp only [Pi.zero_apply, sub_zero, Real.rpow_natCast, Real.Gamma_nat_eq_factorial]

private lemma multidimRLCont_mon_ker {n : ℕ} {T : Fin n → ℝ}
    (hT : ∀ j, (0 : Fin n → ℝ) j < T j) (m : Fin n → ℕ) :
    (fun x ↦ clampExtendBounded hT (multidimMonomialCont T m) x)
      =ᵐ[volume.restrict (openBox 0 T)] multidimRLKernel (fun i ↦ (m i : ℝ) + 1) := by
  filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T)] with t ht
  rw [clampExtendBounded_eq_on_closedBox hT _ ⟨t, openBox_subset_closedBox 0 T ht⟩,
    multidimMonomialCont_apply]

/-- Without any continuity hypothesis, any semigroup on $C([0, T], \mathbb{R})$ agreeing with
`multidimRLCont` on the standard basis vectors agrees with `multidimRLCont` at every positive
dyadic multiorder $(m_1 / 2^K, \dots, m_n / 2^K)$. -/
theorem multidimRLCont_eq_on_dyadic_zero_box {n : ℕ} (hn : 1 ≤ n) {T : Fin n → ℝ}
    (hT : ∀ j, (0 : Fin n → ℝ) j < T j)
    (J : (Fin n → ℝ) → (C(closedBox 0 T, ℝ) →L[ℝ] C(closedBox 0 T, ℝ)))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) = multidimRLCont hT (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (K : ℕ) (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    J (fun i ↦ (m i : ℝ) / (2 : ℝ) ^ K) =
      multidimRLCont hT (fun i ↦ (m i : ℝ) / (2 : ℝ) ^ K) (fun _ ↦ by positivity) :=
  semigroup_eq_on_dyadic hn hT 1 (multidimRLCont hT)
    (fun f x ↦ clampExtendBounded hT f x) (contToLp hT 1) (contToLp_ae_clampExtendBounded hT)
    (clampExtendBounded_inj_ae hT)
    (multidimRLCont_zero hT) (fun _ _ ↦ multidimRLCont_comp hT _ _)
    (fun hα ↦ multidimRLCont_injective hT fun j ↦ (hα j).le)
    (multidimRLCont_one_ker_ae hT) (multidimRLCont_ae_boxConv_zero hT)
    (multidimMonomialCont T) (multidimRLCont_mon_rep hT) (multidimRLCont_mon_ker hT)
    (multidimMonomialCont_span_topologicalClosure T) J h_basis h_add K m hm

/-- Bounded-domain Cartwright–McMullen characterization on $C([0, T], \mathbb{R})$ assuming
single-point continuity of $\alpha \mapsto J^\alpha \mathbf{1}$ at one point
$\alpha_0 \in (0, \infty)^n$. -/
theorem multidimRLCont_characterization_zero_box {n : ℕ} (hn : 1 ≤ n) {T : Fin n → ℝ}
    (hT : ∀ j, (0 : Fin n → ℝ) j < T j)
    (J : (Fin n → ℝ) → (C(closedBox 0 T, ℝ) →L[ℝ] C(closedBox 0 T, ℝ)))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) = multidimRLCont hT (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (h_cont : ∃ α₀ ∈ posOrthant n, ContinuousAt (fun γ : Fin n → ℝ ↦ J γ 1) α₀) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n),
      J α = multidimRLCont hT α (mem_nonnegOrthant_iff.mp hα) :=
  semigroup_eq_of_basis_and_single_point hn hT 1 (multidimRLCont hT)
    (fun f x ↦ clampExtendBounded hT f x) (contToLp hT 1) (contToLp_ae_clampExtendBounded hT)
    (clampExtendBounded_inj_ae hT)
    (multidimRLCont_zero hT) (fun _ _ ↦ multidimRLCont_comp hT _ _)
    (fun hα ↦ multidimRLCont_injective hT fun j ↦ (hα j).le)
    (continuousOn_multidimRLCont_posOrthant hT)
    (multidimRLCont_one_ker_ae hT) (multidimRLCont_ae_boxConv_zero hT)
    (multidimMonomialCont T) (multidimRLCont_mon_rep hT) (multidimRLCont_mon_ker hT)
    (multidimMonomialCont_span_topologicalClosure T) J h_basis h_add h_cont

/-- Bounded-domain Cartwright–McMullen characterization on $C([0, T], \mathbb{R})$ for any
Hausdorff topology $\tau$ on $\mathcal{B}(C([0, T], \mathbb{R}))$ weaker than the operator-norm
topology. -/
theorem multidimRLCont_weak_hausdorff_zero_box {n : ℕ} (hn : 1 ≤ n) {T : Fin n → ℝ}
    (hT : ∀ j, (0 : Fin n → ℝ) j < T j)
    (J : (Fin n → ℝ) → (C(closedBox 0 T, ℝ) →L[ℝ] C(closedBox 0 T, ℝ)))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) = multidimRLCont hT (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    {τ : TopologicalSpace (C(closedBox 0 T, ℝ) →L[ℝ] C(closedBox 0 T, ℝ))}
    (hτ_le : ContinuousLinearMap.topologicalSpace ≤ τ)
    (hτ_t2 : @T2Space (C(closedBox 0 T, ℝ) →L[ℝ] C(closedBox 0 T, ℝ)) τ)
    (h_cont : @ContinuousOn (Fin n → ℝ) (C(closedBox 0 T, ℝ) →L[ℝ] C(closedBox 0 T, ℝ))
      _ τ J (posOrthant n)) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n),
      J α = multidimRLCont hT α (mem_nonnegOrthant_iff.mp hα) :=
  semigroup_eq_of_basis_and_weak_hausdorff hn hT 1 (multidimRLCont hT)
    (fun f x ↦ clampExtendBounded hT f x) (contToLp hT 1) (contToLp_ae_clampExtendBounded hT)
    (clampExtendBounded_inj_ae hT)
    (multidimRLCont_zero hT) (fun _ _ ↦ multidimRLCont_comp hT _ _)
    (fun hα ↦ multidimRLCont_injective hT fun j ↦ (hα j).le)
    (continuousOn_multidimRLCont_posOrthant hT)
    (multidimRLCont_one_ker_ae hT) (multidimRLCont_ae_boxConv_zero hT)
    (multidimMonomialCont T) (multidimRLCont_mon_rep hT) (multidimRLCont_mon_ker hT)
    (multidimMonomialCont_span_topologicalClosure T) J h_basis h_add hτ_le hτ_t2 h_cont

/-! ### 4. Several-Variable Cartwright–McMullen Characterization on $[0, 1]^n$ -/

/-- Multidimensional Cartwright–McMullen characterization on $L^p((0, 1)^n)$
($1 \le p < \infty$) for any Hausdorff topology $\tau$ on $\mathcal{B}(L^p((0, 1)^n))$ weaker than
the operator-norm topology: basis interpolation, the index law on $[0, \infty)^n$, and
$\tau$-continuity on $(0, \infty)^n$ uniquely force $J^\alpha = I^\alpha$ for all
$\alpha \in [0, \infty)^n$. -/
theorem theorem_3_1_cartwrightMcMullen_several_Lp {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (J : (Fin n → ℝ) →
      (Lp ℝ p (volume.restrict (openBox 0 (onesVec n))) →L[ℝ]
        Lp ℝ p (volume.restrict (openBox 0 (onesVec n)))))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) = multidimRLLp (onesVec_pos n) hp (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    {τ : TopologicalSpace
      (Lp ℝ p (volume.restrict (openBox 0 (onesVec n))) →L[ℝ]
        Lp ℝ p (volume.restrict (openBox 0 (onesVec n))))}
    (hτ_le : ContinuousLinearMap.topologicalSpace ≤ τ)
    (hτ_t2 : @T2Space
      (Lp ℝ p (volume.restrict (openBox 0 (onesVec n))) →L[ℝ]
        Lp ℝ p (volume.restrict (openBox 0 (onesVec n)))) τ)
    (h_cont : @ContinuousOn (Fin n → ℝ)
      (Lp ℝ p (volume.restrict (openBox 0 (onesVec n))) →L[ℝ]
        Lp ℝ p (volume.restrict (openBox 0 (onesVec n))))
      _ τ J (posOrthant n)) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n),
      J α = multidimRLLp (onesVec_pos n) hp α (mem_nonnegOrthant_iff.mp hα) :=
  multidimRLLp_weak_hausdorff_zero_box hn (onesVec_pos n) hp J h_basis h_add hτ_le hτ_t2 h_cont

/-- Multidimensional Cartwright–McMullen characterization on $C([0, 1]^n, \mathbb{R})$ for any
Hausdorff topology $\tau$ on $\mathcal{B}(C([0, 1]^n, \mathbb{R}))$ weaker than the operator-norm
topology: basis interpolation, the index law on $[0, \infty)^n$, and $\tau$-continuity on
$(0, \infty)^n$ uniquely force $J^\alpha = I^\alpha$ for all $\alpha \in [0, \infty)^n$. -/
theorem theorem_3_1_cartwrightMcMullen_several_cont {n : ℕ} (hn : 1 ≤ n)
    (J : (Fin n → ℝ) → (C(closedBox 0 (onesVec n), ℝ) →L[ℝ] C(closedBox 0 (onesVec n), ℝ)))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) = multidimRLCont (onesVec_pos n) (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    {τ : TopologicalSpace (C(closedBox 0 (onesVec n), ℝ) →L[ℝ] C(closedBox 0 (onesVec n), ℝ))}
    (hτ_le : ContinuousLinearMap.topologicalSpace ≤ τ)
    (hτ_t2 : @T2Space (C(closedBox 0 (onesVec n), ℝ) →L[ℝ] C(closedBox 0 (onesVec n), ℝ)) τ)
    (h_cont : @ContinuousOn (Fin n → ℝ)
      (C(closedBox 0 (onesVec n), ℝ) →L[ℝ] C(closedBox 0 (onesVec n), ℝ))
      _ τ J (posOrthant n)) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n),
      J α = multidimRLCont (onesVec_pos n) α (mem_nonnegOrthant_iff.mp hα) :=
  multidimRLCont_weak_hausdorff_zero_box hn (onesVec_pos n) J h_basis h_add hτ_le hτ_t2 h_cont

end Papers.arxiv_2604_00714
