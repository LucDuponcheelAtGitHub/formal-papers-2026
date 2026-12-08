module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyajyoti Achar, Md Hasan Ali Biswas,
   Ramesh Manna, "Characterization of Fourier transform of Hilbert space Valued functions",
   arXiv:2610.36957 (v1), https://arxiv.org/abs/2610.36957v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.MultiplicativeCharacter
public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Papers.arxiv_2610_36957.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Characterization of Discrete Fourier Transform on `ZMod n → H`

This module formalizes the discrete Fourier transform characterization results of
`arXiv:2610.36957v1`: discrete convolution-to-product and product-to-convolution identities on
`ZMod n → H`, the scalar discrete Jaming characterization on `ZMod n → ℂ`, the five-step
Hilbert-space-valued characterization on `ZMod n → H` for odd `n > 1`, and the resulting vector
characterizations of `ZMod.dft` up to coprime frequency scaling and coordinatewise conjugation.

## Main declarations

* `Papers.arxiv_2610_36957.dft_discConv`, `Papers.arxiv_2610_36957.dft_discScalarConv`,
  `Papers.arxiv_2610_36957.th_dis_conv_to_pro`, `Papers.arxiv_2610_36957.th_dis_pro_to_conv`,
  `Papers.arxiv_2610_36957.dft_discScalarSelfConv`,
  `Papers.arxiv_2610_36957.dft_mul_eq_inv_nsmul_discScalarSelfConv`: discrete Fourier
  convolution-product identities.
* `Papers.arxiv_2610_36957.th_discrete_jaming_unit`,
  `Papers.arxiv_2610_36957.th_discrete_jaming`: scalar discrete Jaming characterization (`1 < n`).
* `Papers.arxiv_2610_36957.th_T4_4_unit`, `Papers.arxiv_2610_36957.th_T4_4`: characterization
  of bijections preserving discrete triple products, convolutions, and basis orthogonality.
* `Papers.arxiv_2610_36957.th_main_discrete_unit`, `Papers.arxiv_2610_36957.th_main_discrete`,
  `Papers.arxiv_2610_36957.cor_main_discrete`, `Papers.arxiv_2610_36957.th_intro_discrete`:
  inner-product and vector-level characterizations of `ZMod.dft` on `ZMod n → H`.
* `Papers.arxiv_2610_36957.nonvacuity_th_T4_4`,
  `Papers.arxiv_2610_36957.nonvacuity_th_main_discrete`: non-vacuity witnesses on
  `ZMod 3 → ℓ²(ℕ, ℂ)`.

## Source correspondence

* `Fourier_Char.tex` (arXiv:2610.36957v1): Section 1 (`L259-270`,
  `L284-315`) and Section 4 (`L1415-1721`).

## Formalization Notes

* See `Papers.arxiv_2610_36957.ErrataWitnesses`: `Odd n` (and `1 < n`) is required in `T4.4`
  (`L1482-1500`, `L1544`), `1 < n` is required in `L265` (`ZMod 1` admits `conjNormMulChar`), and
  basis continuity/constancy for `U` in `L1456`, `L285`, `L305`, `L1712-1714` applies to
  `discDelta 0 (e k) = ZMod.dft.symm (discConst (e k))`.
-/

public section

open Complex Filter Set TopologicalSpace
open scoped FourierTransform Topology

namespace Papers.arxiv_2610_36957

/-! ### Discrete Convolution and Product Fourier Identities -/

section DiscreteFourierIdentities

private theorem stdAddChar_conj {n : ℕ} [NeZero n] (x : ZMod n) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj (ZMod.toCircle x)).symm

/-- Discrete Fourier transform converts `discConv` into `discProd`. -/
theorem dft_discConv {n : ℕ} [NeZero n] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a b : ZMod n → H) :
    ZMod.dft (discConv a b) = discProd (ZMod.dft a) (ZMod.dft b) := by
  ext k; rw [ZMod.dft_apply, discProd_apply, ZMod.dft_apply, ZMod.dft_apply, inner_sum]
  simp_rw [discConv_apply, smul_eq_mul, Finset.mul_sum, sum_inner]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ (Fintype.sum_equiv (Equiv.addRight j) _ _ fun m ↦ ?_).symm
  dsimp only [Equiv.coe_addRight]
  have hchar : ZMod.stdAddChar (-((m + j) * k)) =
      starRingEnd ℂ (ZMod.stdAddChar (-(m * -k))) * ZMod.stdAddChar (-(j * k)) := by
    rw [stdAddChar_conj, show -((m + j) * k) = -(-(m * -k)) + -(j * k) by ring,
      AddChar.map_add_eq_mul]
  rw [add_sub_cancel_right, inner_smul_left, inner_smul_right, hchar, mul_assoc]

/-- Discrete Fourier transform converts `discScalarConv` into `discScalarMul`. -/
theorem dft_discScalarConv {n : ℕ} [NeZero n] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a : ZMod n → ℂ) (b : ZMod n → H) :
    ZMod.dft (discScalarConv a b) = discScalarMul (ZMod.dft a) (ZMod.dft b) := by
  ext k; rw [ZMod.dft_apply, discScalarMul_apply, ZMod.dft_apply, ZMod.dft_apply, Finset.sum_smul]
  simp_rw [discScalarConv_apply, Finset.smul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ (Fintype.sum_equiv (Equiv.addRight j) _ _ fun m ↦ ?_).symm
  dsimp only [Equiv.coe_addRight]
  rw [add_sub_cancel_right, show -((m + j) * k) = -(j * k) + -(m * k) by ring,
    AddChar.map_add_eq_mul]
  simp only [smul_eq_mul, smul_smul]; congr 1; ring

/-- Discrete triple convolution-to-product theorem on `ZMod n → H`. -/
theorem th_dis_conv_to_pro {n : ℕ} [NeZero n] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a b c : ZMod n → H) :
    ZMod.dft (discScalarConv (discConv a b) c) =
      discScalarMul (discProd (ZMod.dft a) (ZMod.dft b)) (ZMod.dft c) := by
  rw [dft_discScalarConv, dft_discConv]

/-- Discrete triple product-to-convolution theorem on `ZMod n → H`. -/
theorem th_dis_pro_to_conv {n : ℕ} [NeZero n] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a b c : ZMod n → H) :
    ZMod.dft (discScalarMul (discProd a b) c) =
      ((n : ℂ)⁻¹ ^ 2) • discScalarConv (discConv (ZMod.dft a) (ZMod.dft b)) (ZMod.dft c) := by
  apply ZMod.dft.injective
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [map_smul, th_dis_conv_to_pro, ZMod.dft_dft, ZMod.dft_dft, ZMod.dft_dft, ZMod.dft_dft]
  ext k; simp only [Pi.smul_apply, discScalarMul_apply, discProd_apply, neg_neg,
    inner_smul_left, inner_smul_right, Complex.conj_natCast, smul_smul]
  congr 1; field_simp [hn]

/-- Scalar discrete Fourier transform converts `discScalarSelfConv` into pointwise product. -/
theorem dft_discScalarSelfConv {n : ℕ} [NeZero n] (a b : ZMod n → ℂ) :
    ZMod.dft (discScalarSelfConv a b) = ZMod.dft a * ZMod.dft b := by
  have h : discScalarSelfConv a b = ZMod.cyclicConv a b :=
    funext fun l ↦ by rw [discScalarSelfConv_apply, ZMod.cyclicConv_apply]
  rw [h, ZMod.dft_cyclicConv]

/-- Scalar discrete Fourier transform converts pointwise product into scaled convolution. -/
theorem dft_mul_eq_inv_nsmul_discScalarSelfConv {n : ℕ} [NeZero n] (a b : ZMod n → ℂ) :
    ZMod.dft (a * b) = (n : ℂ)⁻¹ • discScalarSelfConv (ZMod.dft a) (ZMod.dft b) := by
  apply ZMod.dft.injective
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [map_smul, dft_discScalarSelfConv, ZMod.dft_dft, ZMod.dft_dft, ZMod.dft_dft]
  ext k; simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; field_simp [hn]

end DiscreteFourierIdentities

/-! ### Auxiliary Lemmas on `ZMod n` Units and Delta DFT -/

section ZModHelpers

private theorem unit_to_ico_coprime {n : ℕ} [NeZero n] (hn : 1 < n) (η : (ZMod n)ˣ) :
    ∃ m : ℕ, m ∈ Finset.Ico 1 n ∧ Nat.Coprime m n ∧ (m : ZMod n) = η.val := by
  have : Fact (1 < n) := ⟨hn⟩
  let m : ℕ := η.val.val
  have hm_cast : (m : ZMod n) = η.val := ZMod.natCast_zmod_val η.val
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    exact Units.ne_zero η (by rw [← hm_cast, h0, Nat.cast_zero])
  have hcop : Nat.Coprime m n := by
    let k : ℕ := (η⁻¹).val.val
    have hmk : ((m * k : ℕ) : ZMod n) = 1 := by
      rw [Nat.cast_mul, hm_cast, ZMod.natCast_zmod_val, ← Units.val_mul, mul_inv_cancel,
        Units.val_one]
    have hmod : (m * k) % n = 1 := by
      simpa only [ZMod.val_natCast, ZMod.val_one] using congrArg ZMod.val hmk
    refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one ?_)
    have hd_mk : Nat.gcd m n ∣ m * k := dvd_mul_of_dvd_left (Nat.gcd_dvd_left m n) k
    have hd_n : Nat.gcd m n ∣ n * ((m * k) / n) :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_right m n) _
    have hdiv := Nat.div_add_mod (m * k) n
    rw [hmod] at hdiv; rw [← hdiv] at hd_mk
    exact (Nat.dvd_add_right hd_n).mp hd_mk
  exact ⟨m, Finset.mem_Ico.mpr ⟨hm_pos, ZMod.val_lt η.val⟩, hcop, hm_cast⟩

private theorem sum_discDelta {n : ℕ} [NeZero n] {E : Type*} [AddCommMonoid E]
    (m : ZMod n) (v : E) : ∑ j : ZMod n, discDelta m v j = v := by
  rw [Finset.sum_eq_single m (fun _ _ hj ↦ by simp [discDelta_apply, hj])
    (fun h ↦ absurd (Finset.mem_univ m) h)]; simp [discDelta_apply]

/-- Discrete Fourier transform of `discDelta 0 v` is `discConst v`. -/
theorem dft_discDelta_zero {n : ℕ} [NeZero n] {E : Type*} [AddCommGroup E] [Module ℂ E] (v : E) :
    ZMod.dft (discDelta (0 : ZMod n) v) = discConst v := by
  ext k; rw [ZMod.dft_apply, Finset.sum_eq_single 0 (fun _ _ hj ↦ by simp [discDelta_apply, hj])
    (fun h0 ↦ absurd (Finset.mem_univ 0) h0)]; simp [discDelta_apply, discConst_apply]

/-- Inverse discrete Fourier transform of `discConst v` is `discDelta 0 v`. -/
theorem dft_symm_discConst {n : ℕ} [NeZero n] {E : Type*} [AddCommGroup E] [Module ℂ E] (v : E) :
    ZMod.dft.symm (discConst v) = discDelta (0 : ZMod n) v :=
  ZMod.dft.injective (by simp [dft_discDelta_zero])

/-- Discrete Fourier transform of `discConst v` is `discDelta 0 ((n : ℂ) • v)`. -/
theorem dft_discConst_eq_discDelta {n : ℕ} [NeZero n] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (v : E) : ZMod.dft (discConst v) = discDelta (0 : ZMod n) ((n : ℂ) • v) := by
  rw [← dft_discDelta_zero, ZMod.dft_dft]; ext k; simp [discDelta_apply, neg_eq_zero, smul_ite]

private theorem discScalarSelfConv_discDelta {n : ℕ} [NeZero n] (l m : ZMod n) (u v : ℂ) :
    discScalarSelfConv (discDelta l u) (discDelta m v) = discDelta (l + m) (u * v) := by
  ext r; rw [discScalarSelfConv_apply, Finset.sum_eq_single l
    (fun _ _ hj ↦ by simp [discDelta_apply, hj]) (fun hl ↦ absurd (Finset.mem_univ l) hl)]
  simp only [discDelta_apply, ↓reduceIte]
  by_cases h : r - l = m
  · simp [eq_add_of_sub_eq' h]
  · simp [h, show r ≠ l + m from fun heq ↦ h (by rw [heq, add_sub_cancel_left])]

private theorem exists_unit_of_add_bijective {n : ℕ} [NeZero n] {σ : ZMod n → ZMod n}
    (hbij : Function.Bijective σ) (hadd : ∀ l m : ZMod n, σ (l + m) = σ l + σ m) :
    ∃ η : (ZMod n)ˣ, ∀ j : ZMod n, σ j = η.val * j := by
  let σHom : ZMod n →+ ZMod n := AddMonoidHom.mk' σ hadd
  have hσ_eq_mul : ∀ j : ZMod n, σ j = σ 1 * j := fun j ↦ by
    have hj : j = j.val • (1 : ZMod n) := by rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    calc σ j = σHom (j.val • (1 : ZMod n)) := by rw [← hj]; rfl
      _ = j.val • σ 1 := map_nsmul σHom j.val 1
      _ = σ 1 * j := by rw [nsmul_eq_mul, mul_comm, ZMod.natCast_zmod_val]
  obtain ⟨m_inv, hm_inv⟩ := hbij.surjective 1
  exact ⟨Units.mkOfMulEqOne (σ 1) m_inv (by rw [← hσ_eq_mul, hm_inv]), hσ_eq_mul⟩

end ZModHelpers

/-! ### Scalar Discrete Jaming Characterization -/

section ScalarDiscreteJaming

/-- Unit-indexed scalar discrete Jaming characterization of `ZMod.dft` on `ZMod n → ℂ` (`1 < n`). -/
theorem th_discrete_jaming_unit {n : ℕ} [NeZero n] (hn : 1 < n)
    (T : (ZMod n → ℂ) → (ZMod n → ℂ)) (hT_bij : Function.Bijective T)
    (hT_cont : Continuous (fun c : ℂ ↦ T (fun _ ↦ c)))
    (hT_mul : ∀ a b : ZMod n → ℂ, T (a * b) = (n : ℂ)⁻¹ • discScalarSelfConv (T a) (T b))
    (hT_conv : ∀ a b : ZMod n → ℂ, T (discScalarSelfConv a b) = T a * T b) :
    ∃ η : (ZMod n)ˣ,
      (∀ (a : ZMod n → ℂ) (j : ZMod n), T a (η.val * j) = ZMod.dft a j) ∨
      (∀ (a : ZMod n → ℂ) (j : ZMod n), T a (η.val * j) = starRingEnd ℂ (ZMod.dft a j)) := by
  have : Fact (1 < n) := ⟨hn⟩
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let S : (ZMod n → ℂ) → (ZMod n → ℂ) := fun x ↦ T (ZMod.dft.symm x)
  have hS_bij : Function.Bijective S := hT_bij.comp ZMod.dft.symm.bijective
  have hS_dft (a : ZMod n → ℂ) : S (ZMod.dft a) = T a := by simp [S]
  have hS_mul (x y : ZMod n → ℂ) : S (x * y) = S x * S y := by
    have hd : ZMod.dft.symm (x * y) = discScalarSelfConv (ZMod.dft.symm x) (ZMod.dft.symm y) :=
      ZMod.dft.injective (by simp [dft_discScalarSelfConv])
    dsimp only [S]; rw [hd, hT_conv]
  have hS_conv (x y : ZMod n → ℂ) :
      S ((n : ℂ)⁻¹ • discScalarSelfConv x y) = (n : ℂ)⁻¹ • discScalarSelfConv (S x) (S y) := by
    have hd : (n : ℂ)⁻¹ • discScalarSelfConv x y =
        ZMod.dft (ZMod.dft.symm x * ZMod.dft.symm y) := by
      rw [dft_mul_eq_inv_nsmul_discScalarSelfConv, ZMod.dft.apply_symm_apply,
        ZMod.dft.apply_symm_apply]
    rw [hd, hS_dft, hT_mul]
  have hS_zero : S 0 = 0 := by
    obtain ⟨x, hx⟩ := hS_bij.surjective 0
    calc S 0 = S (0 * x) := by rw [zero_mul]
      _ = S 0 * S x := hS_mul 0 x
      _ = 0 := by rw [hx, mul_zero]
  have hS_one : S 1 = 1 := by
    obtain ⟨x, hx⟩ := hS_bij.surjective 1
    calc S 1 = S 1 * S x := by rw [hx, mul_one]
      _ = S (1 * x) := (hS_mul 1 x).symm
      _ = 1 := by rw [one_mul, hx]
  have hS_delta_supp (j : ZMod n) : ∃ m : ZMod n, S (discDelta j 1) = discDelta m 1 := by
    have hidem (m : ZMod n) : S (discDelta j 1) m = 0 ∨ S (discDelta j 1) m = 1 := by
      have hsq : discDelta j (1 : ℂ) * discDelta j 1 = discDelta j 1 := by
        ext r; by_cases hr : r = j <;> simp [discDelta_apply, hr]
      have hm := congrFun (hS_mul (discDelta j 1) (discDelta j 1)) m
      rw [hsq, Pi.mul_apply] at hm
      exact (mul_eq_zero.mp (show (S (discDelta j 1) m - 1) * S (discDelta j 1) m = 0 by
        linear_combination -hm)).elim (Or.inr ∘ sub_eq_zero.mp) Or.inl
    have hne0 : S (discDelta j 1) ≠ 0 := fun h0 ↦ by
      have hd := congrFun (hS_bij.injective (h0.trans hS_zero.symm)) j; simp [discDelta_apply] at hd
    obtain ⟨m, hm⟩ : ∃ m : ZMod n, S (discDelta j 1) m ≠ 0 := by
      by_contra hall; push Not at hall; exact hne0 (funext hall)
    have h_nz {x : ZMod n → ℂ} {r : ZMod n} (hx : S x = discDelta r 1)
        (hr1 : S (discDelta j 1) r = 1) : x j ≠ 0 := fun hxj0 ↦ by
      have hfix : discDelta j 1 * x = x := hS_bij.injective (by
        rw [hS_mul, hx]; ext s; by_cases hs : s = r <;> simp [discDelta_apply, hs, hr1])
      have hx0 : x = 0 := by
        rw [← hfix]; ext s; by_cases hs : s = j <;> simp [discDelta_apply, hs, hxj0]
      have h1 := congrFun (hx.symm.trans (by rw [hx0, hS_zero])) r; simp [discDelta_apply] at h1
    refine ⟨m, funext fun l ↦ ?_⟩
    by_cases hlm : l = m
    · subst hlm; simp [discDelta_apply, (hidem l).resolve_left hm]
    · simp only [discDelta_apply, hlm, ↓reduceIte]; by_contra hlnz
      obtain ⟨a, ha⟩ := hS_bij.surjective (discDelta m 1)
      obtain ⟨b, hb⟩ := hS_bij.surjective (discDelta l 1)
      have hab0 : S (a * b) = S 0 := by
        rw [hS_mul, ha, hb, hS_zero]; ext r
        by_cases hr : r = l
        · subst hr; simp [discDelta_apply, hlm]
        · simp [discDelta_apply, hr]
      exact mul_ne_zero (h_nz ha ((hidem m).resolve_left hm))
        (h_nz hb ((hidem l).resolve_left hlnz)) (congrFun (hS_bij.injective hab0) j)
  choose σ hσ using hS_delta_supp
  have hσ_inj : Function.Injective σ := fun j₁ j₂ h12 ↦ by
    have hd := congrFun (hS_bij.injective (by rw [hσ, hσ, h12] :
      S (discDelta j₁ 1) = S (discDelta j₂ 1))) j₁
    by_contra hj; simp [discDelta_apply, hj] at hd
  have hσ_bij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ_inj
  let β : ZMod n → ℂ → ℂ := fun j c ↦ S (discDelta j c) (σ j)
  have hS_eval (x : ZMod n → ℂ) (j : ZMod n) : S x (σ j) = β j (x j) := by
    have hx : x * discDelta j 1 = discDelta j (x j) := by
      ext r; by_cases hr : r = j <;> simp [discDelta_apply, hr]
    have hm := congrFun (hS_mul x (discDelta j 1)) (σ j)
    rw [hx, hσ] at hm; simpa [β, discDelta_apply] using hm.symm
  have hS_delta (j : ZMod n) (c : ℂ) : S (discDelta j c) = discDelta (σ j) (β j c) := by
    have hx : discDelta j c * discDelta j 1 = discDelta j c := by
      ext r; by_cases hr : r = j <;> simp [discDelta_apply, hr]
    have hm := hS_mul (discDelta j c) (discDelta j 1); rw [hx, hσ] at hm; rw [hm]; ext r
    by_cases hr : r = σ j
    · subst hr; simp [β, discDelta_apply]
    · simp [discDelta_apply, hr]
  have hβ_one (j : ZMod n) : β j 1 = 1 := by simp [β, hσ, discDelta_apply]
  have hβ_zero (j : ZMod n) : β j 0 = 0 := by
    have h0 : discDelta j (0 : ℂ) = 0 := by ext r; simp [discDelta_apply]
    simp [β, h0, hS_zero]
  have hβ_mul (j : ZMod n) (c₁ c₂ : ℂ) : β j (c₁ * c₂) = β j c₁ * β j c₂ := by
    have hd : discDelta j (c₁ * c₂) = discDelta j c₁ * discDelta j c₂ := by
      ext r; by_cases hr : r = j <;> simp [discDelta_apply, hr]
    change S (discDelta j (c₁ * c₂)) (σ j) = S (discDelta j c₁) (σ j) * S (discDelta j c₂) (σ j)
    rw [hd]; exact congrFun (hS_mul (discDelta j c₁) (discDelta j c₂)) (σ j)
  have hconv_rel (l m : ZMod n) (u v : ℂ) :
      discDelta (σ (l + m)) (β (l + m) ((n : ℂ)⁻¹ * (u * v))) =
        discDelta (σ l + σ m) ((n : ℂ)⁻¹ * (β l u * β m v)) := by
    have h1 : (n : ℂ)⁻¹ • discScalarSelfConv (discDelta l u) (discDelta m v) =
        discDelta (l + m) ((n : ℂ)⁻¹ * (u * v)) := by
      rw [discScalarSelfConv_discDelta]; ext r; simp [discDelta_apply, mul_ite]
    have h2 : (n : ℂ)⁻¹ • discScalarSelfConv (S (discDelta l u)) (S (discDelta m v)) =
        discDelta (σ l + σ m) ((n : ℂ)⁻¹ * (β l u * β m v)) := by
      rw [hS_delta, hS_delta, discScalarSelfConv_discDelta]; ext r; simp [discDelta_apply, mul_ite]
    rw [← hS_delta, ← h1, hS_conv, h2]
  have hσ_add (l m : ZMod n) : σ (l + m) = σ l + σ m := by
    have hc := congrFun (hconv_rel l m (n : ℂ) 1) (σ (l + m))
    rw [mul_one, inv_mul_cancel₀ hn_ne, hβ_one] at hc
    by_contra hne; simp [discDelta_apply, hne] at hc
  have hσ_zero : σ 0 = 0 := by have h0 := hσ_add 0 0; rw [add_zero] at h0; linear_combination -h0
  obtain ⟨η, hη_val⟩ := exists_unit_of_add_bijective hσ_bij hσ_add
  have hβ_inv_n (l : ZMod n) : β l ((n : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
    have hc := congrFun (hconv_rel l 0 1 1) (σ (l + 0)); rw [hσ_add l 0] at hc
    simpa only [discDelta_apply, ↓reduceIte, add_zero, mul_one, hβ_one] using hc
  have hβ_indep (m : ZMod n) (u : ℂ) : β m u = β 0 u := by
    have hc := congrFun (hconv_rel 0 m u 1) (σ (0 + m)); rw [hσ_add 0 m] at hc
    simp only [discDelta_apply, ↓reduceIte, zero_add, mul_one, hβ_one] at hc
    rw [hβ_mul, hβ_inv_n] at hc; exact mul_left_cancel₀ (inv_ne_zero hn_ne) hc
  have hβ_add (c₁ c₂ : ℂ) : β 0 (c₁ + c₂) = β 0 c₁ + β 0 c₂ := by
    have h10 : (1 : ZMod n) ≠ 0 := one_ne_zero
    let x : ZMod n → ℂ := discDelta 0 c₁ + discDelta 1 c₂
    have hx_sum : ∑ j : ZMod n, x j = c₁ + c₂ := by
      change ∑ j : ZMod n, (discDelta 0 c₁ j + discDelta 1 c₂ j) = c₁ + c₂
      rw [Finset.sum_add_distrib, sum_discDelta, sum_discDelta]
    have hlhs : S ((n : ℂ)⁻¹ • discScalarSelfConv x 1) 0 = (n : ℂ)⁻¹ * β 0 (c₁ + c₂) := by
      conv_lhs => rw [← hσ_zero]
      rw [hS_eval, show ((n : ℂ)⁻¹ • discScalarSelfConv x 1) 0 = (n : ℂ)⁻¹ * (c₁ + c₂) by
        simp [discScalarSelfConv_apply, hx_sum], hβ_mul, hβ_inv_n]
    have hrhs : ((n : ℂ)⁻¹ • discScalarSelfConv (S x) (S 1)) 0 =
        (n : ℂ)⁻¹ * (β 0 c₁ + β 0 c₂) := by
      rw [hS_one]; simp only [Pi.smul_apply, discScalarSelfConv_apply, Pi.one_apply, mul_one,
        smul_eq_mul]; congr 1
      rw [show ∑ m : ZMod n, S x m = ∑ j : ZMod n, S x (σ j) from
        (Fintype.sum_equiv (Equiv.ofBijective σ hσ_bij) _ _ fun _ ↦ rfl).symm]
      simp_rw [hS_eval, hβ_indep]
      have hpair : ({0, 1} : Finset (ZMod n)).sum (fun j ↦ β 0 (x j)) = β 0 c₁ + β 0 c₂ := by
        rw [Finset.sum_pair h10.symm]; simp [x, discDelta_apply, h10, h10.symm]
      rw [← hpair]; refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [x, discDelta_apply, hj.1, hj.2, hβ_zero]
    have heq := congrFun (hS_conv x 1) 0; rw [hlhs, hrhs] at heq
    exact mul_left_cancel₀ (inv_ne_zero hn_ne) heq
  have hβ_cont : Continuous (β 0) := by
    have hEq : β 0 = fun c : ℂ ↦ T (fun _ ↦ (n : ℂ)⁻¹ * c) 0 := funext fun c ↦ by
      have hd : ZMod.dft (discConst ((n : ℂ)⁻¹ * c) : ZMod n → ℂ) = discDelta 0 c := by
        rw [dft_discConst_eq_discDelta, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
      calc β 0 c = S (discDelta 0 c) (σ 0) := rfl
        _ = T (fun _ ↦ (n : ℂ)⁻¹ * c) 0 := by rw [← hd, hσ_zero, ← hS_dft]; rfl
    rw [hEq]; exact ((continuous_apply 0).comp hT_cont).comp (continuous_const.mul continuous_id)
  rcases Complex.eq_id_or_conj_of_continuous_add_mul hβ_cont (hβ_one 0) hβ_add (hβ_mul 0) with
    hid | hconj
  · exact ⟨η, Or.inl fun a j ↦ by rw [← hη_val, ← hS_dft, hS_eval, hβ_indep, hid, id_eq]⟩
  · exact ⟨η, Or.inr fun a j ↦ by rw [← hη_val, ← hS_dft, hS_eval, hβ_indep, hconj]⟩

/-- Scalar discrete Jaming characterization of `ZMod.dft` on `ZMod n → ℂ` with coprime
frequency scaling `η ∈ Finset.Ico 1 n`. -/
theorem th_discrete_jaming {n : ℕ} [NeZero n] (hn : 1 < n)
    (T : (ZMod n → ℂ) → (ZMod n → ℂ)) (hT_bij : Function.Bijective T)
    (hT_cont : Continuous (fun c : ℂ ↦ T (fun _ ↦ c)))
    (hT_mul : ∀ a b : ZMod n → ℂ, T (a * b) = (n : ℂ)⁻¹ • discScalarSelfConv (T a) (T b))
    (hT_conv : ∀ a b : ZMod n → ℂ, T (discScalarSelfConv a b) = T a * T b) :
    ∃ η : ℕ, η ∈ Finset.Ico 1 n ∧ Nat.Coprime η n ∧
      ((∀ (a : ZMod n → ℂ) (j : ZMod n), T a ((η : ZMod n) * j) = ZMod.dft a j) ∨
       (∀ (a : ZMod n → ℂ) (j : ZMod n),
          T a ((η : ZMod n) * j) = starRingEnd ℂ (ZMod.dft a j))) := by
  obtain ⟨u, hu⟩ := th_discrete_jaming_unit hn T hT_bij hT_cont hT_mul hT_conv
  obtain ⟨η, hη_mem, hη_cop, hη_cast⟩ := unit_to_ico_coprime hn u
  exact ⟨η, hη_mem, hη_cop, by simpa only [hη_cast] using hu⟩

end ScalarDiscreteJaming

/-! ### Hilbert-Space-Valued Discrete Fourier Characterizations -/

section HilbertDiscreteCharacterization

private theorem conj_mul_self_eq_norm_sq (z : ℂ) :
    starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem hilbertBasis_ext {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) {v w : H} (h : ∀ k : ℕ, inner ℂ (e k) v = inner ℂ (e k) w) : v = w :=
  e.repr.injective (lp.ext (funext fun k ↦ by simpa only [HilbertBasis.repr_apply_apply] using h k))

private theorem inner_basis_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) (k : ℕ) : inner ℂ (e k) (e k) = (1 : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 k]; norm_num

private theorem basis_ne_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) (k : ℕ) : e k ≠ 0 := fun h0 ↦ by
  have hn := e.orthonormal.1 k; rw [h0, norm_zero] at hn; exact zero_ne_one hn

private theorem eq_inner_smul_of_ortho {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) (k : ℕ) {v : H} (h : ∀ l ≠ k, inner ℂ (e l) v = 0) :
    v = inner ℂ (e k) v • e k := by
  refine hilbertBasis_ext e fun l ↦ ?_
  by_cases hl : l = k
  · subst hl; rw [inner_smul_right, inner_basis_self, mul_one]
  · rw [h l hl, inner_smul_right, e.orthonormal.2 hl, mul_zero]

private noncomputable def diagLpLinear (u : ℕ → ℂ) (hu : ∀ k : ℕ, ‖u k‖ = 1) :
    lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun f := ⟨fun k ↦ u k * f k, (lp.memℓp f).mono' fun k ↦ by
    change ‖u k * f k‖ ≤ ‖f k‖; simp [hu k]⟩
  map_add' f g := by ext k; exact mul_add (u k) (f k) (g k)
  map_smul' c f := by ext k; exact mul_left_comm (u k) c (f k)

private noncomputable def diagUnitary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) (u : ℕ → ℂ) (hu : ∀ k : ℕ, ‖u k‖ = 1) : H ≃ₗᵢ[ℂ] H :=
  let hu_conj : ∀ k : ℕ, ‖starRingEnd ℂ (u k)‖ = 1 := fun k ↦ by simp [hu k]
  let eqv : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    LinearEquiv.ofLinearMap (diagLpLinear u hu) (diagLpLinear (fun k ↦ starRingEnd ℂ (u k)) hu_conj)
      (by ext f k; change u k * (starRingEnd ℂ (u k) * f k) = f k
          rw [← mul_assoc, mul_comm (u k), conj_mul_self_eq_norm_sq, hu k]; simp)
      (by ext f k; change starRingEnd ℂ (u k) * (u k * f k) = f k
          rw [← mul_assoc, conj_mul_self_eq_norm_sq, hu k]; simp)
  have hiso : ∀ f : lp (fun _ : ℕ ↦ ℂ) 2, ‖eqv f‖ = ‖f‖ := fun f ↦ by
    have hinner : inner ℂ (eqv f) (eqv f) = inner ℂ f f := by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; congr 1; ext k
      change inner ℂ (u k * f k) (u k * f k) = inner ℂ (f k) (f k)
      rw [RCLike.inner_apply, RCLike.inner_apply, map_mul,
        show u k * f k * (starRingEnd ℂ (u k) * starRingEnd ℂ (f k)) =
          (starRingEnd ℂ (u k) * u k) * (f k * starRingEnd ℂ (f k)) by ring,
        conj_mul_self_eq_norm_sq, hu k]; simp
    have hsq : ‖eqv f‖ ^ 2 = ‖f‖ ^ 2 := by
      simpa only [inner_self_eq_norm_sq] using congrArg RCLike.re hinner
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  (e.repr.trans ⟨eqv, hiso⟩).trans e.repr.symm

private theorem inner_diagUnitary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) (u : ℕ → ℂ) (hu : ∀ k : ℕ, ‖u k‖ = 1) (k : ℕ) (x : H) :
    inner ℂ (e k) (diagUnitary e u hu x) = u k * inner ℂ (e k) x := by
  rw [← e.repr_apply_apply, ← e.repr_apply_apply]
  change (e.repr (e.repr.symm (diagLpLinear u hu (e.repr x)))) k = u k * (e.repr x) k
  rw [LinearIsometryEquiv.apply_symm_apply]; rfl

private theorem diagUnitary_basis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) (u : ℕ → ℂ) (hu : ∀ k : ℕ, ‖u k‖ = 1) (k : ℕ) :
    diagUnitary e u hu (e k) = u k • e k := by
  refine hilbertBasis_ext e fun l ↦ ?_
  rw [inner_diagUnitary, inner_smul_right]
  by_cases hl : l = k
  · subst l; rfl
  · rw [e.orthonormal.2 hl, mul_zero, mul_zero]

private theorem discSum_eq {n : ℕ} [NeZero n] {H : Type*} [NormedAddCommGroup H]
    (a : ZMod n → H) : discSum a = ∑ j : ZMod n, a j := rfl

private theorem discDelta_ortho {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) (k : ℕ) (m : ZMod n) {r : ℕ} (hr : r ≠ k) :
    DiscOrthoTo (discDelta m (e k)) (e r) := fun l ↦ by
  by_cases hl : l = m <;> simp [discDelta_apply, hl, e.orthonormal.2 hr]

private theorem discTripleConv_coord_delta {n : ℕ} [NeZero n] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H) (k : ℕ) {a : ZMod n → H}
    (ha : ∀ r ≠ k, DiscOrthoTo a (e r)) (m r : ZMod n) :
    discScalarConv (discConv a (discDelta m (e k))) (discDelta r (e k)) =
      fun l ↦ a (l - (m + r)) := by
  have hconv (s : ZMod n) : discConv a (discDelta m (e k)) s = inner ℂ (e k) (a (s - m)) := by
    rw [discConv_apply, Finset.sum_eq_single (s - m)
      (fun t _ ht ↦ by simp [discDelta_apply, show s - t ≠ m from fun h ↦ ht (by rw [← h]; ring)])
      (fun hs ↦ absurd (Finset.mem_univ _) hs)]; simp [discDelta_apply]
  ext l; rw [discScalarConv_apply, Finset.sum_eq_single (l - r)
    (fun s _ hs ↦ by simp [discDelta_apply, show l - s ≠ r from fun h ↦ hs (by rw [← h]; ring)])
    (fun hl ↦ absurd (Finset.mem_univ _) hl), hconv]
  simp only [sub_sub_cancel, discDelta_apply, ↓reduceIte, sub_sub]
  exact (eq_inner_smul_of_ortho e k fun p hp ↦ ha p hp (l - (r + m))).symm.trans
    (by rw [add_comm r m])

private theorem discTripleConv_delta_any {n : ℕ} [NeZero n] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H) (b : ZMod n → H) (m : ZMod n) :
    discScalarConv (discConv (discDelta m (e 0)) (discDelta 0 (e 0))) b = fun l ↦ b (l - m) := by
  have hconv (s : ZMod n) :
      discConv (discDelta m (e 0)) (discDelta 0 (e 0)) s = if s = m then 1 else 0 := by
    rw [discConv_apply, Finset.sum_eq_single s
      (fun t _ ht ↦ by simp [discDelta_apply, sub_ne_zero.mpr (Ne.symm ht)])
      (fun hs ↦ absurd (Finset.mem_univ _) hs)]
    by_cases hs : s = m
    · subst s; simp [discDelta_apply, e.orthonormal.1 0]
    · simp [discDelta_apply, hs]
  ext l; rw [discScalarConv_apply, Finset.sum_eq_single m (fun s _ hs ↦ by rw [hconv]; simp [hs])
    (fun hm ↦ absurd (Finset.mem_univ _) hm), hconv]; simp

private theorem odd_add_self_eq_zero {n : ℕ} (hn_odd : Odd n) {x : ZMod n} (hx : x + x = 0) :
    x = 0 := by
  obtain ⟨q, hq⟩ := hn_odd
  have h2inv : ((q + 1 : ℕ) : ZMod n) * 2 = 1 := by
    have h0 : ((2 * q + 1 : ℕ) : ZMod n) = 0 := hq ▸ ZMod.natCast_self n
    push_cast at h0 ⊢; linear_combination h0
  calc x = (((q + 1 : ℕ) : ZMod n) * 2) * x := by rw [h2inv, one_mul]
    _ = ((q + 1 : ℕ) : ZMod n) * (x + x) := by ring
    _ = 0 := by rw [hx, mul_zero]

private theorem discTripleConv_smul_left {n : ℕ} [NeZero n] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (c : ℂ) (a b d : ZMod n → H) :
    discScalarConv (discConv (c • a) b) d = c • discScalarConv (discConv a b) d := by
  ext r; simp only [discScalarConv_apply, discConv_apply, Pi.smul_apply, inner_smul_right,
    ← Finset.mul_sum, mul_smul, ← Finset.smul_sum]

/-- Unified five-step characterization for scaled discrete triple-convolution operators
(`μ = 1` unscaled, and `μ = n` for composition with `ZMod.dft.symm`). -/
private theorem th_hilbert_discrete_scaled_unit {n : ℕ} [NeZero n] (hn : 1 < n) (hn_odd : Odd n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H)
    {μ : ℝ} (hμ : 0 < μ) (T : (ZMod n → H) → (ZMod n → H)) (hT_bij : Function.Bijective T)
    (hT_cont : ∀ k : ℕ, Continuous (fun c : ℂ ↦ T (discConst (c • e k))))
    (hT_const : ∀ k : ℕ, ∃ v : H, T (discConst (e k)) = discConst v)
    (hT_prod : ∀ a b c : ZMod n → H,
      T (discScalarMul (discProd a b) c) = discScalarMul (discProd (T a) (T b)) (T c))
    (hT_conv : ∀ a b c : ZMod n → H,
      T (discScalarConv (discConv a b) c) =
        ((μ : ℂ)⁻¹ ^ 2) • discScalarConv (discConv (T (((μ : ℂ) ^ 2) • a)) (T b)) (T c))
    (hT_ortho : ∀ (a : ZMod n → H) (k : ℕ), DiscOrthoTo a (e k) → DiscOrthoTo (T a) (e k)) :
    ∃ η : (ZMod n)ˣ,
      (∀ (a b : ZMod n → H) (j : ZMod n),
        inner ℂ (T b (η.val * j)) (T a (η.val * j)) = inner ℂ (b j) (a j)) ∨
      (∀ (a b : ZMod n → H) (j : ZMod n),
        inner ℂ (T b (η.val * j)) (T a (η.val * j)) = inner ℂ (a j) (b j)) := by
  have : Fact (1 < n) := ⟨hn⟩
  let M2 : ℂ := (μ : ℂ) ^ 2
  have hM2_ne : M2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hμ.ne')
  have hM_inv_sq : (μ : ℂ)⁻¹ ^ 2 = M2⁻¹ := inv_pow (μ : ℂ) 2
  have hM_cancel (x : ZMod n → H) : M2 • (M2⁻¹ • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ hM2_ne, one_smul]
  -- Step 1: Action on `0` and `discConst (e k)`, and diagonal unitary normalization
  have hT_zero : T 0 = 0 := funext fun j ↦ hilbertBasis_ext e fun k ↦ by
    simpa only [Pi.zero_apply, inner_zero_right] using hT_ortho 0 k (fun _ ↦ inner_zero_right _) j
  have hα_exists (k : ℕ) : ∃ c : ℂ, ‖c‖ = 1 ∧ T (discConst (e k)) = discConst (c • e k) := by
    obtain ⟨v, hv⟩ := hT_const k
    have hv_ortho (l : ℕ) (hl : l ≠ k) : inner ℂ (e l) v = 0 := by
      have hTc := hT_ortho (discConst (e k)) l (fun _ ↦ e.orthonormal.2 hl) 0
      rwa [hv, discConst_apply] at hTc
    let c : ℂ := inner ℂ (e k) v
    have hv_eq : v = c • e k := eq_inner_smul_of_ortho e k hv_ortho
    have hc_ne : c ≠ 0 := fun hc0 ↦ by
      have hT0 : T (discConst (e k)) = T 0 := by rw [hv, hv_eq, hc0, zero_smul, hT_zero]; rfl
      exact basis_ne_zero e k (congrFun (hT_bij.injective hT0) 0)
    have hprod_id : discScalarMul (discProd (discConst (e k)) (discConst (e k)))
        (discConst (e k)) = (discConst (e k) : ZMod n → H) := by
      ext j; simp [discScalarMul_apply, discProd_apply, discConst_apply, e.orthonormal.1 k]
    have hTp := congrFun (hT_prod (discConst (e k)) (discConst (e k)) (discConst (e k))) 0
    rw [hprod_id, hv, hv_eq] at hTp
    simp only [discConst_apply, discScalarMul_apply, discProd_apply, inner_smul_left,
      inner_smul_right, inner_basis_self, mul_one, smul_smul] at hTp
    have hcsq : c = c * starRingEnd ℂ c * c := by
      simpa only [inner_smul_right, inner_basis_self, mul_one] using congrArg (inner ℂ (e k)) hTp
    have h1 : starRingEnd ℂ c * c = 1 := mul_right_cancel₀ hc_ne (by linear_combination -hcsq)
    rw [conj_mul_self_eq_norm_sq] at h1
    have hsq : ‖c‖ ^ 2 = 1 ^ 2 := by simpa using Complex.ofReal_injective h1
    exact ⟨c, (sq_eq_sq₀ (norm_nonneg c) zero_le_one).mp hsq, hv.trans (congrArg discConst hv_eq)⟩
  choose α hα_norm hα_eq using hα_exists
  let W : H ≃ₗᵢ[ℂ] H := diagUnitary e (fun k ↦ starRingEnd ℂ (α k)) (fun k ↦ by simp [hα_norm k])
  let T₁ : (ZMod n → H) → (ZMod n → H) := fun a j ↦ W (T a j)
  have hT₁_bij : Function.Bijective T₁ :=
    Function.Bijective.comp ⟨fun f g h ↦ funext fun j ↦ W.injective (congrFun h j),
      fun g ↦ ⟨fun j ↦ W.symm (g j), funext fun j ↦ W.apply_symm_apply (g j)⟩⟩ hT_bij
  have hT₁_zero : T₁ 0 = 0 := by ext j; simp [T₁, hT_zero]
  have hT₁_basis (k : ℕ) : T₁ (discConst (e k)) = discConst (e k) := by
    ext j; simp only [T₁, hα_eq k, discConst_apply, map_smul]
    rw [diagUnitary_basis, smul_smul, mul_comm, conj_mul_self_eq_norm_sq, hα_norm k]; simp
  have hT₁_cont (k : ℕ) : Continuous (fun c : ℂ ↦ T₁ (discConst (c • e k))) :=
    (continuous_pi fun j ↦ W.continuous.comp (continuous_apply j)).comp (hT_cont k)
  have hT₁_prod (a b c : ZMod n → H) :
      T₁ (discScalarMul (discProd a b) c) = discScalarMul (discProd (T₁ a) (T₁ b)) (T₁ c) := by
    ext j; simp [T₁, hT_prod, discScalarMul_apply, discProd_apply, W.inner_map_map]
  have hT₁_conv (a b c : ZMod n → H) : T₁ (discScalarConv (discConv a b) c) =
      M2⁻¹ • discScalarConv (discConv (T₁ (M2 • a)) (T₁ b)) (T₁ c) := by
    ext j; dsimp only [M2] at hM_inv_sq ⊢
    simp only [T₁, hT_conv, hM_inv_sq, Pi.smul_apply, map_smul, discScalarConv_apply, map_sum,
      discConv_apply, W.inner_map_map]
  have hT₁_ortho_imp (a : ZMod n → H) (k : ℕ) (ha : DiscOrthoTo a (e k)) :
      DiscOrthoTo (T₁ a) (e k) := fun j ↦ by
    simp only [T₁, W, inner_diagUnitary, hT_ortho a k ha j, mul_zero]
  have hT₁_ortho_iff (a : ZMod n → H) (k : ℕ) : DiscOrthoTo (T₁ a) (e k) ↔ DiscOrthoTo a (e k) :=
    ⟨fun hTa j ↦ by
      have hTp : T₁ (discScalarMul (discProd a (discConst (e k))) (discConst (e k))) = T₁ 0 := by
        rw [hT₁_prod, hT₁_basis, hT₁_zero]
        ext l; simp [discScalarMul_apply, discProd_apply, discConst_apply, hTa l]
      simpa only [discScalarMul_apply, discProd_apply, discConst_apply, Pi.zero_apply,
        inner_smul_right, inner_basis_self, mul_one, inner_zero_right] using
        congrArg (inner ℂ (e k)) (congrFun (hT₁_bij.injective hTp) j),
      hT₁_ortho_imp a k⟩
  let Φ : ℂ → ZMod n → ℂ := fun c l ↦ inner ℂ (e 0) (T₁ (discConst (c • e 0)) l)
  have hT₁_smul (c : ℂ) (a : ZMod n → H) (l : ZMod n) : T₁ (c • a) l = Φ c l • T₁ a l := by
    have hid : c • a = discScalarMul (discProd (discConst (c • e 0)) (discConst (e 0))) a := by
      ext r; simp [discScalarMul_apply, discProd_apply, discConst_apply, inner_smul_right,
        e.orthonormal.1 0]
    have hTp := congrFun (hT₁_prod (discConst (c • e 0)) (discConst (e 0)) a) l
    rw [← hid, hT₁_basis] at hTp
    simpa [discScalarMul_apply, discProd_apply, discConst_apply] using hTp
  have hΦ_one (l : ZMod n) : Φ 1 l = 1 := by
    simp [Φ, one_smul, hT₁_basis, discConst_apply, e.orthonormal.1 0]
  have hΦ_zero (l : ZMod n) : Φ 0 l = 0 := by
    have h0 : (discConst ((0 : ℂ) • e 0) : ZMod n → H) = 0 := by ext; simp [discConst_apply]
    dsimp only [Φ]; rw [h0, hT₁_zero, Pi.zero_apply, inner_zero_right]
  have hΦ_mul (c₁ c₂ : ℂ) (l : ZMod n) : Φ (c₁ * c₂) l = Φ c₁ l * Φ c₂ l := by
    have h1 : T₁ ((c₁ * c₂) • discConst (e 0)) l = Φ (c₁ * c₂) l • e 0 := by
      rw [hT₁_smul, hT₁_basis, discConst_apply]
    have h2 : T₁ (c₁ • (c₂ • discConst (e 0))) l = (Φ c₁ l * Φ c₂ l) • e 0 := by
      rw [hT₁_smul, hT₁_smul, hT₁_basis, discConst_apply, smul_smul]
    rw [smul_smul] at h2
    simpa only [inner_smul_right, inner_basis_self, mul_one] using
      congrArg (inner ℂ (e 0)) (h1.symm.trans h2)
  -- Step 2: `T₁ (discDelta j (e k))` has singleton support and unit scalar `1`
  have hdelta_supp (k : ℕ) (j : ZMod n) :
      ∃ m : ZMod n, T₁ (discDelta j (e k)) = discDelta m (e k) := by
    have hcoord (m : ZMod n) :
        T₁ (discDelta j (e k)) m = inner ℂ (e k) (T₁ (discDelta j (e k)) m) • e k :=
      eq_inner_smul_of_ortho e k (fun r hr ↦ hT₁_ortho_imp _ r (discDelta_ortho e k j hr) m)
    have hne0 : T₁ (discDelta j (e k)) ≠ 0 := fun h0 ↦ by
      have hd := congrFun (hT₁_bij.injective (h0.trans hT₁_zero.symm)) j
      simp [discDelta_apply, basis_ne_zero e k] at hd
    obtain ⟨m, hm⟩ : ∃ m : ZMod n, T₁ (discDelta j (e k)) m ≠ 0 := by
      by_contra hall; push Not at hall; exact hne0 (funext hall)
    have h_nz {x : ZMod n → H} {r : ZMod n} (hx : T₁ x = discDelta r (e k))
        (hr_nz : T₁ (discDelta j (e k)) r ≠ 0) : inner ℂ (e k) (x j) ≠ 0 := fun h0 ↦ by
      have hp0 : discScalarMul (discProd x (discConst (e k))) (discDelta j (e k)) = 0 := by
        ext s; by_cases hs : s = j <;>
          simp [discScalarMul_apply, discProd_apply, discConst_apply, discDelta_apply, hs, h0]
      have hTp := congrFun (hT₁_prod x (discConst (e k)) (discDelta j (e k))) r
      rw [hp0, hT₁_zero, hx, hT₁_basis] at hTp
      simp only [Pi.zero_apply, discScalarMul_apply, discProd_apply, discConst_apply,
        discDelta_apply, ↓reduceIte, inner_basis_self, one_smul] at hTp
      exact hr_nz hTp.symm
    have huniq (l : ZMod n) (hlm : l ≠ m) : T₁ (discDelta j (e k)) l = 0 := by
      by_contra hlnz
      obtain ⟨a, ha⟩ := hT₁_bij.surjective (discDelta m (e k))
      obtain ⟨b, hb⟩ := hT₁_bij.surjective (discDelta l (e k))
      have hab0 : T₁ (discScalarMul (discProd a (discConst (e k))) b) = T₁ 0 := by
        rw [hT₁_prod, ha, hb, hT₁_basis, hT₁_zero]; ext r
        by_cases hr : r = l
        · subst hr; simp [discScalarMul_apply, discProd_apply, discDelta_apply, hlm]
        · simp [discScalarMul_apply, discDelta_apply, hr]
      have habj := congrFun (hT₁_bij.injective hab0) j
      simp only [discScalarMul_apply, discProd_apply, discConst_apply, Pi.zero_apply,
        smul_eq_zero] at habj
      exact habj.elim (h_nz ha hm) (fun hb0 ↦ h_nz hb hlnz (by simp [hb0]))
    let c := inner ℂ (e k) (T₁ (discDelta j (e k)) m)
    have hc_ne : c ≠ 0 := fun hc0 ↦ hm (by rw [hcoord m]; change c • e k = 0; rw [hc0, zero_smul])
    have hform : T₁ (discDelta j (e k)) = c • discDelta m (e k) := by
      ext r; by_cases hr : r = m
      · subst hr; simpa [discDelta_apply, c] using hcoord r
      · simp [discDelta_apply, hr, huniq r hr]
    have hid : discScalarMul (discProd (discDelta j (e k)) (discConst (e k)))
        (discDelta j (e k)) = discDelta j (e k) := by
      ext r; by_cases hr : r = j <;> simp [discScalarMul_apply, discProd_apply, discConst_apply,
        discDelta_apply, hr, e.orthonormal.1 k]
    have hTp := congrFun (hT₁_prod (discDelta j (e k)) (discConst (e k)) (discDelta j (e k))) m
    rw [hid, hform, hT₁_basis] at hTp
    simp only [Pi.smul_apply, discDelta_apply, ↓reduceIte, discScalarMul_apply, discProd_apply,
      discConst_apply, inner_smul_right, inner_basis_self, mul_one, smul_smul] at hTp
    have hi := congrArg (inner ℂ (e k)) hTp
    simp only [inner_smul_right, inner_basis_self, mul_one] at hi
    have hci : c = 1 := mul_right_cancel₀ hc_ne (by linear_combination -hi)
    exact ⟨m, by rw [hform, hci, one_smul]⟩
  choose σ_k hσ_k using hdelta_supp
  let σ : ZMod n → ZMod n := σ_k 0
  have hσ_all (k : ℕ) (j : ZMod n) : T₁ (discDelta j (e k)) = discDelta (σ j) (e k) := by
    have hid : discScalarMul (discProd (discDelta j (e 0)) (discConst (e 0)))
        (discDelta j (e k)) = discDelta j (e k) := by
      ext r; by_cases hr : r = j <;> simp [discScalarMul_apply, discProd_apply, discConst_apply,
        discDelta_apply, hr, e.orthonormal.1 0]
    have hTp := congrFun (hT₁_prod (discDelta j (e 0)) (discConst (e 0)) (discDelta j (e k)))
      (σ_k k j)
    rw [hid, hσ_k 0 j, hσ_k k j, hT₁_basis] at hTp
    have h_eq : σ_k k j = σ j := by
      by_contra hne; simp [σ, discScalarMul_apply, discProd_apply, discConst_apply,
        discDelta_apply, hne, basis_ne_zero e k] at hTp
    rw [hσ_k k j, h_eq]
  -- Step 3 & Step 4: `σ 0 = 0` via `Odd n`, `Φ M2⁻¹ = M2⁻¹`, and `σ j = η.val * j`
  have hstep3_rel (m : ZMod n) :
      Φ M2⁻¹ m • discDelta m (e 0) = M2⁻¹ • discDelta (m + (σ 0 + σ 0)) (e 0) := by
    obtain ⟨a, ha⟩ := hT₁_bij.surjective (discDelta m (e 0))
    have ha_ortho (r : ℕ) (hr : r ≠ 0) : DiscOrthoTo (M2⁻¹ • a) (e r) := fun l ↦ by
      simp [inner_smul_right, (hT₁_ortho_iff a r).mp (ha ▸ discDelta_ortho e 0 m hr) l]
    have hid := discTripleConv_coord_delta e 0 ha_ortho 0 0; simp only [add_zero, sub_zero] at hid
    have hTc := hT₁_conv (M2⁻¹ • a) (discDelta 0 (e 0)) (discDelta 0 (e 0))
    rw [hid, hM_cancel, ha, hσ_all 0 0,
      discTripleConv_coord_delta e 0 (fun _ hr ↦ discDelta_ortho e 0 m hr)] at hTc
    ext l; have hl := congrFun hTc l; rw [hT₁_smul, ha] at hl
    by_cases hlm : l = m
    · subst l
      by_cases hs : σ 0 + σ 0 = 0
      · simpa [discDelta_apply, hs] using hl
      · simpa [discDelta_apply, show m - (σ 0 + σ 0) ≠ m from fun h ↦ hs (by linear_combination -h),
          show m ≠ m + (σ 0 + σ 0) from fun h ↦ hs (by linear_combination -h)] using hl
    · by_cases hls : l - (σ 0 + σ 0) = m
      · have hl2 : l = m + (σ 0 + σ 0) := by linear_combination hls
        simpa [discDelta_apply, hl2, show σ 0 + σ 0 ≠ 0 from
          fun h0 ↦ hlm (by rw [hl2, h0, add_zero])] using hl
      · simp [discDelta_apply, hlm,
          show l ≠ m + (σ 0 + σ 0) from fun h ↦ hls (by rw [h, add_sub_cancel_right])]
  have hσ_zero : σ 0 = 0 := by
    have h0 := congrFun (hstep3_rel 0) (σ 0 + σ 0); rw [zero_add] at h0
    refine odd_add_self_eq_zero hn_odd ?_; by_contra hne
    simp only [Pi.smul_apply, discDelta_apply, hne, ↓reduceIte, smul_zero] at h0
    exact (smul_eq_zero.mp h0.symm).elim (inv_ne_zero hM2_ne) (basis_ne_zero e 0)
  have hΦ_M2inv (m : ZMod n) : Φ M2⁻¹ m = M2⁻¹ := by
    simpa only [hσ_zero, add_zero, Pi.smul_apply, discDelta_apply, ↓reduceIte, inner_smul_right,
      inner_basis_self, mul_one] using congrArg (inner ℂ (e 0)) (congrFun (hstep3_rel m) m)
  have hσ_add (l m : ZMod n) : σ (l + m) = σ l + σ m := by
    have ha_ortho (r : ℕ) (hr : r ≠ 0) : DiscOrthoTo (M2⁻¹ • discDelta l (e 0)) (e r) := fun p ↦ by
      rw [Pi.smul_apply, inner_smul_right, discDelta_ortho e 0 l hr p, mul_zero]
    have hid := discTripleConv_coord_delta e 0 ha_ortho m 0
    have hTc := hT₁_conv (M2⁻¹ • discDelta l (e 0)) (discDelta m (e 0)) (discDelta 0 (e 0))
    rw [hM_cancel, hσ_all 0 l, hσ_all 0 m, hσ_all 0 0, hσ_zero,
      discTripleConv_coord_delta e 0 (fun _ hr ↦ discDelta_ortho e 0 (σ l) hr)] at hTc
    have heval := congrFun hTc (σ (l + m))
    have heq_fn : (fun r ↦ (M2⁻¹ • discDelta l (e 0)) (r - (m + 0))) =
        M2⁻¹ • discDelta (l + m) (e 0) := by
      ext r; simp only [add_zero, Pi.smul_apply, discDelta_apply, smul_ite, smul_zero]
      by_cases hr : r - m = l
      · simp [show r = l + m by linear_combination hr]
      · simp [hr, show r ≠ l + m from fun h ↦ hr (by rw [h, add_sub_cancel_right])]
    have hlhs : T₁ (discScalarConv (discConv (M2⁻¹ • discDelta l (e 0)) (discDelta m (e 0)))
        (discDelta 0 (e 0))) (σ (l + m)) = M2⁻¹ • e 0 := by
      rw [hid, heq_fn, hT₁_smul, hΦ_M2inv, hσ_all 0 (l + m)]; simp [discDelta_apply]
    rw [hlhs] at heval; by_contra hne
    have hrhs : σ (l + m) - (σ m + 0) ≠ σ l := fun h ↦ hne (by linear_combination h)
    simp only [Pi.smul_apply, discDelta_apply, hrhs, ↓reduceIte, smul_zero] at heval
    exact (smul_eq_zero.mp heval).elim (inv_ne_zero hM2_ne) (basis_ne_zero e 0)
  have hσ_inj : Function.Injective σ := fun j₁ j₂ h12 ↦ by
    have hd := congrFun (hT₁_bij.injective (by rw [hσ_all, hσ_all, h12] :
      T₁ (discDelta j₁ (e 0)) = T₁ (discDelta j₂ (e 0)))) j₁
    by_contra hj; simp [discDelta_apply, hj, basis_ne_zero e 0] at hd
  have hσ_bij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ_inj
  obtain ⟨η, hη_val⟩ := exists_unit_of_add_bijective hσ_bij hσ_add
  -- Step 5: Translation covariance, multiplicative character `β`, `α = 1`, and isometry
  have hT₁_shift (b : ZMod n → H) (m l : ZMod n) :
      T₁ (fun r ↦ b (r - m)) l = T₁ b (l - η.val * m) := by
    have hid : discScalarConv (discConv (M2⁻¹ • discDelta m (e 0)) (discDelta 0 (e 0))) b =
        M2⁻¹ • fun r ↦ b (r - m) := by rw [discTripleConv_smul_left, discTripleConv_delta_any]
    have hTc := congrFun (hT₁_conv (M2⁻¹ • discDelta m (e 0)) (discDelta 0 (e 0)) b) l
    rw [hid, hT₁_smul, hΦ_M2inv, hM_cancel, hσ_all 0 m, hσ_all 0 0, hσ_zero, hη_val,
      discTripleConv_delta_any] at hTc
    exact smul_right_injective H (inv_ne_zero hM2_ne) hTc
  have hT₁_const_map (v : H) (l : ZMod n) : T₁ (discConst v) l = T₁ (discConst v) 0 := by
    have hsh := hT₁_shift (discConst v) ((η⁻¹).val * l) l
    rwa [show η.val * ((η⁻¹).val * l) = l by
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul], sub_self] at hsh
  let β : ℂ → ℂ := fun c ↦ Φ c 0
  have hΦ_const (c : ℂ) (l : ZMod n) : Φ c l = β c := by
    dsimp only [Φ, β]; rw [hT₁_const_map (c • e 0) l]
  have hT₁_smul_β (c : ℂ) (a : ZMod n → H) : T₁ (c • a) = β c • T₁ a := by
    ext l; rw [hT₁_smul, hΦ_const]; rfl
  have hinner_zero (a b : ZMod n → H) : inner ℂ (T₁ b 0) (T₁ a 0) = β (inner ℂ (b 0) (a 0)) := by
    have hid : discScalarMul (discProd a b) (discDelta 0 (e 0)) =
        inner ℂ (b 0) (a 0) • discDelta 0 (e 0) := by
      ext r; by_cases hr : r = 0 <;> simp [discScalarMul_apply, discProd_apply, discDelta_apply, hr]
    have hTp := congrArg (inner ℂ (e 0)) (congrFun (hT₁_prod a b (discDelta 0 (e 0))) 0)
    rw [hid, hT₁_smul_β, hσ_all 0 0, hσ_zero] at hTp
    simpa only [Pi.smul_apply, discScalarMul_apply, discProd_apply, discDelta_apply, ↓reduceIte,
      neg_zero, inner_smul_right, inner_basis_self, mul_one] using hTp.symm
  have hinner_all (a b : ZMod n → H) (j : ZMod n) :
      inner ℂ (T₁ b (η.val * j)) (T₁ a (η.val * j)) = β (inner ℂ (b j) (a j)) := by
    have hz := hinner_zero (fun r ↦ a (r - -j)) (fun r ↦ b (r - -j))
    rw [hT₁_shift a (-j) 0, hT₁_shift b (-j) 0] at hz
    simpa only [zero_sub, mul_neg, neg_neg] using hz
  have hβ_cont : Continuous β :=
    (innerSL ℂ (e 0)).continuous.comp ((continuous_apply 0).comp (hT₁_cont 0))
  have hβ_mul (c₁ c₂ : ℂ) : β (c₁ * c₂) = β c₁ * β c₂ := hΦ_mul c₁ c₂ 0
  have hβ_inj : Function.Injective β := fun c₁ c₂ h12 ↦ by
    have hT12 : T₁ (discConst (c₁ • e 0)) = T₁ (discConst (c₂ • e 0)) := by
      change T₁ (c₁ • discConst (e 0)) = T₁ (c₂ • discConst (e 0))
      rw [hT₁_smul_β, hT₁_smul_β, h12]
    simpa only [discConst_apply, inner_smul_right, inner_basis_self, mul_one] using
      congrArg (inner ℂ (e 0)) (congrFun (hT₁_bij.injective hT12) 0)
  obtain ⟨α_exp, k_exp, _, hk_exp, hβ_form⟩ :=
    Complex.eq_unit_pow_mul_norm_cpow_of_continuous_mul_injective hβ_cont hβ_inj hβ_mul
  have hβ_pos_real (r : ℝ) (hr : 0 < r) : β (r : ℂ) = ((r : ℂ) ^ α_exp) := by
    have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    rw [hβ_form (r : ℂ), ite_eq_right_iff.mpr fun h ↦ absurd h hne, Complex.norm_real,
      Real.norm_of_nonneg hr.le, div_self hne, one_zpow, one_mul]
  have hα_im : α_exp.im = 0 := by
    by_contra him
    let s : ℝ := Real.pi / (2 * |α_exp.im|)
    let r : ℝ := Real.exp (s / 2)
    have hrr : ((r : ℂ) * (r : ℂ)) = ((Real.exp s : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_halves]
    have his := hinner_zero (discConst ((r : ℂ) • e 0)) (discConst ((r : ℂ) • e 0))
    have hlhs_im : (inner ℂ (T₁ (discConst ((r : ℂ) • e 0)) 0)
        (T₁ (discConst ((r : ℂ) • e 0)) 0)).im = 0 :=
      Complex.conj_eq_iff_im.mp (inner_conj_symm _ _)
    have h_inner_r : inner ℂ (discConst ((r : ℂ) • e 0) (0 : ZMod n))
        (discConst ((r : ℂ) • e 0) (0 : ZMod n)) = ((Real.exp s : ℝ) : ℂ) := by
      simp only [discConst_apply, inner_smul_left, inner_smul_right, inner_basis_self, mul_one,
        conj_ofReal, hrr]
    rw [h_inner_r, hβ_pos_real (Real.exp s) (Real.exp_pos s),
      cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos s).ne'),
      ← ofReal_log (Real.exp_nonneg s), Real.log_exp] at his
    have hrhs_im := congrArg Complex.im his
    rw [hlhs_im, exp_im, show ((s : ℂ) * α_exp).im = s * α_exp.im by simp] at hrhs_im
    have hsin_ne : Real.sin (s * α_exp.im) ≠ 0 := by
      rcases lt_or_gt_of_ne him with hneg | hpos
      · rw [show s * α_exp.im = -(Real.pi / 2) by
          dsimp [s]; rw [abs_of_neg hneg]; field_simp [him],
          Real.sin_neg, Real.sin_pi_div_two]; norm_num
      · rw [show s * α_exp.im = Real.pi / 2 by
          dsimp [s]; rw [abs_of_pos hpos]; field_simp [him], Real.sin_pi_div_two]; norm_num
    exact mul_ne_zero (Real.exp_pos _).ne' hsin_ne hrhs_im.symm
  have hα_real : α_exp = (α_exp.re : ℂ) := by apply Complex.ext <;> simp [hα_im]
  -- Evaluate on `a₁ = δ_0^{e 0} + δ_1^{e 0}` (`t = 1`) to force `α_exp = 1`
  have hsum_id (a : ZMod n → H) :
      discScalarConv (discConv a (discConst (e 0))) (discDelta 0 (e 0)) =
        discScalarMul (discProd (discConst (discSum a)) (discConst (e 0))) (discConst (e 0)) := by
    ext j
    have hc (s : ZMod n) : discConv a (discConst (e 0)) s = inner ℂ (e 0) (discSum a) := by
      simp [discConv_apply, discConst_apply, discSum_eq, inner_sum]
    rw [discScalarConv_apply, Finset.sum_eq_single j
      (fun s _ hs ↦ by simp [discDelta_apply, sub_ne_zero.mpr (Ne.symm hs)])
      (fun hj ↦ absurd (Finset.mem_univ _) hj), hc]
    simp [discDelta_apply, discScalarMul_apply, discProd_apply, discConst_apply]
  have hsum_T₁ (a : ZMod n → H) :
      inner ℂ (e 0) (discSum (T₁ a)) = inner ℂ (e 0) (T₁ (discConst (discSum a)) 0) := by
    have hTc := congrArg (inner ℂ (e 0))
      (congrFun (hT₁_conv (M2⁻¹ • a) (discConst (e 0)) (discDelta 0 (e 0))) 0)
    rw [discTripleConv_smul_left, hsum_id a, hT₁_smul_β, hM_cancel, hT₁_basis, hσ_all 0 0,
      hσ_zero, hsum_id (T₁ a), hT₁_prod, hT₁_basis] at hTc
    have hβ_M2inv : β M2⁻¹ = M2⁻¹ := hΦ_M2inv 0
    simp only [Pi.smul_apply, hβ_M2inv, discScalarMul_apply, discProd_apply, discConst_apply,
      inner_basis_self, mul_one, inner_smul_right] at hTc
    exact mul_left_cancel₀ (inv_ne_zero hM2_ne) hTc.symm
  let a₁ : ZMod n → H := discDelta 0 (e 0) + discDelta 1 (e 0)
  have h10 : (1 : ZMod n) ≠ 0 := one_ne_zero
  have hsum_a₁ : discSum a₁ = (2 : ℂ) • e 0 := by
    change ∑ j : ZMod n, (discDelta 0 (e 0) j + discDelta 1 (e 0) j) = (2 : ℂ) • e 0
    rw [Finset.sum_add_distrib, sum_discDelta, sum_discDelta, two_smul]
  have hsum_Ta₁ : inner ℂ (e 0) (discSum (T₁ a₁)) = 2 := by
    rw [discSum_eq, inner_sum, show ∑ m : ZMod n, inner ℂ (e 0) (T₁ a₁ m) =
        ∑ j : ZMod n, inner ℂ (e 0) (T₁ a₁ (η.val * j)) from
      (Fintype.sum_equiv (Equiv.ofBijective σ hσ_bij)
        (fun j ↦ inner ℂ (e 0) (T₁ a₁ (η.val * j))) (fun m ↦ inner ℂ (e 0) (T₁ a₁ m)) fun j ↦ by
        change inner ℂ (e 0) (T₁ a₁ (η.val * j)) = inner ℂ (e 0) (T₁ a₁ (σ j)); rw [hη_val]).symm]
    have hterm (j : ZMod n) : inner ℂ (e 0) (T₁ a₁ (η.val * j)) = β (inner ℂ (e 0) (a₁ j)) := by
      have hi := hinner_all a₁ (discConst (e 0)) j
      rwa [hT₁_basis, discConst_apply, discConst_apply] at hi
    simp_rw [hterm]
    have hβ1 : β 1 = 1 := hΦ_one 0
    have hβ0 : β 0 = 0 := hΦ_zero 0
    have hpair : ({0, 1} : Finset (ZMod n)).sum (fun j ↦ β (inner ℂ (e 0) (a₁ j))) = 2 := by
      rw [Finset.sum_pair h10.symm]
      simp only [a₁, Pi.add_apply, discDelta_apply, ↓reduceIte, h10, h10.symm, add_zero, zero_add,
        inner_basis_self, hβ1]
      norm_num
    rw [← hpair]; refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [a₁, discDelta_apply, hj.1, hj.2, hβ0]
  have hβ2 : β 2 = 2 := by
    have hs := hsum_T₁ a₁; rw [hsum_Ta₁, hsum_a₁] at hs
    change 2 = inner ℂ (e 0) (T₁ ((2 : ℂ) • discConst (e 0)) 0) at hs
    rw [hT₁_smul_β, hT₁_basis] at hs
    simpa only [Pi.smul_apply, discConst_apply, inner_smul_right, inner_basis_self,
      mul_one] using hs.symm
  have hα_eq_one : α_exp = 1 := by
    have h2 : (((2 : ℝ) ^ α_exp.re : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by
      rw [ofReal_cpow zero_le_two, ← hα_real, ← hβ_pos_real 2 zero_lt_two]; simpa using hβ2
    have h2r : (2 : ℝ) ^ α_exp.re = (2 : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_one]; exact Complex.ofReal_injective h2
    rw [hα_real, (Real.rpow_right_inj zero_lt_two (by norm_num)).mp h2r, Complex.ofReal_one]
  rcases hk_exp with hk1 | hkm1
  · refine ⟨η, Or.inl fun a b j ↦ ?_⟩
    have hβ_id (c : ℂ) : β c = c := by
      rw [hβ_form c, hk1, hα_eq_one]
      by_cases hc : c = 0
      · simp [hc]
      · simp [hc, cpow_one, div_mul_cancel₀ c
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc))]
    exact (W.inner_map_map _ _).symm.trans ((hinner_all a b j).trans (hβ_id _))
  · refine ⟨η, Or.inr fun a b j ↦ ?_⟩
    have hβ_conj (c : ℂ) : β c = starRingEnd ℂ c := by
      rw [hβ_form c, hkm1, hα_eq_one]
      by_cases hc : c = 0
      · simp [hc]
      · simp only [hc, ↓reduceIte, zpow_neg, zpow_one, inv_div, cpow_one]
        calc ((‖c‖ : ℂ) / c) * (‖c‖ : ℂ) = ((‖c‖ ^ 2 : ℝ) : ℂ) / c := by push_cast; ring
          _ = (starRingEnd ℂ c * c) / c := by rw [conj_mul_self_eq_norm_sq]
          _ = starRingEnd ℂ c := mul_div_cancel_right₀ _ hc
    exact (W.inner_map_map _ _).symm.trans
      ((hinner_all a b j).trans ((hβ_conj _).trans (inner_conj_symm _ _)))

/-- Unit-indexed characterization of bijections on `ZMod n → H` preserving discrete triple
products, discrete triple convolutions, and basis orthogonality for odd `n > 1`. -/
theorem th_T4_4_unit {n : ℕ} [NeZero n] (hn : 1 < n) (hn_odd : Odd n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H)
    (T : (ZMod n → H) → (ZMod n → H)) (hT_bij : Function.Bijective T)
    (hT_cont : ∀ k : ℕ, Continuous (fun c : ℂ ↦ T (discConst (c • e k))))
    (hT_const : ∀ k : ℕ, ∃ v : H, T (discConst (e k)) = discConst v)
    (hT_prod : ∀ a b c : ZMod n → H,
      T (discScalarMul (discProd a b) c) = discScalarMul (discProd (T a) (T b)) (T c))
    (hT_conv : ∀ a b c : ZMod n → H,
      T (discScalarConv (discConv a b) c) = discScalarConv (discConv (T a) (T b)) (T c))
    (hT_ortho : ∀ (a : ZMod n → H) (k : ℕ), DiscOrthoTo a (e k) → DiscOrthoTo (T a) (e k)) :
    ∃ η : (ZMod n)ˣ,
      (∀ (a b : ZMod n → H) (j : ZMod n),
        inner ℂ (T b (η.val * j)) (T a (η.val * j)) = inner ℂ (b j) (a j)) ∨
      (∀ (a b : ZMod n → H) (j : ZMod n),
        inner ℂ (T b (η.val * j)) (T a (η.val * j)) = inner ℂ (a j) (b j)) :=
  th_hilbert_discrete_scaled_unit hn hn_odd e zero_lt_one T hT_bij hT_cont hT_const
    hT_prod (fun a b c ↦ by simpa using hT_conv a b c) hT_ortho

/-- Characterization of bijections on `ZMod n → H` preserving discrete triple products,
convolutions, and basis orthogonality for odd `n > 1`, with coprime `η ∈ Finset.Ico 1 n`. -/
theorem th_T4_4 {n : ℕ} [NeZero n] (hn : 1 < n) (hn_odd : Odd n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H)
    (T : (ZMod n → H) → (ZMod n → H)) (hT_bij : Function.Bijective T)
    (hT_cont : ∀ k : ℕ, Continuous (fun c : ℂ ↦ T (discConst (c • e k))))
    (hT_const : ∀ k : ℕ, ∃ v : H, T (discConst (e k)) = discConst v)
    (hT_prod : ∀ a b c : ZMod n → H,
      T (discScalarMul (discProd a b) c) = discScalarMul (discProd (T a) (T b)) (T c))
    (hT_conv : ∀ a b c : ZMod n → H,
      T (discScalarConv (discConv a b) c) = discScalarConv (discConv (T a) (T b)) (T c))
    (hT_ortho : ∀ (a : ZMod n → H) (k : ℕ), DiscOrthoTo a (e k) → DiscOrthoTo (T a) (e k)) :
    ∃ η : ℕ, η ∈ Finset.Ico 1 n ∧ Nat.Coprime η n ∧
      ((∀ (a b : ZMod n → H) (j : ZMod n),
          inner ℂ (T b ((η : ZMod n) * j)) (T a ((η : ZMod n) * j)) = inner ℂ (b j) (a j)) ∨
       (∀ (a b : ZMod n → H) (j : ZMod n),
          inner ℂ (T b ((η : ZMod n) * j)) (T a ((η : ZMod n) * j)) = inner ℂ (a j) (b j))) := by
  obtain ⟨u, hu⟩ := th_T4_4_unit hn hn_odd e T hT_bij hT_cont hT_const hT_prod hT_conv hT_ortho
  obtain ⟨η, hη_mem, hη_cop, hη_cast⟩ := unit_to_ico_coprime hn u
  exact ⟨η, hη_mem, hη_cop, by simpa only [hη_cast] using hu⟩

/-- Unit-indexed inner-product characterization of `ZMod.dft` on `ZMod n → H` for odd `n > 1`. -/
theorem th_main_discrete_unit {n : ℕ} [NeZero n] (hn : 1 < n) (hn_odd : Odd n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H)
    (U : (ZMod n → H) → (ZMod n → H)) (hU_bij : Function.Bijective U)
    (hU_cont : ∀ k : ℕ, Continuous (fun c : ℂ ↦ U (c • discDelta 0 (e k))))
    (hU_const : ∀ k : ℕ, ∃ v : H, U (discDelta 0 (e k)) = discConst v)
    (hU_prod : ∀ a b c : ZMod n → H, U (discScalarMul (discProd a b) c) =
      ((n : ℂ)⁻¹ ^ 2) • discScalarConv (discConv (U a) (U b)) (U c))
    (hU_conv : ∀ a b c : ZMod n → H,
      U (discScalarConv (discConv a b) c) = discScalarMul (discProd (U a) (U b)) (U c))
    (hU_ortho : ∀ (a : ZMod n → H) (k : ℕ), DiscOrthoTo a (e k) → DiscOrthoTo (U a) (e k)) :
    ∃ η : (ZMod n)ˣ,
      (∀ (a b : ZMod n → H) (j : ZMod n),
        inner ℂ (U b (η.val * j)) (U a (η.val * j)) = inner ℂ (ZMod.dft b j) (ZMod.dft a j)) ∨
      (∀ (a b : ZMod n → H) (j : ZMod n),
        inner ℂ (U b (η.val * j)) (U a (η.val * j)) = inner ℂ (ZMod.dft a j) (ZMod.dft b j)) := by
  let T : (ZMod n → H) → (ZMod n → H) := fun x ↦ U (ZMod.dft.symm x)
  have hT_bij : Function.Bijective T := hU_bij.comp ZMod.dft.symm.bijective
  have hT_cont (k : ℕ) : Continuous (fun c : ℂ ↦ T (discConst (c • e k))) := by
    have hEq : (fun c : ℂ ↦ T (discConst (c • e k))) = fun c : ℂ ↦ U (c • discDelta 0 (e k)) := by
      ext c j; have hd : discDelta (0 : ZMod n) (c • e k) = c • discDelta 0 (e k) := by
        ext r; simp [discDelta_apply, smul_ite]
      simp only [T, dft_symm_discConst, hd]
    rw [hEq]; exact hU_cont k
  have hT_const (k : ℕ) : ∃ v : H, T (discConst (e k)) = discConst v := by
    simpa only [T, dft_symm_discConst] using hU_const k
  have hT_prod (x y z : ZMod n → H) :
      T (discScalarMul (discProd x y) z) = discScalarMul (discProd (T x) (T y)) (T z) := by
    have hd : ZMod.dft.symm (discScalarMul (discProd x y) z) =
        discScalarConv (discConv (ZMod.dft.symm x) (ZMod.dft.symm y)) (ZMod.dft.symm z) :=
      ZMod.dft.injective (by simp [th_dis_conv_to_pro])
    dsimp only [T]; rw [hd, hU_conv]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hT_conv (x y z : ZMod n → H) : T (discScalarConv (discConv x y) z) =
      (((n : ℝ) : ℂ)⁻¹ ^ 2) •
        discScalarConv (discConv (T ((((n : ℝ) : ℂ) ^ 2) • x)) (T y)) (T z) := by
    have hd : ZMod.dft.symm (discScalarConv (discConv x y) z) =
        discScalarMul (discProd (ZMod.dft.symm (((n : ℂ) ^ 2) • x)) (ZMod.dft.symm y))
          (ZMod.dft.symm z) := ZMod.dft.injective <| by
      rw [ZMod.dft.apply_symm_apply, th_dis_pro_to_conv, ZMod.dft.apply_symm_apply,
        ZMod.dft.apply_symm_apply, ZMod.dft.apply_symm_apply, discTripleConv_smul_left,
        smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hn_ne), one_smul]
    simp only [Complex.ofReal_natCast, T]; rw [hd, hU_prod]
  have hT_ortho (x : ZMod n → H) (k : ℕ) (hx : DiscOrthoTo x (e k)) : DiscOrthoTo (T x) (e k) := by
    have hsymm : ZMod.dft.symm x = (n : ℂ)⁻¹ • fun l ↦ ZMod.dft x (-l) := ZMod.dft.injective <| by
      rw [ZMod.dft.apply_symm_apply, map_smul]; ext l
      rw [Pi.smul_apply, ZMod.dft_comp_neg, ZMod.dft_dft]; simp [smul_smul, inv_mul_cancel₀ hn_ne]
    refine hU_ortho _ k fun j ↦ ?_
    rw [hsymm, Pi.smul_apply, ZMod.dft_apply, inner_smul_right, inner_sum]
    simp [inner_smul_right, hx _]
  obtain ⟨η, hη | hη⟩ := th_hilbert_discrete_scaled_unit hn hn_odd e hn_pos T hT_bij hT_cont
    hT_const hT_prod hT_conv hT_ortho
  · exact ⟨η, Or.inl fun a b j ↦ by simpa [T] using hη (ZMod.dft a) (ZMod.dft b) j⟩
  · exact ⟨η, Or.inr fun a b j ↦ by simpa [T] using hη (ZMod.dft a) (ZMod.dft b) j⟩

/-- Inner-product characterization of `ZMod.dft` on `ZMod n → H` for odd `n > 1`, with coprime
frequency scaling `η ∈ Finset.Ico 1 n`. -/
theorem th_main_discrete {n : ℕ} [NeZero n] (hn : 1 < n) (hn_odd : Odd n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H)
    (U : (ZMod n → H) → (ZMod n → H)) (hU_bij : Function.Bijective U)
    (hU_cont : ∀ k : ℕ, Continuous (fun c : ℂ ↦ U (c • discDelta 0 (e k))))
    (hU_const : ∀ k : ℕ, ∃ v : H, U (discDelta 0 (e k)) = discConst v)
    (hU_prod : ∀ a b c : ZMod n → H, U (discScalarMul (discProd a b) c) =
      ((n : ℂ)⁻¹ ^ 2) • discScalarConv (discConv (U a) (U b)) (U c))
    (hU_conv : ∀ a b c : ZMod n → H,
      U (discScalarConv (discConv a b) c) = discScalarMul (discProd (U a) (U b)) (U c))
    (hU_ortho : ∀ (a : ZMod n → H) (k : ℕ), DiscOrthoTo a (e k) → DiscOrthoTo (U a) (e k)) :
    ∃ η : ℕ, η ∈ Finset.Ico 1 n ∧ Nat.Coprime η n ∧
      ((∀ (a b : ZMod n → H) (j : ZMod n),
          inner ℂ (U b ((η : ZMod n) * j)) (U a ((η : ZMod n) * j)) =
            inner ℂ (ZMod.dft b j) (ZMod.dft a j)) ∨
       (∀ (a b : ZMod n → H) (j : ZMod n),
          inner ℂ (U b ((η : ZMod n) * j)) (U a ((η : ZMod n) * j)) =
            inner ℂ (ZMod.dft a j) (ZMod.dft b j))) := by
  obtain ⟨u, hu⟩ :=
    th_main_discrete_unit hn hn_odd e U hU_bij hU_cont hU_const hU_prod hU_conv hU_ortho
  obtain ⟨η, hη_mem, hη_cop, hη_cast⟩ := unit_to_ico_coprime hn u
  exact ⟨η, hη_mem, hη_cop, by simpa only [hη_cast] using hu⟩

/-- Full vector-level corollary characterizing `ZMod.dft` on `ZMod n → H` for odd `n > 1`
under the basis normalization `U (discDelta 0 (e k)) = discConst (e k)`. -/
theorem cor_main_discrete {n : ℕ} [NeZero n] (hn : 1 < n) (hn_odd : Odd n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H)
    (U : (ZMod n → H) → (ZMod n → H)) (hU_bij : Function.Bijective U)
    (hU_cont : ∀ k : ℕ, Continuous (fun c : ℂ ↦ U (c • discDelta 0 (e k))))
    (hU_prod : ∀ a b c : ZMod n → H, U (discScalarMul (discProd a b) c) =
      ((n : ℂ)⁻¹ ^ 2) • discScalarConv (discConv (U a) (U b)) (U c))
    (hU_conv : ∀ a b c : ZMod n → H,
      U (discScalarConv (discConv a b) c) = discScalarMul (discProd (U a) (U b)) (U c))
    (hU_ortho : ∀ (a : ZMod n → H) (k : ℕ), DiscOrthoTo a (e k) → DiscOrthoTo (U a) (e k))
    (hU_fix : ∀ k : ℕ, U (discDelta 0 (e k)) = discConst (e k)) :
    ∃ η : (ZMod n)ˣ,
      (∀ (a : ZMod n → H) (j : ZMod n), U a (η.val * j) = ZMod.dft a j) ∨
      (∀ (a : ZMod n → H) (j : ZMod n),
        U a (η.val * j) = ∑' k : ℕ, starRingEnd ℂ (inner ℂ (e k) (ZMod.dft a j)) • e k) := by
  obtain ⟨η, hlin | hconj⟩ := th_main_discrete_unit hn hn_odd e U hU_bij hU_cont
    (fun k ↦ ⟨e k, hU_fix k⟩) hU_prod hU_conv hU_ortho
  · refine ⟨η, Or.inl fun a j ↦ hilbertBasis_ext e fun k ↦ ?_⟩
    have hi := hlin a (discDelta 0 (e k)) j
    rwa [hU_fix k, dft_discDelta_zero, discConst_apply, discConst_apply] at hi
  · refine ⟨η, Or.inr fun a j ↦ ?_⟩
    have hcoord (k : ℕ) :
        e.repr (U a (η.val * j)) k = starRingEnd ℂ (inner ℂ (e k) (ZMod.dft a j)) := by
      rw [e.repr_apply_apply]
      have hi := hconj a (discDelta 0 (e k)) j
      rw [hU_fix k, dft_discDelta_zero, discConst_apply, discConst_apply] at hi
      exact hi.trans (inner_conj_symm _ _).symm
    have hsum := e.hasSum_repr (U a (η.val * j)); simp_rw [hcoord] at hsum; exact hsum.tsum_eq.symm

/-- Full discrete Fourier characterization theorem on `ZMod n → H` for odd `n > 1`, with coprime
frequency scaling `η ∈ Finset.Ico 1 n`. -/
theorem th_intro_discrete {n : ℕ} [NeZero n] (hn : 1 < n) (hn_odd : Odd n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H)
    (U : (ZMod n → H) → (ZMod n → H)) (hU_bij : Function.Bijective U)
    (hU_cont : ∀ k : ℕ, Continuous (fun c : ℂ ↦ U (c • discDelta 0 (e k))))
    (hU_prod : ∀ a b c : ZMod n → H, U (discScalarMul (discProd a b) c) =
      ((n : ℂ)⁻¹ ^ 2) • discScalarConv (discConv (U a) (U b)) (U c))
    (hU_conv : ∀ a b c : ZMod n → H,
      U (discScalarConv (discConv a b) c) = discScalarMul (discProd (U a) (U b)) (U c))
    (hU_ortho : ∀ (a : ZMod n → H) (k : ℕ), DiscOrthoTo a (e k) → DiscOrthoTo (U a) (e k))
    (hU_fix : ∀ k : ℕ, U (discDelta 0 (e k)) = discConst (e k)) :
    ∃ η : ℕ, η ∈ Finset.Ico 1 n ∧ Nat.Coprime η n ∧
      ((∀ (a : ZMod n → H) (j : ZMod n), U a ((η : ZMod n) * j) = ZMod.dft a j) ∨
       (∀ (a : ZMod n → H) (j : ZMod n), U a ((η : ZMod n) * j) =
          ∑' k : ℕ, starRingEnd ℂ (inner ℂ (e k) (ZMod.dft a j)) • e k)) := by
  obtain ⟨u, hu⟩ := cor_main_discrete hn hn_odd e U hU_bij hU_cont hU_prod hU_conv hU_ortho hU_fix
  obtain ⟨η, hη_mem, hη_cop, hη_cast⟩ := unit_to_ico_coprime hn u
  exact ⟨η, hη_mem, hη_cop, by simpa only [hη_cast] using hu⟩

/-- Non-vacuity witness for `th_T4_4` and `th_T4_4_unit` at `n = 3` on the infinite-dimensional
separable Hilbert space `ℓ²(ℕ, ℂ)` via `T = id`. -/
theorem nonvacuity_th_T4_4 :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let e : HilbertBasis ℕ ℂ H := default
    let T : (ZMod 3 → H) → (ZMod 3 → H) := id
    1 < (3 : ℕ) ∧ Odd (3 : ℕ) ∧ e 0 ≠ e 1 ∧
    Function.Bijective T ∧
    (∀ k : ℕ, Continuous (fun c : ℂ ↦ T (discConst (c • e k)))) ∧
    (∀ k : ℕ, ∃ v : H, T (discConst (e k)) = discConst v) ∧
    (∀ a b c : ZMod 3 → H,
      T (discScalarMul (discProd a b) c) = discScalarMul (discProd (T a) (T b)) (T c)) ∧
    (∀ a b c : ZMod 3 → H,
      T (discScalarConv (discConv a b) c) = discScalarConv (discConv (T a) (T b)) (T c)) ∧
    (∀ (a : ZMod 3 → H) (k : ℕ), DiscOrthoTo a (e k) → DiscOrthoTo (T a) (e k)) := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let e : HilbertBasis ℕ ℂ H := default
  refine ⟨by norm_num, by decide, fun h01 ↦ ?_, Function.bijective_id, fun k ↦ ?_,
    fun k ↦ ⟨e k, rfl⟩, (fun _ _ _ ↦ rfl), (fun _ _ _ ↦ rfl), fun _ _ h ↦ h⟩
  · have h1 : inner ℂ (e 0) (e 1) = 0 := e.orthonormal.2 zero_ne_one
    rw [← h01, inner_basis_self] at h1
    exact one_ne_zero h1
  · exact continuous_pi fun _ ↦ continuous_id.smul continuous_const

/-- Joint non-vacuity witness for `th_main_discrete`, `th_main_discrete_unit`,
`cor_main_discrete`, and `th_intro_discrete` at `n = 3` on the infinite-dimensional separable
Hilbert space `ℓ²(ℕ, ℂ)` via `U = ZMod.dft`. -/
theorem nonvacuity_th_main_discrete :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let e : HilbertBasis ℕ ℂ H := default
    let U : (ZMod 3 → H) → (ZMod 3 → H) := ZMod.dft
    1 < (3 : ℕ) ∧ Odd (3 : ℕ) ∧ e 0 ≠ e 1 ∧
    Function.Bijective U ∧
    (∀ k : ℕ, Continuous (fun c : ℂ ↦ U (c • discDelta 0 (e k)))) ∧
    (∀ k : ℕ, ∃ v : H, U (discDelta 0 (e k)) = discConst v) ∧
    (∀ a b c : ZMod 3 → H, U (discScalarMul (discProd a b) c) =
      (((3 : ℕ) : ℂ)⁻¹ ^ 2) • discScalarConv (discConv (U a) (U b)) (U c)) ∧
    (∀ a b c : ZMod 3 → H,
      U (discScalarConv (discConv a b) c) = discScalarMul (discProd (U a) (U b)) (U c)) ∧
    (∀ (a : ZMod 3 → H) (k : ℕ), DiscOrthoTo a (e k) → DiscOrthoTo (U a) (e k)) ∧
    (∀ k : ℕ, U (discDelta 0 (e k)) = discConst (e k)) := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let e : HilbertBasis ℕ ℂ H := default
  refine ⟨by norm_num, by decide, fun h01 ↦ ?_, ZMod.dft.bijective, fun k ↦ ?_,
    fun k ↦ ⟨e k, dft_discDelta_zero (e k)⟩, th_dis_pro_to_conv, th_dis_conv_to_pro,
    fun a k ha l ↦ ?_, fun k ↦ dft_discDelta_zero (e k)⟩
  · have h1 : inner ℂ (e 0) (e 1) = 0 := e.orthonormal.2 zero_ne_one
    rw [← h01, inner_basis_self] at h1
    exact one_ne_zero h1
  · have hEq : (fun c : ℂ ↦ ZMod.dft (c • discDelta (0 : ZMod 3) (e k))) =
        fun c : ℂ ↦ fun _ ↦ c • e k := by
      ext c j
      rw [map_smul, dft_discDelta_zero, Pi.smul_apply, discConst_apply]
    rw [hEq]
    exact continuous_pi fun _ ↦ continuous_id.smul continuous_const
  · rw [ZMod.dft_apply, inner_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [inner_smul_right, ha j, mul_zero]

end HilbertDiscreteCharacterization

end Papers.arxiv_2610_36957
