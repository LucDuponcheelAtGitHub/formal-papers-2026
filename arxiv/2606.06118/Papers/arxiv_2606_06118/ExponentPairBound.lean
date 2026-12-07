module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Liangxun Li, "On a conjecture
   on Romanoff type sumsets", arXiv:2606.06118, https://arxiv.org/abs/2606.06118. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.ErdosTuran
public import Papers.arxiv_2606_06118.AProcessBound
public import Papers.arxiv_2606_06118.ErdosTuranOrder

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Units

/-!
# Exponent-Pair Fractional Congruence Bounds

Formalization of Lemma 3.4 (`Ding-Li.tex:390-396`, Ding–Zhai exponent-pair bound on
$2^{\lfloor m_1^{r_1} \rfloor} \equiv f \pmod{d}$) from Yuchen Ding and Liangxun Li, *On a
conjecture on Romanoff type sumsets* (`arXiv:2606.06118v2`), feeding into Lemma 3.5
in `Papers.arxiv_2606_06118.NonIntMomentSum`.

## Main declarations

- `Papers.arxiv_2606_06118.twoPowRpowCongruenceCount`,
  `Papers.arxiv_2606_06118.twoPowRpowCongruenceMax`: count and maximum over residue classes
  $f$ of $1 \le m \le (\log(2x)/\log 2)^{1/r_1}$ satisfying
  $2^{\lfloor m^{r_1}\rfloor} \equiv f \pmod{d}$.
- `Papers.arxiv_2606_06118.fractPowerCongruenceCount_le_of_exponentPair`,
  `Papers.arxiv_2606_06118.twoPowRpowCongruenceMax_le_of_exponentPair`: general exponent-pair
  congruence bound for any derivative-scale exponent pair $(\kappa, \lambda)$
  (Ding–Li, Lemma 3.4).
- `Papers.arxiv_2606_06118.fractPowerCongruenceCount_le_of_aProcess`,
  `Papers.arxiv_2606_06118.twoPowRpowCongruenceMax_le_of_aProcess`: exact specialization to the
  $q$-fold Weyl–van der Corput $A^q B$-process family
  $\bigl(1/(4 \cdot 2^q - 2),\, 1 - (q + 1)/(4 \cdot 2^q - 2)\bigr)$.

## Source correspondence

- `Ding-Li.tex`:
  - Lemma 3.4 (`Ding-Li.tex:390-396`): `twoPowRpowCongruenceCount`,
    `fractPowerCongruenceCount_le_of_exponentPair`,
    `twoPowRpowCongruenceMax_le_of_exponentPair`, `fractPowerCongruenceCount_le_of_aProcess`,
    `twoPowRpowCongruenceMax_le_of_aProcess`.

## Formalization Notes

Lemma 3.4 is formalized both for an arbitrary derivative-scale exponent pair
`IsDerivScaleExponentPair κ lam` (which implies `CircleMethod.IsExponentPair κ lam`) and via its
exact $q$-fold Weyl–van der Corput $A^q B$-process instantiation, with exact exponents and no
$+\varepsilon$ loss.
-/

public section

namespace Papers.arxiv_2606_06118

open Finset
open scoped ArithmeticFunction

/-! ### 1. Congruence Counting Functions and Reduction Modulo $e_2(d)$ -/

section CongruenceDefs

/-- Number of integers $1 \le m \le \lfloor (\log(2x)/\log 2)^{1/r_1} \rfloor_+$ satisfying
$2^{\lfloor m^{r_1} \rfloor} \equiv f \pmod{d}$. -/
@[expose]
noncomputable def twoPowRpowCongruenceCount (d : ℕ) (r₁ : ℝ) (f : ℤ) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊(Real.log (2 * x) / Real.log 2) ^ (1 / r₁)⌋₊).filter fun m : ℕ ↦
    ((2 : ℤ) ^ ⌊(m : ℝ) ^ r₁⌋₊ - f) % (d : ℤ) = 0).card

/-- Definitional unfolding of `twoPowRpowCongruenceCount`. -/
lemma twoPowRpowCongruenceCount_def (d : ℕ) (r₁ : ℝ) (f : ℤ) (x : ℝ) :
    twoPowRpowCongruenceCount d r₁ f x =
      ((Finset.Icc 1 ⌊(Real.log (2 * x) / Real.log 2) ^ (1 / r₁)⌋₊).filter fun m : ℕ ↦
        ((2 : ℤ) ^ ⌊(m : ℝ) ^ r₁⌋₊ - f) % (d : ℤ) = 0).card := rfl

/-- Maximum of `twoPowRpowCongruenceCount d r₁ f x` over residue classes $0 \le f < d$. -/
@[expose]
noncomputable def twoPowRpowCongruenceMax (d : ℕ) (r₁ : ℝ) (x : ℝ) : ℕ :=
  (Finset.range d).sup fun f : ℕ ↦ twoPowRpowCongruenceCount d r₁ (f : ℤ) x

/-- Definitional unfolding of `twoPowRpowCongruenceMax`. -/
lemma twoPowRpowCongruenceMax_def (d : ℕ) (r₁ : ℝ) (x : ℝ) :
    twoPowRpowCongruenceMax d r₁ x =
      (Finset.range d).sup fun f : ℕ ↦ twoPowRpowCongruenceCount d r₁ (f : ℤ) x := rfl

lemma twoPowRpowCongruenceCount_le_max {d : ℕ} (hd : 1 ≤ d) (r₁ : ℝ) (f : ℤ) (x : ℝ) :
    twoPowRpowCongruenceCount d r₁ f x ≤ twoPowRpowCongruenceMax d r₁ x := by
  have hd_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hmod_nonneg : 0 ≤ f % (d : ℤ) := Int.emod_nonneg f hd_pos.ne'
  have hmod_lt : (f % (d : ℤ)).toNat < d := by
    have h1 : f % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos f hd_pos
    omega
  have hcount_eq : twoPowRpowCongruenceCount d r₁ f x =
      twoPowRpowCongruenceCount d r₁ ((f % (d : ℤ)).toNat : ℤ) x := by
    simp only [twoPowRpowCongruenceCount_def]
    congr 2
    ext m
    simp only [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hcast : (((f % (d : ℤ)).toNat : ℤ) : ZMod d) = (f : ZMod d) := by
      rw [Int.toNat_of_nonneg hmod_nonneg]
      exact ZMod.intCast_mod f d
    simp only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, hcast]
  rw [hcount_eq, twoPowRpowCongruenceMax_def]
  exact Finset.le_sup (f := fun k : ℕ ↦ twoPowRpowCongruenceCount d r₁ (k : ℤ) x)
    (Finset.mem_range.mpr hmod_lt)

lemma exists_eq_twoPowRpowCongruenceMax {d : ℕ} (hd : 1 ≤ d) (r₁ : ℝ) (x : ℝ) :
    ∃ f : ℕ, f < d ∧ twoPowRpowCongruenceCount d r₁ (f : ℤ) x =
      twoPowRpowCongruenceMax d r₁ x := by
  have hne : (Finset.range d).Nonempty := ⟨0, Finset.mem_range.mpr hd⟩
  obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image (Finset.range d)
    (fun k : ℕ ↦ twoPowRpowCongruenceCount d r₁ (k : ℤ) x) hne
  refine ⟨f, Finset.mem_range.mp hf, le_antisymm ?_ ?_⟩
  · exact Finset.le_sup (f := fun k : ℕ ↦ twoPowRpowCongruenceCount d r₁ (k : ℤ) x) hf
  · exact Finset.sup_le fun k hk ↦ hmax k hk

private lemma modEq_ordTwo_of_twoPow_modEq {d a b : ℕ} (hd : 3 ≤ d) (hodd : ¬ 2 ∣ d)
    (h : ((2 : ℤ) ^ a - (2 : ℤ) ^ b) % (d : ℤ) = 0) :
    a ≡ b [MOD ordTwo d] := by
  have : NeZero d := ⟨by omega⟩
  have hcop : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr hodd
  let u : (ZMod d)ˣ := ZMod.unitOfCoprime 2 hcop
  have hu : (u : ZMod d) = (2 : ZMod d) := ZMod.coe_unitOfCoprime 2 hcop
  have hu_ord : orderOf u = ordTwo d := by rw [ordTwo_def, ← hu, orderOf_units]
  rw [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  simp only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, sub_eq_zero] at h
  have hpow_u : u ^ a = u ^ b := Units.ext (by simpa [hu] using h)
  rcases le_or_gt a b with hab | hab
  · have h1 : u ^ (b - a) = 1 := by
      rw [← mul_right_inj (u ^ a), ← pow_add, Nat.add_sub_cancel' hab, mul_one, hpow_u]
    have hdvd : ordTwo d ∣ b - a := hu_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr h1
    exact (Nat.modEq_iff_dvd' hab).mpr hdvd
  · have h1 : u ^ (a - b) = 1 := by
      rw [← mul_right_inj (u ^ b), ← pow_add, Nat.add_sub_cancel' hab.le, mul_one, hpow_u]
    have hdvd : ordTwo d ∣ a - b := hu_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr h1
    exact ((Nat.modEq_iff_dvd' hab.le).mpr hdvd).symm

private lemma exists_residue_fract_subset {d : ℕ} (hd : 3 ≤ d) (hodd : ¬ 2 ∣ d)
    (r₁ : ℝ) (f : ℤ) (s : Finset ℕ) :
    (s.filter fun m : ℕ ↦ ((2 : ℤ) ^ ⌊(m : ℝ) ^ r₁⌋₊ - f) % (d : ℤ) = 0) = ∅ ∨
      ∃ y : ℕ, y < ordTwo d ∧
        (s.filter fun m : ℕ ↦ ((2 : ℤ) ^ ⌊(m : ℝ) ^ r₁⌋₊ - f) % (d : ℤ) = 0) ⊆
          (s.filter fun m : ℕ ↦
            Int.fract (((m : ℝ) ^ r₁ - (y : ℝ)) / (ordTwo d : ℝ)) ∈
              Set.Icc (0 : ℝ) (1 / (ordTwo d : ℝ))) := by
  set S₀ := s.filter fun m : ℕ ↦ ((2 : ℤ) ^ ⌊(m : ℝ) ^ r₁⌋₊ - f) % (d : ℤ) = 0
  rcases S₀.eq_empty_or_nonempty with hemp | ⟨m₀, hm₀⟩
  · exact Or.inl hemp
  right
  set L : ℕ := ordTwo d
  have hL2 : 2 ≤ L := two_le_ordTwo_of_odd hd hodd
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  refine ⟨⌊(m₀ : ℝ) ^ r₁⌋₊ % L, Nat.mod_lt _ (by omega), fun m hm ↦ ?_⟩
  rw [Finset.mem_filter] at hm₀ hm ⊢
  refine ⟨hm.1, ?_⟩
  have hdiff_mod : ((2 : ℤ) ^ ⌊(m : ℝ) ^ r₁⌋₊ - (2 : ℤ) ^ ⌊(m₀ : ℝ) ^ r₁⌋₊) % (d : ℤ) = 0 := by
    have h1 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hm.2
    have h2 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hm₀.2
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (h1.trans h2.symm)
  have hmod : ⌊(m : ℝ) ^ r₁⌋₊ % L = ⌊(m₀ : ℝ) ^ r₁⌋₊ % L :=
    modEq_ordTwo_of_twoPow_modEq hd hodd hdiff_mod
  set y : ℕ := ⌊(m₀ : ℝ) ^ r₁⌋₊ % L
  set q : ℕ := ⌊(m : ℝ) ^ r₁⌋₊ / L
  have hdecomp : ⌊(m : ℝ) ^ r₁⌋₊ = L * q + y := by
    rw [← hmod]; exact (Nat.div_add_mod _ L).symm
  have hrpow_nn : 0 ≤ (m : ℝ) ^ r₁ := Real.rpow_nonneg (Nat.cast_nonneg m) r₁
  have hfl_le : ((L * q + y : ℕ) : ℝ) ≤ (m : ℝ) ^ r₁ := by
    rw [← hdecomp]; exact Nat.floor_le hrpow_nn
  have hlt_fl : (m : ℝ) ^ r₁ < ((L * q + y + 1 : ℕ) : ℝ) := by
    rw [← hdecomp]; push_cast; exact Nat.lt_floor_add_one _
  set z : ℝ := ((m : ℝ) ^ r₁ - (y : ℝ)) / (L : ℝ)
  have hz_ge : (q : ℝ) ≤ z := by
    dsimp [z]; rw [le_div_iff₀ hL_pos]; push_cast at hfl_le; linarith
  have hz_lt : z < (q : ℝ) + 1 / (L : ℝ) := by
    dsimp [z]; rw [div_lt_iff₀ hL_pos]; push_cast at hlt_fl
    have h1 : (1 / (L : ℝ)) * (L : ℝ) = 1 := one_div_mul_cancel hL_pos.ne'
    nlinarith
  have hz_lt_q1 : z < (q : ℝ) + 1 := by
    have : 1 / (L : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ L by omega)) hL_pos.le
    linarith
  have hfl_z : ⌊z⌋ = (q : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast hz_ge, by exact_mod_cast hz_lt_q1⟩
  rw [Set.mem_Icc, Int.fract, hfl_z, Int.cast_natCast]
  exact ⟨by linarith, by linarith⟩

end CongruenceDefs

/-! ### 2. Exponent-Pair Congruence Bound (Lemma 3.4) -/

section Lemma33

private lemma sum_Icc_rpow_sub_one_le {K : ℕ} (hK : 1 ≤ K) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    (∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (κ - 1)) ≤ (4 / κ) * (K : ℝ) ^ κ := by
  have hstep : ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) ^ (κ - 1) ≤ (4 / κ) * ((k : ℝ) ^ κ - ((k - 1 : ℕ) : ℝ) ^ κ) := by
    intro k hk2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hkm_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
    have hkm_ge1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - 1 by omega)
    set u : ℝ := ((k - 1 : ℕ) : ℝ)⁻¹
    have hu_nn : 0 ≤ u := by positivity
    have hu_le1 : u ≤ 1 := inv_le_one_of_one_le₀ hkm_ge1
    set t : ℝ := u / (1 + u)
    have ht_nn : 0 ≤ t := by positivity
    have ht_le1 : t ≤ 1 := by dsimp [t]; rw [div_le_one (by linarith)]; linarith
    have hu_half_le_t : u / 2 ≤ t := by
      dsimp [t]; rw [div_le_div_iff₀ two_pos (by linarith)]; nlinarith
    have hrpow_κ : (1 - t) ^ κ ≤ 1 - κ * t := by
      have hgm := Real.geom_mean_le_arith_mean2_weighted hκ0.le (by linarith : 0 ≤ 1 - κ)
        (by linarith : 0 ≤ 1 - t) zero_le_one (by ring : κ + (1 - κ) = 1)
      rw [Real.one_rpow, mul_one] at hgm
      linarith
    have h1u_inv : 1 - t = (1 + u)⁻¹ := by
      dsimp [t]; field_simp [show 1 + u ≠ 0 by linarith]; ring
    rw [h1u_inv, Real.inv_rpow (by linarith)] at hrpow_κ
    have h1u_ge1 : (1 : ℝ) ≤ (1 + u) ^ κ := Real.one_le_rpow (by linarith) hκ0.le
    have hmul1 : (1 : ℝ) ≤ (1 + u) ^ κ * (1 - κ * t) := by
      calc (1 : ℝ) = (1 + u) ^ κ * ((1 + u) ^ κ)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
        _ ≤ (1 + u) ^ κ * (1 - κ * t) := mul_le_mul_of_nonneg_left hrpow_κ (by positivity)
    have h1u_diff : (κ / 2) * u ≤ (1 + u) ^ κ - 1 := by
      have hnonneg : 0 ≤ ((1 + u) ^ κ - 1) * (κ * t) :=
        mul_nonneg (by linarith) (mul_nonneg hκ0.le ht_nn)
      have h1 : (1 + u) ^ κ * (1 - κ * t) ≤ (1 + u) ^ κ - κ * t := by linarith
      have h2 : κ * (u / 2) ≤ κ * t := mul_le_mul_of_nonneg_left hu_half_le_t hκ0.le
      linarith
    have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) * (1 + u) := by
      have hsucc : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (Nat.sub_add_cancel (show 1 ≤ k by omega)).symm
      dsimp [u]; rw [hsucc]; field_simp [hkm_pos.ne']
    have hnext : (k : ℝ) ^ κ - ((k - 1 : ℕ) : ℝ) ^ κ =
        ((k - 1 : ℕ) : ℝ) ^ κ * ((1 + u) ^ κ - 1) := by
      rw [hk_eq, Real.mul_rpow hkm_pos.le (by linarith)]; ring
    have hkm_le_k1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have hk_rpow_le : (k : ℝ) ^ (κ - 1) ≤ 2 * ((k - 1 : ℕ) : ℝ) ^ (κ - 1) := by
      have hneg : κ - 1 ≤ 0 := by linarith
      have h1 : (k : ℝ) ^ (κ - 1) ≤ ((k - 1 : ℕ) : ℝ) ^ (κ - 1) :=
        Real.rpow_le_rpow_of_nonpos hkm_pos hkm_le_k1 hneg
      have : 0 ≤ ((k - 1 : ℕ) : ℝ) ^ (κ - 1) := Real.rpow_nonneg hkm_pos.le _
      linarith
    have hkm_pow_eq : ((k - 1 : ℕ) : ℝ) ^ κ * u = ((k - 1 : ℕ) : ℝ) ^ (κ - 1) := by
      dsimp [u]; rw [sub_eq_add_neg, Real.rpow_add hkm_pos, Real.rpow_neg_one]
    rw [hnext, div_mul_eq_mul_div, le_div_iff₀ hκ0]
    have hprod_le : (κ / 2) * (((k - 1 : ℕ) : ℝ) ^ κ * u) ≤
        ((k - 1 : ℕ) : ℝ) ^ κ * ((1 + u) ^ κ - 1) := by
      calc (κ / 2) * (((k - 1 : ℕ) : ℝ) ^ κ * u)
          = ((k - 1 : ℕ) : ℝ) ^ κ * ((κ / 2) * u) := by ring
        _ ≤ ((k - 1 : ℕ) : ℝ) ^ κ * ((1 + u) ^ κ - 1) :=
            mul_le_mul_of_nonneg_left h1u_diff (Real.rpow_nonneg hkm_pos.le κ)
    rw [hkm_pow_eq] at hprod_le
    have hk_rpow_mul : (k : ℝ) ^ (κ - 1) * κ ≤ 2 * ((k - 1 : ℕ) : ℝ) ^ (κ - 1) * κ :=
      mul_le_mul_of_nonneg_right hk_rpow_le hκ0.le
    linarith
  induction K, hK using Nat.le_induction with
  | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow, mul_one]
      rw [le_div_iff₀ hκ0]; linarith
  | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hst := hstep (m + 1) (by omega)
      have hsub_eq : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hsub_eq] at hst
      linarith

private lemma sum_Icc_inv_sq_le (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ 2)⁻¹) ≤ 2 := by
  induction K with
  | zero => simp
  | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      rw [Finset.sum_Icc_succ_top (by omega)]
      have htel : ∀ n : ℕ, 1 ≤ n →
          (∑ k ∈ Finset.Icc 1 n, ((k : ℝ) ^ 2)⁻¹) ≤ 2 - (n : ℝ)⁻¹ := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp; norm_num
        | succ k hk ihk =>
            rw [Finset.sum_Icc_succ_top (by omega)]
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
            have hs : (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ := by
              have hdiff : (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ = ((k : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹ := by
                push_cast; field_simp [hk_pos.ne', show (k : ℝ) + 1 ≠ 0 by linarith]; ring
              rw [hdiff, inv_le_inv₀ (by positivity) (by positivity)]
              push_cast; nlinarith
            linarith
      have hbound := htel (m + 1) (by omega)
      rw [Finset.sum_Icc_succ_top (by omega)] at hbound
      have hnonneg : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := by positivity
      linarith

private lemma dyadic_block_fract_bound_of_exponentPair {κ lam : ℝ}
    (hpair : IsDerivScaleExponentPair κ lam)
    {r₁ : ℝ} (hr₁ : 1 < r₁) (hr₁_not_nat : ∀ n : ℕ, r₁ ≠ (n : ℝ)) :
    ∃ C_blk : ℝ, 0 < C_blk ∧ ∀ {L : ℕ} (_hL2 : 2 ≤ L) (y : ℕ) {B h : ℝ},
      (L : ℝ) ^ (1 / r₁) ≤ B → 1 ≤ h → h ≤ B →
        (((Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊).filter fun m : ℕ ↦
          Int.fract (((m : ℝ) ^ r₁ - (y : ℝ)) / (L : ℝ)) ∈
            Set.Icc (0 : ℝ) (1 / (L : ℝ))).card : ℝ) ≤
          C_blk * (B / (L : ℝ) +
            B ^ ((r₁ * κ + lam) / (1 + κ)) * (L : ℝ) ^ (-(κ / (1 + κ))) +
            (L : ℝ) / B ^ (r₁ - 1)) := by
  rcases eq_or_lt_of_le hpair.1 with rfl | hκ_pos
  · have hlam_eq1 : lam = 1 := by
      rcases hpair.pos_or_eq_one with hlt | h1
      · linarith
      · exact h1
    rw [hlam_eq1]
    refine ⟨2, two_pos, fun {L} hL2 y {B h} hBL _ hhB ↦ ?_⟩
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ (1 / r₁) :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ L by omega)) (by positivity)
    have hB1 : 1 ≤ B := hL_ge1.trans hBL
    have hB_pos : 0 < B := by linarith
    have hs_card_le : (((Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊).filter fun m : ℕ ↦
        Int.fract (((m : ℝ) ^ r₁ - (y : ℝ)) / (L : ℝ)) ∈
          Set.Icc (0 : ℝ) (1 / (L : ℝ))).card : ℝ) ≤ 2 * B := by
      calc (((Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊).filter _).card : ℝ)
          ≤ ((Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊).card : ℝ) := by
            exact_mod_cast Finset.card_filter_le _ _
        _ ≤ 2 * B := by
            rw [Nat.card_Ioc]
            have h1 : (⌊B + h⌋₊ : ℝ) ≤ B + h := Nat.floor_le (by linarith)
            have h2 : B < (⌊B⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one B
            rw [Nat.cast_sub (Nat.floor_mono (by linarith))]
            linarith
    have hpow_eq : B ^ ((r₁ * 0 + 1) / (1 + 0)) * (L : ℝ) ^ (-((0 : ℝ) / (1 + 0))) = B := by
      norm_num
    rw [hpow_eq]
    have ht1 : 0 ≤ B / (L : ℝ) := by positivity
    have ht2 : 0 ≤ (L : ℝ) / B ^ (r₁ - 1) := by positivity
    nlinarith
  let c₁ : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (-(r₁ + (j : ℝ))) * ∏ i ∈ Finset.range j, |r₁ - (i : ℝ)|
  let c₂ : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ r₁ * ∏ i ∈ Finset.range j, |r₁ - (i : ℝ)|
  have hc : ∀ j : ℕ, 1 ≤ j → 0 < c₁ j ∧ c₁ j ≤ c₂ j := fun j _ ↦ by
    dsimp [c₁, c₂]
    have hprod_pos : 0 < ∏ i ∈ Finset.range j, |r₁ - (i : ℝ)| :=
      Finset.prod_pos fun i _ ↦ abs_pos.mpr (sub_ne_zero.mpr (hr₁_not_nat i))
    have hpow_le : (2 : ℝ) ^ (-(r₁ + (j : ℝ))) ≤ (2 : ℝ) ^ r₁ :=
      Real.rpow_le_rpow_of_exponent_le one_le_two
        (by linarith [Nat.cast_nonneg (α := ℝ) j])
    exact ⟨by positivity, mul_le_mul_of_nonneg_right hpow_le hprod_pos.le⟩
  obtain ⟨C_ap, hC_ap_pos, h_ap⟩ := hpair.2.2.2.2 c₁ c₂ hc
  have hκ_le1 : κ ≤ 1 := by linarith [hpair.2.1]
  have hlam_nn : 0 ≤ lam := by linarith [hpair.2.2.1]
  obtain ⟨C_blk, hC_blk_def⟩ : ∃ C_blk : ℝ,
      C_blk = 6 + 12 * C_ap / κ + 36 * C_ap := ⟨_, rfl⟩
  refine ⟨C_blk, by rw [hC_blk_def]; positivity, fun {L} hL2 y {B h} hBL hh1 hhB ↦ ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
  have hL_rpow_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ (1 / r₁) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hB1 : 1 ≤ B := hL_rpow_ge1.trans hBL
  have hB_pos : 0 < B := by linarith
  set s := Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊
  have hs_card_le : (s.card : ℝ) ≤ 2 * B := by
    rw [Nat.card_Ioc]
    have h1 : (⌊B + h⌋₊ : ℝ) ≤ B + h := Nat.floor_le (by linarith)
    have h2 : B < (⌊B⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one B
    rw [Nat.cast_sub (Nat.floor_mono (by linarith))]
    linarith
  have hfilt_le_s : (((s.filter fun m : ℕ ↦
      Int.fract (((m : ℝ) ^ r₁ - (y : ℝ)) / (L : ℝ)) ∈
        Set.Icc (0 : ℝ) (1 / (L : ℝ))).card : ℝ)) ≤ (s.card : ℝ) := by
    exact_mod_cast Finset.card_filter_le _ _
  set α : ℝ := (r₁ * κ + lam) / (1 + κ)
  set β : ℝ := κ / (1 + κ)
  set mainTerm : ℝ := B ^ α * (L : ℝ) ^ (-β)
  have hmain_pos : 0 < mainTerm := by dsimp [mainTerm]; positivity
  set T : ℝ := ((L : ℝ) ^ κ * B ^ (1 - (r₁ - 1) * κ - lam)) ^ (1 / (1 + κ))
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hB_div_T : B / T = mainTerm := by
    have hT_inv : T⁻¹ = (L : ℝ) ^ (-β) * B ^ (-((1 - (r₁ - 1) * κ - lam) / (1 + κ))) := by
      dsimp [T, β]
      rw [← Real.rpow_neg_one, ← Real.rpow_mul (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hL_pos.le, ← Real.rpow_mul hB_pos.le]
      congr 2 <;> field_simp [show 1 + κ ≠ 0 by positivity]
    rw [div_eq_mul_inv, hT_inv]
    dsimp [mainTerm, α]
    calc B * ((L : ℝ) ^ (-β) * B ^ (-((1 - (r₁ - 1) * κ - lam) / (1 + κ))))
        = (B ^ (1 : ℝ) * B ^ (-((1 - (r₁ - 1) * κ - lam) / (1 + κ)))) * (L : ℝ) ^ (-β) := by
            rw [Real.rpow_one]; ring
      _ = B ^ ((r₁ * κ + lam) / (1 + κ)) * (L : ℝ) ^ (-β) := by
            rw [← Real.rpow_add hB_pos]
            congr 2; field_simp [show 1 + κ ≠ 0 by positivity]; ring
  by_cases hT_lt1 : T < 1
  · have hB_le_main : B ≤ mainTerm := by
      rw [← hB_div_T]
      exact (le_div_iff₀ hT_pos).mpr (by nlinarith)
    calc (((s.filter fun m : ℕ ↦
            Int.fract (((m : ℝ) ^ r₁ - (y : ℝ)) / (L : ℝ)) ∈
              Set.Icc (0 : ℝ) (1 / (L : ℝ))).card : ℝ))
        ≤ (s.card : ℝ) := hfilt_le_s
      _ ≤ 2 * B := hs_card_le
      _ ≤ 2 * mainTerm := by linarith
      _ ≤ C_blk * (B / (L : ℝ) + mainTerm + (L : ℝ) / B ^ (r₁ - 1)) := by
          have hC_ge2 : 2 ≤ C_blk := by
            rw [hC_blk_def]; linarith [show 0 ≤ 12 * C_ap / κ + 36 * C_ap by positivity]
          have : 0 ≤ B / (L : ℝ) + (L : ℝ) / B ^ (r₁ - 1) := by positivity
          nlinarith
  push Not at hT_lt1
  set K : ℕ := ⌊T⌋₊
  have hK_ge1 : 1 ≤ K := Nat.le_floor (by exact_mod_cast hT_lt1)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_ge1
  have hK_le_T : (K : ℝ) ≤ T := Nat.floor_le hT_pos.le
  have hT_lt_K1 : T < (K : ℝ) + 1 := Nat.lt_floor_add_one T
  have het := CircleMethod.abs_card_filter_fract_mem_Icc_le_erdos_turan s
    (fun m : ℕ ↦ ((m : ℝ) ^ r₁ - (y : ℝ)) / (L : ℝ))
    le_rfl (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ))
    (div_le_one_of_le₀ (by linarith) hL_pos.le) K
  have hcard_et : (((s.filter fun m : ℕ ↦
      Int.fract (((m : ℝ) ^ r₁ - (y : ℝ)) / (L : ℝ)) ∈
        Set.Icc (0 : ℝ) (1 / (L : ℝ))).card : ℝ)) ≤
      2 * (B / (L : ℝ)) + 3 * ((s.card : ℝ) / ((K : ℝ) + 1) +
        ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) *
          ‖∑ m ∈ s, CircleMethod.stdExp ((k : ℝ) * (((m : ℝ) ^ r₁ - (y : ℝ)) / (L : ℝ)))‖) := by
    have h1 := (le_abs_self _).trans het
    have h2 : (1 / (L : ℝ) - 0) * (s.card : ℝ) ≤ 2 * (B / (L : ℝ)) := by
      rw [sub_zero, one_div_mul_eq_div, mul_div_assoc']
      exact div_le_div_of_nonneg_right hs_card_le hL_pos.le
    linarith
  have hsum_k : ∀ k ∈ Finset.Icc 1 K,
      ‖∑ m ∈ s, CircleMethod.stdExp ((k : ℝ) * (((m : ℝ) ^ r₁ - (y : ℝ)) / (L : ℝ)))‖ ≤
        C_ap * ((k : ℝ) ^ κ * ((L : ℝ) ^ (-κ) * B ^ ((r₁ - 1) * κ + lam)) +
          ((L : ℝ) / B ^ (r₁ - 1)) * (k : ℝ)⁻¹) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
    have hnorm_eq :
        ‖∑ m ∈ s, CircleMethod.stdExp ((k : ℝ) * (((m : ℝ) ^ r₁ - (y : ℝ)) / (L : ℝ)))‖ =
          ‖∑ m ∈ s, CircleMethod.stdExp (((k : ℝ) / (L : ℝ)) * (m : ℝ) ^ r₁)‖ := by
      have hphase : ∀ m : ℕ,
          (k : ℝ) * (((m : ℝ) ^ r₁ - (y : ℝ)) / (L : ℝ)) =
            ((k : ℝ) / (L : ℝ)) * (m : ℝ) ^ r₁ + (-((k : ℝ) * (y : ℝ) / (L : ℝ))) := fun m ↦ by
        ring
      simp_rw [hphase, CircleMethod.stdExp_add, ← Finset.sum_mul, norm_mul,
        CircleMethod.norm_stdExp, mul_one]
    rw [hnorm_eq]
    have hscale := hasSmoothDerivScaleAt_const_mul_rpow_of_not_nat (c := (k : ℝ) / (L : ℝ))
      hr₁ hr₁_not_nat (by positivity) hB1 hh1 hhB
    have habs_c : |(k : ℝ) / (L : ℝ)| = (k : ℝ) / (L : ℝ) := abs_of_pos (by positivity)
    rw [habs_c] at hscale
    have hap := h_ap hB1 hh1 hhB (by positivity) hscale
    have hpow_eq : ((k : ℝ) / (L : ℝ) * B ^ (r₁ - 1)) ^ κ * B ^ lam =
        (k : ℝ) ^ κ * ((L : ℝ) ^ (-κ) * B ^ ((r₁ - 1) * κ + lam)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hk_pos.le (by positivity), Real.inv_rpow hL_pos.le,
        ← Real.rpow_mul hB_pos.le, ← Real.rpow_neg hL_pos.le]
      calc (k : ℝ) ^ κ * (L : ℝ) ^ (-κ) * B ^ ((r₁ - 1) * κ) * B ^ lam
          = (k : ℝ) ^ κ * ((L : ℝ) ^ (-κ) * (B ^ ((r₁ - 1) * κ) * B ^ lam)) := by ring
        _ = (k : ℝ) ^ κ * ((L : ℝ) ^ (-κ) * B ^ ((r₁ - 1) * κ + lam)) := by
            rw [← Real.rpow_add hB_pos]
    have hinv_eq : ((k : ℝ) / (L : ℝ) * B ^ (r₁ - 1))⁻¹ = ((L : ℝ) / B ^ (r₁ - 1)) * (k : ℝ)⁻¹ := by
      have hBr_ne : B ^ (r₁ - 1) ≠ 0 := (Real.rpow_pos_of_pos hB_pos _).ne'
      field_simp [hk_pos.ne', hL_pos.ne', hBr_ne]
    rw [hpow_eq, hinv_eq] at hap
    exact hap
  have hT_pow_eq : T ^ κ * ((L : ℝ) ^ (-κ) * B ^ ((r₁ - 1) * κ + lam)) = mainTerm := by
    have hTκ : T ^ κ = (L : ℝ) ^ (κ * κ / (1 + κ)) *
        B ^ ((1 - (r₁ - 1) * κ - lam) * (κ / (1 + κ))) := by
      dsimp [T]
      rw [← Real.rpow_mul (by positivity), Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hL_pos.le, ← Real.rpow_mul hB_pos.le]
      congr 2 <;> ring
    rw [hTκ]
    dsimp [mainTerm, α, β]
    calc (L : ℝ) ^ (κ * κ / (1 + κ)) * B ^ ((1 - (r₁ - 1) * κ - lam) * (κ / (1 + κ))) *
          ((L : ℝ) ^ (-κ) * B ^ ((r₁ - 1) * κ + lam))
        = (B ^ ((1 - (r₁ - 1) * κ - lam) * (κ / (1 + κ))) * B ^ ((r₁ - 1) * κ + lam)) *
            ((L : ℝ) ^ (κ * κ / (1 + κ)) * (L : ℝ) ^ (-κ)) := by ring
      _ = B ^ ((r₁ * κ + lam) / (1 + κ)) * (L : ℝ) ^ (-(κ / (1 + κ))) := by
            rw [← Real.rpow_add hB_pos, ← Real.rpow_add hL_pos]
            congr 2 <;> field_simp [show 1 + κ ≠ 0 by positivity] <;> ring
  have hk_sum_le :
      (∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) *
        ‖∑ m ∈ s, CircleMethod.stdExp ((k : ℝ) * (((m : ℝ) ^ r₁ - (y : ℝ)) / (L : ℝ)))‖) ≤
      (4 * C_ap / κ) * mainTerm + 2 * C_ap * ((L : ℝ) / B ^ (r₁ - 1)) := by
    calc (∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) *
          ‖∑ m ∈ s, CircleMethod.stdExp ((k : ℝ) * (((m : ℝ) ^ r₁ - (y : ℝ)) / (L : ℝ)))‖)
        ≤ ∑ k ∈ Finset.Icc 1 K,
            (C_ap * ((k : ℝ) ^ (κ - 1) * ((L : ℝ) ^ (-κ) * B ^ ((r₁ - 1) * κ + lam))) +
              C_ap * ((L : ℝ) / B ^ (r₁ - 1)) * ((k : ℝ) ^ 2)⁻¹) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 := (Finset.mem_Icc.mp hk).1
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
          have h1 := mul_le_mul_of_nonneg_left (hsum_k k hk) (by positivity : 0 ≤ 1 / (k : ℝ))
          have hpow_k : (1 / (k : ℝ)) * (k : ℝ) ^ κ = (k : ℝ) ^ (κ - 1) := by
            rw [sub_eq_add_neg, Real.rpow_add hk_pos, Real.rpow_neg_one, one_div]; ring
          have hinv_k : (1 / (k : ℝ)) * (k : ℝ)⁻¹ = ((k : ℝ) ^ 2)⁻¹ := by
            rw [one_div, sq, mul_inv]
          linarith [show (1 / (k : ℝ)) * (C_ap * ((k : ℝ) ^ κ *
              ((L : ℝ) ^ (-κ) * B ^ ((r₁ - 1) * κ + lam)) +
              ((L : ℝ) / B ^ (r₁ - 1)) * (k : ℝ)⁻¹)) =
              C_ap * ((k : ℝ) ^ (κ - 1) * ((L : ℝ) ^ (-κ) * B ^ ((r₁ - 1) * κ + lam))) +
              C_ap * ((L : ℝ) / B ^ (r₁ - 1)) * ((k : ℝ) ^ 2)⁻¹ by
            calc (1 / (k : ℝ)) * (C_ap * ((k : ℝ) ^ κ *
                  ((L : ℝ) ^ (-κ) * B ^ ((r₁ - 1) * κ + lam)) +
                  ((L : ℝ) / B ^ (r₁ - 1)) * (k : ℝ)⁻¹))
                = C_ap * (((1 / (k : ℝ)) * (k : ℝ) ^ κ) *
                    ((L : ℝ) ^ (-κ) * B ^ ((r₁ - 1) * κ + lam))) +
                  C_ap * ((L : ℝ) / B ^ (r₁ - 1)) * ((1 / (k : ℝ)) * (k : ℝ)⁻¹) := by ring
              _ = _ := by rw [hpow_k, hinv_k]]
      _ = C_ap * ((∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (κ - 1)) *
            ((L : ℝ) ^ (-κ) * B ^ ((r₁ - 1) * κ + lam))) +
          C_ap * ((L : ℝ) / B ^ (r₁ - 1)) * (∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ 2)⁻¹) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ C_ap * (((4 / κ) * T ^ κ) * ((L : ℝ) ^ (-κ) * B ^ ((r₁ - 1) * κ + lam))) +
          C_ap * ((L : ℝ) / B ^ (r₁ - 1)) * 2 := by
          have hsum1 : (∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (κ - 1)) ≤ (4 / κ) * T ^ κ :=
            (sum_Icc_rpow_sub_one_le hK_ge1 hκ_pos hκ_le1).trans
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hK_pos.le hK_le_T hκ_pos.le) (by positivity))
          have hsum2 := sum_Icc_inv_sq_le K
          gcongr
      _ = (4 * C_ap / κ) * mainTerm + 2 * C_ap * ((L : ℝ) / B ^ (r₁ - 1)) := by
          rw [← hT_pow_eq]; ring
  have hs_div_K1 : (s.card : ℝ) / ((K : ℝ) + 1) ≤ 2 * mainTerm := by
    rw [← hB_div_T, mul_div_assoc']
    exact div_le_div₀ (by positivity) hs_card_le hT_pos hT_lt_K1.le
  calc (((s.filter fun m : ℕ ↦
          Int.fract (((m : ℝ) ^ r₁ - (y : ℝ)) / (L : ℝ)) ∈
            Set.Icc (0 : ℝ) (1 / (L : ℝ))).card : ℝ))
      ≤ 2 * (B / (L : ℝ)) + 3 * (2 * mainTerm +
          ((4 * C_ap / κ) * mainTerm + 2 * C_ap * ((L : ℝ) / B ^ (r₁ - 1)))) := by
        linarith
    _ = 2 * (B / (L : ℝ)) + (6 + 12 * C_ap / κ) * mainTerm +
          (6 * C_ap) * ((L : ℝ) / B ^ (r₁ - 1)) := by
        ring
    _ ≤ C_blk * (B / (L : ℝ) + mainTerm + (L : ℝ) / B ^ (r₁ - 1)) := by
        have h1 : 2 ≤ C_blk := by
          rw [hC_blk_def]; linarith [show 0 ≤ 12 * C_ap / κ + 36 * C_ap by positivity]
        have h2 : 6 + 12 * C_ap / κ ≤ C_blk := by
          rw [hC_blk_def]; linarith [show 0 ≤ 36 * C_ap by positivity]
        have h3 : 6 * C_ap ≤ C_blk := by
          rw [hC_blk_def]; linarith [show 0 ≤ 12 * C_ap / κ by positivity]
        have ht1 : 0 ≤ B / (L : ℝ) := by positivity
        have ht2 : 0 ≤ (L : ℝ) / B ^ (r₁ - 1) := by positivity
        calc 2 * (B / (L : ℝ)) + (6 + 12 * C_ap / κ) * mainTerm +
              (6 * C_ap) * ((L : ℝ) / B ^ (r₁ - 1))
            ≤ C_blk * (B / (L : ℝ)) + C_blk * mainTerm +
                C_blk * ((L : ℝ) / B ^ (r₁ - 1)) :=
              add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1 ht1)
                (mul_le_mul_of_nonneg_right h2 hmain_pos.le)) (mul_le_mul_of_nonneg_right h3 ht2)
          _ = C_blk * (B / (L : ℝ) + mainTerm + (L : ℝ) / B ^ (r₁ - 1)) := by ring

/-- Dyadic summation bound for the three regimes in Lemma 3.4. -/
private lemma dyadic_sum_fract_bound {C_blk r₁ α β X₁ : ℝ} {L J : ℕ}
    (hC_blk_pos : 0 < C_blk) (hr₁ : 1 < r₁) (hα_pos : 0 < α) (_hX₁_pos : 0 < X₁)
    (hL2 : 2 ≤ L) (h2J_X₁ : (2 : ℝ) ^ J ≤ X₁) :
    (∑ j ∈ Finset.range (J + 1),
      if (2 : ℝ) ^ j < (L : ℝ) ^ (1 / r₁) then (2 : ℝ) ^ j
      else C_blk * ((2 : ℝ) ^ j / (L : ℝ) +
        ((2 : ℝ) ^ j) ^ α * (L : ℝ) ^ (-β) +
        (L : ℝ) / ((2 : ℝ) ^ j) ^ (r₁ - 1))) ≤
    3 * (L : ℝ) ^ (1 / r₁) +
      C_blk * (2 * X₁ / (L : ℝ) +
        ((2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)) * X₁ ^ α * (L : ℝ) ^ (-β) +
        (2 : ℝ) ^ (r₁ - 1) * (1 / (1 - (2 : ℝ) ^ (-(r₁ - 1)))) * (L : ℝ) ^ (1 / r₁)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hL_rpow_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ (1 / r₁) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ L)) (by positivity)
  have h2α_gt1 : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow one_lt_two hα_pos
  have h2r_lt1 : (2 : ℝ) ^ (-(r₁ - 1)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set G_α : ℝ := (2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)
  have hGα_pos : 0 < G_α := div_pos (by positivity) (by linarith)
  set G_r : ℝ := 1 / (1 - (2 : ℝ) ^ (-(r₁ - 1)))
  have hsplit_ite : ∀ j : ℕ,
      (if (2 : ℝ) ^ j < (L : ℝ) ^ (1 / r₁) then (2 : ℝ) ^ j
       else C_blk * ((2 : ℝ) ^ j / (L : ℝ) +
         ((2 : ℝ) ^ j) ^ α * (L : ℝ) ^ (-β) +
         (L : ℝ) / ((2 : ℝ) ^ j) ^ (r₁ - 1))) ≤
      (if (2 : ℝ) ^ j < (L : ℝ) ^ (1 / r₁) then (2 : ℝ) ^ j else 0) +
      C_blk * ((2 : ℝ) ^ j / (L : ℝ) + ((2 : ℝ) ^ j) ^ α * (L : ℝ) ^ (-β)) +
      (if (L : ℝ) ^ (1 / r₁) ≤ (2 : ℝ) ^ j then
        C_blk * ((L : ℝ) / ((2 : ℝ) ^ j) ^ (r₁ - 1)) else 0) := by
    intro j
    by_cases h1 : (2 : ℝ) ^ j < (L : ℝ) ^ (1 / r₁)
    · have h2 : ¬ ((L : ℝ) ^ (1 / r₁) ≤ (2 : ℝ) ^ j) := not_le.mpr h1
      simp only [h1, h2, ↓reduceIte, add_zero]
      have : 0 ≤ C_blk * ((2 : ℝ) ^ j / (L : ℝ) + ((2 : ℝ) ^ j) ^ α * (L : ℝ) ^ (-β)) := by
        positivity
      linarith
    · have h2 : (L : ℝ) ^ (1 / r₁) ≤ (2 : ℝ) ^ j := le_of_not_gt h1
      simp only [h1, h2, ↓reduceIte, zero_add]
      ring_nf; exact le_rfl
  have hsum_small :
      (∑ j ∈ Finset.range (J + 1), if (2 : ℝ) ^ j < (L : ℝ) ^ (1 / r₁) then (2 : ℝ) ^ j else 0) ≤
        3 * (L : ℝ) ^ (1 / r₁) := by
    set j₀ : ℕ := ⌊Real.log ((L : ℝ) ^ (1 / r₁)) / Real.log 2⌋₊
    have hsub_j₀ : ∀ j ∈ Finset.range (J + 1),
        (2 : ℝ) ^ j < (L : ℝ) ^ (1 / r₁) → j ∈ Finset.range (j₀ + 1) := by
      intro j _ hlt
      rw [Finset.mem_range]
      have hlog_lt : (j : ℝ) * Real.log 2 < Real.log ((L : ℝ) ^ (1 / r₁)) := by
        have := Real.log_lt_log (by positivity) hlt
        rwa [Real.log_pow] at this
      have hj_lt_div : (j : ℝ) < Real.log ((L : ℝ) ^ (1 / r₁)) / Real.log 2 :=
        (lt_div_iff₀ hlog2_pos).mpr hlog_lt
      exact Nat.lt_succ_of_le (Nat.le_floor hj_lt_div.le)
    have h2j₀_le : (2 : ℝ) ^ j₀ ≤ (L : ℝ) ^ (1 / r₁) := by
      have hj₀_le : (j₀ : ℝ) ≤ Real.log ((L : ℝ) ^ (1 / r₁)) / Real.log 2 :=
        Nat.floor_le (div_nonneg (Real.log_nonneg hL_rpow_ge1) hlog2_pos.le)
      calc (2 : ℝ) ^ j₀ = Real.exp ((j₀ : ℝ) * Real.log 2) := by
            rw [← Real.rpow_natCast 2 j₀, Real.rpow_def_of_pos two_pos, mul_comm]
        _ ≤ Real.exp (Real.log ((L : ℝ) ^ (1 / r₁))) :=
            Real.exp_le_exp.mpr ((le_div_iff₀ hlog2_pos).mp hj₀_le)
        _ = (L : ℝ) ^ (1 / r₁) := Real.exp_log (by positivity)
    calc (∑ j ∈ Finset.range (J + 1), if (2 : ℝ) ^ j < (L : ℝ) ^ (1 / r₁) then (2 : ℝ) ^ j else 0)
        ≤ ∑ j ∈ Finset.range (j₀ + 1), (2 : ℝ) ^ j := by
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun _ _ _ ↦ by positivity)
          rw [Finset.mem_filter] at hj
          exact hsub_j₀ j hj.1 hj.2
      _ = (2 : ℝ) ^ (j₀ + 1) - 1 := by
          rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
          norm_num
      _ ≤ 2 * (2 : ℝ) ^ j₀ := by rw [pow_succ']; linarith
      _ ≤ 3 * (L : ℝ) ^ (1 / r₁) := by linarith [show (0 : ℝ) ≤ (L : ℝ) ^ (1 / r₁) by positivity]
  have hsum_lin :
      (∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j / (L : ℝ)) ≤ 2 * X₁ / (L : ℝ) := by
    rw [← Finset.sum_div, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    refine div_le_div_of_nonneg_right ?_ hL_pos.le
    rw [pow_succ']
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ J by positivity]
  have hsum_α :
      (∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ j) ^ α * (L : ℝ) ^ (-β)) ≤
        G_α * X₁ ^ α * (L : ℝ) ^ (-β) := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hpow_rewrite : ∀ j : ℕ, ((2 : ℝ) ^ j) ^ α = ((2 : ℝ) ^ α) ^ j := fun j ↦ by
      rw [← Real.rpow_natCast 2 j, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_natCast ((2 : ℝ) ^ α) j, ← Real.rpow_mul two_pos.le, mul_comm]
    simp_rw [hpow_rewrite]
    rw [geom_sum_eq h2α_gt1.ne']
    have hnum_le : ((2 : ℝ) ^ α) ^ (J + 1) - 1 ≤ (2 : ℝ) ^ α * X₁ ^ α := by
      rw [pow_succ', ← hpow_rewrite J]
      have h1 : ((2 : ℝ) ^ J) ^ α ≤ X₁ ^ α := Real.rpow_le_rpow (by positivity) h2J_X₁ hα_pos.le
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ α by positivity]
    calc (((2 : ℝ) ^ α) ^ (J + 1) - 1) / ((2 : ℝ) ^ α - 1)
        ≤ ((2 : ℝ) ^ α * X₁ ^ α) / ((2 : ℝ) ^ α - 1) :=
          div_le_div_of_nonneg_right hnum_le (by linarith)
      _ = G_α * X₁ ^ α := by dsimp [G_α]; ring
  have hsum_tail :
      (∑ j ∈ Finset.range (J + 1),
        if (L : ℝ) ^ (1 / r₁) ≤ (2 : ℝ) ^ j then
          C_blk * ((L : ℝ) / ((2 : ℝ) ^ j) ^ (r₁ - 1)) else 0) ≤
        C_blk * ((2 : ℝ) ^ (r₁ - 1) * G_r * (L : ℝ) ^ (1 / r₁)) := by
    set j₀ : ℕ := ⌊Real.log ((L : ℝ) ^ (1 / r₁)) / Real.log 2⌋₊
    have hge_j₀ : ∀ j : ℕ, (L : ℝ) ^ (1 / r₁) ≤ (2 : ℝ) ^ j → j₀ ≤ j := by
      intro j hge
      have hlog_le : Real.log ((L : ℝ) ^ (1 / r₁)) ≤ (j : ℝ) * Real.log 2 := by
        have := Real.log_le_log (by positivity) hge
        rwa [Real.log_pow] at this
      have hdiv_le : Real.log ((L : ℝ) ^ (1 / r₁)) / Real.log 2 ≤ (j : ℝ) :=
        (div_le_iff₀ hlog2_pos).mpr hlog_le
      exact Nat.floor_le_of_le (by exact_mod_cast hdiv_le)
    have h2j₀1_ge : (L : ℝ) ^ (1 / r₁) ≤ (2 : ℝ) ^ (j₀ + 1) := by
      have hlt_j₀1 : Real.log ((L : ℝ) ^ (1 / r₁)) / Real.log 2 < ((j₀ + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_floor_add_one _
      calc (L : ℝ) ^ (1 / r₁) = Real.exp (Real.log ((L : ℝ) ^ (1 / r₁))) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (((j₀ + 1 : ℕ) : ℝ) * Real.log 2) :=
            Real.exp_le_exp.mpr ((div_lt_iff₀ hlog2_pos).mp hlt_j₀1).le
        _ = (2 : ℝ) ^ (j₀ + 1) := by
            rw [mul_comm, ← Real.rpow_def_of_pos two_pos]; exact Real.rpow_natCast 2 (j₀ + 1)
    let q_geo : ℝ := (2 : ℝ) ^ (-(r₁ - 1))
    have hq_geo_nn : 0 ≤ q_geo := by dsimp [q_geo]; positivity
    have hq_geo_lt1 : q_geo < 1 := h2r_lt1
    have hterm_geo : ∀ j : ℕ, (L : ℝ) / ((2 : ℝ) ^ j) ^ (r₁ - 1) = (L : ℝ) * q_geo ^ j := fun j ↦ by
      dsimp [q_geo]
      rw [div_eq_mul_inv, ← Real.rpow_natCast 2 j, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_neg two_pos.le, ← Real.rpow_natCast ((2 : ℝ) ^ (-(r₁ - 1))) j,
        ← Real.rpow_mul two_pos.le]
      congr 2; ring
    have hgeo_bound : ∀ m : ℕ, (∑ i ∈ Finset.range m, q_geo ^ (j₀ + i)) ≤ G_r * q_geo ^ j₀ := by
      intro m
      have hpull : (∑ i ∈ Finset.range m, q_geo ^ (j₀ + i)) =
          q_geo ^ j₀ * ∑ i ∈ Finset.range m, q_geo ^ i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ pow_add q_geo j₀ i
      have hgeom_eq : (q_geo ^ m - 1) / (q_geo - 1) = (1 - q_geo ^ m) / (1 - q_geo) := by
        rw [← neg_div_neg_eq]; ring_nf
      rw [hpull, geom_sum_eq hq_geo_lt1.ne, hgeom_eq]
      have h1_sub : 1 - q_geo ^ m ≤ 1 := by linarith [pow_nonneg hq_geo_nn m]
      calc q_geo ^ j₀ * ((1 - q_geo ^ m) / (1 - q_geo))
          ≤ q_geo ^ j₀ * (1 / (1 - q_geo)) := by gcongr
        _ = G_r * q_geo ^ j₀ := by dsimp [G_r, q_geo]; ring
    have hL_q_le : (L : ℝ) * q_geo ^ j₀ ≤ (2 : ℝ) ^ (r₁ - 1) * (L : ℝ) ^ (1 / r₁) := by
      have h1 : (L : ℝ) ^ (1 - 1 / r₁) ≤ ((2 : ℝ) ^ (j₀ + 1)) ^ (r₁ - 1) := by
        calc (L : ℝ) ^ (1 - 1 / r₁) = ((L : ℝ) ^ (1 / r₁)) ^ (r₁ - 1) := by
              rw [← Real.rpow_mul hL_pos.le]; congr 1; field_simp [hr₁.ne']
          _ ≤ ((2 : ℝ) ^ (j₀ + 1)) ^ (r₁ - 1) :=
              Real.rpow_le_rpow (by positivity) h2j₀1_ge (by linarith)
      have h2 : ((2 : ℝ) ^ (j₀ + 1)) ^ (r₁ - 1) = (2 : ℝ) ^ (r₁ - 1) * (q_geo ^ j₀)⁻¹ := by
        dsimp [q_geo]
        rw [pow_succ', Real.mul_rpow two_pos.le (by positivity),
          ← Real.rpow_natCast 2 j₀, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(r₁ - 1))) j₀, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_neg two_pos.le]
        congr 2; ring
      rw [h2] at h1
      have h3 : (L : ℝ) ^ (1 - 1 / r₁) * q_geo ^ j₀ ≤ (2 : ℝ) ^ (r₁ - 1) := by
        have hq_pos : 0 < q_geo ^ j₀ := pow_pos (by dsimp [q_geo]; positivity) j₀
        have := mul_le_mul_of_nonneg_right h1 hq_pos.le
        rwa [mul_assoc, inv_mul_cancel₀ hq_pos.ne', mul_one] at this
      calc (L : ℝ) * q_geo ^ j₀
          = (L : ℝ) ^ (1 / r₁) * ((L : ℝ) ^ (1 - 1 / r₁) * q_geo ^ j₀) := by
            rw [← mul_assoc, ← Real.rpow_add hL_pos, add_sub_cancel, Real.rpow_one]
        _ ≤ (L : ℝ) ^ (1 / r₁) * (2 : ℝ) ^ (r₁ - 1) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (2 : ℝ) ^ (r₁ - 1) * (L : ℝ) ^ (1 / r₁) := by ring
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hC_blk_pos.le
    simp_rw [hterm_geo]
    rw [← Finset.mul_sum]
    rcases le_or_gt (J + 1) j₀ with hJ_le | hj₀_lt
    · have hemp_f :
          ((Finset.range (J + 1)).filter fun j ↦ (L : ℝ) ^ (1 / r₁) ≤ (2 : ℝ) ^ j) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
        intro hj hge
        have := hge_j₀ j hge
        omega
      rw [hemp_f, Finset.sum_empty, mul_zero]
      positivity
    · have hsub_f : ((Finset.range (J + 1)).filter fun j ↦ (L : ℝ) ^ (1 / r₁) ≤ (2 : ℝ) ^ j) ⊆
          (Finset.range (J + 1 - j₀)).image (fun i ↦ j₀ + i) := by
        intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        rw [Finset.mem_image]
        have hj0 := hge_j₀ j hj.2
        exact ⟨j - j₀, Finset.mem_range.mpr (by omega), by omega⟩
      calc (L : ℝ) * ∑ j ∈ (Finset.range (J + 1)).filter (fun j ↦ (L : ℝ) ^ (1 / r₁) ≤ (2 : ℝ) ^ j),
              q_geo ^ j
          ≤ (L : ℝ) * ∑ j ∈ (Finset.range (J + 1 - j₀)).image (fun i ↦ j₀ + i), q_geo ^ j := by
            gcongr
        _ = (L : ℝ) * ∑ i ∈ Finset.range (J + 1 - j₀), q_geo ^ (j₀ + i) := by
            rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
        _ ≤ (L : ℝ) * (G_r * q_geo ^ j₀) := by
            gcongr
            exact hgeo_bound (J + 1 - j₀)
        _ = G_r * ((L : ℝ) * q_geo ^ j₀) := by ring
        _ ≤ G_r * ((2 : ℝ) ^ (r₁ - 1) * (L : ℝ) ^ (1 / r₁)) := by gcongr
        _ = (2 : ℝ) ^ (r₁ - 1) * G_r * (L : ℝ) ^ (1 / r₁) := by ring
  calc ∑ j ∈ Finset.range (J + 1),
          (if (2 : ℝ) ^ j < (L : ℝ) ^ (1 / r₁) then (2 : ℝ) ^ j
           else C_blk * ((2 : ℝ) ^ j / (L : ℝ) +
             ((2 : ℝ) ^ j) ^ α * (L : ℝ) ^ (-β) +
             (L : ℝ) / ((2 : ℝ) ^ j) ^ (r₁ - 1)))
      ≤ ∑ j ∈ Finset.range (J + 1),
          ((if (2 : ℝ) ^ j < (L : ℝ) ^ (1 / r₁) then (2 : ℝ) ^ j else 0) +
            C_blk * ((2 : ℝ) ^ j / (L : ℝ) + ((2 : ℝ) ^ j) ^ α * (L : ℝ) ^ (-β)) +
            (if (L : ℝ) ^ (1 / r₁) ≤ (2 : ℝ) ^ j then
              C_blk * ((L : ℝ) / ((2 : ℝ) ^ j) ^ (r₁ - 1)) else 0)) :=
        Finset.sum_le_sum fun j _ ↦ hsplit_ite j
    _ = (∑ j ∈ Finset.range (J + 1), if (2 : ℝ) ^ j < (L : ℝ) ^ (1 / r₁) then (2 : ℝ) ^ j else 0) +
          C_blk * ((∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j / (L : ℝ)) +
            (∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ j) ^ α * (L : ℝ) ^ (-β))) +
          (∑ j ∈ Finset.range (J + 1),
            if (L : ℝ) ^ (1 / r₁) ≤ (2 : ℝ) ^ j then
              C_blk * ((L : ℝ) / ((2 : ℝ) ^ j) ^ (r₁ - 1)) else 0) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 3 * (L : ℝ) ^ (1 / r₁) +
          C_blk * (2 * X₁ / (L : ℝ) + G_α * X₁ ^ α * (L : ℝ) ^ (-β)) +
          C_blk * ((2 : ℝ) ^ (r₁ - 1) * G_r * (L : ℝ) ^ (1 / r₁)) := by gcongr
    _ = 3 * (L : ℝ) ^ (1 / r₁) +
          C_blk * (2 * X₁ / (L : ℝ) + G_α * X₁ ^ α * (L : ℝ) ^ (-β) +
            (2 : ℝ) ^ (r₁ - 1) * G_r * (L : ℝ) ^ (1 / r₁)) := by ring

/-- Dyadic block assembly for `d ≥ 3` in Lemma 3.4. -/
private lemma fractPowerCongruenceCount_le_of_three_le
    {C_blk r₁ α β K_x G_α G_r C_tot X₁ x : ℝ} {d : ℕ} {f : ℤ}
    (hC_blk_pos : 0 < C_blk) (hr₁ : 1 < r₁) (hα_pos : 0 < α)
    (hGα_pos : 0 < G_α) (hGα_def : G_α = (2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1))
    (hGr_def : G_r = 1 / (1 - (2 : ℝ) ^ (-(r₁ - 1))))
    (hC_tot_pos : 0 < C_tot)
    (hC_tot_def : C_tot = K_x + 4 + 2 * C_blk * K_x + C_blk * G_α * K_x ^ α +
      C_blk * (2 : ℝ) ^ (r₁ - 1) * G_r)
    (hx : 2 ≤ x) (hX₁_def : X₁ = (Real.log (2 * x) / Real.log 2) ^ (1 / r₁))
    (hX₁_pos : 0 < X₁) (hX₁_le : X₁ ≤ K_x * (Real.log x) ^ (1 / r₁))
    (hd3 : 3 ≤ d) (hodd : ¬ 2 ∣ d)
    (h_blk : ∀ (y : ℕ) {B h : ℝ},
      (ordTwo d : ℝ) ^ (1 / r₁) ≤ B → 1 ≤ h → h ≤ B →
        (((Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊).filter fun m : ℕ ↦
          Int.fract (((m : ℝ) ^ r₁ - (y : ℝ)) / (ordTwo d : ℝ)) ∈
            Set.Icc (0 : ℝ) (1 / (ordTwo d : ℝ))).card : ℝ) ≤
          C_blk * (B / (ordTwo d : ℝ) +
            B ^ α * (ordTwo d : ℝ) ^ (-β) +
            (ordTwo d : ℝ) / B ^ (r₁ - 1))) :
    (twoPowRpowCongruenceCount d r₁ f x : ℝ) ≤
      C_tot * ((Real.log x) ^ (1 / r₁) / (ordTwo d : ℝ) +
        (Real.log x) ^ (α / r₁) * (ordTwo d : ℝ) ^ (-β) +
        (ordTwo d : ℝ) ^ (1 / r₁)) := by
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hL2 : 2 ≤ ordTwo d := two_le_ordTwo_of_odd hd3 hodd
  have hL_pos : (0 : ℝ) < (ordTwo d : ℝ) := by exact_mod_cast (show 0 < ordTwo d by omega)
  have hL_rpow_ge1 : (1 : ℝ) ≤ (ordTwo d : ℝ) ^ (1 / r₁) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ ordTwo d by omega)) (by positivity)
  have hrhs_nn : 0 ≤ (Real.log x) ^ (1 / r₁) / (ordTwo d : ℝ) +
      (Real.log x) ^ (α / r₁) * (ordTwo d : ℝ) ^ (-β) + (ordTwo d : ℝ) ^ (1 / r₁) := by
    have : 0 ≤ (Real.log x) ^ (1 / r₁) := Real.rpow_nonneg hlogx_pos.le _
    have : 0 ≤ (Real.log x) ^ (α / r₁) := Real.rpow_nonneg hlogx_pos.le _
    positivity
  rcases exists_residue_fract_subset hd3 hodd r₁ f
      (Finset.Icc 1 ⌊(Real.log (2 * x) / Real.log 2) ^ (1 / r₁)⌋₊) with hemp | ⟨y, _, hsub⟩
  · have h0 : twoPowRpowCongruenceCount d r₁ f x = 0 := by
      rw [twoPowRpowCongruenceCount_def, hemp, Finset.card_empty]
    rw [h0, Nat.cast_zero]
    exact mul_nonneg hC_tot_pos.le hrhs_nn
  obtain ⟨N₁, hN₁_def⟩ : ∃ N₁ : ℕ, N₁ = ⌊X₁⌋₊ := ⟨_, rfl⟩
  rcases eq_or_ne N₁ 0 with hN₁0 | hN₁_ne0
  · have h0 : twoPowRpowCongruenceCount d r₁ f x = 0 := by
      rw [twoPowRpowCongruenceCount_def, ← hX₁_def, ← hN₁_def, hN₁0]
      simp
    rw [h0, Nat.cast_zero]
    exact mul_nonneg hC_tot_pos.le hrhs_nn
  have hN₁_le : (N₁ : ℝ) ≤ X₁ := by rw [hN₁_def]; exact Nat.floor_le hX₁_pos.le
  obtain ⟨J, hJ_def⟩ : ∃ J : ℕ, J = Nat.log 2 N₁ := ⟨_, rfl⟩
  have h2J_le : 2 ^ J ≤ N₁ := by rw [hJ_def]; exact Nat.pow_log_le_self 2 hN₁_ne0
  have hN₁_lt : N₁ < 2 ^ (J + 1) := by
    rw [hJ_def]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) N₁
  have h2J_X₁ : (2 : ℝ) ^ J ≤ X₁ := by
    have : ((2 ^ J : ℕ) : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast h2J_le
    push_cast at this; linarith
  let good : ℕ → Prop := fun m ↦
    Int.fract (((m : ℝ) ^ r₁ - (y : ℝ)) / (ordTwo d : ℝ)) ∈ Set.Icc (0 : ℝ) (1 / (ordTwo d : ℝ))
  let cnt : Finset ℕ → ℝ := fun s ↦ ((s.filter good).card : ℝ)
  have hpart : cnt (Finset.Icc 1 N₁) ≤
      1 + (∑ j ∈ Finset.range J, cnt (Finset.Ioc (2 ^ j) (2 ^ (j + 1)))) +
        cnt (Finset.Ioc (2 ^ J) N₁) := by
    have hcov : (Finset.Icc 1 N₁).filter good ⊆
        insert 1
          (((Finset.range J).biUnion fun j ↦ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter good) ∪
          ((Finset.Ioc (2 ^ J) N₁).filter good)) := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_filter, Finset.mem_Ioc]
      rcases eq_or_lt_of_le hm.1.1 with rfl | hm2
      · exact Or.inl rfl
      · rcases le_or_gt m (2 ^ J) with hmJ | hmJ
        · right; left
          obtain ⟨j, hj_def⟩ : ∃ j : ℕ, j = Nat.log 2 (m - 1) := ⟨_, rfl⟩
          have hj_le : 2 ^ j ≤ m - 1 := by rw [hj_def]; exact Nat.pow_log_le_self 2 (by omega)
          have hj_lt : m - 1 < 2 ^ (j + 1) := by
            rw [hj_def]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m - 1)
          have hj_lt_J : j < J := by
            by_contra hge; push Not at hge
            have : 2 ^ J ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hge
            omega
          exact ⟨j, hj_lt_J, ⟨by omega, by omega⟩, hm.2⟩
        · exact Or.inr (Or.inr ⟨⟨hmJ, hm.1.2⟩, hm.2⟩)
    calc cnt (Finset.Icc 1 N₁)
        ≤ ((insert 1 (((Finset.range J).biUnion fun j ↦
              (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter good) ∪
              ((Finset.Ioc (2 ^ J) N₁).filter good))).card : ℝ) := by
          dsimp [cnt]; exact_mod_cast Finset.card_le_card hcov
      _ ≤ 1 + (((Finset.range J).biUnion fun j ↦
            (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter good).card : ℝ) +
          cnt (Finset.Ioc (2 ^ J) N₁) := by
          have h1 := Finset.card_insert_le 1 (((Finset.range J).biUnion fun j ↦
            (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter good) ∪ ((Finset.Ioc (2 ^ J) N₁).filter good))
          have h2 := Finset.card_union_le ((Finset.range J).biUnion fun j ↦
            (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter good) ((Finset.Ioc (2 ^ J) N₁).filter good)
          have h3 : (1 : ℝ) + ((Finset.range J).biUnion fun j ↦
              (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter good).card +
              cnt (Finset.Ioc (2 ^ J) N₁) =
            ((((Finset.range J).biUnion fun j ↦
              (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter good).card +
              ((Finset.Ioc (2 ^ J) N₁).filter good).card + 1 : ℕ) : ℝ) := by
            dsimp [cnt]; push_cast; ring
          rw [h3]; exact_mod_cast h1.trans (Nat.add_le_add_right h2 1)
      _ ≤ 1 + (∑ j ∈ Finset.range J, cnt (Finset.Ioc (2 ^ j) (2 ^ (j + 1)))) +
            cnt (Finset.Ioc (2 ^ J) N₁) := by
          have hbi : (((Finset.range J).biUnion fun j ↦
              (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter good).card : ℝ) ≤
              ∑ j ∈ Finset.range J, cnt (Finset.Ioc (2 ^ j) (2 ^ (j + 1))) := by
            dsimp [cnt]; exact_mod_cast Finset.card_biUnion_le
          linarith
  have hdyadic_item : ∀ j : ℕ, 2 ^ j ≤ N₁ →
      (if (2 : ℝ) ^ j < (ordTwo d : ℝ) ^ (1 / r₁) then (2 : ℝ) ^ j
       else C_blk * ((2 : ℝ) ^ j / (ordTwo d : ℝ) +
         ((2 : ℝ) ^ j) ^ α * (ordTwo d : ℝ) ^ (-β) +
         (ordTwo d : ℝ) / ((2 : ℝ) ^ j) ^ (r₁ - 1))) ≥ 0 := by
    intro j _
    split_ifs <;> positivity
  have hblock_general : ∀ (j : ℕ) {M : ℕ}, 2 ^ j ≤ M → M ≤ 2 ^ (j + 1) → M ≤ N₁ →
      cnt (Finset.Ioc (2 ^ j) M) ≤
        if (2 : ℝ) ^ j < (ordTwo d : ℝ) ^ (1 / r₁) then (2 : ℝ) ^ j
        else C_blk * ((2 : ℝ) ^ j / (ordTwo d : ℝ) +
          ((2 : ℝ) ^ j) ^ α * (ordTwo d : ℝ) ^ (-β) +
          (ordTwo d : ℝ) / ((2 : ℝ) ^ j) ^ (r₁ - 1)) := by
    intro j M hjM hM2j hMN
    rcases eq_or_lt_of_le hjM with rfl | hlt
    · simp only [Finset.Ioc_self, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, cnt]
      exact hdyadic_item j hMN
    split_ifs with hsmall
    · calc cnt (Finset.Ioc (2 ^ j) M)
          ≤ ((Finset.Ioc (2 ^ j) M).card : ℝ) := by
            dsimp [cnt]; exact_mod_cast Finset.card_filter_le _ _
        _ ≤ ((2 ^ j : ℕ) : ℝ) := by
            rw [Nat.card_Ioc]
            exact_mod_cast (show M - 2 ^ j ≤ 2 ^ j by rw [pow_succ'] at hM2j; omega)
        _ = (2 : ℝ) ^ j := by push_cast; rfl
    · push Not at hsmall
      obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = (2 : ℝ) ^ j := ⟨_, rfl⟩
      obtain ⟨h, hh_def⟩ : ∃ h : ℝ, h = (M : ℝ) - B := ⟨_, rfl⟩
      have hB_fl : ⌊B⌋₊ = 2 ^ j := by
        have hB_nat : B = ((2 ^ j : ℕ) : ℝ) := by rw [hB_def]; push_cast; rfl
        rw [hB_nat, Nat.floor_natCast]
      have hBh_fl : ⌊B + h⌋₊ = M := by
        rw [show B + h = (M : ℝ) by rw [hh_def]; ring, Nat.floor_natCast]
      have hh1 : 1 ≤ h := by
        rw [hh_def, hB_def]
        have : ((2 ^ j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hlt
        push_cast at this; linarith
      have hhB : h ≤ B := by
        rw [hh_def, hB_def]
        have : (M : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hM2j
        push_cast at this; rw [pow_succ'] at this; linarith
      have hb := h_blk y (hB_def ▸ hsmall) hh1 hhB
      dsimp [cnt, good]
      rwa [hB_fl, hBh_fl, hB_def] at hb
  have hsum_all_blocks := dyadic_sum_fract_bound (β := β) hC_blk_pos hr₁ hα_pos hX₁_pos hL2 h2J_X₁
  rw [← hGα_def, ← hGr_def] at hsum_all_blocks
  have hKx_pos : 0 < K_x := by
    by_contra! hle
    have h1 : K_x * (Real.log x) ^ (1 / r₁) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (Real.rpow_nonneg hlogx_pos.le _)
    linarith
  have hGr_pos : 0 < G_r := by
    rw [hGr_def]
    have : (2 : ℝ) ^ (-(r₁ - 1)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    exact div_pos zero_lt_one (by linarith)
  have hX₁_α : X₁ ^ α ≤ K_x ^ α * (Real.log x) ^ (α / r₁) := by
    calc X₁ ^ α ≤ (K_x * (Real.log x) ^ (1 / r₁)) ^ α :=
          Real.rpow_le_rpow hX₁_pos.le hX₁_le hα_pos.le
      _ = K_x ^ α * ((Real.log x) ^ (1 / r₁)) ^ α :=
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hlogx_pos.le _)
      _ = K_x ^ α * (Real.log x) ^ (α / r₁) := by
          rw [← Real.rpow_mul hlogx_pos.le]; congr 2; ring
  have hcnt_le : (twoPowRpowCongruenceCount d r₁ f x : ℝ) ≤ cnt (Finset.Icc 1 N₁) := by
    rw [twoPowRpowCongruenceCount_def]
    dsimp [cnt, good]
    rw [hN₁_def, hX₁_def]
    exact_mod_cast Finset.card_le_card hsub
  have hblocks_sum :
      (∑ j ∈ Finset.range J, cnt (Finset.Ioc (2 ^ j) (2 ^ (j + 1)))) + cnt (Finset.Ioc (2 ^ J) N₁) ≤
        ∑ j ∈ Finset.range (J + 1),
          if (2 : ℝ) ^ j < (ordTwo d : ℝ) ^ (1 / r₁) then (2 : ℝ) ^ j
          else C_blk * ((2 : ℝ) ^ j / (ordTwo d : ℝ) +
            ((2 : ℝ) ^ j) ^ α * (ordTwo d : ℝ) ^ (-β) +
            (ordTwo d : ℝ) / ((2 : ℝ) ^ j) ^ (r₁ - 1)) := by
    rw [Finset.sum_range_succ]
    refine add_le_add ?_ (hblock_general J h2J_le hN₁_lt.le le_rfl)
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have h2j_le : 2 ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ j)
    have h2j1_N₁ : 2 ^ (j + 1) ≤ N₁ :=
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hj)).trans h2J_le
    exact hblock_general j h2j_le le_rfl h2j1_N₁
  calc (twoPowRpowCongruenceCount d r₁ f x : ℝ)
      ≤ cnt (Finset.Icc 1 N₁) := hcnt_le
    _ ≤ 1 + (∑ j ∈ Finset.range J, cnt (Finset.Ioc (2 ^ j) (2 ^ (j + 1)))) +
          cnt (Finset.Ioc (2 ^ J) N₁) := hpart
    _ ≤ 1 + (3 * (ordTwo d : ℝ) ^ (1 / r₁) +
          C_blk * (2 * X₁ / (ordTwo d : ℝ) + G_α * X₁ ^ α * (ordTwo d : ℝ) ^ (-β) +
            (2 : ℝ) ^ (r₁ - 1) * G_r * (ordTwo d : ℝ) ^ (1 / r₁))) := by
        linarith [hblocks_sum, hsum_all_blocks]
    _ ≤ 4 * (ordTwo d : ℝ) ^ (1 / r₁) +
          C_blk * (2 * (K_x * (Real.log x) ^ (1 / r₁)) / (ordTwo d : ℝ) +
            G_α * (K_x ^ α * (Real.log x) ^ (α / r₁)) * (ordTwo d : ℝ) ^ (-β) +
            (2 : ℝ) ^ (r₁ - 1) * G_r * (ordTwo d : ℝ) ^ (1 / r₁)) := by
        have h1_le : (1 : ℝ) ≤ (ordTwo d : ℝ) ^ (1 / r₁) := hL_rpow_ge1
        have h1 : 2 * X₁ / (ordTwo d : ℝ) ≤ 2 * (K_x * (Real.log x) ^ (1 / r₁)) / (ordTwo d : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX₁_le zero_le_two) hL_pos.le
        have h2 : G_α * X₁ ^ α * (ordTwo d : ℝ) ^ (-β) ≤
            G_α * (K_x ^ α * (Real.log x) ^ (α / r₁)) * (ordTwo d : ℝ) ^ (-β) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX₁_α hGα_pos.le) (by positivity)
        nlinarith [hC_blk_pos]
    _ = (2 * C_blk * K_x) * ((Real.log x) ^ (1 / r₁) / (ordTwo d : ℝ)) +
          (C_blk * G_α * K_x ^ α) * ((Real.log x) ^ (α / r₁) * (ordTwo d : ℝ) ^ (-β)) +
          (4 + C_blk * (2 : ℝ) ^ (r₁ - 1) * G_r) * (ordTwo d : ℝ) ^ (1 / r₁) := by ring
    _ ≤ C_tot * ((Real.log x) ^ (1 / r₁) / (ordTwo d : ℝ) +
          (Real.log x) ^ (α / r₁) * (ordTwo d : ℝ) ^ (-β) + (ordTwo d : ℝ) ^ (1 / r₁)) := by
        have hC1 : 2 * C_blk * K_x ≤ C_tot := by
          rw [hC_tot_def]
          linarith [show 0 ≤ K_x + 4 + C_blk * G_α * K_x ^ α +
            C_blk * (2 : ℝ) ^ (r₁ - 1) * G_r by positivity]
        have hC2 : C_blk * G_α * K_x ^ α ≤ C_tot := by
          rw [hC_tot_def]
          linarith [show 0 ≤ K_x + 4 + 2 * C_blk * K_x +
            C_blk * (2 : ℝ) ^ (r₁ - 1) * G_r by positivity]
        have hC3 : 4 + C_blk * (2 : ℝ) ^ (r₁ - 1) * G_r ≤ C_tot := by
          rw [hC_tot_def]
          linarith [show 0 ≤ K_x + 2 * C_blk * K_x + C_blk * G_α * K_x ^ α by positivity]
        have ht1 : 0 ≤ (Real.log x) ^ (1 / r₁) / (ordTwo d : ℝ) :=
          div_nonneg (Real.rpow_nonneg hlogx_pos.le _) hL_pos.le
        have ht2 : 0 ≤ (Real.log x) ^ (α / r₁) * (ordTwo d : ℝ) ^ (-β) :=
          mul_nonneg (Real.rpow_nonneg hlogx_pos.le _) (by positivity)
        have ht3 : 0 ≤ (ordTwo d : ℝ) ^ (1 / r₁) := by positivity
        nlinarith

/-- **Exponent-pair congruence bound for non-integer powers** (Ding–Li, Lemma 3.4):
for every derivative-scale exponent pair $(\kappa, \lambda)$ and every non-integer $r_1 > 1$,
there exists $C > 0$ such that for all odd $d \ge 1$, $f \in \mathbb{Z}$, and $x \ge 2$,
$$\begin{aligned}
\#\Bigl\{1 \le m \le (\log(2x)/\log 2)^{1/r_1} : 2^{\lfloor m^{r_1}\rfloor} \equiv f \pmod{d}\Bigr\}
  &\le C \biggl(\frac{(\log x)^{1/r_1}}{e_2(d)} \\
  &\quad + (\log x)^{\frac{r_1 \kappa + \lambda}{r_1 (1 + \kappa)}}
      e_2(d)^{-\frac{\kappa}{1 + \kappa}} + e_2(d)^{\frac{1}{r_1}}\biggr).
\end{aligned}$$ -/
theorem fractPowerCongruenceCount_le_of_exponentPair {κ lam : ℝ}
    (hpair : IsDerivScaleExponentPair κ lam)
    {r₁ : ℝ} (hr₁ : 1 < r₁) (hr₁_not_nat : ∀ n : ℕ, r₁ ≠ (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ¬ 2 ∣ d → ∀ (f : ℤ) (x : ℝ), 2 ≤ x →
      (twoPowRpowCongruenceCount d r₁ f x : ℝ) ≤
        C * ((Real.log x) ^ (1 / r₁) / (ordTwo d : ℝ) +
          (Real.log x) ^ ((r₁ * κ + lam) / (r₁ * (1 + κ))) *
            (ordTwo d : ℝ) ^ (-(κ / (1 + κ))) +
          (ordTwo d : ℝ) ^ (1 / r₁)) := by
  obtain ⟨C_blk, hC_blk_pos, h_blk⟩ :=
    dyadic_block_fract_bound_of_exponentPair hpair hr₁ hr₁_not_nat
  have hκ_nn : 0 ≤ κ := hpair.1
  have hlam_pos : 0 < lam := by linarith [hpair.2.2.1]
  obtain ⟨α, hα_def⟩ : ∃ α : ℝ, α = (r₁ * κ + lam) / (1 + κ) := ⟨_, rfl⟩
  obtain ⟨β, hβ_def⟩ : ∃ β : ℝ, β = κ / (1 + κ) := ⟨_, rfl⟩
  have hα_pos : 0 < α := by rw [hα_def]; positivity
  obtain ⟨K_x, hKx_def⟩ : ∃ K_x : ℝ, K_x = (2 / Real.log 2) ^ (1 / r₁) := ⟨_, rfl⟩
  have hKx_ge1 : 1 ≤ K_x := by
    rw [hKx_def]
    refine Real.one_le_rpow ?_ (by positivity)
    rw [one_le_div (Real.log_pos one_lt_two)]
    exact (Real.log_two_lt_d9).le.trans (by norm_num)
  have hKx_pos : 0 < K_x := zero_lt_one.trans_le hKx_ge1
  obtain ⟨G_α, hGα_def⟩ : ∃ G_α : ℝ, G_α = (2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1) := ⟨_, rfl⟩
  have h2α_gt1 : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow one_lt_two hα_pos
  have hGα_pos : 0 < G_α := by rw [hGα_def]; exact div_pos (by positivity) (by linarith)
  obtain ⟨G_r, hGr_def⟩ : ∃ G_r : ℝ, G_r = 1 / (1 - (2 : ℝ) ^ (-(r₁ - 1))) := ⟨_, rfl⟩
  have h2r_lt1 : (2 : ℝ) ^ (-(r₁ - 1)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hGr_pos : 0 < G_r := by rw [hGr_def]; exact div_pos zero_lt_one (by linarith)
  obtain ⟨C_tot, hC_tot_def⟩ : ∃ C_tot : ℝ,
      C_tot = K_x + 4 + 2 * C_blk * K_x + C_blk * G_α * K_x ^ α +
        C_blk * (2 : ℝ) ^ (r₁ - 1) * G_r := ⟨_, rfl⟩
  have hC_tot_pos : 0 < C_tot := by rw [hC_tot_def]; positivity
  refine ⟨C_tot, hC_tot_pos, fun d hd1 hodd f x hx ↦ ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2x_le : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul two_ne_zero (by linarith)]
    linarith [Real.log_le_log zero_lt_two hx]
  obtain ⟨X₁, hX₁_def⟩ : ∃ X₁ : ℝ, X₁ = (Real.log (2 * x) / Real.log 2) ^ (1 / r₁) := ⟨_, rfl⟩
  have hX₁_pos : 0 < X₁ := by
    rw [hX₁_def]; exact Real.rpow_pos_of_pos (div_pos (Real.log_pos (by linarith)) hlog2_pos) _
  have hX₁_le : X₁ ≤ K_x * (Real.log x) ^ (1 / r₁) := by
    rw [hX₁_def, hKx_def]
    calc (Real.log (2 * x) / Real.log 2) ^ (1 / r₁)
        ≤ ((2 / Real.log 2) * Real.log x) ^ (1 / r₁) := by
          refine Real.rpow_le_rpow (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le) ?_
            (by positivity)
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right hlog2x_le hlog2_pos.le
      _ = (2 / Real.log 2) ^ (1 / r₁) * (Real.log x) ^ (1 / r₁) :=
          Real.mul_rpow (div_nonneg zero_le_two hlog2_pos.le) hlogx_pos.le
  have hα_div_eq : (r₁ * κ + lam) / (r₁ * (1 + κ)) = α / r₁ := by
    have hdenom_ne : 1 + κ ≠ 0 := by positivity
    rw [hα_def]
    field_simp [hr₁.ne', hdenom_ne]
  rw [hα_div_eq, ← hβ_def]
  rcases eq_or_lt_of_le hd1 with rfl | hd_gt1
  · rw [ordTwo_one, Nat.cast_one, div_one, Real.one_rpow, mul_one, Real.one_rpow]
    have htriv : (twoPowRpowCongruenceCount 1 r₁ f x : ℝ) ≤ X₁ := by
      calc (twoPowRpowCongruenceCount 1 r₁ f x : ℝ)
          ≤ ((Finset.Icc 1 ⌊X₁⌋₊).card : ℝ) := by
            rw [twoPowRpowCongruenceCount_def, ← hX₁_def]
            exact_mod_cast Finset.card_filter_le _ _
        _ ≤ (⌊X₁⌋₊ : ℝ) := by
            have hcard : (Finset.Icc 1 ⌊X₁⌋₊).card ≤ ⌊X₁⌋₊ := by simp
            exact_mod_cast hcard
        _ ≤ X₁ := Nat.floor_le hX₁_pos.le
    calc (twoPowRpowCongruenceCount 1 r₁ f x : ℝ)
        ≤ K_x * (Real.log x) ^ (1 / r₁) := htriv.trans hX₁_le
      _ ≤ C_tot * ((Real.log x) ^ (1 / r₁) + (Real.log x) ^ (α / r₁) + 1) := by
          have hC_ge : K_x ≤ C_tot := by
            rw [hC_tot_def]
            linarith [show 0 ≤ 4 + 2 * C_blk * K_x + C_blk * G_α * K_x ^ α +
              C_blk * (2 : ℝ) ^ (r₁ - 1) * G_r by positivity]
          have : 0 ≤ (Real.log x) ^ (α / r₁) + 1 := by
            have := Real.rpow_nonneg hlogx_pos.le (α / r₁); linarith
          nlinarith [Real.rpow_nonneg hlogx_pos.le (1 / r₁)]
  have hd3 : 3 ≤ d := by
    have : d ≠ 2 := fun h2 ↦ hodd (h2 ▸ dvd_rfl)
    omega
  refine fractPowerCongruenceCount_le_of_three_le hC_blk_pos hr₁ hα_pos hGα_pos hGα_def hGr_def
    hC_tot_pos hC_tot_def hx hX₁_def hX₁_pos hX₁_le hd3 hodd fun y {B h} hBL hh1 hhB ↦ ?_
  have hb := h_blk (two_le_ordTwo_of_odd hd3 hodd) y hBL hh1 hhB
  rwa [← hα_def, ← hβ_def] at hb

/-- Uniform-in-residue-class corollary of `fractPowerCongruenceCount_le_of_exponentPair`
(Ding–Li, Lemma 3.4). -/
theorem twoPowRpowCongruenceMax_le_of_exponentPair {κ lam : ℝ}
    (hpair : IsDerivScaleExponentPair κ lam)
    {r₁ : ℝ} (hr₁ : 1 < r₁) (hr₁_not_nat : ∀ n : ℕ, r₁ ≠ (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ¬ 2 ∣ d → ∀ (x : ℝ), 2 ≤ x →
      (twoPowRpowCongruenceMax d r₁ x : ℝ) ≤
        C * ((Real.log x) ^ (1 / r₁) / (ordTwo d : ℝ) +
          (Real.log x) ^ ((r₁ * κ + lam) / (r₁ * (1 + κ))) *
            (ordTwo d : ℝ) ^ (-(κ / (1 + κ))) +
          (ordTwo d : ℝ) ^ (1 / r₁)) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    fractPowerCongruenceCount_le_of_exponentPair hpair hr₁ hr₁_not_nat
  refine ⟨C, hC_pos, fun d hd1 hodd x hx ↦ ?_⟩
  rw [twoPowRpowCongruenceMax_def]
  obtain ⟨f, _, hsup_eq⟩ := Finset.exists_mem_eq_sup (Finset.range d)
    (Finset.nonempty_range_iff.mpr (by omega)) (fun f ↦ twoPowRpowCongruenceCount d r₁ (f : ℤ) x)
  rw [hsup_eq]
  exact hC d hd1 hodd (f : ℤ) x hx

/-- Specialization of `fractPowerCongruenceCount_le_of_exponentPair` to the exact $q$-fold
Weyl–van der Corput $A^q B$-process family
$\bigl(\kappa_q, \lambda_q\bigr) = \bigl(\frac{1}{4 \cdot 2^q - 2},
  1 - \frac{q + 1}{4 \cdot 2^q - 2}\bigr)$
(Ding–Li, Lemma 3.4). -/
theorem fractPowerCongruenceCount_le_of_aProcess (q : ℕ)
    {r₁ : ℝ} (hr₁ : 1 < r₁) (hr₁_not_nat : ∀ n : ℕ, r₁ ≠ (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ¬ 2 ∣ d → ∀ (f : ℤ) (x : ℝ), 2 ≤ x →
      (twoPowRpowCongruenceCount d r₁ f x : ℝ) ≤
        C * ((Real.log x) ^ (1 / r₁) / (ordTwo d : ℝ) +
          (Real.log x) ^ ((r₁ * (1 / (4 * (2 : ℝ) ^ q - 2)) +
            (1 - ((q : ℝ) + 1) / (4 * (2 : ℝ) ^ q - 2))) /
            (r₁ * (1 + 1 / (4 * (2 : ℝ) ^ q - 2)))) *
            (ordTwo d : ℝ) ^ (-((1 / (4 * (2 : ℝ) ^ q - 2)) /
              (1 + 1 / (4 * (2 : ℝ) ^ q - 2)))) +
          (ordTwo d : ℝ) ^ (1 / r₁)) :=
  fractPowerCongruenceCount_le_of_exponentPair (isDerivScaleExponentPair_aProcess_pow q)
    hr₁ hr₁_not_nat

/-- Uniform-in-residue-class corollary of `fractPowerCongruenceCount_le_of_aProcess`
(Ding–Li, Lemma 3.4). -/
theorem twoPowRpowCongruenceMax_le_of_aProcess (q : ℕ)
    {r₁ : ℝ} (hr₁ : 1 < r₁) (hr₁_not_nat : ∀ n : ℕ, r₁ ≠ (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ¬ 2 ∣ d → ∀ (x : ℝ), 2 ≤ x →
      (twoPowRpowCongruenceMax d r₁ x : ℝ) ≤
        C * ((Real.log x) ^ (1 / r₁) / (ordTwo d : ℝ) +
          (Real.log x) ^ ((r₁ * (1 / (4 * (2 : ℝ) ^ q - 2)) +
            (1 - ((q : ℝ) + 1) / (4 * (2 : ℝ) ^ q - 2))) /
            (r₁ * (1 + 1 / (4 * (2 : ℝ) ^ q - 2)))) *
            (ordTwo d : ℝ) ^ (-((1 / (4 * (2 : ℝ) ^ q - 2)) /
              (1 + 1 / (4 * (2 : ℝ) ^ q - 2)))) +
          (ordTwo d : ℝ) ^ (1 / r₁)) :=
  twoPowRpowCongruenceMax_le_of_exponentPair (isDerivScaleExponentPair_aProcess_pow q)
    hr₁ hr₁_not_nat

end Lemma33

end Papers.arxiv_2606_06118
