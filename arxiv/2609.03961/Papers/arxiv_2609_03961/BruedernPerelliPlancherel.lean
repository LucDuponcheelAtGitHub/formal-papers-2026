module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, Alexandru Zaharescu, Dirk
   Zeindler, "On the exponential sum over squarefree integers", arXiv:2609.03961,
   https://arxiv.org/abs/2609.03961. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03961.BruedernPerelliContour
public import Papers.arxiv_2609_03961.BruedernPerelliFourierKernel

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Papers.arxiv_2609_03961.BruedernPerelliMeanSquare
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Data.ZMod.Count
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel

/-!
# Gauss Sum Bounds, Character Orthogonality, and Dyadic Major-Arc Mean Square

This module proves the general $\sqrt{d}$ Gauss sum upper bound for arbitrary (not necessarily
primitive) Dirichlet characters, character orthogonality over reduced residues modulo $q$, and the
conditional dyadic $\beta$-block mean-square discrepancy bound (`[BP, Lemma 3]`) under
`GeneralizedRiemannHypothesis` with standard Lean axioms. It also publicly re-exports the
truncated Gaussian Bessel–Plancherel inequality from `BruedernPerelliFourierKernel`.

## Main declarations

- `Papers.arxiv_2609_03961.norm_gaussSum_inv_stdAddChar_le_sqrt`
- `Papers.arxiv_2609_03961.exists_sum_coprime_integral_abelSqfreeExpSum_sub_approx_sq_le`

## Source correspondence

Section 6 (`sec:three`, `\eqref{eq:BP-lemma4}` prerequisite mean-square estimate) of
`arXiv:2609.03961`.

## Formalization Notes

None.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ArithmeticFunction.Moebius BigOperators Real Topology

namespace Papers.arxiv_2609_03961

section GaussSumAndOrthogonality

private lemma ite_gcd_eq_one_eq_sum_divisors_moebius {d : ℕ} [NeZero d] (j : ℕ) :
    (if j.gcd d = 1 then (1 : ℂ) else 0) = ∑ k ∈ d.divisors, if k ∣ j then (μ k : ℂ) else 0 := by
  have hd_pos : 0 < d := NeZero.pos d
  have hgcd_pos : 0 < j.gcd d := Nat.gcd_pos_of_pos_right j hd_pos
  have hmoeb : ∑ k ∈ (j.gcd d).divisors, (μ k : ℂ) = if j.gcd d = 1 then 1 else 0 := by
    have h1 := congrArg (fun f : ArithmeticFunction ℤ ↦ f (j.gcd d))
      ArithmeticFunction.moebius_mul_coe_zeta
    simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h1
    exact_mod_cast h1
  rw [← hmoeb, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k; simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hd_pos.ne', hgcd_pos.ne', and_comm]

private lemma stdAddChar_natCast_mul_eq {m k d : ℕ} [NeZero m] [NeZero k] [NeZero d]
    (hmk : m * k = d) (y : ZMod m) :
    ZMod.stdAddChar ((k * y.val : ℕ) : ZMod d) = ZMod.stdAddChar ((1 : ZMod m) * y) := by
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hd : (d : ℂ) = (m : ℂ) * (k : ℂ) := by exact_mod_cast hmk.symm
  have h1 : ((k * y.val : ℕ) : ZMod d) = (((k * y.val : ℕ) : ℤ) : ZMod d) := by simp
  have h2 : (1 : ZMod m) * y = ((y.val : ℤ) : ZMod m) := by simp
  rw [h1, h2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, hd]
  congr 1; push_cast; field_simp

private lemma sum_zmod_ite_dvd_inv_mul_stdAddChar {d f : ℕ} [NeZero d]
    (φ : DirichletCharacter ℂ f) {k : ℕ} (hk : k ∈ d.divisors) :
    have : NeZero (d / k) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos d)
      (Nat.mem_divisors.mp hk).1) (Nat.pos_of_mem_divisors hk)).ne'⟩
    (∑ x : ZMod d, if k ∣ x.val then φ⁻¹ (x.val : ZMod f) * ZMod.stdAddChar x else 0) =
      φ⁻¹ (k : ZMod f) *
        ∑ y : ZMod (d / k), φ⁻¹ (y.val : ZMod f) * ZMod.stdAddChar ((1 : ZMod (d / k)) * y) := by
  have hk_dvd : k ∣ d := (Nat.mem_divisors.mp hk).1
  have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk
  have : NeZero k := ⟨hk_pos.ne'⟩
  have hm_pos : 0 < d / k := Nat.div_pos (Nat.le_of_dvd (NeZero.pos d) hk_dvd) hk_pos
  have : NeZero (d / k) := ⟨hm_pos.ne'⟩
  have hstep := ZMod.sum_ite_dvd_val (m := d / k) (n := d) (Nat.div_dvd_of_dvd hk_dvd)
    (fun r : ℕ ↦ φ⁻¹ ((k * r : ℕ) : ZMod f) * ZMod.stdAddChar ((k * r : ℕ) : ZMod d))
  rw [Nat.div_div_self hk_dvd (NeZero.ne d)] at hstep
  have hcongr1 : (∑ x : ZMod d,
        if k ∣ x.val then φ⁻¹ (x.val : ZMod f) * ZMod.stdAddChar x else 0) =
      ∑ x : ZMod d, if k ∣ x.val then φ⁻¹ ((k * (x.val / k) : ℕ) : ZMod f) *
        ZMod.stdAddChar ((k * (x.val / k) : ℕ) : ZMod d) else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by
      split_ifs with hkx
      · rw [Nat.mul_div_cancel' hkx, ZMod.natCast_zmod_val]
      · rfl
  rw [hcongr1, hstep]
  have hmk : (d / k) * k = d := Nat.div_mul_cancel hk_dvd
  simp_rw [show ∀ y : ZMod (d / k),
      φ⁻¹ ((k * y.val : ℕ) : ZMod f) * ZMod.stdAddChar ((k * y.val : ℕ) : ZMod d) =
        φ⁻¹ (k : ZMod f) * (φ⁻¹ (y.val : ZMod f) * ZMod.stdAddChar ((1 : ZMod (d / k)) * y)) from
    fun y ↦ by rw [Nat.cast_mul, map_mul, stdAddChar_natCast_mul_eq hmk y, mul_assoc]]
  exact (Finset.mul_sum _ _ _).symm

/-- For every level $d \ge 1$ and every Dirichlet character $\psi \pmod d$,
$\|\tau(\psi^{-1})\| \le \sqrt{d}$. -/
theorem norm_gaussSum_inv_stdAddChar_le_sqrt {d : ℕ} [NeZero d] (ψ : DirichletCharacter ℂ d) :
    ‖gaussSum ψ⁻¹ ZMod.stdAddChar‖ ≤ Real.sqrt d := by
  classical
  have hd_pos : 0 < d := NeZero.pos d
  set f : ℕ := ψ.conductor
  have hf_pos : 0 < f := Nat.pos_of_ne_zero ψ.conductor_ne_zero
  have : NeZero f := ⟨hf_pos.ne'⟩
  have hf_dvd : f ∣ d := ψ.conductor_dvd_level
  set φ : DirichletCharacter ℂ f := ψ.primitiveCharacter
  have hφ_prim : φ.IsPrimitive := ψ.primitiveCharacter_isPrimitive
  have hψ_val : ∀ x : ZMod d, ψ⁻¹ x =
      (if x.val.gcd d = 1 then (1 : ℂ) else 0) * φ⁻¹ (x.val : ZMod f) := fun x ↦ by
    rw [← ψ.changeLevel_primitiveCharacter]
    by_cases hcop : x.val.Coprime d
    · rw [ite_eq_left (hcop : x.val.gcd d = 1), one_mul]
      have hcl := DirichletCharacter.changeLevel_eq_cast_of_dvd' φ hf_dvd
        (Nat.isCoprime_iff_coprime.mpr hcop)
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hcl
      rw [MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv', hcl]
    · have hnu : ¬ IsUnit x := by
        rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]; exact hcop
      rw [ite_eq_right (hcop : x.val.gcd d ≠ 1), zero_mul, MulChar.map_nonunit _ hnu]
  have hsum_div : gaussSum ψ⁻¹ ZMod.stdAddChar = ∑ k ∈ d.divisors, (μ k : ℂ) *
      ∑ x : ZMod d, if k ∣ x.val then φ⁻¹ (x.val : ZMod f) * ZMod.stdAddChar x else 0 := by
    rw [gaussSum]
    simp_rw [fun x : ZMod d ↦ show ψ⁻¹ x * ZMod.stdAddChar x = ∑ k ∈ d.divisors,
        (μ k : ℂ) * (if k ∣ x.val then φ⁻¹ (x.val : ZMod f) * ZMod.stdAddChar x else 0) by
      rw [hψ_val x, ite_gcd_eq_one_eq_sum_divisors_moebius x.val, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  have hk_eval : ∀ k ∈ d.divisors, k ≠ d / f → (μ k : ℂ) *
      (∑ x : ZMod d, if k ∣ x.val then φ⁻¹ (x.val : ZMod f) * ZMod.stdAddChar x else 0) = 0 :=
    fun k hk hkne ↦ by
      have hk_dvd : k ∣ d := (Nat.mem_divisors.mp hk).1
      have hm_pos : 0 < d / k :=
        Nat.div_pos (Nat.le_of_dvd hd_pos hk_dvd) (Nat.pos_of_mem_divisors hk)
      have : NeZero (d / k) := ⟨hm_pos.ne'⟩
      have hdm : d / (d / k) = k := Nat.div_div_self hk_dvd hd_pos.ne'
      rw [sum_zmod_ite_dvd_inv_mul_stdAddChar φ hk]
      by_cases hkf : k.Coprime f
      · have hfm : f ∣ d / k := by
          have hdvd_mul : f ∣ k * (d / k) := (Nat.mul_div_cancel' hk_dvd).symm ▸ hf_dvd
          exact hkf.symm.dvd_of_dvd_mul_left hdvd_mul
        rw [hφ_prim.sum_inv_mul_stdAddChar hfm (1 : ZMod (d / k))]
        have hm_ne_f : d / k ≠ f := fun hmf ↦ hkne (by rw [← hmf, hdm])
        have hm2 : 2 ≤ d / k := by
          by_contra hlt; have hm1 : d / k = 1 := by omega
          exact hm_ne_f (hm1.trans (Nat.eq_one_of_dvd_one (hm1 ▸ hfm)).symm)
        have : Fact (1 < d / k) := ⟨by omega⟩
        have hndvd : ¬ ((d / k) / f ∣ (1 : ZMod (d / k)).val) := by
          rw [ZMod.val_one (d / k), Nat.dvd_one]; intro hdiv1
          have heq := Nat.mul_div_cancel' hfm; rw [hdiv1, mul_one] at heq; exact hm_ne_f heq.symm
        simp [hndvd]
      · simp [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime] : ¬ IsUnit (k : ZMod f))]
  have hdf_mem : d / f ∈ d.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hf_dvd, hd_pos.ne'⟩
  rw [hsum_div, Finset.sum_eq_single (d / f) (fun k hk hne ↦ hk_eval k hk hne)
    (fun h ↦ absurd hdf_mem h)]
  have hm₀_eq : d / (d / f) = f := Nat.div_div_self hf_dvd hd_pos.ne'
  have : NeZero (d / (d / f)) := ⟨by rw [hm₀_eq]; exact hf_pos.ne'⟩
  have heval₀ : (∑ x : ZMod d,
        if d / f ∣ x.val then φ⁻¹ (x.val : ZMod f) * ZMod.stdAddChar x else 0) =
      φ⁻¹ ((d / f : ℕ) : ZMod f) *
        (φ (((1 : ZMod f).val / 1 : ℕ) : ZMod f) * gaussSum φ⁻¹ ZMod.stdAddChar) := by
    rw [sum_zmod_ite_dvd_inv_mul_stdAddChar φ hdf_mem]; congr 1
    have haux : ∀ (m : ℕ) [NeZero m], m = f →
        (∑ y : ZMod m, φ⁻¹ (y.val : ZMod f) * ZMod.stdAddChar ((1 : ZMod m) * y)) =
          φ (((1 : ZMod f).val / 1 : ℕ) : ZMod f) * gaussSum φ⁻¹ ZMod.stdAddChar :=
      fun m _ hmf ↦ by
        subst hmf
        rw [hφ_prim.sum_inv_mul_stdAddChar dvd_rfl (1 : ZMod f),
          Nat.div_self hf_pos, ite_eq_left (one_dvd _), Nat.cast_one, one_mul]
    exact haux (d / (d / f)) hm₀_eq
  rw [heval₀, norm_mul, norm_mul, norm_mul,
    hφ_prim.inv.norm_gaussSum (ZMod.isPrimitive_stdAddChar f)]
  have hmu : ‖(μ (d / f) : ℂ)‖ ≤ 1 := by
    simpa using (Int.cast_le (R := ℝ)).mpr (ArithmeticFunction.abs_moebius_le_one (n := d / f))
  calc ‖(μ (d / f) : ℂ)‖ * (‖φ⁻¹ ((d / f : ℕ) : ZMod f)‖ *
        (‖φ (((1 : ZMod f).val / 1 : ℕ) : ZMod f)‖ * Real.sqrt f))
      ≤ 1 * (1 * (1 * Real.sqrt f)) := by
        gcongr <;> exact DirichletCharacter.norm_le_one _ _
    _ = Real.sqrt f := by ring
    _ ≤ Real.sqrt d := Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_of_dvd hd_pos hf_dvd))

private lemma star_dirichlet_apply {d : ℕ} [NeZero d] (ψ : DirichletCharacter ℂ d) (y : ZMod d) :
    star (ψ y) = ψ⁻¹ y := by
  by_cases hy : IsUnit y
  · have hu : (hy.unit : ZMod d) = y := IsUnit.unit_spec hy
    have hpow : (ψ y) ^ Fintype.card (ZMod d)ˣ = 1 := by
      rw [← hu, ← MulChar.pow_apply_coe, MulChar.pow_card_eq_one, MulChar.one_apply_coe]
    have hnorm1 : ‖ψ y‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp
        (by rw [← norm_pow, hpow, norm_one])
    have hmul : ψ y * star (ψ y) = 1 := by
      change ψ y * starRingEnd ℂ (ψ y) = 1; rw [Complex.mul_conj', hnorm1]; norm_num
    have hne : ψ y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm1; norm_num at hnorm1
    rw [MulChar.inv_apply_eq_inv']
    exact mul_left_cancel₀ hne (hmul.trans (mul_inv_cancel₀ hne).symm)
  · simp [MulChar.map_nonunit _ hy]

private lemma sum_zmod_norm_sum_dirichlet_sq {d : ℕ} [NeZero d]
    (c : DirichletCharacter ℂ d → ℂ) :
    ∑ y : ZMod d, ‖∑ ψ : DirichletCharacter ℂ d, ψ y * c ψ‖ ^ 2 =
      (d.totient : ℝ) * ∑ ψ : DirichletCharacter ℂ d, ‖c ψ‖ ^ 2 := by
  classical
  refine Complex.ofReal_inj.mp ?_; push_cast
  have h1 : ∀ y : ZMod d, (((‖∑ ψ : DirichletCharacter ℂ d, ψ y * c ψ‖ : ℝ) : ℂ) ^ 2) =
      ∑ ψ₁ : DirichletCharacter ℂ d, ∑ ψ₂ : DirichletCharacter ℂ d,
        (c ψ₁ * star (c ψ₂)) * ((ψ₁ * ψ₂⁻¹) y) := fun y ↦ by
    rw [(Complex.mul_conj' (∑ ψ : DirichletCharacter ℂ d, ψ y * c ψ)).symm, map_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun ψ₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ψ₂ _ ↦ ?_
    rw [map_mul, show starRingEnd ℂ (ψ₂ y) = ψ₂⁻¹ y from star_dirichlet_apply ψ₂ y,
      show starRingEnd ℂ (c ψ₂) = star (c ψ₂) from rfl, MulChar.mul_apply]; ring
  simp_rw [h1]; rw [Finset.sum_comm]
  simp_rw [fun ψ₁ : DirichletCharacter ℂ d ↦ (Finset.sum_comm :
    (∑ y : ZMod d, ∑ ψ₂ : DirichletCharacter ℂ d, (c ψ₁ * star (c ψ₂)) * ((ψ₁ * ψ₂⁻¹) y)) = _)]
  have horth : ∀ ψ₁ ψ₂ : DirichletCharacter ℂ d,
      (∑ y : ZMod d, (ψ₁ * ψ₂⁻¹) y) = if ψ₁ = ψ₂ then (d.totient : ℂ) else 0 := fun ψ₁ ψ₂ ↦ by
    by_cases h : ψ₁ = ψ₂
    · subst h; rw [ite_eq_left rfl, mul_inv_cancel, MulChar.sum_one_eq_card_units,
        ZMod.card_units_eq_totient]
    · rw [ite_eq_right h, MulChar.sum_eq_zero_of_ne_one fun heq ↦ h (mul_inv_eq_one.mp heq)]
  refine (Finset.sum_congr rfl fun ψ₁ _ ↦ ?_).trans (Finset.mul_sum _ _ _).symm
  simp_rw [fun ψ₂ : DirichletCharacter ℂ d ↦ show
      (∑ y : ZMod d, (c ψ₁ * star (c ψ₂)) * ((ψ₁ * ψ₂⁻¹) y)) =
        if ψ₁ = ψ₂ then (d.totient : ℂ) * (((‖c ψ₁‖ : ℝ) : ℂ) ^ 2) else 0 by
    rw [← Finset.mul_sum, horth ψ₁ ψ₂]
    by_cases h : ψ₁ = ψ₂
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
      change c ψ₁ * starRingEnd ℂ (c ψ₁) * (d.totient : ℂ) = _
      rw [Complex.mul_conj']; ring
    · simp [h]]
  simp

private lemma sum_coprime_norm_sub_approx_sq_le_pointwise (hGRH : GeneralizedRiemannHypothesis)
    {q : ℕ} [NeZero q] {N : ℝ} (hN : 0 < N) (β : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    ∑ a ∈ (Finset.range q).filter (·.Coprime q),
        ‖abelSqfreeExpSum ((a : ℝ) / q + β) N -
            ((6 / Real.pi ^ 2 : ℝ) : ℂ) * (bpMultG q : ℂ) *
              ((1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ))⁻¹‖ ^ 2 ≤
      (q.divisors.card : ℝ) * ∑ d ∈ q.divisors.attach,
        ((q : ℝ) / (d.1.totient : ℝ)) * ∑ ψ : DirichletCharacter ℂ d.1,
          ‖shiftedCharIntegral d ψ (1 / 4 + δ) N β‖ ^ 2 := by
  let c (d : q.divisors) (ψ : DirichletCharacter ℂ d.1) : ℂ :=
    gaussSum ψ⁻¹ ZMod.stdAddChar * shiftedCharIntegral d ψ (1 / 4 + δ) N β
  let W (d : q.divisors) (y : ZMod d.1) : ℂ :=
    (((μ (q / d.1) : ℝ) ^ 2 / (d.1.totient : ℝ) : ℝ) : ℂ) *
      ∑ ψ : DirichletCharacter ℂ d.1, ψ y * c d ψ
  have hpt : ∀ a ∈ (Finset.range q).filter (·.Coprime q),
      ‖abelSqfreeExpSum ((a : ℝ) / q + β) N -
          ((6 / Real.pi ^ 2 : ℝ) : ℂ) * (bpMultG q : ℂ) *
            ((1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ))⁻¹‖ ^ 2 ≤
        (q.divisors.card : ℝ) * ∑ d ∈ q.divisors.attach, ‖W d (a : ZMod d.1)‖ ^ 2 := fun a ha ↦ by
    have heq := abelSqfreeExpSum_sub_approx_eq_sum_shiftedCharIntegral hGRH
      (Nat.isCoprime_iff_coprime.mpr (Finset.mem_filter.mp ha).2) hN β hδ0 hδ4
    simp only [Int.cast_natCast] at heq; rw [heq]
    rw [show (∑ d ∈ q.divisors.attach, (((μ (q / d.1) : ℝ) ^ 2 / (d.1.totient : ℝ) : ℝ) : ℂ) *
        ∑ ψ : DirichletCharacter ℂ d.1, ψ (a : ZMod d.1) * gaussSum ψ⁻¹ ZMod.stdAddChar *
          shiftedCharIntegral d ψ (1 / 4 + δ) N β) =
        ∑ d ∈ q.divisors.attach, W d (a : ZMod d.1) from
      Finset.sum_congr rfl fun d _ ↦ by dsimp [W, c]; simp_rw [mul_assoc]]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq q.divisors.attach (fun _ ↦ (1 : ℝ))
      (fun d ↦ ‖W d (a : ZMod d.1)‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (by simpa using hcs)
  refine (Finset.sum_le_sum hpt).trans ?_; rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ ↦ ?_) (Nat.cast_nonneg _)
  have hd_dvd : d.1 ∣ q := (Nat.mem_divisors.mp d.2).1
  have htot_pos : (0 : ℝ) < d.1.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos d.1))
  have hsub : ∑ a ∈ (Finset.range q).filter (·.Coprime q), ‖W d (a : ZMod d.1)‖ ^ 2 ≤
      ((q / d.1 : ℕ) : ℝ) * ∑ y : ZMod d.1, ‖W d y‖ ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
      ).trans_eq <| by
      rw [← ZMod.sum_val_eq_sum_range (fun a : ℕ ↦ ‖W d (a : ZMod d.1)‖ ^ 2),
        ZMod.sum_comp_natCast_val hd_dvd (fun y : ZMod d.1 ↦ ‖W d y‖ ^ 2), nsmul_eq_mul]
  have hW_norm : ∀ y : ZMod d.1, ‖W d y‖ ^ 2 ≤
      (1 / (d.1.totient : ℝ) ^ 2) * ‖∑ ψ : DirichletCharacter ℂ d.1, ψ y * c d ψ‖ ^ 2 := fun y ↦ by
    dsimp [W]; rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : |(μ (q / d.1) : ℝ)| ≤ 1 := by
      simpa using (Int.cast_le (R := ℝ)).mpr (ArithmeticFunction.abs_moebius_le_one (n := q / d.1))
    have hmu : (μ (q / d.1) : ℝ) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [div_pow]; gcongr; exact pow_le_one₀ (sq_nonneg _) hmu
  have hc_bd : ∀ ψ : DirichletCharacter ℂ d.1,
      ‖c d ψ‖ ^ 2 ≤ (d.1 : ℝ) * ‖shiftedCharIntegral d ψ (1 / 4 + δ) N β‖ ^ 2 := fun ψ ↦ by
    dsimp [c]; rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (norm_nonneg _) (norm_gaussSum_inv_stdAddChar_le_sqrt ψ) 2).trans_eq
        (Real.sq_sqrt (Nat.cast_nonneg d.1))) (sq_nonneg _)
  have hqd : ((q / d.1 : ℕ) : ℝ) * (d.1 : ℝ) = (q : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hd_dvd
  set S_ψ : ℝ := ∑ ψ : DirichletCharacter ℂ d.1, ‖shiftedCharIntegral d ψ (1 / 4 + δ) N β‖ ^ 2
  calc ∑ a ∈ (Finset.range q).filter (·.Coprime q), ‖W d (a : ZMod d.1)‖ ^ 2
      ≤ ((q / d.1 : ℕ) : ℝ) * ∑ y : ZMod d.1, ‖W d y‖ ^ 2 := hsub
    _ ≤ ((q / d.1 : ℕ) : ℝ) * ((1 / (d.1.totient : ℝ) ^ 2) *
          ∑ y : ZMod d.1, ‖∑ ψ : DirichletCharacter ℂ d.1, ψ y * c d ψ‖ ^ 2) := by
        gcongr; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun y _ ↦ hW_norm y
    _ = ((q / d.1 : ℕ) : ℝ) * ((1 / (d.1.totient : ℝ) ^ 2) *
          ((d.1.totient : ℝ) * ∑ ψ : DirichletCharacter ℂ d.1, ‖c d ψ‖ ^ 2)) := by
        rw [sum_zmod_norm_sum_dirichlet_sq]
    _ ≤ ((q / d.1 : ℕ) : ℝ) * ((1 / (d.1.totient : ℝ) ^ 2) *
          ((d.1.totient : ℝ) * ((d.1 : ℝ) * S_ψ))) := by
        gcongr; dsimp [S_ψ]; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun ψ _ ↦ hc_bd ψ
    _ = ((q : ℝ) / (d.1.totient : ℝ)) * S_ψ := by
        field_simp [htot_pos.ne']; linear_combination S_ψ * hqd

end GaussSumAndOrthogonality

section DyadicPlancherel

private lemma intervalIntegrable_sum_fn {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun β : ℝ ↦ ∑ i ∈ s, f i β) volume a b :=
  (IntervalIntegrable.sum s hf).congr fun β _ ↦ Finset.sum_apply β s f

/-- Conditional reduced-residue mean-square bound on $[-B, B]$ under
`GeneralizedRiemannHypothesis`: for $0 < \delta < \frac{1}{4}$ and $\eta > 0$,
$\sum_{\substack{0 \le a < q \\ (a, q) = 1}} \int_{-B}^B
\|\tilde S(a/q + \beta; N) - \frac{6}{\pi^2} G(q) (\frac{1}{N} - 2\pi i \beta)^{-1}\|^2\,d\beta
\ll_{\delta, \eta} N^{-1/2 + 2\delta} q^{3/2 - 2\delta + 5\eta} (1 + N B)^{3/2 - 2\delta + 4\eta}$
for all $q \ge 1$, $N \ge 2$, and $B > 0$. -/
theorem exists_sum_coprime_integral_abelSqfreeExpSum_sub_approx_sq_le
    (hGRH : GeneralizedRiemannHypothesis) {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] {N B : ℝ}, 2 ≤ N → 0 < B →
      ∑ a ∈ (Finset.range q).filter (·.Coprime q),
        (∫ β in (-B)..B,
          ‖abelSqfreeExpSum ((a : ℝ) / q + β) N -
              ((6 / Real.pi ^ 2 : ℝ) : ℂ) * (bpMultG q : ℂ) *
                ((1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ))⁻¹‖ ^ 2) ≤
        C * N ^ (-1 / 2 + 2 * δ) * (q : ℝ) ^ (3 / 2 - 2 * δ + 5 * η) *
          (1 + N * B) ^ (3 / 2 - 2 * δ + 4 * η) := by
  obtain ⟨_, c_st, _, hc_st, hst⟩ := RiemannZeta.exists_stirling_bounds_on_strip (B := 2)
    (by norm_num)
  obtain ⟨C₁, hC₁, hL1⟩ := exists_norm_LFunction_quarter_add_le_of_grh hGRH hδ0 hδ4 hη
  obtain ⟨C₂, hC₂, hL2⟩ := exists_inv_norm_LFunction_two_mul_quarter_add_le_of_grh hGRH hδ0 hδ4 hη
  obtain ⟨C_div, hC_div, hdiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow (half_pos hη)
  obtain ⟨C_half, hC_half, hhalf⟩ := half_line_fourier_arctan_le hδ0 hδ4 hη
  set σ : ℝ := 1 / 4 + δ
  set α : ℝ := 3 / 2 - 2 * δ + 4 * η
  set K₀ : ℝ := c_st * (8 : ℝ) ^ (1 / 4 - δ) * C₁ * C₂
  have hK₀ : 0 < K₀ := by positivity
  set C_tot : ℝ := C_div ^ 2 * ((2 * Real.pi)⁻¹ ^ 3 * (2 * C_half * K₀ ^ 2) * (2 * Real.pi) ^ α)
  refine ⟨C_tot, by positivity, fun {q} _ {N B} hN2 hB ↦ ?_⟩
  have hN_pos : 0 < N := by linarith
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  set U : ℝ := 2 * Real.pi * N * B; have hU_pos : 0 < U := by positivity
  have hdψ_int : ∀ (d : q.divisors) (ψ : DirichletCharacter ℂ d.1),
      IntervalIntegrable (fun β : ℝ ↦ ‖shiftedCharIntegral d ψ σ N β‖ ^ 2) volume (-B) B ∧
        ∫ β in (-B)..B, ‖shiftedCharIntegral d ψ σ N β‖ ^ 2 ≤
          ((2 * Real.pi)⁻¹ ^ 3 * (2 * C_half * K₀ ^ 2) * (2 * Real.pi) ^ α) *
            N ^ (-1 / 2 + 2 * δ) * (q : ℝ) ^ (1 / 2 - 2 * δ + 4 * η) * (1 + N * B) ^ α :=
    fun d ψ ↦ by
      have hdq : d.1 ∣ q := (Nat.mem_divisors.mp d.2).1
      set g : ℕ := q / d.1
      have hg1 : 1 ≤ g :=
        Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hdq) (Nat.pos_of_mem_divisors d.2)
      set χ : DirichletCharacter ℂ q := DirichletCharacter.changeLevel hdq ψ
      let G (t : ℝ) : ℂ := (((g : ℝ) / N : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) *
        (χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I) /
          (χ ^ 2).LFunction (2 * ((σ : ℂ) + (t : ℂ) * Complex.I)))
      have hG_cont : Continuous G := by
        refine continuous_iff_continuousAt.mpr fun t ↦ ?_
        have hs0 : ∀ n : ℕ, (σ : ℂ) + (t : ℂ) * Complex.I ≠ -(n : ℂ) := fun n h ↦ by
          have := congrArg Complex.re h; simp [σ] at this; linarith [Nat.cast_nonneg (α := ℝ) n]
        have hs1 : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h ↦ by
          have := congrArg Complex.re h; simp [σ] at this; linarith
        have h2s1 : 2 * ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := fun h ↦ by
          have := congrArg Complex.re h; simp [σ] at this; linarith
        have hL2_ne : (χ ^ 2).LFunction (2 * ((σ : ℂ) + (t : ℂ) * Complex.I)) ≠ 0 :=
          hGRH.LFunction_ne_zero_of_half_lt_re _ (by simp [σ]; linarith) h2s1
        have hlin : Continuous fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * Complex.I := by fun_prop
        have hc1 : ContinuousAt (fun y : ℝ ↦
            (((g : ℝ) / N : ℝ) : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I))) t :=
          (Continuous.const_cpow (hlin.neg)
            (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity)))).continuousAt
        have hc2 : ContinuousAt (fun y : ℝ ↦ Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)) t :=
          ContinuousAt.comp (g := Complex.Gamma) (f := fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * Complex.I)
            (Complex.differentiableAt_Gamma _ hs0).continuousAt hlin.continuousAt
        have hc3 : ContinuousAt (fun y : ℝ ↦ χ.LFunction ((σ : ℂ) + (y : ℂ) * Complex.I)) t :=
          ContinuousAt.comp (g := χ.LFunction) (f := fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * Complex.I)
            (DirichletCharacter.differentiableAt_LFunction χ _ (.inl hs1)).continuousAt
            hlin.continuousAt
        have hc4 : ContinuousAt (fun y : ℝ ↦
            (χ ^ 2).LFunction (2 * ((σ : ℂ) + (y : ℂ) * Complex.I))) t :=
          ContinuousAt.comp (g := (χ ^ 2).LFunction)
            (f := fun y : ℝ ↦ 2 * ((σ : ℂ) + (y : ℂ) * Complex.I))
            (DirichletCharacter.differentiableAt_LFunction (χ ^ 2) _ (.inl h2s1)).continuousAt
            (continuous_const.mul hlin).continuousAt
        exact ((hc1.mul hc2).mul (hc3.div hc4 hL2_ne))
      set M : ℝ := K₀ * N ^ σ * (q : ℝ) ^ (1 / 4 - δ + 2 * η)
      have hM_nn : 0 ≤ M := by positivity
      have hG_bd : ∀ t : ℝ, ‖G t‖ ≤ M * (|t| + 8) ^ (2 * η) * Real.exp (-Real.pi * |t| / 2) :=
        fun t ↦ by
          dsimp [G]
          rw [norm_mul, norm_mul, norm_div,
            Complex.norm_cpow_eq_rpow_re_of_pos (div_pos (Nat.cast_pos.mpr hg1) hN_pos)]
          have hre_s : (-((σ : ℂ) + (t : ℂ) * Complex.I)).re = -σ := by simp
          rw [hre_s, div_eq_mul_inv]
          have hgn : ((g : ℝ) / N) ^ (-σ) ≤ N ^ σ := by
            rw [Real.div_rpow (by positivity) hN_pos.le, Real.rpow_neg hN_pos.le, div_inv_eq_mul]
            exact mul_le_of_le_one_left (by positivity)
              (Real.rpow_le_one_of_one_le_of_nonpos
                (by exact_mod_cast hg1) (by dsimp [σ]; linarith))
          have hgam := (hst ((σ : ℂ) + (t : ℂ) * Complex.I) (by simp [σ]; linarith)
            (by simp [σ]; linarith)).2
          have him_eq : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
          have hre_eq : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
          rw [him_eq, hre_eq] at hgam
          have h8t :
              (1 + |t|) ^ (σ - 1 / 2) ≤ (8 : ℝ) ^ (1 / 4 - δ) * (|t| + 8) ^ (-1 / 4 + δ) := by
            have h1 : (|t| + 8) / 8 ≤ 1 + |t| := by linarith [abs_nonneg t]
            calc (1 + |t|) ^ (σ - 1 / 2)
                ≤ ((|t| + 8) / 8) ^ (-1 / 4 + δ) := by
                  rw [show σ - 1 / 2 = -1 / 4 + δ by dsimp [σ]; ring]
                  exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
              _ = _ := by
                  rw [Real.div_rpow (by positivity) (by norm_num), div_eq_inv_mul,
                    ← Real.rpow_neg (by norm_num)]; congr 2; ring
          have h1L := hL1 χ t; have h2L := hL2 χ t
          have hq_exp : (q : ℝ) ^ (1 / 4 - δ + η) * (q : ℝ) ^ η = (q : ℝ) ^ (1 / 4 - δ + 2 * η) :=
            by rw [← Real.rpow_add hq_pos]; congr 1; ring
          have ht_exp : (|t| + 8) ^ (-1 / 4 + δ) * (|t| + 8) ^ (1 / 4 - δ + η) * (|t| + 8) ^ η =
              (|t| + 8) ^ (2 * η) := by
            rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]; congr 1; ring
          calc ((g : ℝ) / N) ^ (-σ) * ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
                (‖χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
                  ‖(χ ^ 2).LFunction (2 * ((σ : ℂ) + (t : ℂ) * Complex.I))‖⁻¹)
              ≤ N ^ σ * (c_st * ((8 : ℝ) ^ (1 / 4 - δ) * (|t| + 8) ^ (-1 / 4 + δ)) *
                  Real.exp (-Real.pi * |t| / 2)) *
                ((C₁ * (q : ℝ) ^ (1 / 4 - δ + η) * (|t| + 8) ^ (1 / 4 - δ + η)) *
                  (C₂ * (q : ℝ) ^ η * (|t| + 8) ^ η)) := by
                gcongr; exact hgam.trans (by gcongr)
            _ = (K₀ * N ^ σ * ((q : ℝ) ^ (1 / 4 - δ + η) * (q : ℝ) ^ η)) *
                  ((|t| + 8) ^ (-1 / 4 + δ) * (|t| + 8) ^ (1 / 4 - δ + η) * (|t| + 8) ^ η) *
                  Real.exp (-Real.pi * |t| / 2) := by dsimp [K₀]; ring
            _ = M * (|t| + 8) ^ (2 * η) * Real.exp (-Real.pi * |t| / 2) := by
                rw [hq_exp, ht_exp]
      let J_pos (u : ℝ) : ℝ := (1 + u ^ 2) ^ (-σ) *
        ‖∫ t : ℝ, G t * (Real.exp (-t * Real.arctan u) : ℂ) *
            Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))‖ ^ 2
      let G' (t : ℝ) : ℂ := star (G (-t))
      let J_neg (u : ℝ) : ℝ := (1 + u ^ 2) ^ (-σ) *
        ‖∫ t : ℝ, G' t * (Real.exp (-t * Real.arctan u) : ℂ) *
            Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))‖ ^ 2
      have hG'_cont : Continuous G' := continuous_star.comp (hG_cont.comp continuous_neg)
      have hG'_bd : ∀ t : ℝ, ‖G' t‖ ≤ M * (|t| + 8) ^ (2 * η) * Real.exp (-Real.pi * |t| / 2) :=
        fun t ↦ by dsimp only [G']; rw [norm_star]; simpa [abs_neg] using hG_bd (-t)
      obtain ⟨hJp_cont, hJp_bd⟩ := hhalf hG_cont hM_nn hG_bd hU_pos
      obtain ⟨hJn_cont, hJn_bd⟩ := hhalf hG'_cont hM_nn hG'_bd hU_pos
      have hshift_norm : ∀ β : ℝ,
          ‖shiftedCharIntegral d ψ σ N β‖ ^ 2 = (2 * Real.pi)⁻¹ ^ 2 * J_pos (2 * Real.pi * N * β) :=
        fun β ↦ by
          set u : ℝ := 2 * Real.pi * N * β
          have hrew : shiftedCharIntegral d ψ σ N β = (2 * Real.pi : ℂ)⁻¹ *
              (Complex.exp (((-σ * logPhase u : ℝ) : ℂ) +
                  Complex.I * (σ : ℂ) * (Real.arctan u : ℂ)) *
                ∫ t : ℝ, G t * (Real.exp (-t * Real.arctan u) : ℂ) *
                  Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))) := by
            rw [shiftedCharIntegral_def]; congr 1; rw [← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
            dsimp only [G, g, χ, u]
            rw [cpow_div_sub_two_pi_mul_I_eq hg1 hN_pos β σ t]; ring
          have hexp_norm : ‖Complex.exp (((-σ * logPhase u : ℝ) : ℂ) +
              Complex.I * (σ : ℂ) * (Real.arctan u : ℂ))‖ ^ 2 = (1 + u ^ 2) ^ (-σ) := by
            have hre : (((-σ * logPhase u : ℝ) : ℂ) +
                Complex.I * (σ : ℂ) * (Real.arctan u : ℂ)).re = -σ * logPhase u := by
              simp [mul_assoc]
            rw [Complex.norm_exp, hre, ← Real.exp_nat_mul, Real.rpow_def_of_pos (by positivity),
              logPhase_def]
            congr 1; push_cast; ring
          rw [hrew, norm_mul, norm_mul, mul_pow, mul_pow, hexp_norm, norm_inv, norm_mul,
            Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hneg_sym : ∀ u : ℝ, J_pos (-u) = J_neg u := fun u ↦ by
        have hl : logPhase (-u) = logPhase u := logPhase_neg u
        dsimp only [J_pos, J_neg]; rw [neg_sq, hl, Real.arctan_neg]; congr 1
        have h1 : (∫ t : ℝ, G t * (Real.exp (-t * -Real.arctan u) : ℂ) *
              Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))) =
            star (∫ t : ℝ, G' t * (Real.exp (-t * Real.arctan u) : ℂ) *
              Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))) := by
          rw [← MeasureTheory.integral_neg_eq_self]
          change _ = starRingEnd ℂ _; rw [← integral_conj]
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          dsimp [G']; change _ = starRingEnd ℂ _
          rw [map_mul, map_mul, starRingEnd_self_apply, Complex.conj_ofReal,
            ← Complex.exp_conj]; congr 2
          · simp only [neg_mul, mul_neg, neg_neg]
          · simp
        rw [h1, norm_star]
      have hJ_cont_sym : ContinuousOn J_pos (Set.Icc (-U) U) := by
        have hneg_Icc : ContinuousOn J_pos (Set.Icc (-U) 0) :=
          (hJn_cont.comp continuousOn_neg fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
            ).congr fun u _ ↦ by
              change J_pos u = J_neg (-u); rw [← hneg_sym (-u), neg_neg]
        have hp_union : Set.Icc (-U) U = Set.Icc (-U) 0 ∪ Set.Icc 0 U :=
          (Set.Icc_union_Icc_eq_Icc (by linarith) hU_pos.le).symm
        rw [hp_union]
        exact ContinuousOn.union_of_isClosed hneg_Icc hJp_cont isClosed_Icc isClosed_Icc
      have hlin_β : Continuous fun β : ℝ ↦ 2 * Real.pi * N * β := by fun_prop
      have hint_β : IntervalIntegrable (fun β : ℝ ↦ ‖shiftedCharIntegral d ψ σ N β‖ ^ 2)
          volume (-B) B := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by linarith)]
        refine ((hJ_cont_sym.comp hlin_β.continuousOn fun β hβ ↦ ?_).const_mul
          ((2 * Real.pi)⁻¹ ^ 2)).congr fun β _ ↦ hshift_norm β
        exact ⟨by dsimp [U]; nlinarith [hβ.1, Real.pi_pos],
          by dsimp [U]; nlinarith [hβ.2, Real.pi_pos]⟩
      refine ⟨hint_β, ?_⟩
      have hsub_u : ∫ β in (-B)..B, ‖shiftedCharIntegral d ψ σ N β‖ ^ 2 =
          (2 * Real.pi)⁻¹ ^ 3 * N⁻¹ *
            ((∫ u in (0 : ℝ)..U, J_neg u) + ∫ u in (0 : ℝ)..U, J_pos u) := by
        simp_rw [hshift_norm]; rw [intervalIntegral.integral_const_mul]
        have hcomp := intervalIntegral.integral_comp_mul_left (a := -B) (b := B) J_pos
          (by positivity : 2 * Real.pi * N ≠ 0)
        dsimp at hcomp; rw [show 2 * Real.pi * N * -B = -U by dsimp [U]; ring,
          show 2 * Real.pi * N * B = U from rfl] at hcomp
        rw [hcomp, ← intervalIntegral.integral_add_adjacent_intervals
          (b := 0) ((hJ_cont_sym.mono (Set.Icc_subset_Icc_right hU_pos.le)
            ).intervalIntegrable_of_Icc (by linarith))
          (hJp_cont.intervalIntegrable_of_Icc hU_pos.le)]
        have hneg_int : ∫ u in (-U)..0, J_pos u = ∫ u in (0 : ℝ)..U, J_neg u := by
          have hsub := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := U) J_pos
          rw [neg_zero] at hsub
          exact hsub.symm.trans (intervalIntegral.integral_congr fun u _ ↦ hneg_sym u)
        rw [hneg_int]; field_simp [Real.pi_ne_zero, hN_pos.ne']
      have hU_pow : (1 + U) ^ α ≤ (2 * Real.pi) ^ α * (1 + N * B) ^ α := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (by positivity)
          (by dsimp [U]; nlinarith [Real.two_le_pi]) (by dsimp [α]; linarith)
      have hM_sq : N⁻¹ * M ^ 2 =
          K₀ ^ 2 * N ^ (-1 / 2 + 2 * δ) * (q : ℝ) ^ (1 / 2 - 2 * δ + 4 * η) := by
        dsimp [M]; rw [mul_pow, mul_pow,
          ← Real.rpow_natCast (N ^ σ) 2, ← Real.rpow_mul hN_pos.le,
          ← Real.rpow_natCast ((q : ℝ) ^ _) 2, ← Real.rpow_mul hq_pos.le]
        have hN_exp : N⁻¹ * N ^ (σ * ((2 : ℕ) : ℝ)) = N ^ (-1 / 2 + 2 * δ) := by
          rw [← Real.rpow_neg_one N, ← Real.rpow_add hN_pos]; congr 1; dsimp [σ]; ring
        have hq_exp : (q : ℝ) ^ ((1 / 4 - δ + 2 * η) * ((2 : ℕ) : ℝ)) =
            (q : ℝ) ^ (1 / 2 - 2 * δ + 4 * η) := by congr 1; push_cast; ring
        calc N⁻¹ * (K₀ ^ 2 * N ^ (σ * ((2 : ℕ) : ℝ)) *
              (q : ℝ) ^ ((1 / 4 - δ + 2 * η) * ((2 : ℕ) : ℝ)))
            = K₀ ^ 2 * (N⁻¹ * N ^ (σ * ((2 : ℕ) : ℝ))) *
                (q : ℝ) ^ ((1 / 4 - δ + 2 * η) * ((2 : ℕ) : ℝ)) := by ring
          _ = _ := by rw [hN_exp, hq_exp]
      rw [hsub_u]
      calc (2 * Real.pi)⁻¹ ^ 3 * N⁻¹ *
            ((∫ u in (0 : ℝ)..U, J_neg u) + ∫ u in (0 : ℝ)..U, J_pos u)
          ≤ (2 * Real.pi)⁻¹ ^ 3 * N⁻¹ *
              (2 * C_half * M ^ 2 * ((2 * Real.pi) ^ α * (1 + N * B) ^ α)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (add_le_add hJn_bd hJp_bd).trans
              ((by ring : _ = 2 * C_half * M ^ 2 * (1 + U) ^ α).trans_le
                (mul_le_mul_of_nonneg_left hU_pow (by positivity)))
        _ = ((2 * Real.pi)⁻¹ ^ 3 * (2 * C_half) * (2 * Real.pi) ^ α) *
              (N⁻¹ * M ^ 2) * (1 + N * B) ^ α := by ring
        _ = _ := by rw [hM_sq]; ring
  let E (a : ℕ) (β : ℝ) : ℝ := ‖abelSqfreeExpSum ((a : ℝ) / q + β) N -
    ((6 / Real.pi ^ 2 : ℝ) : ℂ) * (bpMultG q : ℂ) *
      ((1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ))⁻¹‖ ^ 2
  have hE_int : ∀ a : ℕ, IntervalIntegrable (E a) volume (-B) B := fun a ↦
    Continuous.intervalIntegrable (Continuous.pow (Continuous.norm <|
      ((continuous_abelSqfreeExpSum N).comp (continuous_const.add continuous_id)).sub
        (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun β h ↦ by
          have hre := congrArg Complex.re h
          simp [one_div] at hre; linarith [inv_pos.mpr hN_pos]))) 2)
      (-B) B
  have hrhs_int : IntervalIntegrable (fun β : ℝ ↦ (q.divisors.card : ℝ) *
      ∑ d ∈ q.divisors.attach, ((q : ℝ) / (d.1.totient : ℝ)) *
        ∑ ψ : DirichletCharacter ℂ d.1, ‖shiftedCharIntegral d ψ σ N β‖ ^ 2) volume (-B) B :=
    (intervalIntegrable_sum_fn q.divisors.attach fun d _ ↦
      (intervalIntegrable_sum_fn Finset.univ fun ψ _ ↦ (hdψ_int d ψ).1).const_mul _).const_mul _
  have hsum_fn : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ i ∈ s, IntervalIntegrable (f i) volume (-B) B) →
        ∫ β in (-B)..B, (∑ i ∈ s, f i β) = ∑ i ∈ s, ∫ β in (-B)..B, f i β := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      simp only [Finset.sum_insert his]
      rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
        (intervalIntegrable_sum_fn s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]
  have hint_step : ∑ a ∈ (Finset.range q).filter (·.Coprime q), ∫ β in (-B)..B, E a β ≤
      (q.divisors.card : ℝ) * ∑ d ∈ q.divisors.attach, ((q : ℝ) / (d.1.totient : ℝ)) *
        ∑ ψ : DirichletCharacter ℂ d.1, ∫ β in (-B)..B, ‖shiftedCharIntegral d ψ σ N β‖ ^ 2 := by
    have hLHS : ∑ a ∈ (Finset.range q).filter (·.Coprime q), ∫ β in (-B)..B, E a β =
        ∫ β in (-B)..B, ∑ a ∈ (Finset.range q).filter (·.Coprime q), E a β :=
      (hsum_fn ((Finset.range q).filter (Nat.Coprime · q)) E (fun a _ ↦ hE_int a)).symm
    have hRHS₁ : ∫ β in (-B)..B, ∑ d ∈ q.divisors.attach, ((q : ℝ) / (d.1.totient : ℝ)) *
          ∑ ψ : DirichletCharacter ℂ d.1, ‖shiftedCharIntegral d ψ σ N β‖ ^ 2 =
        ∑ d ∈ q.divisors.attach, ∫ β in (-B)..B, ((q : ℝ) / (d.1.totient : ℝ)) *
          ∑ ψ : DirichletCharacter ℂ d.1, ‖shiftedCharIntegral d ψ σ N β‖ ^ 2 :=
      hsum_fn q.divisors.attach _ (fun d _ ↦
        (intervalIntegrable_sum_fn Finset.univ fun ψ _ ↦ (hdψ_int d ψ).1).const_mul _)
    have hRHS₂ : ∀ d : q.divisors,
        ∫ β in (-B)..B, ∑ ψ : DirichletCharacter ℂ d.1, ‖shiftedCharIntegral d ψ σ N β‖ ^ 2 =
          ∑ ψ : DirichletCharacter ℂ d.1, ∫ β in (-B)..B, ‖shiftedCharIntegral d ψ σ N β‖ ^ 2 :=
      fun d ↦ hsum_fn Finset.univ _ (fun ψ _ ↦ (hdψ_int d ψ).1)
    rw [hLHS]
    refine (intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_sum_fn _ fun a _ ↦ hE_int a) hrhs_int
      fun β _ ↦ sum_coprime_norm_sub_approx_sq_le_pointwise hGRH hN_pos β hδ0 hδ4).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, hRHS₁]
    congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, hRHS₂ d]
  set P_unit : ℝ := ((2 * Real.pi)⁻¹ ^ 3 * (2 * C_half * K₀ ^ 2) * (2 * Real.pi) ^ α) *
    N ^ (-1 / 2 + 2 * δ) * (q : ℝ) ^ (1 / 2 - 2 * δ + 4 * η) * (1 + N * B) ^ α
  have hd_card : ∀ d : q.divisors, (Fintype.card (DirichletCharacter ℂ d.1) : ℝ) = d.1.totient :=
    fun d ↦ by
      have h1 := DirichletCharacter.sum_characters_eq (R := ℂ) (1 : ZMod d.1)
      simp only [map_one, Finset.sum_const, nsmul_eq_mul, mul_one, ↓reduceIte] at h1
      exact_mod_cast h1
  have hsum_d : (q.divisors.card : ℝ) * ∑ d ∈ q.divisors.attach, ((q : ℝ) / (d.1.totient : ℝ)) *
      ∑ ψ : DirichletCharacter ℂ d.1, ∫ β in (-B)..B, ‖shiftedCharIntegral d ψ σ N β‖ ^ 2 ≤
      (q.divisors.card : ℝ) ^ 2 * (q : ℝ) * P_unit := by
    have hd_bd : ∀ d ∈ q.divisors.attach, ((q : ℝ) / (d.1.totient : ℝ)) *
        ∑ ψ : DirichletCharacter ℂ d.1, ∫ β in (-B)..B, ‖shiftedCharIntegral d ψ σ N β‖ ^ 2 ≤
        (q : ℝ) * P_unit := fun d _ ↦ by
      have htot_ne : (d.1.totient : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos d.1)).ne'
      calc ((q : ℝ) / (d.1.totient : ℝ)) *
            ∑ ψ : DirichletCharacter ℂ d.1, ∫ β in (-B)..B, ‖shiftedCharIntegral d ψ σ N β‖ ^ 2
          ≤ ((q : ℝ) / (d.1.totient : ℝ)) * ∑ _ψ : DirichletCharacter ℂ d.1, P_unit :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ψ _ ↦ (hdψ_int d ψ).2) (by positivity)
        _ = ((q : ℝ) / (d.1.totient : ℝ)) * ((d.1.totient : ℝ) * P_unit) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hd_card d]
        _ = (q : ℝ) * P_unit := by field_simp [htot_ne]
    calc (q.divisors.card : ℝ) * ∑ d ∈ q.divisors.attach, ((q : ℝ) / (d.1.totient : ℝ)) *
          ∑ ψ : DirichletCharacter ℂ d.1, ∫ β in (-B)..B, ‖shiftedCharIntegral d ψ σ N β‖ ^ 2
        ≤ (q.divisors.card : ℝ) * ∑ _d ∈ q.divisors.attach, (q : ℝ) * P_unit :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hd_bd) (Nat.cast_nonneg _)
      _ = (q.divisors.card : ℝ) ^ 2 * (q : ℝ) * P_unit := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]; ring
  have hdiv_sq : (q.divisors.card : ℝ) ^ 2 ≤ C_div ^ 2 * (q : ℝ) ^ η := by
    calc (q.divisors.card : ℝ) ^ 2 ≤ (C_div * (q : ℝ) ^ (η / 2)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv q) 2
      _ = C_div ^ 2 * ((q : ℝ) ^ (η / 2)) ^ ((2 : ℕ) : ℝ) := by rw [mul_pow, Real.rpow_natCast]
      _ = C_div ^ 2 * (q : ℝ) ^ η := by rw [← Real.rpow_mul hq_pos.le]; congr 2; push_cast; ring
  have hq_all : (q : ℝ) ^ η * (q : ℝ) * (q : ℝ) ^ (1 / 2 - 2 * δ + 4 * η) =
      (q : ℝ) ^ (3 / 2 - 2 * δ + 5 * η) := by
    conv_lhs =>
      rw [show (q : ℝ) ^ η * (q : ℝ) = (q : ℝ) ^ η * (q : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]; congr 1; ring
  refine (hint_step.trans hsum_d).trans ?_
  calc (q.divisors.card : ℝ) ^ 2 * (q : ℝ) * P_unit
      ≤ (C_div ^ 2 * (q : ℝ) ^ η) * (q : ℝ) * P_unit :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv_sq hq_pos.le)
          (by dsimp [P_unit]; positivity)
    _ = C_tot * N ^ (-1 / 2 + 2 * δ) *
          ((q : ℝ) ^ η * (q : ℝ) * (q : ℝ) ^ (1 / 2 - 2 * δ + 4 * η)) * (1 + N * B) ^ α := by
        dsimp [C_tot, P_unit]; ring
    _ = _ := by rw [hq_all]

end DyadicPlancherel

end Papers.arxiv_2609_03961
