module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Paulina Halwas, Ell
   Ari Nitsche, Ángel Morán Ledezma, "$p$-Adic Diffusion and Random Walks on $[0, 1]$",
   arXiv:2608.02103, https://arxiv.org/abs/2608.02103. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.PiSystem
import TauCeti.MeasureTheory.Integral.PiSystem

/-!
# Generalized Real Haar Wavelets on $\mathbb{R}_+$

Formalizes Section 2 (`genwavelet`, L415–440) of Bradley, Halwas, Nitsche, and Morán Ledezma,
*"$p$-Adic Diffusion and Random Walks on $[0, 1]$"* (`arXiv:2608.02103v2`), under standard Lean
axioms:

- Generalized Haar mother functions `haarMother` and wavelets `haarWavelet` ($\psi_{rnj}^{(p)}$),
  with support localization (`haarWavelet_support_subset_Ico`, `haarWavelet_exists_gt_one_of_pos`).
- Orthonormal Hilbert basis `haarWaveletBasisPos` of $L^2(\mathbb{R}_+, \lambda)$.
-/

public section

namespace Papers.arxiv_2608_02103

open scoped ENNReal NNReal InnerProductSpace
open MeasureTheory Topology

noncomputable section

section RootsOfUnity

variable (p : ℕ) [Fact p.Prime]

private lemma hp1' : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
private lemma hp0' : (0 : ℝ) < p := zero_lt_one.trans (hp1' p)
private lemma hpC0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

/-- The $p$-th root of unity factor $\exp(2\pi i k \ell / p)$. -/
def padicWaveletChar (k ℓ : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) / (p : ℂ))

omit [Fact p.Prime] in
/-- Definitional unfolding of `padicWaveletChar`. -/
theorem padicWaveletChar_def (k ℓ : ℤ) :
    padicWaveletChar p k ℓ =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) / (p : ℂ)) := by rfl

omit [Fact p.Prime] in
private lemma padicWaveletChar_conj (k ℓ : ℤ) :
    star (padicWaveletChar p k ℓ) = padicWaveletChar p (-k) ℓ := by
  simp only [padicWaveletChar, RCLike.star_def, ← Complex.exp_conj, map_div₀, map_mul,
    map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_intCast]
  congr 1; push_cast; ring

omit [Fact p.Prime] in
private lemma padicWaveletChar_mul (k₁ k₂ ℓ : ℤ) :
    padicWaveletChar p k₁ ℓ * padicWaveletChar p k₂ ℓ = padicWaveletChar p (k₁ + k₂) ℓ := by
  simp only [padicWaveletChar, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma sum_padicWaveletChar_fin (m : ℤ) :
    ∑ ℓ : Fin p, padicWaveletChar p m (ℓ.1 : ℤ) = if (p : ℤ) ∣ m then (p : ℂ) else 0 := by
  by_cases hd : (p : ℤ) ∣ m
  · obtain ⟨q, rfl⟩ := hd
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_mul_right (p : ℤ) q) h)]
    have h1 (ℓ : Fin p) : padicWaveletChar p ((p : ℤ) * q) (ℓ.1 : ℤ) = 1 := by
      simp only [padicWaveletChar, Int.cast_mul, Int.cast_natCast]
      rw [show 2 * Real.pi * Complex.I * ((p : ℂ) * q) * (ℓ.1 : ℂ) / p =
        ((q * ℓ.1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hpC0 p]]
      exact Complex.exp_int_mul_two_pi_mul_I _
    simp [h1]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd)]
    let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))
    have hz_ne : z ≠ 1 := by
      intro hz1
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hz1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (m : ℂ) / (p : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc 2 * Real.pi * Complex.I * ((m : ℂ) / p)
            = 2 * Real.pi * Complex.I * (m : ℂ) / p := by ring
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
      have hZ : (m : ℂ) = ((n * (p : ℤ) : ℤ) : ℂ) := by
        push_cast; rw [← hdiv]; field_simp [hpC0 p]
      exact hd ⟨n, mul_comm (p : ℤ) n ▸ Int.cast_injective hZ⟩
    have hpow : z ^ p = 1 := by
      dsimp only [z]; rw [← Complex.exp_nat_mul]
      rw [show (p : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / p) =
        (m : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hpC0 p]]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have hterm (ℓ : ℕ) : padicWaveletChar p m (ℓ : ℤ) = z ^ ℓ := by
      dsimp only [padicWaveletChar, z]; rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hsum : (∑ ℓ ∈ Finset.range p, z ^ ℓ) * (z - 1) = 0 := by
      rw [geom_sum_mul, hpow, sub_self]
    have hzero : (∑ ℓ ∈ Finset.range p, z ^ ℓ) = 0 :=
      (mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hz_ne)
    simpa only [Fin.sum_univ_eq_sum_range, Int.cast_natCast, hterm] using hzero

private lemma sum_padicWaveletChar_ortho (j₁ j₂ : Fin (p - 1)) :
    ∑ ℓ : Fin p, star (padicWaveletChar p (j₁.1 + 1 : ℕ) (ℓ.1 : ℤ)) *
      padicWaveletChar p (j₂.1 + 1 : ℕ) (ℓ.1 : ℤ) = if j₁ = j₂ then (p : ℂ) else 0 := by
  have hterm (ℓ : Fin p) : star (padicWaveletChar p (j₁.1 + 1 : ℕ) (ℓ.1 : ℤ)) *
      padicWaveletChar p (j₂.1 + 1 : ℕ) (ℓ.1 : ℤ) =
      padicWaveletChar p (((j₂.1 + 1 : ℕ) : ℤ) - ((j₁.1 + 1 : ℕ) : ℤ)) (ℓ.1 : ℤ) := by
    rw [padicWaveletChar_conj, padicWaveletChar_mul, ← sub_eq_neg_add]
  simp_rw [hterm, sum_padicWaveletChar_fin]
  have hdvd : (p : ℤ) ∣ (((j₂.1 + 1 : ℕ) : ℤ) - ((j₁.1 + 1 : ℕ) : ℤ)) ↔ j₁ = j₂ := by
    refine ⟨fun ⟨q, hq⟩ ↦ Fin.ext ?_, fun h ↦ h ▸ ⟨0, by simp⟩⟩
    have h1 : (j₁.1 : ℤ) + 1 < p := by have := j₁.2; have := (Fact.out : p.Prime).two_le; omega
    have h2 : (j₂.1 : ℤ) + 1 < p := by have := j₂.2; have := (Fact.out : p.Prime).two_le; omega
    have hj1 : (0 : ℤ) ≤ j₁.1 := Nat.cast_nonneg _
    have hj2 : (0 : ℤ) ≤ j₂.1 := Nat.cast_nonneg _
    have hpZ : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    push_cast at hq
    have hq0 : q = 0 := by nlinarith
    subst hq0; omega
  by_cases heq : j₁ = j₂
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hdvd.mpr heq) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hdvd.mp h) heq),
      ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]

/-- Mean of nontrivial $p$-th roots of unity vanishes. -/
lemma sum_padicWaveletChar_mean (j : Fin (p - 1)) :
    ∑ ℓ : Fin p, padicWaveletChar p (j.1 + 1 : ℕ) (ℓ.1 : ℤ) = 0 := by
  have h := sum_padicWaveletChar_fin p ((j.1 + 1 : ℕ) : ℤ)
  rw [h, ite_eq_right_iff]
  intro hd
  have h1 := Int.le_of_dvd (by omega) hd
  have := j.2; have := (Fact.out : p.Prime).two_le; omega

private lemma sum_padicWaveletChar_inv (ℓ₀ ℓ : Fin p) :
    (1 : ℂ) + ∑ j : Fin (p - 1),
      padicWaveletChar p (-((j.1 + 1 : ℕ) : ℤ)) (ℓ₀.1 : ℤ) *
        padicWaveletChar p ((j.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ) =
      if ℓ = ℓ₀ then (p : ℂ) else 0 := by
  have hterm (j : ℕ) :
      padicWaveletChar p (-(j : ℤ)) (ℓ₀.1 : ℤ) * padicWaveletChar p (j : ℤ) (ℓ.1 : ℤ) =
        padicWaveletChar p ((ℓ.1 : ℤ) - (ℓ₀.1 : ℤ)) (j : ℤ) := by
    simp only [padicWaveletChar, ← Complex.exp_add]; congr 1; push_cast; ring
  have hterm0 : (1 : ℂ) = padicWaveletChar p ((ℓ.1 : ℤ) - (ℓ₀.1 : ℤ)) (0 : ℤ) := by
    simp [padicWaveletChar]
  have hp1_lt : 0 < p := (Fact.out : p.Prime).pos
  have hsplit : (∑ j : Fin p, padicWaveletChar p ((ℓ.1 : ℤ) - (ℓ₀.1 : ℤ)) (j.1 : ℤ)) =
      1 + ∑ j : Fin (p - 1), padicWaveletChar p ((ℓ.1 : ℤ) - (ℓ₀.1 : ℤ))
        ((j.1 + 1 : ℕ) : ℤ) := by
    have hrng : Finset.range p = Finset.range (p - 1 + 1) :=
      congrArg Finset.range (Nat.sub_add_cancel hp1_lt).symm
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      padicWaveletChar p ((ℓ.1 : ℤ) - (ℓ₀.1 : ℤ)) (k : ℤ)) p, hrng, Finset.sum_range_succ']
    simp only [Nat.cast_zero, ← hterm0, add_comm, ← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      padicWaveletChar p ((ℓ.1 : ℤ) - (ℓ₀.1 : ℤ)) ((k + 1 : ℕ) : ℤ)) (p - 1)]
  rw [show (∑ j : Fin (p - 1), padicWaveletChar p (-((j.1 + 1 : ℕ) : ℤ)) (ℓ₀.1 : ℤ) *
      padicWaveletChar p ((j.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ)) =
      ∑ j : Fin (p - 1), padicWaveletChar p ((ℓ.1 : ℤ) - (ℓ₀.1 : ℤ)) ((j.1 + 1 : ℕ) : ℤ) from
    Finset.sum_congr rfl fun j _ ↦ hterm (j.1 + 1), ← hsplit, sum_padicWaveletChar_fin]
  have hdvd : (p : ℤ) ∣ ((ℓ.1 : ℤ) - (ℓ₀.1 : ℤ)) ↔ ℓ = ℓ₀ := by
    refine ⟨fun ⟨q, hq⟩ ↦ Fin.ext ?_, fun h ↦ h ▸ ⟨0, by simp⟩⟩
    have h1 : (ℓ.1 : ℤ) < p := by exact_mod_cast ℓ.2
    have h2 : (ℓ₀.1 : ℤ) < p := by exact_mod_cast ℓ₀.2
    have hℓ1 : (0 : ℤ) ≤ ℓ.1 := Nat.cast_nonneg _
    have hℓ2 : (0 : ℤ) ≤ ℓ₀.1 := Nat.cast_nonneg _
    have hq0 : q = 0 := by nlinarith
    subst hq0; omega
  by_cases heq : ℓ = ℓ₀
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hdvd.mpr heq) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hdvd.mp h) heq),
      ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]

end RootsOfUnity

section HaarWaveletsPos

variable (p : ℕ) [Fact p.Prime]

/-- Half-open $p$-adic grid cell $[n p^r, (n + 1) p^r)$ in $\mathbb{R}_+$. -/
def haarCell (r : ℤ) (n : ℕ) : Set ℝ :=
  Set.Ico ((n : ℝ) * (p : ℝ) ^ r) (((n : ℝ) + 1) * (p : ℝ) ^ r)

omit [Fact p.Prime] in
/-- Definitional unfolding of `haarCell`. -/
theorem haarCell_def (r : ℤ) (n : ℕ) :
    haarCell p r n = Set.Ico ((n : ℝ) * (p : ℝ) ^ r) (((n : ℝ) + 1) * (p : ℝ) ^ r) := by rfl

omit [Fact p.Prime] in
/-- Every `haarCell p r n` is Borel measurable. -/
lemma measurableSet_haarCell (r : ℤ) (n : ℕ) : MeasurableSet (haarCell p r n) :=
  measurableSet_Ico

/-- Every `haarCell p r n` is contained in `[0, ∞)`. -/
lemma haarCell_subset_Ici (r : ℤ) (n : ℕ) : haarCell p r n ⊆ Set.Ici (0 : ℝ) :=
  fun _ hx ↦ le_trans (mul_nonneg (Nat.cast_nonneg n) (zpow_nonneg (hp0' p).le r)) hx.1

/-- Measure of `haarCell p r n` under Lebesgue measure on `[0, ∞)` is `p ^ r`. -/
lemma volume_haarCell (r : ℤ) (n : ℕ) :
    (volume.restrict (Set.Ici (0 : ℝ))) (haarCell p r n) = ENNReal.ofReal ((p : ℝ) ^ r) := by
  rw [Measure.restrict_apply (measurableSet_haarCell p r n),
    Set.inter_eq_left.mpr (haarCell_subset_Ici p r n), haarCell, Real.volume_Ico]
  congr 1; ring

lemma volumeReal_haarCell (r : ℤ) (n : ℕ) :
    (volume.restrict (Set.Ici (0 : ℝ))).real (haarCell p r n) = (p : ℝ) ^ r := by
  rw [Measure.real, volume_haarCell, ENNReal.toReal_ofReal (zpow_nonneg (hp0' p).le r)]

lemma haarCell_measure_ne_top (r : ℤ) (n : ℕ) :
    (volume.restrict (Set.Ici (0 : ℝ))) (haarCell p r n) ≠ ∞ := by
  rw [volume_haarCell]; exact ENNReal.ofReal_ne_top

lemma pairwiseDisjoint_haarCell (r : ℤ) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (haarCell p r) := by
  have hlt {a b : ℕ} (hab : a < b) : Disjoint (haarCell p r a) (haarCell p r b) := by
    refine Set.disjoint_left.mpr fun x ha hb ↦ ?_
    have hpr : (0 : ℝ) < (p : ℝ) ^ r := zpow_pos (hp0' p) r
    have hle : ((a : ℝ) + 1) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith [ha.2, hb.1, mul_le_mul_of_nonneg_right hle hpr.le]
  intro a _ b _ hab
  rcases lt_or_gt_of_ne hab with h | h
  · exact hlt h
  · exact (hlt h).symm

lemma iUnion_haarCell_children (r : ℤ) (n : ℕ) :
    (⋃ ℓ : Fin p, haarCell p (r - 1) (p * n + ℓ.1)) = haarCell p r n := by
  have hpr1 : (0 : ℝ) < (p : ℝ) ^ (r - 1) := zpow_pos (hp0' p) (r - 1)
  have hpr_eq : (p : ℝ) ^ r = (p : ℝ) * (p : ℝ) ^ (r - 1) := by
    rw [← zpow_one_add₀ (hp0' p).ne' (r - 1)]; congr 1; ring
  ext x; simp only [Set.mem_iUnion, haarCell, Set.mem_Ico]
  refine ⟨fun ⟨ℓ, hlo, hhi⟩ ↦ ⟨?_, ?_⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · have h1 : (n : ℝ) * (p : ℝ) ^ r ≤ ((p * n + ℓ.1 : ℕ) : ℝ) * (p : ℝ) ^ (r - 1) := by
      rw [hpr_eq, Nat.cast_add, Nat.cast_mul]
      nlinarith [hpr1, (Nat.cast_nonneg ℓ.1 : (0 : ℝ) ≤ ℓ.1)]
    exact h1.trans hlo
  · have h2 : (((p * n + ℓ.1 : ℕ) : ℝ) + 1) * (p : ℝ) ^ (r - 1) ≤ ((n : ℝ) + 1) * (p : ℝ) ^ r := by
      have hℓ : (ℓ.1 : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ℓ.2
      rw [hpr_eq, Nat.cast_add, Nat.cast_mul]; nlinarith [hpr1]
    exact hhi.trans_le h2
  · let t : ℝ := (x - (n : ℝ) * (p : ℝ) ^ r) / (p : ℝ) ^ (r - 1)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) hpr1.le
    have htp : t < p := by rw [div_lt_iff₀ hpr1]; rw [hpr_eq] at hlo hhi; linarith
    refine ⟨⟨⌊t⌋₊, (Nat.floor_lt ht0).mpr htp⟩, ?_, ?_⟩
    · have h1 : (⌊t⌋₊ : ℝ) * (p : ℝ) ^ (r - 1) ≤ x - (n : ℝ) * (p : ℝ) ^ r :=
        (le_div_iff₀ hpr1).mp (Nat.floor_le ht0)
      calc ((p * n + ⌊t⌋₊ : ℕ) : ℝ) * (p : ℝ) ^ (r - 1)
          = (n : ℝ) * ((p : ℝ) * (p : ℝ) ^ (r - 1)) + (⌊t⌋₊ : ℝ) * (p : ℝ) ^ (r - 1) := by
            push_cast; ring
        _ ≤ x := by rw [← hpr_eq]; linarith
    · have h2 : x - (n : ℝ) * (p : ℝ) ^ r < ((⌊t⌋₊ : ℝ) + 1) * (p : ℝ) ^ (r - 1) :=
        (div_lt_iff₀ hpr1).mp (Nat.lt_floor_add_one t)
      calc x < (n : ℝ) * ((p : ℝ) * (p : ℝ) ^ (r - 1)) +
            ((⌊t⌋₊ : ℝ) + 1) * (p : ℝ) ^ (r - 1) := by rw [← hpr_eq]; linarith
        _ = (((p * n + ⌊t⌋₊ : ℕ) : ℝ) + 1) * (p : ℝ) ^ (r - 1) := by push_cast; ring

lemma haarCell_disjoint_or_subset {r₁ r₂ : ℤ} (h : r₁ < r₂) (n₁ n₂ : ℕ) :
    Disjoint (haarCell p r₁ n₁) (haarCell p r₂ n₂) ∨
      ∃ ℓ : Fin p, haarCell p r₁ n₁ ⊆ haarCell p (r₂ - 1) (p * n₂ + ℓ.1) := by
  let d : ℕ := ((r₂ - 1) - r₁).toNat
  have hd : r₁ + (d : ℤ) = r₂ - 1 := by omega
  have hpr1 : (0 : ℝ) < (p : ℝ) ^ r₁ := zpow_pos (hp0' p) r₁
  have hpr2 : (p : ℝ) ^ (r₂ - 1) = (p : ℝ) ^ d * (p : ℝ) ^ r₁ := by
    rw [← zpow_natCast (p : ℝ) d, ← zpow_add₀ (hp0' p).ne', add_comm, hd]
  have hp_pos : 0 < p ^ d := pow_pos (Fact.out : p.Prime).pos d
  let q : ℕ := n₁ / p ^ d
  have hsub_q : haarCell p r₁ n₁ ⊆ haarCell p (r₂ - 1) q := fun x ⟨hlo, hhi⟩ ↦ by
    have hq1R : (q : ℝ) * (p : ℝ) ^ d ≤ n₁ := by exact_mod_cast Nat.div_mul_le_self n₁ (p ^ d)
    have hq2R : (n₁ : ℝ) + 1 ≤ ((q : ℝ) + 1) * (p : ℝ) ^ d := by
      have := Nat.succ_le_of_lt (Nat.lt_mul_div_succ n₁ hp_pos)
      rw [mul_comm] at this; exact_mod_cast this
    refine ⟨le_trans ?_ hlo, lt_of_lt_of_le hhi ?_⟩ <;> rw [hpr2] <;> nlinarith [hpr1]
  by_cases hq : p * n₂ ≤ q ∧ q < p * n₂ + p
  · refine Or.inr ⟨⟨q - p * n₂, by omega⟩, ?_⟩
    simpa [show p * n₂ + (q - p * n₂) = q by omega] using hsub_q
  · refine Or.inl ?_
    rw [← iUnion_haarCell_children p r₂ n₂, Set.disjoint_iUnion_right]
    intro ℓ
    have hne : q ≠ p * n₂ + ℓ.1 := fun heq ↦ hq ⟨by omega, by have := ℓ.2; omega⟩
    exact (pairwiseDisjoint_haarCell p (r₂ - 1) trivial trivial hne).mono_left hsub_q

/-- Generalized Haar mother wavelet $\Psi_j^{(p)}(x) = \sum_{\ell=0}^{p-1}
e^{2\pi i j \ell / p} \mathbf{1}_{[\ell p^{-1}, (\ell + 1) p^{-1})}(x)$ (L420–423). -/
def haarMother (j : ℕ) (x : ℝ) : ℂ :=
  ∑ ℓ : Fin p, padicWaveletChar p (j : ℤ) (ℓ.1 : ℤ) *
    (Set.Ico ((ℓ.1 : ℝ) / p) (((ℓ.1 : ℝ) + 1) / p)).indicator (1 : ℝ → ℂ) x

/-- Closed-interval variant of `haarMother`, matching the closed-interval notation of L421. -/
def haarMotherClosed (j : ℕ) (x : ℝ) : ℂ :=
  ∑ ℓ : Fin p, padicWaveletChar p (j : ℤ) (ℓ.1 : ℤ) *
    (Set.Icc ((ℓ.1 : ℝ) / p) (((ℓ.1 : ℝ) + 1) / p)).indicator (1 : ℝ → ℂ) x

/-- Generalized Haar wavelet $\psi_{r,n,j}^{(p)}(x) = p^{-r/2} \Psi_j^{(p)}(p^{-r} x - n)$
(L416–419). -/
def haarWavelet (r : ℤ) (n j : ℕ) (x : ℝ) : ℂ :=
  Complex.ofReal ((p : ℝ) ^ (-(r : ℝ) / 2)) * haarMother p j ((p : ℝ) ^ (-r) * x - n)

/-- Closed-interval variant of `haarWavelet` (`Set.Icc` mother intervals). -/
def haarWaveletClosed (r : ℤ) (n j : ℕ) (x : ℝ) : ℂ :=
  Complex.ofReal ((p : ℝ) ^ (-(r : ℝ) / 2)) * haarMotherClosed p j ((p : ℝ) ^ (-r) * x - n)

private lemma mem_Ico_mother_iff (r : ℤ) (n : ℕ) (ℓ : Fin p) (x : ℝ) :
    (p : ℝ) ^ (-r) * x - n ∈ Set.Ico ((ℓ.1 : ℝ) / p) (((ℓ.1 : ℝ) + 1) / p) ↔
      x ∈ haarCell p (r - 1) (p * n + ℓ.1) := by
  have hp : (0 : ℝ) < p := hp0' p
  have hpr : (0 : ℝ) < (p : ℝ) ^ r := zpow_pos hp r
  have hpr1 : (p : ℝ) ^ r = (p : ℝ) * (p : ℝ) ^ (r - 1) := by
    rw [← zpow_one_add₀ hp.ne' (r - 1)]; congr 1; ring
  have hcancel : (p : ℝ) ^ (-r) * x * (p : ℝ) ^ r = x := by
    rw [mul_assoc, mul_comm x, ← mul_assoc, ← zpow_add₀ hp.ne', neg_add_cancel, zpow_zero, one_mul]
  simp only [Set.mem_Ico, haarCell]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := mul_le_mul_of_nonneg_right h1 hpr.le
    have h2' := mul_lt_mul_of_pos_right h2 hpr
    rw [sub_mul, hcancel] at h1' h2'
    have hlo : ((ℓ.1 : ℝ) / p + n) * (p : ℝ) ^ r ≤ x := by rw [add_mul]; linarith
    have hhi : x < (((ℓ.1 : ℝ) + 1) / p + n) * (p : ℝ) ^ r := by rw [add_mul]; linarith
    refine ⟨le_trans (le_of_eq ?_) hlo, lt_of_lt_of_le hhi (le_of_eq ?_)⟩ <;>
      · rw [hpr1, Nat.cast_add, Nat.cast_mul]; field_simp [hp.ne']; ring
  · rintro ⟨hlo, hhi⟩
    have hlo' : ((ℓ.1 : ℝ) / p + n) * (p : ℝ) ^ r ≤ x := by
      refine le_trans (le_of_eq ?_) hlo
      rw [hpr1, Nat.cast_add, Nat.cast_mul]; field_simp [hp.ne']; ring
    have hhi' : x < (((ℓ.1 : ℝ) + 1) / p + n) * (p : ℝ) ^ r := by
      refine lt_of_lt_of_le hhi (le_of_eq ?_)
      rw [hpr1, Nat.cast_add, Nat.cast_mul]; field_simp [hp.ne']; ring
    have h1 := mul_le_mul_of_nonneg_right hlo' (zpow_pos hp (-r)).le
    have h2 := mul_lt_mul_of_pos_right hhi' (zpow_pos hp (-r))
    rw [mul_assoc, ← zpow_add₀ hp.ne', add_neg_cancel, zpow_zero, mul_one, mul_comm x] at h1 h2
    exact ⟨le_sub_iff_add_le.mpr h1, sub_lt_iff_lt_add.mpr h2⟩

theorem haarWavelet_eq_sum_indicator (r : ℤ) (n j : ℕ) (x : ℝ) :
    haarWavelet p r n j x =
      ∑ ℓ : Fin p, Complex.ofReal ((p : ℝ) ^ (-(r : ℝ) / 2)) *
        padicWaveletChar p (j : ℤ) (ℓ.1 : ℤ) *
        (haarCell p (r - 1) (p * n + ℓ.1)).indicator (1 : ℝ → ℂ) x := by
  simp only [haarWavelet, haarMother, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [← mul_assoc]
  by_cases hx : x ∈ haarCell p (r - 1) (p * n + ℓ.1)
  · have hx' := (mem_Ico_mother_iff p r n ℓ x).mpr hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', Pi.one_apply, Pi.one_apply]
  · have hx' : (p : ℝ) ^ (-r) * x - n ∉ Set.Ico ((ℓ.1 : ℝ) / p) (((ℓ.1 : ℝ) + 1) / p) :=
      mt (mem_Ico_mother_iff p r n ℓ x).mp hx
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']

theorem haarWaveletClosed_ae_eq (r : ℤ) (n j : ℕ) :
    haarWaveletClosed p r n j =ᵐ[volume.restrict (Set.Ici (0 : ℝ))] haarWavelet p r n j := by
  have hS : (⋃ ℓ : Fin p,
      ({(p : ℝ) ^ r * ((((ℓ.1 : ℝ) + 1) / p) + n)} : Set ℝ)).Countable :=
    Set.countable_iUnion fun _ ↦ Set.countable_singleton _
  filter_upwards [ae_restrict_of_ae (hS.ae_notMem volume)] with x hx
  simp only [haarWaveletClosed, haarWavelet, haarMotherClosed, haarMother]
  congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ congrArg _ ?_
  have hne : (p : ℝ) ^ (-r) * x - n ≠ ((ℓ.1 : ℝ) + 1) / p := fun heq ↦ hx <|
    Set.mem_iUnion.mpr ⟨ℓ, Set.mem_singleton_iff.mpr <| by
      calc x = (p : ℝ) ^ r * ((p : ℝ) ^ (-r) * x) := by
            rw [← mul_assoc, ← zpow_add₀ (hp0' p).ne', add_neg_cancel, zpow_zero, one_mul]
        _ = (p : ℝ) ^ r * ((((ℓ.1 : ℝ) + 1) / p) + n) := by
            congr 1; linarith⟩
  change (Set.Icc ((ℓ.1 : ℝ) / p) (((ℓ.1 : ℝ) + 1) / p)).indicator (1 : ℝ → ℂ)
      ((p : ℝ) ^ (-r) * x - n) =
    (Set.Ico ((ℓ.1 : ℝ) / p) (((ℓ.1 : ℝ) + 1) / p)).indicator (1 : ℝ → ℂ)
      ((p : ℝ) ^ (-r) * x - n)
  by_cases hm : (p : ℝ) ^ (-r) * x - n ∈ Set.Ico ((ℓ.1 : ℝ) / p) (((ℓ.1 : ℝ) + 1) / p)
  · rw [Set.indicator_of_mem (Set.Ico_subset_Icc_self hm), Set.indicator_of_mem hm]
  · have hm' : (p : ℝ) ^ (-r) * x - n ∉ Set.Icc ((ℓ.1 : ℝ) / p) (((ℓ.1 : ℝ) + 1) / p) :=
      fun ⟨ha, hb⟩ ↦ hm ⟨ha, lt_of_le_of_ne hb hne⟩
    rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem hm]

theorem haarWavelet_support_subset_Ico {r n j : ℕ} (hn : n < p ^ r) :
    Function.support (haarWavelet p (-(r : ℤ)) n j) ⊆ Set.Ico (0 : ℝ) 1 := by
  intro x hx
  rw [Function.mem_support, haarWavelet_eq_sum_indicator] at hx
  have hex : ∃ ℓ : Fin p, x ∈ haarCell p (-(r : ℤ) - 1) (p * n + ℓ.1) := by
    by_contra! hnot; exact hx (Finset.sum_eq_zero fun ℓ _ ↦ by simp [hnot ℓ])
  obtain ⟨ℓ, hℓ⟩ := hex
  have hsub : haarCell p (-(r : ℤ) - 1) (p * n + ℓ.1) ⊆ haarCell p (-(r : ℤ)) n := by
    rw [← iUnion_haarCell_children p (-(r : ℤ)) n]
    exact Set.subset_iUnion (fun k : Fin p ↦ haarCell p (-(r : ℤ) - 1) (p * n + k.1)) ℓ
  obtain ⟨hlo, hhi⟩ := hsub hℓ
  have hn1 : ((n : ℝ) + 1) ≤ (p : ℝ) ^ r := by
    rw [← Nat.cast_pow]; exact_mod_cast Nat.succ_le_of_lt hn
  have hpr : (0 : ℝ) ≤ (p : ℝ) ^ (-(r : ℤ)) := zpow_nonneg (hp0' p).le _
  refine ⟨le_trans (mul_nonneg (Nat.cast_nonneg n) hpr) hlo, lt_of_lt_of_le hhi ?_⟩
  calc ((n : ℝ) + 1) * (p : ℝ) ^ (-(r : ℤ))
      ≤ (p : ℝ) ^ r * (p : ℝ) ^ (-(r : ℤ)) := mul_le_mul_of_nonneg_right hn1 hpr
    _ = 1 := by rw [← zpow_natCast, ← zpow_add₀ (hp0' p).ne', add_neg_cancel, zpow_zero]

theorem haarWavelet_exists_gt_one_of_pos {r : ℤ} (hr : 0 < r) (n : ℕ) (j : Fin (p - 1)) :
    ∃ x > (1 : ℝ), haarWavelet p r n (j.1 + 1) x ≠ 0 := by
  let ℓ₀ : Fin p := ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos Nat.zero_lt_one⟩
  let x := (((p * n + ℓ₀.1 : ℕ) : ℝ) + 1 / 2) * (p : ℝ) ^ (r - 1)
  have hpr1 : (0 : ℝ) < (p : ℝ) ^ (r - 1) := zpow_pos (hp0' p) (r - 1)
  have h1le : (1 : ℝ) ≤ (p : ℝ) ^ (r - 1) := one_le_zpow₀ (hp1' p).le (by omega)
  have hℓ_pos : (1 : ℝ) ≤ ℓ₀.1 := by
    have := (Fact.out : p.Prime).two_le; exact_mod_cast (by omega : 1 ≤ p - 1)
  have hx1 : 1 < x := by
    dsimp only [x]
    have hcoeff : (1 : ℝ) < ((p * n + ℓ₀.1 : ℕ) : ℝ) + 1 / 2 := by
      rw [Nat.cast_add, Nat.cast_mul]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith [h1le]
  have hx_mem : x ∈ haarCell p (r - 1) (p * n + ℓ₀.1) := by
    dsimp only [haarCell, x]; refine ⟨?_, ?_⟩ <;> nlinarith [hpr1]
  have hdisj (ℓ : Fin p) (hℓ : ℓ ≠ ℓ₀) : x ∉ haarCell p (r - 1) (p * n + ℓ.1) := fun hm ↦
    Set.disjoint_left.mp (pairwiseDisjoint_haarCell p (r - 1) trivial trivial
      (by intro heq; exact hℓ (Fin.ext (by omega)))) hm hx_mem
  refine ⟨x, hx1, ?_⟩
  rw [haarWavelet_eq_sum_indicator, Finset.sum_eq_single ℓ₀
    (fun ℓ _ hℓ ↦ by simp [hdisj ℓ hℓ]) (fun h ↦ absurd (Finset.mem_univ _) h),
    Set.indicator_of_mem hx_mem, Pi.one_apply, mul_one]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  exact_mod_cast (Real.rpow_pos_of_pos (hp0' p) _).ne'

/-- $L^2(\mathbb{R}_+, \lambda)$ element representing the generalized Haar wavelet
$\psi_{r,n,j}^{(p)}$. -/
def haarWaveletLp (r : ℤ) (n : ℕ) (j : Fin (p - 1)) :
    Lp ℂ 2 (volume.restrict (Set.Ici (0 : ℝ))) :=
  ∑ ℓ : Fin p, (Complex.ofReal ((p : ℝ) ^ (-(r : ℝ) / 2)) *
    padicWaveletChar p ((j.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ)) •
    indicatorConstLp 2 (measurableSet_haarCell p (r - 1) (p * n + ℓ.1))
      (haarCell_measure_ne_top p (r - 1) (p * n + ℓ.1)) (1 : ℂ)

theorem haarWaveletLp_coeFn (r : ℤ) (n : ℕ) (j : Fin (p - 1)) :
    (haarWaveletLp p r n j : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ici (0 : ℝ))]
      haarWavelet p r n (j.1 + 1) := by
  let term (ℓ : Fin p) : Lp ℂ 2 (volume.restrict (Set.Ici (0 : ℝ))) :=
    (Complex.ofReal ((p : ℝ) ^ (-(r : ℝ) / 2)) *
      padicWaveletChar p ((j.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ)) •
      indicatorConstLp 2 (measurableSet_haarCell p (r - 1) (p * n + ℓ.1))
        (haarCell_measure_ne_top p (r - 1) (p * n + ℓ.1)) (1 : ℂ)
  have hterm (ℓ : Fin p) :
      (term ℓ : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ici (0 : ℝ))] fun x ↦
        Complex.ofReal ((p : ℝ) ^ (-(r : ℝ) / 2)) *
          padicWaveletChar p ((j.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ) *
          (haarCell p (r - 1) (p * n + ℓ.1)).indicator (1 : ℝ → ℂ) x := by
    filter_upwards [Lp.coeFn_smul (Complex.ofReal ((p : ℝ) ^ (-(r : ℝ) / 2)) *
        padicWaveletChar p ((j.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ))
      (indicatorConstLp 2 (measurableSet_haarCell p (r - 1) (p * n + ℓ.1))
        (haarCell_measure_ne_top p (r - 1) (p * n + ℓ.1)) (1 : ℂ)),
      indicatorConstLp_coeFn (μ := volume.restrict (Set.Ici (0 : ℝ))) (p := 2)
        (hs := measurableSet_haarCell p (r - 1) (p * n + ℓ.1))
        (hμs := haarCell_measure_ne_top p (r - 1) (p * n + ℓ.1)) (c := (1 : ℂ))] with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]; rfl
  have hsum : (haarWaveletLp p r n j : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ici (0 : ℝ))]
      ∑ ℓ : Fin p, (term ℓ : ℝ → ℂ) := by
    simpa [haarWaveletLp, term] using Lp.coeFn_finsetSum Finset.univ term
  filter_upwards [hsum, eventuallyEq_sum fun ℓ _ ↦ hterm ℓ] with x h1 h2
  rw [haarWavelet_eq_sum_indicator, h1]
  simpa [Finset.sum_apply] using h2

private lemma inner_haarWaveletLp_eq_zero_of_lt {r₁ r₂ : ℤ} (h : r₁ < r₂)
    (n₁ n₂ : ℕ) (j₁ : Fin (p - 1)) (j₂ : Fin (p - 1)) :
    ⟪haarWaveletLp p r₁ n₁ j₁, haarWaveletLp p r₂ n₂ j₂⟫_ℂ = 0 := by
  let μ := (volume : Measure ℝ).restrict (Set.Ici (0 : ℝ))
  let c₁ : Fin p → ℂ := fun ℓ ↦
    Complex.ofReal ((p : ℝ) ^ (-(r₁ : ℝ) / 2)) *
      padicWaveletChar p ((j₁.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ)
  let c₂ : Fin p → ℂ := fun ℓ ↦
    Complex.ofReal ((p : ℝ) ^ (-(r₂ : ℝ) / 2)) *
      padicWaveletChar p ((j₂.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ)
  have hinner : ⟪haarWaveletLp p r₁ n₁ j₁, haarWaveletLp p r₂ n₂ j₂⟫_ℂ =
      ∑ ℓ₁ : Fin p, ∑ ℓ₂ : Fin p, star (c₁ ℓ₁) * c₂ ℓ₂ *
        ((μ.real (haarCell p (r₁ - 1) (p * n₁ + ℓ₁.1) ∩
          haarCell p (r₂ - 1) (p * n₂ + ℓ₂.1)) : ℝ) : ℂ) := by
    simp_rw [haarWaveletLp, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun ℓ₁ _ ↦ Finset.sum_congr rfl fun ℓ₂ _ ↦ ?_
    rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one _ _
      (haarCell_measure_ne_top p _ _) (haarCell_measure_ne_top p _ _)]
    dsimp only [c₁, c₂]
    rw [← mul_assoc]; rfl
  rw [hinner]
  rcases haarCell_disjoint_or_subset p h n₁ n₂ with hdisj | ⟨ℓ₀, hsub⟩
  · refine Finset.sum_eq_zero fun ℓ₁ _ ↦ Finset.sum_eq_zero fun ℓ₂ _ ↦ ?_
    have hsub1 : haarCell p (r₁ - 1) (p * n₁ + ℓ₁.1) ⊆ haarCell p r₁ n₁ := by
      rw [← iUnion_haarCell_children p r₁ n₁]
      exact Set.subset_iUnion (fun ℓ : Fin p ↦ haarCell p (r₁ - 1) (p * n₁ + ℓ.1)) ℓ₁
    have hsub2 : haarCell p (r₂ - 1) (p * n₂ + ℓ₂.1) ⊆ haarCell p r₂ n₂ := by
      rw [← iUnion_haarCell_children p r₂ n₂]
      exact Set.subset_iUnion (fun ℓ : Fin p ↦ haarCell p (r₂ - 1) (p * n₂ + ℓ.1)) ℓ₂
    rw [(hdisj.mono hsub1 hsub2).inter_eq, measureReal_empty]; simp
  · have hchild (ℓ₁ : Fin p) : haarCell p (r₁ - 1) (p * n₁ + ℓ₁.1) ⊆
        haarCell p (r₂ - 1) (p * n₂ + ℓ₀.1) := by
      have h1 : haarCell p (r₁ - 1) (p * n₁ + ℓ₁.1) ⊆ haarCell p r₁ n₁ := by
        rw [← iUnion_haarCell_children p r₁ n₁]
        exact Set.subset_iUnion (fun ℓ : Fin p ↦ haarCell p (r₁ - 1) (p * n₁ + ℓ.1)) ℓ₁
      exact h1.trans hsub
    have hsplit (ℓ₁ : Fin p) : (∑ ℓ₂ : Fin p, star (c₁ ℓ₁) * c₂ ℓ₂ *
        ((μ.real (haarCell p (r₁ - 1) (p * n₁ + ℓ₁.1) ∩
          haarCell p (r₂ - 1) (p * n₂ + ℓ₂.1)) : ℝ) : ℂ)) =
        star (c₁ ℓ₁) * c₂ ℓ₀ * Complex.ofReal ((p : ℝ) ^ (r₁ - 1)) := by
      rw [Finset.sum_eq_single ℓ₀ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · rw [Set.inter_eq_left.mpr (hchild ℓ₁), volumeReal_haarCell p (r₁ - 1) (p * n₁ + ℓ₁.1)]
      · intro ℓ₂ _ hℓ₂
        have hd := (pairwiseDisjoint_haarCell p (r₂ - 1)
          (Set.mem_univ (p * n₂ + ℓ₀.1)) (Set.mem_univ (p * n₂ + ℓ₂.1))
          (by intro heq; apply hℓ₂; ext; omega)).mono_left (hchild ℓ₁)
        rw [hd.inter_eq, measureReal_empty]; simp
    simp_rw [hsplit]
    have hfact : ∑ ℓ₁ : Fin p, star (c₁ ℓ₁) * c₂ ℓ₀ * Complex.ofReal ((p : ℝ) ^ (r₁ - 1)) =
        (Complex.ofReal ((p : ℝ) ^ (-(r₁ : ℝ) / 2)) * c₂ ℓ₀ *
          Complex.ofReal ((p : ℝ) ^ (r₁ - 1))) *
          ∑ ℓ₁ : Fin p, star (padicWaveletChar p ((j₁.1 + 1 : ℕ) : ℤ) (ℓ₁.1 : ℤ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_
      dsimp only [c₁]; rw [star_mul, RCLike.star_def, Complex.conj_ofReal]; ring
    rw [hfact, ← star_sum, sum_padicWaveletChar_mean p j₁, star_zero, mul_zero]

theorem orthonormal_haarWaveletLp :
    Orthonormal ℂ (fun idx : ℤ × ℕ × Fin (p - 1) ↦ haarWaveletLp p idx.1 idx.2.1 idx.2.2) := by
  let μ := (volume : Measure ℝ).restrict (Set.Ici (0 : ℝ))
  refine orthonormal_iff_ite.mpr fun ⟨r₁, n₁, j₁⟩ ⟨r₂, n₂, j₂⟩ ↦ ?_
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · rw [inner_haarWaveletLp_eq_zero_of_lt p hlt n₁ n₂ j₁ j₂]
    exact (ite_eq_right_iff.mpr fun heq ↦ by cases heq; omega).symm
  · by_cases hn : n₁ = n₂
    · subst hn
      let c₁ : Fin p → ℂ := fun ℓ ↦
        Complex.ofReal ((p : ℝ) ^ (-(r₁ : ℝ) / 2)) *
          padicWaveletChar p ((j₁.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ)
      let c₂ : Fin p → ℂ := fun ℓ ↦
        Complex.ofReal ((p : ℝ) ^ (-(r₁ : ℝ) / 2)) *
          padicWaveletChar p ((j₂.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ)
      have hinner : ⟪haarWaveletLp p r₁ n₁ j₁, haarWaveletLp p r₁ n₁ j₂⟫_ℂ =
          ∑ ℓ : Fin p, star (c₁ ℓ) * c₂ ℓ * Complex.ofReal ((p : ℝ) ^ (r₁ - 1)) := by
        simp_rw [haarWaveletLp, sum_inner]
        simp_rw [inner_sum, inner_smul_left, inner_smul_right]
        refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_
        rw [Finset.sum_eq_single ℓ₁ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
        · rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one _ _
              (haarCell_measure_ne_top p _ _) (haarCell_measure_ne_top p _ _),
            Set.inter_self, volumeReal_haarCell p (r₁ - 1) (p * n₁ + ℓ₁.1)]
          dsimp only [c₁, c₂]; rw [← mul_assoc]; rfl
        · intro ℓ₂ _ hℓ₂
          rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one _ _
              (haarCell_measure_ne_top p _ _) (haarCell_measure_ne_top p _ _),
            (pairwiseDisjoint_haarCell p (r₁ - 1)
              (Set.mem_univ (p * n₁ + ℓ₁.1)) (Set.mem_univ (p * n₁ + ℓ₂.1))
              (by intro heq; apply hℓ₂.symm; ext; omega)).inter_eq,
            measureReal_empty]
          simp
      rw [hinner]
      have hsc : Complex.ofReal ((p : ℝ) ^ (-(r₁ : ℝ) / 2)) *
          Complex.ofReal ((p : ℝ) ^ (-(r₁ : ℝ) / 2)) *
          Complex.ofReal ((p : ℝ) ^ (r₁ - 1)) = ((p : ℝ)⁻¹ : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_inv]; congr 1
        rw [← Real.rpow_add (hp0' p), show (-(r₁ : ℝ) / 2 + -(r₁ : ℝ) / 2) = -(r₁ : ℝ) by ring,
          show (-(r₁ : ℝ)) = ((-r₁ : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast,
          ← zpow_add₀ (hp0' p).ne', show -r₁ + (r₁ - 1) = -1 by omega, zpow_neg_one]
      have hfact : (∑ ℓ : Fin p, star (c₁ ℓ) * c₂ ℓ * Complex.ofReal ((p : ℝ) ^ (r₁ - 1))) =
          ((p : ℝ)⁻¹ : ℂ) * ∑ ℓ : Fin p, star (padicWaveletChar p ((j₁.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ)) *
            padicWaveletChar p ((j₂.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        dsimp only [c₁, c₂]; rw [star_mul, RCLike.star_def, Complex.conj_ofReal, ← hsc]; ring
      rw [hfact, sum_padicWaveletChar_ortho p j₁ j₂]
      by_cases hj : j₁ = j₂
      · simp [hj, inv_mul_cancel₀ (hpC0 p)]
      · simp [hj]
    · have hinner : ⟪haarWaveletLp p r₁ n₁ j₁, haarWaveletLp p r₁ n₂ j₂⟫_ℂ = 0 := by
        simp_rw [haarWaveletLp, sum_inner]
        simp_rw [inner_sum, inner_smul_left, inner_smul_right]
        refine Finset.sum_eq_zero fun ℓ₁ _ ↦ Finset.sum_eq_zero fun ℓ₂ _ ↦ ?_
        have hd : Disjoint (haarCell p (r₁ - 1) (p * n₁ + ℓ₁.1))
            (haarCell p (r₁ - 1) (p * n₂ + ℓ₂.1)) :=
          pairwiseDisjoint_haarCell p (r₁ - 1)
            (Set.mem_univ (p * n₁ + ℓ₁.1)) (Set.mem_univ (p * n₂ + ℓ₂.1))
            (by intro heq; rcases lt_or_gt_of_ne hn with h | h <;> nlinarith [ℓ₁.2, ℓ₂.2])
        rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one _ _
            (haarCell_measure_ne_top p _ _) (haarCell_measure_ne_top p _ _),
          hd.inter_eq, measureReal_empty]
        simp
      rw [hinner]; exact (ite_eq_right_iff.mpr fun heq ↦ absurd (by cases heq; rfl) hn).symm
  · have hsym := inner_haarWaveletLp_eq_zero_of_lt p hgt n₂ n₁ j₂ j₁
    rw [← inner_conj_symm, hsym, map_zero]
    exact (ite_eq_right_iff.mpr fun heq ↦ by cases heq; omega).symm

private lemma setIntegral_haarCell_eq_zero_of_orth
    (f : Lp ℂ 2 (volume.restrict (Set.Ici (0 : ℝ))))
    (hf : ∀ r n j, ⟪haarWaveletLp p r n j, f⟫_ℂ = 0)
    (r : ℤ) (n : ℕ) (ℓ₀ : Fin p) :
    (p : ℂ) * (∫ x in haarCell p (r - 1) (p * n + ℓ₀.1), (f : ℝ → ℂ) x
      ∂(volume.restrict (Set.Ici (0 : ℝ)))) =
      ∫ x in haarCell p r n, (f : ℝ → ℂ) x ∂(volume.restrict (Set.Ici (0 : ℝ))) := by
  let μ := (volume : Measure ℝ).restrict (Set.Ici (0 : ℝ))
  let ind (s : Set ℝ) (hs : MeasurableSet s) (hμs : μ s ≠ ∞) : Lp ℂ 2 μ :=
    indicatorConstLp 2 hs hμs (1 : ℂ)
  have hL2 :
      (p : ℂ) • ind (haarCell p (r - 1) (p * n + ℓ₀.1)) (measurableSet_haarCell p _ _)
          (haarCell_measure_ne_top p _ _) -
        ind (haarCell p r n) (measurableSet_haarCell p _ _) (haarCell_measure_ne_top p _ _) =
      Complex.ofReal ((p : ℝ) ^ ((r : ℝ) / 2)) • ∑ j : Fin (p - 1),
        padicWaveletChar p (-((j.1 + 1 : ℕ) : ℤ)) (ℓ₀.1 : ℤ) • haarWaveletLp p r n j := by
    have hr_one : Complex.ofReal ((p : ℝ) ^ ((r : ℝ) / 2)) *
        Complex.ofReal ((p : ℝ) ^ (-(r : ℝ) / 2)) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add (hp0' p),
        show (r : ℝ) / 2 + -(r : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
    have hparent : ind (haarCell p r n) (measurableSet_haarCell p _ _)
        (haarCell_measure_ne_top p _ _) =
        ∑ ℓ : Fin p, ind (haarCell p (r - 1) (p * n + ℓ.1)) (measurableSet_haarCell p _ _)
          (haarCell_measure_ne_top p _ _) := by
      ext1
      have hsum_ae : (⇑(∑ ℓ : Fin p, ind (haarCell p (r - 1) (p * n + ℓ.1))
          (measurableSet_haarCell p _ _) (haarCell_measure_ne_top p _ _)) : ℝ → ℂ) =ᵐ[μ]
          fun x ↦ ∑ ℓ : Fin p, (haarCell p (r - 1) (p * n + ℓ.1)).indicator (1 : ℝ → ℂ) x := by
        dsimp only [ind]
        refine (Lp.coeFn_finsetSum Finset.univ _).trans
          ((eventuallyEq_sum (s := (Finset.univ : Finset (Fin p))) fun ℓ _ ↦
            indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := measurableSet_haarCell p _ _)
              (hμs := haarCell_measure_ne_top p _ _) (c := (1 : ℂ))).mono fun _ hx ↦ by
            simp only [Finset.sum_apply] at hx ⊢; exact hx)
      filter_upwards [indicatorConstLp_coeFn (μ := μ) (p := 2)
        (hs := measurableSet_haarCell p r n) (hμs := haarCell_measure_ne_top p r n)
        (c := (1 : ℂ)), hsum_ae] with x h1 h2
      dsimp only [ind] at h1 h2
      rw [h1, h2]
      by_cases hx : x ∈ haarCell p r n
      · rw [Set.indicator_of_mem hx]
        have hx' := hx
        rw [← iUnion_haarCell_children p r n, Set.mem_iUnion] at hx'
        obtain ⟨ℓ, hℓ⟩ := hx'
        rw [Finset.sum_eq_single ℓ (fun ℓ' _ hne ↦ Set.indicator_of_notMem (f := (1 : ℝ → ℂ))
            (Set.disjoint_left.mp (pairwiseDisjoint_haarCell p (r - 1)
              (Set.mem_univ (p * n + ℓ'.1)) (Set.mem_univ (p * n + ℓ.1))
              (by intro h; exact hne (Fin.ext (by omega)))) · hℓ))
          (fun h ↦ absurd (Finset.mem_univ _) h), Set.indicator_of_mem hℓ, Pi.one_apply]
      · rw [Set.indicator_of_notMem hx]
        exact Eq.symm (Finset.sum_eq_zero fun ℓ _ ↦ Set.indicator_of_notMem (f := (1 : ℝ → ℂ))
          fun hm ↦ hx (by rw [← iUnion_haarCell_children p r n]; exact Set.mem_iUnion.mpr ⟨ℓ, hm⟩))
    rw [hparent]
    simp only [haarWaveletLp, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp_rw [smul_smul]
    have hcoeff (ℓ : Fin p) :
        (∑ j : Fin (p - 1), Complex.ofReal ((p : ℝ) ^ ((r : ℝ) / 2)) *
          (padicWaveletChar p (-((j.1 + 1 : ℕ) : ℤ)) (ℓ₀.1 : ℤ) *
            (Complex.ofReal ((p : ℝ) ^ (-(r : ℝ) / 2)) *
              padicWaveletChar p ((j.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ)))) =
          (if ℓ = ℓ₀ then (p : ℂ) else 0) - 1 := by
      have hm : ∀ j : Fin (p - 1), Complex.ofReal ((p : ℝ) ^ ((r : ℝ) / 2)) *
          (padicWaveletChar p (-((j.1 + 1 : ℕ) : ℤ)) (ℓ₀.1 : ℤ) *
            (Complex.ofReal ((p : ℝ) ^ (-(r : ℝ) / 2)) *
              padicWaveletChar p ((j.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ))) =
          padicWaveletChar p (-((j.1 + 1 : ℕ) : ℤ)) (ℓ₀.1 : ℤ) *
            padicWaveletChar p ((j.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ) := fun j ↦ by
        calc _ = (Complex.ofReal ((p : ℝ) ^ ((r : ℝ) / 2)) *
              Complex.ofReal ((p : ℝ) ^ (-(r : ℝ) / 2))) *
              (padicWaveletChar p (-((j.1 + 1 : ℕ) : ℤ)) (ℓ₀.1 : ℤ) *
                padicWaveletChar p ((j.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ)) := by ring
          _ = _ := by rw [hr_one, one_mul]
      simp_rw [hm]
      exact eq_sub_of_add_eq' (sum_padicWaveletChar_inv p ℓ₀ ℓ)
    have hsum_ind :
        (∑ x : Fin p, ∑ j : Fin (p - 1), (Complex.ofReal ((p : ℝ) ^ ((r : ℝ) / 2)) *
            (padicWaveletChar p (-((j.1 + 1 : ℕ) : ℤ)) (ℓ₀.1 : ℤ) *
              (Complex.ofReal ((p : ℝ) ^ (-(r : ℝ) / 2)) *
                padicWaveletChar p ((j.1 + 1 : ℕ) : ℤ) (x.1 : ℤ)))) •
            ind (haarCell p (r - 1) (p * n + x.1)) (measurableSet_haarCell p _ _)
              (haarCell_measure_ne_top p _ _)) =
          ∑ ℓ : Fin p, ((if ℓ = ℓ₀ then (p : ℂ) else 0) - 1) •
            ind (haarCell p (r - 1) (p * n + ℓ.1)) (measurableSet_haarCell p _ _)
              (haarCell_measure_ne_top p _ _) := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [← Finset.sum_smul, hcoeff ℓ]
    rw [hsum_ind]
    simp_rw [sub_smul, ite_smul, zero_smul, one_smul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hinner := congrArg (fun g : Lp ℂ 2 μ ↦ ⟪g, f⟫_ℂ) hL2
  have hRHS : ⟪Complex.ofReal ((p : ℝ) ^ ((r : ℝ) / 2)) • ∑ j : Fin (p - 1),
      padicWaveletChar p (-((j.1 + 1 : ℕ) : ℤ)) (ℓ₀.1 : ℤ) • haarWaveletLp p r n j, f⟫_ℂ = 0 := by
    rw [inner_smul_left, sum_inner]
    simp [inner_smul_left, hf]
  rw [inner_sub_left, inner_smul_left, hRHS, sub_eq_zero] at hinner
  dsimp only [ind] at hinner
  rw [L2.inner_indicatorConstLp_one, L2.inner_indicatorConstLp_one] at hinner
  simpa [RCLike.star_def, map_natCast] using hinner

/-- Shared $L^2(\mathbb{R}_+, \lambda)$ uniqueness principle: any $f \in L^2(\mathbb{R}_+)$
whose integral vanishes on every $p$-adic grid cell $[m p^{-k}, (m + 1) p^{-k})$ vanishes a.e. -/
theorem eq_zero_of_haarCell_integral_eq_zero
    (f : Lp ℂ 2 (volume.restrict (Set.Ici (0 : ℝ))))
    (hcell : ∀ k m : ℕ, ∫ x in haarCell p (-(k : ℤ)) m, (f : ℝ → ℂ) x
      ∂(volume.restrict (Set.Ici (0 : ℝ))) = 0) : f = 0 := by
  let μ := (volume : Measure ℝ).restrict (Set.Ici (0 : ℝ))
  have hint_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
      ∫ x in Set.Ico a b, (f : ℝ → ℂ) x ∂μ = 0 := by
    have hfin_Ico : ∫ x in Set.Ico a b, (f : ℝ → ℂ) x ∂μ = 0 := by
      let U (k : ℕ) : Set ℝ :=
        Set.Ico ((⌈a * (p : ℝ) ^ k⌉₊ : ℝ) * (p : ℝ) ^ (-(k : ℤ)))
          ((⌊b * (p : ℝ) ^ k⌋₊ : ℝ) * (p : ℝ) ^ (-(k : ℤ)))
      have hU_int (k : ℕ) : ∫ x in U k, (f : ℝ → ℂ) x ∂μ = 0 := by
        let ak := ⌈a * (p : ℝ) ^ k⌉₊; let bk := ⌊b * (p : ℝ) ^ k⌋₊
        by_cases hle : ak ≤ bk
        · have hU_eq : U k = ⋃ m ∈ Finset.Ico ak bk, haarCell p (-(k : ℤ)) m := by
            ext x; simp only [U, haarCell, Set.mem_Ico, Set.mem_iUnion, Finset.mem_Ico]
            refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun ⟨m, ⟨hm1, hm2⟩, hlo, hhi⟩ ↦ ?_⟩
            · have hpr : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) := zpow_pos (hp0' p) _
              let t := x * (p : ℝ) ^ k
              have hfl : ak ≤ ⌊t⌋₊ := Nat.le_floor (by
                have := mul_le_mul_of_nonneg_right hlo (pow_pos (hp0' p) k).le
                rwa [mul_assoc, ← zpow_natCast, ← zpow_add₀ (hp0' p).ne', neg_add_cancel,
                  zpow_zero, mul_one] at this)
              have hlt : ⌊t⌋₊ < bk := (Nat.floor_lt (mul_nonneg (le_trans (mul_nonneg
                (Nat.cast_nonneg _) hpr.le) hlo) (pow_pos (hp0' p) k).le)).mpr (by
                have := mul_lt_mul_of_pos_right hhi (pow_pos (hp0' p) k)
                rwa [mul_assoc, ← zpow_natCast, ← zpow_add₀ (hp0' p).ne', neg_add_cancel,
                  zpow_zero, mul_one] at this)
              refine ⟨⌊t⌋₊, ⟨hfl, hlt⟩, ?_, ?_⟩
              · have := mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (le_trans
                  (mul_nonneg (Nat.cast_nonneg _) hpr.le) hlo) (pow_pos (hp0' p) k).le)) hpr.le
                rwa [mul_assoc, ← zpow_natCast, ← zpow_add₀ (hp0' p).ne',
                  add_neg_cancel, zpow_zero, mul_one] at this
              · have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one t) hpr
                dsimp only [t] at this
                rwa [mul_assoc, ← zpow_natCast, ← zpow_add₀ (hp0' p).ne',
                  add_neg_cancel, zpow_zero, mul_one] at this
            · have hm2' : ((m : ℝ) + 1) ≤ (bk : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm2
              refine ⟨le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm1)
                (zpow_nonneg (hp0' p).le _)) hlo, lt_of_lt_of_le hhi
                (mul_le_mul_of_nonneg_right hm2' (zpow_nonneg (hp0' p).le _))⟩
          rw [hU_eq, integral_biUnion_finset (Finset.Ico ak bk)
            (fun _ _ ↦ measurableSet_haarCell p _ _)
            (fun m₁ _ m₂ _ hne ↦ pairwiseDisjoint_haarCell p (-(k : ℤ)) trivial trivial hne)
            (fun m _ ↦ integrableOn_Lp_of_measure_ne_top f (by norm_num)
              (haarCell_measure_ne_top p _ _))]
          exact Finset.sum_eq_zero fun m _ ↦ hcell k m
        · have hU_empty : U k = ∅ := Set.Ico_eq_empty (not_lt.mpr <|
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (not_le.mp hle).le)
              (zpow_nonneg (hp0' p).le _))
          rw [hU_empty, setIntegral_empty]
      have hU_sub (k : ℕ) : U k ⊆ Set.Ico a b := fun x ⟨hlo, hhi⟩ ↦ by
        have hpr : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) := zpow_pos (hp0' p) _
        have ha1 : a ≤ (⌈a * (p : ℝ) ^ k⌉₊ : ℝ) * (p : ℝ) ^ (-(k : ℤ)) := by
          have := mul_le_mul_of_nonneg_right (Nat.le_ceil (a * (p : ℝ) ^ k)) hpr.le
          rwa [mul_assoc, ← zpow_natCast, ← zpow_add₀ (hp0' p).ne', add_neg_cancel, zpow_zero,
            mul_one] at this
        have hb1 : (⌊b * (p : ℝ) ^ k⌋₊ : ℝ) * (p : ℝ) ^ (-(k : ℤ)) ≤ b := by
          have := mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (ha.trans hab.le)
            (pow_nonneg (hp0' p).le k))) hpr.le
          rwa [mul_assoc, ← zpow_natCast, ← zpow_add₀ (hp0' p).ne', add_neg_cancel, zpow_zero,
            mul_one] at this
        exact ⟨ha1.trans hlo, hhi.trans_le hb1⟩
      have hzero : Filter.Tendsto (fun k : ℕ ↦ Real.sqrt (2 * (p : ℝ) ^ (-(k : ℤ))) * ‖f‖)
          Filter.atTop (𝓝 0) := by
        have ht0 : Filter.Tendsto (fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ))) Filter.atTop (𝓝 0) := by
          simpa [zpow_neg, zpow_natCast, inv_pow] using
            tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (hp0' p).le)
              (inv_lt_one_of_one_lt₀ (hp1' p))
        simpa using ((ht0.const_mul 2).sqrt).mul_const ‖f‖
      have hle_seq : ∀ k : ℕ, (2 : ℝ) * (p : ℝ) ^ (-(k : ℤ)) < b - a →
          ‖∫ x in Set.Ico a b, (f : ℝ → ℂ) x ∂μ‖ ≤
            Real.sqrt (2 * (p : ℝ) ^ (-(k : ℤ))) * ‖f‖ := fun k _ ↦ by
        have hIco_ne : μ (Set.Ico a b) ≠ ∞ :=
          ((Measure.restrict_apply_le _ _).trans_lt
            (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne
        have hdiff : ∫ x in Set.Ico a b, (f : ℝ → ℂ) x ∂μ =
            ∫ x in Set.Ico a b \ U k, (f : ℝ → ℂ) x ∂μ := by
          have hs := setIntegral_sdiff (measurableSet_Ico : MeasurableSet (U k))
            (integrableOn_Lp_of_measure_ne_top f (by norm_num) hIco_ne) (hU_sub k)
          rw [hU_int k, sub_zero] at hs; exact hs.symm
        rw [hdiff, ← L2.inner_indicatorConstLp_one (measurableSet_Ico.diff measurableSet_Ico)
          (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hIco_ne.lt_top).ne]
        refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
        simp only [norm_one, one_mul, ENNReal.toReal_ofNat]
        rw [Real.sqrt_eq_rpow]
        refine Real.rpow_le_rpow MeasureTheory.measureReal_nonneg ?_ (by positivity)
        have hvol_U : μ.real (U k) =
            ((⌊b * (p : ℝ) ^ k⌋₊ : ℝ) - (⌈a * (p : ℝ) ^ k⌉₊ : ℝ)) * (p : ℝ) ^ (-(k : ℤ)) := by
          have hsub_nonneg : (⌈a * (p : ℝ) ^ k⌉₊ : ℝ) * (p : ℝ) ^ (-(k : ℤ)) ≤
              (⌊b * (p : ℝ) ^ k⌋₊ : ℝ) * (p : ℝ) ^ (-(k : ℤ)) := by
            have hpk : (p : ℝ) ^ k * (p : ℝ) ^ (-(k : ℤ)) = 1 := by
              rw [← zpow_natCast, ← zpow_add₀ (hp0' p).ne', add_neg_cancel, zpow_zero]
            have h1 : (⌈a * (p : ℝ) ^ k⌉₊ : ℝ) * (p : ℝ) ^ (-(k : ℤ)) <
                a + (p : ℝ) ^ (-(k : ℤ)) := by
              have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (mul_nonneg ha
                (pow_nonneg (hp0' p).le k))) (zpow_pos (hp0' p) (-(k : ℤ)))
              rwa [add_mul, mul_assoc, hpk, mul_one, one_mul] at this
            have h2 : b - (p : ℝ) ^ (-(k : ℤ)) <
                (⌊b * (p : ℝ) ^ k⌋₊ : ℝ) * (p : ℝ) ^ (-(k : ℤ)) := by
              have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (b * (p : ℝ) ^ k))
                (zpow_pos (hp0' p) (-(k : ℤ)))
              rw [add_mul, mul_assoc, hpk, mul_one, one_mul] at this
              linarith
            linarith
          have hU_Ici : U k ⊆ Set.Ici (0 : ℝ) := (hU_sub k).trans fun _ hx ↦ ha.trans hx.1
          rw [Measure.real, Measure.restrict_apply measurableSet_Ico,
            Set.inter_eq_left.mpr hU_Ici, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
          ring
        have hvol_Ico : μ.real (Set.Ico a b) = b - a := by
          rw [Measure.real, Measure.restrict_apply measurableSet_Ico,
            Set.inter_eq_left.mpr (fun _ hx ↦ ha.trans (Set.mem_Ico.mp hx).1), Real.volume_Ico,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
        rw [measureReal_sdiff (hU_sub k) measurableSet_Ico hIco_ne, hvol_Ico, hvol_U]
        have hpk : (p : ℝ) ^ k * (p : ℝ) ^ (-(k : ℤ)) = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ (hp0' p).ne', add_neg_cancel, zpow_zero]
        have hce : (⌈a * (p : ℝ) ^ k⌉₊ : ℝ) * (p : ℝ) ^ (-(k : ℤ)) <
            a + (p : ℝ) ^ (-(k : ℤ)) := by
          have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (mul_nonneg ha
            (pow_nonneg (hp0' p).le k))) (zpow_pos (hp0' p) (-(k : ℤ)))
          rwa [add_mul, mul_assoc, hpk, mul_one, one_mul] at this
        have hfl : b - (p : ℝ) ^ (-(k : ℤ)) <
            (⌊b * (p : ℝ) ^ k⌋₊ : ℝ) * (p : ℝ) ^ (-(k : ℤ)) := by
          have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (b * (p : ℝ) ^ k))
            (zpow_pos (hp0' p) (-(k : ℤ)))
          rw [add_mul, mul_assoc, hpk, mul_one, one_mul] at this
          linarith
        linarith
      have hev : ∀ᶠ k : ℕ in Filter.atTop, (2 : ℝ) * (p : ℝ) ^ (-(k : ℤ)) < b - a := by
        have ht0 : Filter.Tendsto (fun k : ℕ ↦ 2 * (p : ℝ) ^ (-(k : ℤ))) Filter.atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (hp0' p).le)
            (inv_lt_one_of_one_lt₀ (hp1' p))).const_mul 2
        exact ht0.eventually (gt_mem_nhds (sub_pos.mpr hab))
      have hnorm0 : ‖∫ x in Set.Ico a b, (f : ℝ → ℂ) x ∂μ‖ ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds hzero (hev.mono hle_seq)
      exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))
    exact hfin_Ico
  let S : Set (Set ℝ) := {s : Set ℝ | ∃ l u : ℝ, l < u ∧ Set.Ico l u = s}
  have hgen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom S := by
    rw [BorelSpace.measurable_eq (α := ℝ)]; exact borel_eq_generateFrom_Ico ℝ
  have hpi : IsPiSystem S := by
    change IsPiSystem {s : Set ℝ | ∃ l u : ℝ, id l < id u ∧ Set.Ico (id l) (id u) = s}
    exact isPiSystem_Ico (id : ℝ → ℝ) (id : ℝ → ℝ)
  have hcover : IsCountablySpanning S :=
    ⟨fun n : ℕ ↦ Set.Ico (-(n : ℝ) - 1) ((n : ℝ) + 1),
      fun n ↦ ⟨-(n : ℝ) - 1, (n : ℝ) + 1, by linarith, rfl⟩,
      Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr (let ⟨n, hn⟩ := exists_nat_gt |x|
        ⟨n, ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩⟩)⟩
  have hfin : ∀ s ∈ S, IntegrableOn (f : ℝ → ℂ) s μ := fun s ⟨l, u, _, hs⟩ ↦
    integrableOn_Lp_of_measure_ne_top f (by norm_num)
      (hs ▸ ((Measure.restrict_apply_le _ _).trans_lt
        (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne)
  have hS : ∀ s ∈ S, ∫ x in s, (f : ℝ → ℂ) x ∂μ = 0 := by
    rintro s ⟨l, u, hlu, rfl⟩
    by_cases hu0 : u ≤ 0
    · have hdisj : Disjoint (Set.Ico l u) (Set.Ici (0 : ℝ)) :=
        Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by
          linarith [Set.mem_Ico.mp hx1 |>.2, Set.mem_Ici.mp hx2, hu0]
      change ∫ x, (f : ℝ → ℂ) x ∂(μ.restrict (Set.Ico l u)) = 0
      dsimp only [μ]
      rw [Measure.restrict_restrict measurableSet_Ico, hdisj.inter_eq,
        Measure.restrict_empty, integral_zero_measure]
    · push Not at hu0
      have hinter : Set.Ico l u ∩ Set.Ici (0 : ℝ) = Set.Ico (max l 0) u := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ici, max_le_iff]; tauto
      have hsub : Set.Ico (max l 0) u ⊆ Set.Ici (0 : ℝ) :=
        fun _ hx ↦ le_trans (le_max_right _ _) hx.1
      change ∫ x, (f : ℝ → ℂ) x ∂(μ.restrict (Set.Ico l u)) = 0
      dsimp only [μ]
      rw [Measure.restrict_restrict measurableSet_Ico, hinter, ← Set.inter_eq_left.mpr hsub,
        ← Measure.restrict_restrict measurableSet_Ico]
      exact hint_nonneg (le_max_right _ _) (max_lt hlu hu0)
  rcases hcover with ⟨c, hcS, hcU⟩
  exact Lp.ext ((TauCeti.ae_eq_zero_of_setIntegral_eq_zero_of_isPiSystem hgen hpi c hcS hcU
    (fun n ↦ hfin _ (hcS n)) hS).trans (Lp.coeFn_zero ℂ 2 μ).symm)

theorem orthogonal_span_haarWaveletLp_eq_bot :
    (Submodule.span ℂ (Set.range fun idx : ℤ × ℕ × Fin (p - 1) ↦
      haarWaveletLp p idx.1 idx.2.1 idx.2.2))ᗮ = ⊥ := by
  rw [eq_bot_iff]; intro f hf_mem; rw [Submodule.mem_bot]
  have hf : ∀ r n j, ⟪haarWaveletLp p r n j, f⟫_ℂ = 0 := fun r n j ↦ by
    have h := (Submodule.mem_orthogonal _ f).mp hf_mem (haarWaveletLp p r n j)
      (Submodule.subset_span ⟨(r, n, j), rfl⟩)
    simpa [inner_conj_symm] using h
  refine eq_zero_of_haarCell_integral_eq_zero p f fun k m ↦ ?_
  let μ := (volume : Measure ℝ).restrict (Set.Ici (0 : ℝ))
  have hclimb (R : ℕ) : (p : ℂ) ^ R * ∫ x in haarCell p (-(k : ℤ)) m, (f : ℝ → ℂ) x ∂μ =
      ∫ x in haarCell p (-(k : ℤ) + R) (m / p ^ R), (f : ℝ → ℂ) x ∂μ := by
    induction R with
    | zero => simp
    | succ R ih =>
      let r : ℤ := -(k : ℤ) + (R + 1 : ℕ)
      let ℓ₀ : Fin p := ⟨(m / p ^ R) % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩
      have hdiv : p * (m / p ^ (R + 1)) + ℓ₀.1 = m / p ^ R := by
        dsimp only [ℓ₀]; rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]
      have hstep := setIntegral_haarCell_eq_zero_of_orth p f hf r (m / p ^ (R + 1)) ℓ₀
      rw [show r - 1 = -(k : ℤ) + R by dsimp [r]; omega, hdiv] at hstep
      rw [pow_succ', mul_assoc, ih, hstep]
  have hbound (S : ℕ) (hS : m < p ^ (k + S)) :
      ‖∫ x in haarCell p (-(k : ℤ)) m, (f : ℝ → ℂ) x ∂μ‖ ≤
        (p : ℝ) ^ (-(k : ℤ)) * ((Real.sqrt p)⁻¹) ^ S * ‖f‖ := by
    have hcl := hclimb (k + S)
    rw [Nat.div_eq_of_lt hS, show -(k : ℤ) + ((k + S : ℕ) : ℤ) = (S : ℤ) by omega] at hcl
    have hnorm := congrArg norm hcl
    rw [← L2.inner_indicatorConstLp_one (measurableSet_haarCell p (S : ℤ) 0)
      (haarCell_measure_ne_top p (S : ℤ) 0) f] at hnorm
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (indicatorConstLp 2 (measurableSet_haarCell p (S : ℤ) 0)
      (haarCell_measure_ne_top p (S : ℤ) 0) (1 : ℂ)) f
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), volumeReal_haarCell] at hcs
    simp only [norm_one, one_mul, ENNReal.toReal_ofNat, one_div] at hcs
    rw [norm_mul, norm_pow, Complex.norm_natCast] at hnorm
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (k + S) := pow_pos (hp0' p) _
    have hle1 : ‖∫ x in haarCell p (-(k : ℤ)) m, (f : ℝ → ℂ) x ∂μ‖ ≤
        ((p : ℝ) ^ (S : ℤ)) ^ ((2 : ℝ)⁻¹) * ‖f‖ / (p : ℝ) ^ (k + S) :=
      (le_div_iff₀' hpow_pos).mpr (hnorm ▸ hcs)
    refine hle1.trans_eq ?_
    have hsqrt : ((p : ℝ) ^ (S : ℤ)) ^ ((2 : ℝ)⁻¹) = (Real.sqrt p) ^ S := by
      rw [zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (hp0' p).le, mul_comm,
        Real.rpow_mul (hp0' p).le, ← one_div, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
    have hp_sq : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt (hp0' p).le
    have hps : (p : ℝ) ^ S = (Real.sqrt p) ^ S * (Real.sqrt p) ^ S := by
      rw [← mul_pow, ← sq, hp_sq]
    rw [hsqrt, pow_add, hps, ← zpow_natCast (p : ℝ) k, zpow_neg]
    have hsq0 : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr (hp0' p)).ne'
    rw [inv_pow]; field_simp [(hp0' p).ne', hsq0]
  have hev : ∀ᶠ S : ℕ in Filter.atTop, m < p ^ (k + S) :=
    Filter.eventually_atTop.mpr ⟨m, fun S hS ↦ lt_of_lt_of_le
      (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega))⟩
  have ht0 : Filter.Tendsto (fun S : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * ((Real.sqrt p)⁻¹) ^ S * ‖f‖)
      Filter.atTop (𝓝 0) := by
    have hlt1 : (Real.sqrt p)⁻¹ < 1 := inv_lt_one_of_one_lt₀
      ((Real.lt_sqrt zero_le_one).mpr (by simpa using hp1' p))
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1).const_mul
      ((p : ℝ) ^ (-(k : ℤ)))).mul_const ‖f‖)
  exact norm_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds ht0 (hev.mono hbound))
    (norm_nonneg _))

/-- Orthonormal Hilbert basis of generalized Haar wavelets on $L^2(\mathbb{R}_+, \lambda)$. -/
def haarWaveletBasisPos :
    HilbertBasis (ℤ × ℕ × Fin (p - 1)) ℂ (Lp ℂ 2 (volume.restrict (Set.Ici (0 : ℝ)))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_haarWaveletLp p)
    (orthogonal_span_haarWaveletLp_eq_bot p)

@[simp] theorem haarWaveletBasisPos_apply (idx : ℤ × ℕ × Fin (p - 1)) :
    haarWaveletBasisPos p idx = haarWaveletLp p idx.1 idx.2.1 idx.2.2 :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_haarWaveletLp p)
    (orthogonal_span_haarWaveletLp_eq_bot p)) idx

end HaarWaveletsPos

end

end Papers.arxiv_2608_02103

