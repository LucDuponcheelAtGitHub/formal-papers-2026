module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Nourozi, Roxana Smarandache, David G.
   M. Mitchell, "Quantum LDPC Codes from Polynomial Minors", arXiv:2610.19459 (v1),
   https://arxiv.org/abs/2610.19459. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19459.BitmaskVerification

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Polynomial.IrreducibleRing

/-!
# Worked Algebraic Examples from Sections II and III-C

This module formalizes the two worked algebraic examples from Sections II and III-C of Nourozi,
Smarandache, and Mitchell, *Quantum LDPC Codes from Polynomial Minors* (`arXiv:2610.19459v1`):

1. **Section II Worked Example (lines 210–229)**: the `3 × 4` polynomial matrix `H(x)` with
   minor greatest common divisors `γ₁ = X^2 + 1`, `γ₂ = (X^2 + 1)^2`, and
   `γ₃ = X^7 (X^2 + 1)^3`, invariant factors `d_i(x) = X^2 + 1` (even `N`) and `d_i(x) = X + 1`
   (odd `N`) for `1 ≤ i ≤ 3`, giving quantum code dimension `K = 10` (`[[176, 10, 8]]`) at
   `N = 44` and `K' = 52` (`[[176, 52, 8]]`) when restricting `H_X` to its first two rows.
2. **Section III-C Residue Example (lines 338–341)**: over `𝔽₂[X] / ⟨1 + X + X^2⟩`, setting
   `s = 1` and `ℓ = X` gives `ℓ^3 = 1` and residues `(a, b, c) ≡ (1, X^2, X) (mod 1 + X + X^2)`
   for which all three `t = 0` shifted minors vanish modulo `1 + X + X^2`.

## Main declarations

* `Papers.arxiv_2610_19459.secIIH`: the `3 × 4` polynomial matrix `H(x)` of Section II.
* `Papers.arxiv_2610_19459.secII_gammaMinor_one`,
  `Papers.arxiv_2610_19459.secII_gammaMinor_two`, &
  `Papers.arxiv_2610_19459.secII_gammaMinor_three`: minor gcds `γ₁, γ₂, γ₃` of `secIIH`.
* `Papers.arxiv_2610_19459.secII_invariantFactor`: invariant factors `d_i(x)` (`1 ≤ i ≤ 3`).
* `Papers.arxiv_2610_19459.secII_cssDimension_44` &
  `Papers.arxiv_2610_19459.secII_cssDimension_44_sub`: dimensions `K = 10` and `K' = 52` at
  `N = 44`.
* `Papers.arxiv_2610_19459.secIIICp`, `Papers.arxiv_2610_19459.secIIIC_p_irreducible`, &
  `Papers.arxiv_2610_19459.secIIIC_residue_example`: Section III-C unequal-residue example.

## Source correspondence

* `Minors-Code-latest.tex` (`arXiv:2610.19459v1`), Section II
  (worked example, lines 210–229) and Section III-C (residue example, lines 338–341).

## Formalization Notes

None.
-/

public section

open Polynomial Matrix Finset
open scoped BigOperators

namespace Papers.arxiv_2610_19459

/-! ### 1. Section II Worked Example (`3 × 4` matrix and `N = 44`) -/

/-- The `3 × 4` polynomial parity-check matrix `H(x)` from the Section II worked example
(lines 211–213). -/
noncomputable def secIIH : Matrix (Fin 3) (Fin 4) (ZMod 2)[X] :=
  !![1 + X ^ 2, 1 + X ^ 4, 1 + X ^ 6, 1 + X ^ 8;
     X ^ 4 + X ^ 12, X ^ 20 + X ^ 22, X ^ 30 + X ^ 42, X ^ 40 + X ^ 14;
     1 + X ^ 4, X ^ 30 + X ^ 24, X ^ 12 + X ^ 14, X ^ 3 + X ^ 13]

private lemma secIIH_bpoly (r : Fin 3) (c : Fin 4) :
    secIIH r c = bpoly (match r, c with
      | 0, 0 => 5 | 0, 1 => 17 | 0, 2 => 65 | 0, 3 => 257
      | 1, 0 => 4112 | 1, 1 => 5242880 | 1, 2 => 4399120252928 | 1, 3 => 1099511644160
      | 2, 0 => 17 | 2, 1 => 1090519040 | 2, 2 => 20480 | 2, 3 => 8200) := by
  fin_cases r <;> fin_cases c <;>
    simp [secIIH, ← bpoly_one_shiftLeft, ← bpoly_one, ← bpoly_xor, add_comm]

private lemma bpoly_dvd_of_bmul_eq {g m q : ℕ} (h : bmul g q = m) : bpoly g ∣ bpoly m :=
  ⟨bpoly q, by rw [← bpoly_mul, h]⟩

private lemma bpoly_five : bpoly 5 = (X : (ZMod 2)[X]) ^ 2 + 1 := by
  rw [show (5 : ℕ) = (1 <<< 2) ^^^ 1 by decide, bpoly_xor, bpoly_one_shiftLeft, bpoly_one]

private lemma bpoly_seventeen : bpoly 17 = ((X : (ZMod 2)[X]) ^ 2 + 1) ^ 2 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  have hsq : ((X : (ZMod 2)[X]) ^ 2 + 1) ^ 2 = X ^ 4 + 1 := by
    calc ((X : (ZMod 2)[X]) ^ 2 + 1) ^ 2 = X ^ 4 + 1 + 2 * X ^ 2 := by ring
      _ = X ^ 4 + 1 := by rw [h2, zero_mul, add_zero]
  rw [hsq, show (17 : ℕ) = (1 <<< 4) ^^^ 1 by decide, bpoly_xor, bpoly_one_shiftLeft, bpoly_one]

private lemma bpoly_10880 : bpoly 10880 = (X : (ZMod 2)[X]) ^ 7 * (X ^ 2 + 1) ^ 3 := by
  have hexp : ((X : (ZMod 2)[X]) ^ 2 + 1) ^ 3 = 1 + X ^ 2 + X ^ 4 + X ^ 6 := by
    ring_nf
    have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
    have h3 : (3 : (ZMod 2)[X]) = 1 := by
      rw [show (3 : (ZMod 2)[X]) = 2 + 1 by norm_num, h2, zero_add]
    simp [h3]
  rw [show (10880 : ℕ) = (1 ^^^ (1 <<< 2) ^^^ (1 <<< 4) ^^^ (1 <<< 6)) <<< 7 by decide,
    bpoly_shiftLeft, bpoly_xor, bpoly_xor, bpoly_xor, bpoly_one, bpoly_one_shiftLeft,
    bpoly_one_shiftLeft, bpoly_one_shiftLeft, hexp]

/-- First minor gcd `γ₁(H) = X^2 + 1` of the `3 × 4` polynomial matrix `secIIH`. -/
theorem secII_gammaMinor_one : gammaMinor secIIH 1 = X ^ 2 + 1 := by
  rw [← bpoly_five]
  refine eq_of_dvd_of_dvd_zmod2 ?_ ?_
  · have h00 : minorDet secIIH ({0} : Finset (Fin 3)) ({0} : Finset (Fin 4))
        (Finset.card_singleton 0) (Finset.card_singleton 0) = bpoly 5 := by
      rw [minorDet_singleton, secIIH_bpoly]
    rw [← h00]
    exact gammaMinor_dvd_minorDet secIIH _ _
  · refine dvd_gammaMinor secIIH fun I K hI hK ↦ ?_
    obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hI
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hK
    rw [minorDet_singleton]
    fin_cases r <;> fin_cases c
    · simp only [secIIH_bpoly]; exact bpoly_dvd_of_bmul_eq (q := 1) (by decide)
    · simp only [secIIH_bpoly]; exact bpoly_dvd_of_bmul_eq (q := 5) (by decide)
    · simp only [secIIH_bpoly]; exact bpoly_dvd_of_bmul_eq (q := 21) (by decide)
    · simp only [secIIH_bpoly]; exact bpoly_dvd_of_bmul_eq (q := 85) (by decide)
    · simp only [secIIH_bpoly]; exact bpoly_dvd_of_bmul_eq (q := 1360) (by decide)
    · simp only [secIIH_bpoly]; exact bpoly_dvd_of_bmul_eq (q := 1048576) (by decide)
    · simp only [secIIH_bpoly]; exact bpoly_dvd_of_bmul_eq (q := 1465657589760) (by decide)
    · simp only [secIIH_bpoly]; exact bpoly_dvd_of_bmul_eq (q := 366503870464) (by decide)
    · simp only [secIIH_bpoly]; exact bpoly_dvd_of_bmul_eq (q := 5) (by decide)
    · simp only [secIIH_bpoly]; exact bpoly_dvd_of_bmul_eq (q := 352321536) (by decide)
    · simp only [secIIH_bpoly]; exact bpoly_dvd_of_bmul_eq (q := 4096) (by decide)
    · simp only [secIIH_bpoly]; exact bpoly_dvd_of_bmul_eq (q := 2728) (by decide)

private lemma secII_minor2_eq (r₁ r₂ : Fin 3) (hr : r₁ < r₂) (c₁ c₂ : Fin 4) (hc : c₁ < c₂) :
    minorDet secIIH ({r₁, r₂} : Finset (Fin 3)) ({c₁, c₂} : Finset (Fin 4))
      (Finset.card_pair (ne_of_lt hr)) (Finset.card_pair (ne_of_lt hc)) =
      secIIH r₁ c₁ * secIIH r₂ c₂ + secIIH r₁ c₂ * secIIH r₂ c₁ := by
  obtain ⟨hr0, hr1⟩ := orderEmb_pair_eq hr (Finset.card_pair (ne_of_lt hr))
  obtain ⟨hc0, hc1⟩ := orderEmb_pair_eq hc (Finset.card_pair (ne_of_lt hc))
  have hmat : secIIH.submatrix
      (({r₁, r₂} : Finset (Fin 3)).orderEmbOfFin (Finset.card_pair (ne_of_lt hr)))
      (({c₁, c₂} : Finset (Fin 4)).orderEmbOfFin (Finset.card_pair (ne_of_lt hc))) =
      !![secIIH r₁ c₁, secIIH r₁ c₂; secIIH r₂ c₁, secIIH r₂ c₂] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hr0, hr1, hc0, hc1]
  change (secIIH.submatrix _ _).det = _
  rw [hmat, det2_zmod2]

/-- Second minor gcd `γ₂(H) = (X^2 + 1)^2` of the `3 × 4` polynomial matrix `secIIH`. -/
theorem secII_gammaMinor_two : gammaMinor secIIH 2 = (X ^ 2 + 1) ^ 2 := by
  rw [← bpoly_seventeen]
  have hr01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hr02 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have hc01 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  have hc02 : ({0, 2} : Finset (Fin 4)).card = 2 := by decide
  have hc03 : ({0, 3} : Finset (Fin 4)).card = 2 := by decide
  have hd01_01 : minorDet secIIH ({0, 1} : Finset (Fin 3)) ({0, 1} : Finset (Fin 4))
      hr01 hc01 = bpoly (bmul 5 5242880 ^^^ bmul 17 4112) := by
    rw [secII_minor2_eq 0 1 (by decide) 0 1 (by decide)]
    simp only [secIIH_bpoly, bpoly_mul, bpoly_xor]
  have hd01_02 : minorDet secIIH ({0, 1} : Finset (Fin 3)) ({0, 2} : Finset (Fin 4))
      hr01 hc02 = bpoly (bmul 5 4399120252928 ^^^ bmul 65 4112) := by
    rw [secII_minor2_eq 0 1 (by decide) 0 2 (by decide)]
    simp only [secIIH_bpoly, bpoly_mul, bpoly_xor]
  have hd01_03 : minorDet secIIH ({0, 1} : Finset (Fin 3)) ({0, 3} : Finset (Fin 4))
      hr01 hc03 = bpoly (bmul 5 1099511644160 ^^^ bmul 257 4112) := by
    rw [secII_minor2_eq 0 1 (by decide) 0 3 (by decide)]
    simp only [secIIH_bpoly, bpoly_mul, bpoly_xor]
  have hd02_01 : minorDet secIIH ({0, 2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 4))
      hr02 hc01 = bpoly (bmul 5 1090519040 ^^^ bmul 17 17) := by
    rw [secII_minor2_eq 0 2 (by decide) 0 1 (by decide)]
    simp only [secIIH_bpoly, bpoly_mul, bpoly_xor]
  refine eq_of_dvd_of_dvd_zmod2 ?_ ?_
  · have h0 := gammaMinor_dvd_minorDet secIIH
      (I := ({0, 1} : Finset (Fin 3))) (K := ({0, 1} : Finset (Fin 4))) hr01 hc01
    have h1 := gammaMinor_dvd_minorDet secIIH
      (I := ({0, 1} : Finset (Fin 3))) (K := ({0, 2} : Finset (Fin 4))) hr01 hc02
    have h2 := gammaMinor_dvd_minorDet secIIH
      (I := ({0, 1} : Finset (Fin 3))) (K := ({0, 3} : Finset (Fin 4))) hr01 hc03
    have h6 := gammaMinor_dvd_minorDet secIIH
      (I := ({0, 2} : Finset (Fin 3))) (K := ({0, 1} : Finset (Fin 4))) hr02 hc01
    rw [hd01_01] at h0; rw [hd01_02] at h1; rw [hd01_03] at h2; rw [hd02_01] at h6
    have hbez : bpoly (bmul 5 5242880 ^^^ bmul 17 4112) * bpoly 78959517198074319027373120 +
        bpoly (bmul 5 4399120252928 ^^^ bmul 65 4112) * bpoly 93746953212550792532 +
        bpoly (bmul 5 1099511644160 ^^^ bmul 257 4112) * bpoly 68157445 +
        bpoly (bmul 5 1090519040 ^^^ bmul 17 17) * bpoly 1 = bpoly 17 := by
      have hm0 : bmul 5 5242880 ^^^ bmul 17 4112 = 17895696 := by decide
      have hm1 : bmul 5 4399120252928 ^^^ bmul 65 4112 = 21995601531920 := by decide
      have hm2 : bmul 5 1099511644160 ^^^ bmul 257 4112 = 5497559269392 := by decide
      have hm6 : bmul 5 1090519040 ^^^ bmul 17 17 = 5452595457 := by decide
      rw [hm0, hm1, hm2, hm6, ← bpoly_mul, ← bpoly_mul, ← bpoly_mul, ← bpoly_mul,
        ← bpoly_xor, ← bpoly_xor, ← bpoly_xor]
      congr 1
    rw [← hbez]
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left h0 _) (dvd_mul_of_dvd_left h1 _))
      (dvd_mul_of_dvd_left h2 _)) (dvd_mul_of_dvd_left h6 _)
  · refine dvd_gammaMinor secIIH fun I K hI hK ↦ ?_
    suffices hord : ∀ (r₁ r₂ : Fin 3) (hr : r₁ < r₂) (c₁ c₂ : Fin 4) (hc : c₁ < c₂),
        bpoly 17 ∣ minorDet secIIH ({r₁, r₂} : Finset (Fin 3)) ({c₁, c₂} : Finset (Fin 4))
          (Finset.card_pair (ne_of_lt hr)) (Finset.card_pair (ne_of_lt hc)) by
      have hswapR : ∀ (r₁ r₂ : Fin 3) (hr : r₁ ≠ r₂) (S : Finset (Fin 4)) (hS : S.card = 2),
          minorDet secIIH ({r₁, r₂} : Finset (Fin 3)) S (Finset.card_pair hr) hS =
          minorDet secIIH ({r₂, r₁} : Finset (Fin 3)) S (Finset.card_pair hr.symm) hS := by
        intro r₁ r₂ _ _ _; simp only [Finset.pair_comm r₁ r₂]
      have hswapC : ∀ (R : Finset (Fin 3)) (hR : R.card = 2) (c₁ c₂ : Fin 4) (hc : c₁ ≠ c₂),
          minorDet secIIH R ({c₁, c₂} : Finset (Fin 4)) hR (Finset.card_pair hc) =
          minorDet secIIH R ({c₂, c₁} : Finset (Fin 4)) hR (Finset.card_pair hc.symm) := by
        intro _ _ c₁ c₂ _; simp only [Finset.pair_comm c₁ c₂]
      obtain ⟨r₁, r₂, hrne, rfl⟩ := Finset.card_eq_two.mp hI
      obtain ⟨c₁, c₂, hcne, rfl⟩ := Finset.card_eq_two.mp hK
      rcases lt_trichotomy r₁ r₂ with hr | rfl | hr <;>
        rcases lt_trichotomy c₁ c₂ with hc | rfl | hc
      · exact hord r₁ r₂ hr c₁ c₂ hc
      · exact absurd rfl hcne
      · rw [hswapC _ hI c₁ c₂ hcne]; exact hord r₁ r₂ hr c₂ c₁ hc
      · exact absurd rfl hrne
      · exact absurd rfl hrne
      · exact absurd rfl hrne
      · rw [hswapR r₁ r₂ hrne _ hK]; exact hord r₂ r₁ hr c₁ c₂ hc
      · exact absurd rfl hcne
      · rw [hswapR r₁ r₂ hrne _ hK, hswapC _ _ c₁ c₂ hcne]; exact hord r₂ r₁ hr c₂ c₁ hc
    intro r₁ r₂ hr c₁ c₂ hc
    rw [secII_minor2_eq r₁ r₂ hr c₁ c₂ hc]
    fin_cases r₁ <;> fin_cases r₂ <;> try exact absurd hr (by decide)
    all_goals (fin_cases c₁ <;> fin_cases c₂ <;> try exact absurd hc (by decide))
    all_goals
      simp only [secIIH_bpoly, ← bpoly_mul, ← bpoly_xor]
      first
      | exact bpoly_dvd_of_bmul_eq (q := 1052688) (by decide)
      | exact bpoly_dvd_of_bmul_eq (q := 1465657607440) (by decide)
      | exact bpoly_dvd_of_bmul_eq (q := 366503809296) (by decide)
      | exact bpoly_dvd_of_bmul_eq (q := 4399142273024) (by decide)
      | exact bpoly_dvd_of_bmul_eq (q := 1099600773120) (by decide)
      | exact bpoly_dvd_of_bmul_eq (q := 70716994371584) (by decide)
      | exact bpoly_dvd_of_bmul_eq (q := 352321553) (by decide)
      | exact bpoly_dvd_of_bmul_eq (q := 4161) (by decide)
      | exact bpoly_dvd_of_bmul_eq (q := 2985) (by decide)
      | exact bpoly_dvd_of_bmul_eq (q := 4580200448) (by decide)
      | exact bpoly_dvd_of_bmul_eq (q := 18538831880) (by decide)
      | exact bpoly_dvd_of_bmul_eq (q := 383624) (by decide)
      | exact bpoly_dvd_of_bmul_eq (q := 296626421760) (by decide)
      | exact bpoly_dvd_of_bmul_eq (q := 4399125823488) (by decide)
      | exact bpoly_dvd_of_bmul_eq (q := 1099513874560) (by decide)
      | exact bpoly_dvd_of_bmul_eq (q := 319665501555052773376) (by decide)
      | exact bpoly_dvd_of_bmul_eq (q := 79935889797797642240) (by decide)
      | exact bpoly_dvd_of_bmul_eq (q := 3904878300626944) (by decide)

private lemma orderEmb_triple_fin4 {c₁ c₂ c₃ : Fin 4} (hc12 : c₁ < c₂) (hc23 : c₂ < c₃)
    (hK : ({c₁, c₂, c₃} : Finset (Fin 4)).card = 3) :
    ({c₁, c₂, c₃} : Finset (Fin 4)).orderEmbOfFin hK 0 = c₁ ∧
      ({c₁, c₂, c₃} : Finset (Fin 4)).orderEmbOfFin hK 1 = c₂ ∧
      ({c₁, c₂, c₃} : Finset (Fin 4)).orderEmbOfFin hK 2 = c₃ := by
  have hm0 := Finset.orderEmbOfFin_mem ({c₁, c₂, c₃} : Finset (Fin 4)) hK 0
  have hm1 := Finset.orderEmbOfFin_mem ({c₁, c₂, c₃} : Finset (Fin 4)) hK 1
  have hm2 := Finset.orderEmbOfFin_mem ({c₁, c₂, c₃} : Finset (Fin 4)) hK 2
  have h01 := (({c₁, c₂, c₃} : Finset (Fin 4)).orderEmbOfFin hK).strictMono
    (by decide : (0 : Fin 3) < 1)
  have h12 := (({c₁, c₂, c₃} : Finset (Fin 4)).orderEmbOfFin hK).strictMono
    (by decide : (1 : Fin 3) < 2)
  set e := ({c₁, c₂, c₃} : Finset (Fin 4)).orderEmbOfFin hK
  have hm0 : e 0 ∈ ({c₁, c₂, c₃} : Finset (Fin 4)) := Finset.orderEmbOfFin_mem _ hK 0
  have hm1 : e 1 ∈ ({c₁, c₂, c₃} : Finset (Fin 4)) := Finset.orderEmbOfFin_mem _ hK 1
  have hm2 : e 2 ∈ ({c₁, c₂, c₃} : Finset (Fin 4)) := Finset.orderEmbOfFin_mem _ hK 2
  have h01 : (e 0).1 < (e 1).1 := e.strictMono (by decide : (0 : Fin 3) < 1)
  have h12 : (e 1).1 < (e 2).1 := e.strictMono (by decide : (1 : Fin 3) < 2)
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm0 hm1 hm2
  have hc12' : c₁.1 < c₂.1 := hc12
  have hc23' : c₂.1 < c₃.1 := hc23
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;> omega

private lemma orderEmb_univ_fin3 (x : Fin 3) :
    (Finset.univ : Finset (Fin 3)).orderEmbOfFin (by simp) x = x := by
  have hcard : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
  set e := (Finset.univ : Finset (Fin 3)).orderEmbOfFin hcard
  have h01 : (e 0).1 < (e 1).1 := e.strictMono (by decide : (0 : Fin 3) < 1)
  have h12 : (e 1).1 < (e 2).1 := e.strictMono (by decide : (1 : Fin 3) < 2)
  have hb0 : (e 0).1 < 3 := (e 0).2
  have hb1 : (e 1).1 < 3 := (e 1).2
  have hb2 : (e 2).1 < 3 := (e 2).2
  have he0 : e 0 = 0 := Fin.ext (by omega)
  have he1 : e 1 = 1 := Fin.ext (by omega)
  have he2 : e 2 = 2 := Fin.ext (by omega)
  fin_cases x <;> assumption

private lemma secII_det3_eq (c₁ c₂ c₃ : Fin 4) (hc12 : c₁ < c₂) (hc23 : c₂ < c₃)
    (hK : ({c₁, c₂, c₃} : Finset (Fin 4)).card = 3) :
    minorDet secIIH Finset.univ ({c₁, c₂, c₃} : Finset (Fin 4)) (by simp) hK =
      secIIH 0 c₁ * (secIIH 1 c₂ * secIIH 2 c₃ + secIIH 1 c₃ * secIIH 2 c₂) +
      secIIH 0 c₂ * (secIIH 1 c₁ * secIIH 2 c₃ + secIIH 1 c₃ * secIIH 2 c₁) +
      secIIH 0 c₃ * (secIIH 1 c₁ * secIIH 2 c₂ + secIIH 1 c₂ * secIIH 2 c₁) := by
  obtain ⟨he0, he1, he2⟩ := orderEmb_triple_fin4 hc12 hc23 hK
  change (secIIH.submatrix _ _).det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_three]
  simp only [Matrix.submatrix_apply, orderEmb_univ_fin3, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one, one_mul, CharTwo.neg_eq, Matrix.det_fin_two, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, sub_eq_add_neg]
  have hs0 : (Fin.succAbove (0 : Fin 3) 0, Fin.succAbove (0 : Fin 3) 1) = (1, 2) := rfl
  have hs1 : (Fin.succAbove (1 : Fin 3) 0, Fin.succAbove (1 : Fin 3) 1) = (0, 2) := rfl
  have hs2 : (Fin.succAbove (2 : Fin 3) 0, Fin.succAbove (2 : Fin 3) 1) = (0, 1) := rfl
  simp only [Prod.mk.injEq] at hs0 hs1 hs2
  rw [hs0.1, hs0.2, hs1.1, hs1.2, hs2.1, hs2.2, he0, he1, he2]
  ring

/-- Third minor gcd `γ₃(H) = X^7 (X^2 + 1)^3` in `(ZMod 2)[X]` of the `3 × 4` polynomial matrix
`secIIH` (in `R_N`, `X^7` is a unit, so `d_3` and `gcd(γ₃, X^N + 1)` match `(X^2 + 1)^3`). -/
theorem secII_gammaMinor_three : gammaMinor secIIH 3 = X ^ 7 * (X ^ 2 + 1) ^ 3 := by
  rw [← bpoly_10880]
  have hcard123 : ({1, 2, 3} : Finset (Fin 4)).card = 3 := by decide
  have hcard023 : ({0, 2, 3} : Finset (Fin 4)).card = 3 := by decide
  have hd123 : minorDet secIIH Finset.univ ({1, 2, 3} : Finset (Fin 4)) (by simp) hcard123 =
      bpoly (bmul 17 (bmul 4399120252928 8200 ^^^ bmul 1099511644160 20480) ^^^
        bmul 65 (bmul 5242880 8200 ^^^ bmul 1099511644160 1090519040) ^^^
        bmul 257 (bmul 5242880 20480 ^^^ bmul 4399120252928 1090519040)) := by
    rw [secII_det3_eq 1 2 3 (by decide) (by decide) hcard123]
    simp only [secIIH_bpoly, bpoly_mul, bpoly_xor]
  have hd023 : minorDet secIIH Finset.univ ({0, 2, 3} : Finset (Fin 4)) (by simp) hcard023 =
      bpoly (bmul 5 (bmul 4399120252928 8200 ^^^ bmul 1099511644160 20480) ^^^
        bmul 65 (bmul 4112 8200 ^^^ bmul 1099511644160 17) ^^^
        bmul 257 (bmul 4112 20480 ^^^ bmul 4399120252928 17)) := by
    rw [secII_det3_eq 0 2 3 (by decide) (by decide) hcard023]
    simp only [secIIH_bpoly, bpoly_mul, bpoly_xor]
  refine eq_of_dvd_of_dvd_zmod2 ?_ ?_
  · have h0 := gammaMinor_dvd_minorDet secIIH
      (I := (Finset.univ : Finset (Fin 3))) (K := ({1, 2, 3} : Finset (Fin 4)))
      (by simp) hcard123
    have h1 := gammaMinor_dvd_minorDet secIIH
      (I := (Finset.univ : Finset (Fin 3))) (K := ({0, 2, 3} : Finset (Fin 4)))
      (by simp) hcard023
    rw [hd123] at h0; rw [hd023] at h1
    have hbez : bpoly 7123555729773 *
          bpoly (bmul 17 (bmul 4399120252928 8200 ^^^ bmul 1099511644160 20480) ^^^
            bmul 65 (bmul 5242880 8200 ^^^ bmul 1099511644160 1090519040) ^^^
            bmul 257 (bmul 5242880 20480 ^^^ bmul 4399120252928 1090519040)) +
        bpoly 49942779300230030485 *
          bpoly (bmul 5 (bmul 4399120252928 8200 ^^^ bmul 1099511644160 20480) ^^^
            bmul 65 (bmul 4112 8200 ^^^ bmul 1099511644160 17) ^^^
            bmul 257 (bmul 4112 20480 ^^^ bmul 4399120252928 17)) = bpoly 10880 := by
      rw [← bpoly_mul, ← bpoly_mul, ← bpoly_xor]; congr 1
    rw [← hbez]
    exact dvd_add (dvd_mul_of_dvd_right h0 _) (dvd_mul_of_dvd_right h1 _)
  · refine dvd_gammaMinor secIIH fun I K hI hK ↦ ?_
    have hI_eq : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hI)
    subst hI_eq
    have hK_cases : K = {1, 2, 3} ∨ K = {0, 2, 3} ∨ K = {0, 1, 3} ∨ K = {0, 1, 2} := by
      have hsub : K ∈ (Finset.univ : Finset (Fin 4)).powersetCard 3 :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ K, hK⟩
      fin_cases K <;> simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hsub <;>
        first | exact absurd hsub (by decide) | decide
    rcases hK_cases with rfl | rfl | rfl | rfl
    · rw [hd123]; exact bpoly_dvd_of_bmul_eq (q := 194269630636238635008) (by decide)
    · rw [hd023]; exact bpoly_dvd_of_bmul_eq (q := 27748778065349) (by decide)
    · rw [secII_det3_eq 0 1 3 (by decide) (by decide) hK]
      simp only [secIIH_bpoly, ← bpoly_mul, ← bpoly_xor]
      exact bpoly_dvd_of_bmul_eq (q := 624499008191362773) (by decide)
    · rw [secII_det3_eq 0 1 2 (by decide) (by decide) hK]
      simp only [secIIH_bpoly, ← bpoly_mul, ← bpoly_xor]
      exact bpoly_dvd_of_bmul_eq (q := 2497386876896944640) (by decide)

private lemma gcd_X_sq_add_one_polyModulus (N : ℕ) [NeZero N] :
    EuclideanDomain.gcd ((X : (ZMod 2)[X]) ^ 2 + 1) (polyModulus N) =
      if Even N then X ^ 2 + 1 else X + 1 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  have hsq : ((X : (ZMod 2)[X]) + 1) ^ 2 = X ^ 2 + 1 := by
    calc ((X : (ZMod 2)[X]) + 1) ^ 2 = X ^ 2 + 1 + 2 * X := by ring
      _ = X ^ 2 + 1 := by rw [h2, zero_mul, add_zero]
  have hdvd_even : ∀ k : ℕ, (X : (ZMod 2)[X]) ^ 2 + 1 ∣ polyModulus (2 * k) := by
    intro k
    induction k with
    | zero =>
      rw [mul_zero, polyModulus_def, pow_zero, CharTwo.add_self_eq_zero]; exact dvd_zero _
    | succ k ih =>
      have heq : polyModulus (2 * (k + 1)) =
          X ^ (2 * k) * (X ^ 2 + 1) + polyModulus (2 * k) := by
        calc polyModulus (2 * (k + 1))
            = polyModulus (2 * (k + 1)) + 2 * X ^ (2 * k) := by rw [h2, zero_mul, add_zero]
          _ = X ^ (2 * k) * (X ^ 2 + 1) + polyModulus (2 * k) := by
              rw [polyModulus_def, polyModulus_def]; ring
      rw [heq]
      exact dvd_add (dvd_mul_left _ _) ih
  by_cases hN : Even N
  · simp only [hN, ↓reduceIte]
    obtain ⟨k, hk⟩ := hN
    have hdvd : (X : (ZMod 2)[X]) ^ 2 + 1 ∣ polyModulus N := by
      rw [hk, ← two_mul]; exact hdvd_even k
    exact eq_of_dvd_of_dvd_zmod2 (EuclideanDomain.gcd_dvd_left _ _)
      (EuclideanDomain.dvd_gcd dvd_rfl hdvd)
  · simp only [hN, ↓reduceIte]
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hN
    have hsplit : polyModulus (2 * k + 1) = X * polyModulus (2 * k) + (X + 1) := by
      calc polyModulus (2 * k + 1)
          = polyModulus (2 * k + 1) + 2 * X := by rw [h2, zero_mul, add_zero]
        _ = X * polyModulus (2 * k) + (X + 1) := by rw [polyModulus_def, polyModulus_def]; ring
    have hX1_dvd_sq : (X : (ZMod 2)[X]) + 1 ∣ X ^ 2 + 1 := by
      rw [← hsq]; exact dvd_pow_self _ (by decide)
    have hX1_dvd : (X : (ZMod 2)[X]) + 1 ∣ polyModulus (2 * k + 1) := by
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_trans hX1_dvd_sq (hdvd_even k)) _) dvd_rfl
    refine eq_of_dvd_of_dvd_zmod2 ?_ (EuclideanDomain.dvd_gcd hX1_dvd_sq hX1_dvd)
    set G := EuclideanDomain.gcd ((X : (ZMod 2)[X]) ^ 2 + 1) (polyModulus (2 * k + 1))
    have hGX : G ∣ X * polyModulus (2 * k) :=
      dvd_mul_of_dvd_right (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (hdvd_even k)) _
    have hGsum : G ∣ polyModulus (2 * k + 1) + X * polyModulus (2 * k) :=
      dvd_add (EuclideanDomain.gcd_dvd_right _ _) hGX
    have hdiff : polyModulus (2 * k + 1) + X * polyModulus (2 * k) = X + 1 := by
      calc polyModulus (2 * k + 1) + X * polyModulus (2 * k)
          = X + 1 + 2 * (X * polyModulus (2 * k)) := by rw [hsplit]; ring
        _ = X + 1 := by rw [h2, zero_mul, add_zero]
    rwa [hdiff] at hGsum

/-- Invariant factors `d_i(x) = gcd(γ_i / γ_{i-1}, X^N + 1)` (`1 ≤ i ≤ 3`) of the `3 × 4`
polynomial matrix `secIIH`: `X^2 + 1` when `N` is even and `X + 1` when `N` is
odd. -/
theorem secII_invariantFactor (N : ℕ) [NeZero N] {i : ℕ} (hi : i ∈ ({1, 2, 3} : Finset ℕ)) :
    invariantFactor N secIIH i = if Even N then X ^ 2 + 1 else X + 1 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  have hne : ((X : (ZMod 2)[X]) ^ 2 + 1) ≠ 0 := by
    intro h0; have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) h0; simp at hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · rw [invariantFactor_def, Nat.sub_self, gammaMinor_zero, secII_gammaMinor_one,
      EuclideanDomain.div_one, gcd_X_sq_add_one_polyModulus]
  · rw [invariantFactor_def, show 2 - 1 = 1 by decide, secII_gammaMinor_one,
      secII_gammaMinor_two, sq, mul_div_cancel_left₀ _ hne,
      gcd_X_sq_add_one_polyModulus]
  · rw [invariantFactor_def, show 3 - 1 = 2 by decide, secII_gammaMinor_two,
      secII_gammaMinor_three, show (X : (ZMod 2)[X]) ^ 7 * (X ^ 2 + 1) ^ 3 =
        (X ^ 2 + 1) ^ 2 * (X ^ 7 * (X ^ 2 + 1)) by ring,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hne)]
    have hcopX : IsCoprime ((X : (ZMod 2)[X]) ^ 7) (polyModulus N) := by
      cases N with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ m =>
        have h1 : (X : (ZMod 2)[X]) ^ m * X + 1 * polyModulus (m + 1) = 1 := by
          calc (X : (ZMod 2)[X]) ^ m * X + 1 * polyModulus (m + 1)
              = 1 + 2 * X ^ (m + 1) := by rw [polyModulus_def]; ring
            _ = 1 := by rw [h2, zero_mul, add_zero]
        exact IsCoprime.pow_left ⟨X ^ m, 1, h1⟩
    have hgcd_eq : EuclideanDomain.gcd ((X : (ZMod 2)[X]) ^ 7 * (X ^ 2 + 1)) (polyModulus N) =
        EuclideanDomain.gcd (X ^ 2 + 1) (polyModulus N) := by
      refine eq_of_dvd_of_dvd_zmod2 ?_ ?_
      · obtain ⟨u, v, huv⟩ := hcopX
        have hcopG : IsCoprime
            (EuclideanDomain.gcd ((X : (ZMod 2)[X]) ^ 7 * (X ^ 2 + 1)) (polyModulus N))
            ((X : (ZMod 2)[X]) ^ 7) := by
          obtain ⟨r, hr⟩ := EuclideanDomain.gcd_dvd_right
            ((X : (ZMod 2)[X]) ^ 7 * (X ^ 2 + 1)) (polyModulus N)
          refine ⟨v * r, u, ?_⟩
          calc v * r * EuclideanDomain.gcd ((X : (ZMod 2)[X]) ^ 7 * (X ^ 2 + 1)) (polyModulus N) +
                u * (X : (ZMod 2)[X]) ^ 7
              = u * (X : (ZMod 2)[X]) ^ 7 +
                  v * (EuclideanDomain.gcd ((X : (ZMod 2)[X]) ^ 7 * (X ^ 2 + 1))
                    (polyModulus N) * r) := by ring
            _ = u * (X : (ZMod 2)[X]) ^ 7 + v * polyModulus N := by rw [← hr]
            _ = 1 := huv
        exact EuclideanDomain.dvd_gcd
          (hcopG.dvd_of_dvd_mul_left (EuclideanDomain.gcd_dvd_left _ _))
          (EuclideanDomain.gcd_dvd_right _ _)
      · exact EuclideanDomain.dvd_gcd
          (dvd_mul_of_dvd_right
            (EuclideanDomain.gcd_dvd_left ((X : (ZMod 2)[X]) ^ 2 + 1) (polyModulus N)) _)
          (EuclideanDomain.gcd_dvd_right _ _)
    rw [hgcd_eq, gcd_X_sq_add_one_polyModulus]

/-- The `3 × 4` parity-check matrix `H_X` at `N = 44`. -/
noncomputable def secIIHX44 : Matrix (Fin 3) (Fin 4) (PolyQuotRing 44) :=
  secIIH.map (polyQuotMk 44)

/-- The `1 × 4` minor parity-check matrix `H_Z` at `N = 44` (`S = {0, 1, 2}`). -/
noncomputable def secIIHZ44 :
    Matrix {i : Fin 4 // i ∉ ({0, 1, 2} : Finset (Fin 4))} (Fin 4) (PolyQuotRing 44) :=
  minorsCheckMatrix secIIHX44 {0, 1, 2} (by decide)

/-- At `N = 44`, `gcd(γ₃(H), X^44 + 1) = (X^2 + 1)^2` of degree `4`. -/
theorem secII_gcd_gamma3_44 :
    EuclideanDomain.gcd (gammaMinor secIIH 3) (polyModulus 44) = (X ^ 2 + 1) ^ 2 ∧
      (EuclideanDomain.gcd (gammaMinor secIIH 3) (polyModulus 44)).natDegree = 4 := by
  have hgcd : EuclideanDomain.gcd (gammaMinor secIIH 3) (polyModulus 44) = (X ^ 2 + 1) ^ 2 := by
    rw [secII_gammaMinor_three, ← bpoly_10880, ← bpoly_polyModulus 44, ← bpoly_seventeen]
    exact gcd2_eq_bpoly (qa := 640) (qb := 1172812402961) (ua := 730312870410) (ub := 273)
      (by decide) (by decide) (by decide)
  refine ⟨hgcd, ?_⟩
  rw [hgcd, ← bpoly_seventeen, natDegree_bpoly (by decide)]
  decide

/-- At `N = 44`, the `3 × 4` polynomial minor construction has length `4 * 44 = 176` and dimension
`cssDimension 44 secIIHX44 secIIHZ44 = 10` (`[[176, 10, 8]]`). -/
theorem secII_cssDimension_44 : cssDimension 44 secIIHX44 secIIHZ44 = 10 := by
  dsimp only [secIIHZ44]
  rw [minorsCode_dimension_eq_of_succ secIIHX44 {0, 1, 2} (by decide) secIIH rfl,
    secII_gcd_gamma3_44.2]
  have hdeg2 : ((X : (ZMod 2)[X]) ^ 2 + 1).natDegree = 2 := by
    rw [← bpoly_five, natDegree_bpoly (by decide)]; decide
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    secII_invariantFactor 44 (by decide), secII_invariantFactor 44 (by decide),
    secII_invariantFactor 44 (by decide)]
  simp only [(by decide : Even 44), ↓reduceIte, hdeg2]
  decide

/-- Submatrix `H'_X` consisting of the first two rows of `secIIHX44` (line 229). -/
noncomputable def secIIHX44Sub : Matrix (Fin 2) (Fin 4) (PolyQuotRing 44) :=
  secIIHX44.submatrix Fin.castSucc id

/-- Restricting `secIIHX44` to its first two rows enlarges the quantum code at `N = 44` to
dimension `cssDimension 44 secIIHX44Sub secIIHZ44 = 52` (`[[176, 52, 8]]`). -/
theorem secII_cssDimension_44_sub : cssDimension 44 secIIHX44Sub secIIHZ44 = 52 := by
  let M_sub : Matrix (Fin 2) (Fin 4) (ZMod 2)[X] := secIIH.submatrix Fin.castSucc id
  have hmap : M_sub.map (polyQuotMk 44) = secIIHX44Sub := by ext r c; rfl
  have hgam1 : gammaMinor M_sub 1 = bpoly 5 := by
    refine eq_of_dvd_of_dvd_zmod2 ?_ ?_
    · have h00 : minorDet M_sub ({0} : Finset (Fin 2)) ({0} : Finset (Fin 4))
          (Finset.card_singleton 0) (Finset.card_singleton 0) = bpoly 5 := by
        rw [minorDet_singleton]; exact secIIH_bpoly 0 0
      rw [← h00]; exact gammaMinor_dvd_minorDet M_sub _ _
    · refine dvd_gammaMinor M_sub fun I K hI hK ↦ ?_
      obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hI
      obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hK
      rw [minorDet_singleton]
      dsimp only [M_sub, Matrix.submatrix_apply, id_eq]
      fin_cases r <;> fin_cases c
      · simp only [secIIH_bpoly]; exact bpoly_dvd_of_bmul_eq (q := 1) (by decide)
      · simp only [secIIH_bpoly]; exact bpoly_dvd_of_bmul_eq (q := 5) (by decide)
      · simp only [secIIH_bpoly]; exact bpoly_dvd_of_bmul_eq (q := 21) (by decide)
      · simp only [secIIH_bpoly]; exact bpoly_dvd_of_bmul_eq (q := 85) (by decide)
      · simp only [secIIH_bpoly]; exact bpoly_dvd_of_bmul_eq (q := 1360) (by decide)
      · simp only [secIIH_bpoly]; exact bpoly_dvd_of_bmul_eq (q := 1048576) (by decide)
      · simp only [secIIH_bpoly]; exact bpoly_dvd_of_bmul_eq (q := 1465657589760) (by decide)
      · simp only [secIIH_bpoly]; exact bpoly_dvd_of_bmul_eq (q := 366503870464) (by decide)
  have hgam2 : gammaMinor M_sub 2 = bpoly 272 := by
    have hminor_eq : ∀ (c₁ c₂ : Fin 4) (hc : c₁ < c₂),
        minorDet M_sub Finset.univ ({c₁, c₂} : Finset (Fin 4)) (by simp)
          (Finset.card_pair (ne_of_lt hc)) =
          secIIH 0 c₁ * secIIH 1 c₂ + secIIH 0 c₂ * secIIH 1 c₁ := by
      intro c₁ c₂ hc
      obtain ⟨hc0, hc1⟩ := orderEmb_pair_eq hc (Finset.card_pair (ne_of_lt hc))
      have hcard2 : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
      set er := (Finset.univ : Finset (Fin 2)).orderEmbOfFin hcard2
      have hlt : (er 0).1 < (er 1).1 := er.strictMono (by decide : (0 : Fin 2) < 1)
      have hb0 : (er 0).1 < 2 := (er 0).2
      have hb1 : (er 1).1 < 2 := (er 1).2
      have hr0 : er 0 = 0 := Fin.ext (by omega)
      have hr1 : er 1 = 1 := Fin.ext (by omega)
      have hmat : M_sub.submatrix er
          (({c₁, c₂} : Finset (Fin 4)).orderEmbOfFin (Finset.card_pair (ne_of_lt hc))) =
          !![secIIH 0 c₁, secIIH 0 c₂; secIIH 1 c₁, secIIH 1 c₂] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M_sub, hr0, hr1, hc0, hc1]
      change (M_sub.submatrix _ _).det = _
      rw [hmat, det2_zmod2]
    refine eq_of_dvd_of_dvd_zmod2 ?_ ?_
    · have hcard01 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
      have hcard02 : ({0, 2} : Finset (Fin 4)).card = 2 := by decide
      have hcard03 : ({0, 3} : Finset (Fin 4)).card = 2 := by decide
      have h0 := gammaMinor_dvd_minorDet M_sub
        (I := (Finset.univ : Finset (Fin 2))) (K := ({0, 1} : Finset (Fin 4)))
        (by simp) hcard01
      have h1 := gammaMinor_dvd_minorDet M_sub
        (I := (Finset.univ : Finset (Fin 2))) (K := ({0, 2} : Finset (Fin 4)))
        (by simp) hcard02
      have h2 := gammaMinor_dvd_minorDet M_sub
        (I := (Finset.univ : Finset (Fin 2))) (K := ({0, 3} : Finset (Fin 4)))
        (by simp) hcard03
      rw [hminor_eq 0 1 (by decide)] at h0; rw [hminor_eq 0 2 (by decide)] at h1
      rw [hminor_eq 0 3 (by decide)] at h2
      simp only [secIIH_bpoly, ← bpoly_mul, ← bpoly_xor] at h0 h1 h2
      have hbez : bpoly 5784121746958648384 * bpoly (bmul 5 5242880 ^^^ bmul 17 4112) +
          bpoly 4678377096532 * bpoly (bmul 5 4399120252928 ^^^ bmul 65 4112) +
          bpoly 5 * bpoly (bmul 5 1099511644160 ^^^ bmul 257 4112) = bpoly 272 := by
        rw [← bpoly_mul, ← bpoly_mul, ← bpoly_mul, ← bpoly_xor, ← bpoly_xor]; congr 1
      rw [← hbez]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right h0 _) (dvd_mul_of_dvd_right h1 _))
        (dvd_mul_of_dvd_right h2 _)
    · refine dvd_gammaMinor M_sub fun I K hI hK ↦ ?_
      have hI_eq : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hI)
      subst hI_eq
      suffices hord : ∀ (c₁ c₂ : Fin 4) (hc : c₁ < c₂),
          bpoly 272 ∣ minorDet M_sub Finset.univ ({c₁, c₂} : Finset (Fin 4)) hI
            (Finset.card_pair (ne_of_lt hc)) by
        have hswap : ∀ (c₁ c₂ : Fin 4) (hc : c₁ ≠ c₂),
            minorDet M_sub Finset.univ ({c₁, c₂} : Finset (Fin 4)) hI (Finset.card_pair hc) =
            minorDet M_sub Finset.univ ({c₂, c₁} : Finset (Fin 4)) hI
              (Finset.card_pair hc.symm) := by
          intro c₁ c₂ _; simp only [Finset.pair_comm c₁ c₂]
        obtain ⟨c₁, c₂, hcne, rfl⟩ := Finset.card_eq_two.mp hK
        rcases lt_trichotomy c₁ c₂ with hc | rfl | hc
        · exact hord c₁ c₂ hc
        · exact absurd rfl hcne
        · rw [hswap c₁ c₂ hcne]; exact hord c₂ c₁ hc
      intro c₁ c₂ hc
      rw [hminor_eq c₁ c₂ hc]
      fin_cases c₁ <;> fin_cases c₂ <;> try exact absurd hc (by decide)
      · simp only [secIIH_bpoly, ← bpoly_mul, ← bpoly_xor]
        exact bpoly_dvd_of_bmul_eq (q := 65793) (by decide)
      · simp only [secIIH_bpoly, ← bpoly_mul, ← bpoly_xor]
        exact bpoly_dvd_of_bmul_eq (q := 91603600465) (by decide)
      · simp only [secIIH_bpoly, ← bpoly_mul, ← bpoly_xor]
        exact bpoly_dvd_of_bmul_eq (q := 22906488081) (by decide)
      · simp only [secIIH_bpoly, ← bpoly_mul, ← bpoly_xor]
        exact bpoly_dvd_of_bmul_eq (q := 274946392064) (by decide)
      · simp only [secIIH_bpoly, ← bpoly_mul, ← bpoly_xor]
        exact bpoly_dvd_of_bmul_eq (q := 68725048320) (by decide)
      · simp only [secIIH_bpoly, ← bpoly_mul, ← bpoly_xor]
        exact bpoly_dvd_of_bmul_eq (q := 4419812148224) (by decide)
  have hinv1 : invariantFactor 44 M_sub 1 = bpoly 5 := by
    rw [invariantFactor_def, Nat.sub_self, gammaMinor_zero, hgam1, EuclideanDomain.div_one,
      ← bpoly_polyModulus 44]
    exact gcd2_eq_bpoly (qa := 1) (qb := 5864062014805) (ua := 1) (ub := 0)
      (by decide) (by decide) (by decide)
  have hinv2 : invariantFactor 44 M_sub 2 = bpoly 5 := by
    have hdiv : bpoly 272 / bpoly 5 = bpoly 80 := by
      have hne : bpoly 5 ≠ 0 := by rw [ne_eq, bpoly_eq_zero_iff]; decide
      rw [show bpoly 272 = bpoly 5 * bpoly 80 by rw [← bpoly_mul]; congr 1,
        mul_div_cancel_left₀ _ hne]
    rw [invariantFactor_def, show 2 - 1 = 1 by decide, hgam1, hgam2, hdiv, ← bpoly_polyModulus 44]
    exact gcd2_eq_bpoly (qa := 16) (qb := 5864062014805) (ua := 1099511627776) (ub := 5)
      (by decide) (by decide) (by decide)
  have hrk_sub : (blockCirculant 44 secIIHX44Sub).rank = 84 := by
    rw [← hmap, rank_blockCirculant_eq 44 M_sub]
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hIcc, Finset.sum_pair (by decide), hinv1, hinv2, natDegree_bpoly (by decide)]
    decide
  have hdim_full := secII_cssDimension_44
  rw [cssDimension_eq_sub_rank, Fintype.card_fin] at hdim_full
  have hrk_full : (blockCirculant 44 secIIHX44).rank = 126 := by
    change (blockCirculant 44 (secIIH.map (polyQuotMk 44))).rank = 126
    rw [rank_blockCirculant_eq 44 secIIH]
    have hdeg2 : ((X : (ZMod 2)[X]) ^ 2 + 1).natDegree = 2 := by
      rw [← bpoly_five, natDegree_bpoly (by decide)]; decide
    have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      secII_invariantFactor 44 (by decide), secII_invariantFactor 44 (by decide),
      secII_invariantFactor 44 (by decide)]
    simp only [(by decide : Even 44), ↓reduceIte, hdeg2]
    decide
  rw [cssDimension_eq_sub_rank, Fintype.card_fin, hrk_sub]
  omega

/-! ### 2. Section III-C Residue Example (`p = 1 + X + X^2`, `s = 1`, `ℓ = X`) -/

/-- The irreducible polynomial `p(x) = 1 + X + X^2 ∈ 𝔽₂[X]` (line 338). -/
noncomputable def secIIICp : (ZMod 2)[X] := 1 + X + X ^ 2

private lemma bpoly_seven : bpoly 7 = secIIICp := by
  rw [show (7 : ℕ) = 1 ^^^ (1 <<< 1) ^^^ (1 <<< 2) by decide,
    bpoly_xor, bpoly_xor, bpoly_one, bpoly_one_shiftLeft, bpoly_one_shiftLeft,
    pow_one, secIIICp, add_assoc]

/-- `secIIICp = 1 + X + X^2` is irreducible over `ZMod 2`. -/
theorem secIIIC_p_irreducible : Irreducible secIIICp := by
  have hp_deg : secIIICp.natDegree = 2 := by
    rw [← bpoly_seven, natDegree_bpoly (by decide)]; decide
  have hp_ne : secIIICp ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hp_deg; omega
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun ⟨v, hv⟩ ↦ by
    interval_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  · have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hp_ne)
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hp_ne)
    have hdeg_add : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hp_deg]
    by_cases hda0 : a.natDegree = 0
    · left
      rcases hz2 (a.coeff 0) with hc0 | hc0
      · exfalso
        apply ha0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hda0, hc0, map_zero]
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hda0, hc0, map_one]
        exact isUnit_one
    · by_cases hdb0 : b.natDegree = 0
      · right
        rcases hz2 (b.coeff 0) with hc0 | hc0
        · exfalso
          apply hb0
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdb0, hc0, map_zero]
        · rw [Polynomial.eq_C_of_natDegree_eq_zero hdb0, hc0, map_one]
          exact isUnit_one
      · exfalso
        have hda1 : a.natDegree = 1 := by omega
        have ha_eq : a = Polynomial.C (a.coeff 0) + Polynomial.C (a.coeff 1) * X := by
          ext i
          rcases i with _ | _ | i
          · simp
          · simp
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < i + 2)]
        have hc1_one : a.coeff 1 = 1 := by
          rcases hz2 (a.coeff 1) with hc1 | hc1
          · exfalso
            have hle : a.natDegree ≤ 0 := by rw [ha_eq, hc1]; simp
            omega
          · exact hc1
        have hroot : secIIICp.eval (a.coeff 0) = 0 := by
          have ha_root : a.eval (a.coeff 0) = 0 := by
            rw [ha_eq, hc1_one]; simp [CharTwo.add_self_eq_zero]
          rw [hab, Polynomial.eval_mul, ha_root, zero_mul]
        rcases hz2 (a.coeff 0) with hc0 | hc0 <;>
          rw [hc0] at hroot <;> simp [secIIICp, CharTwo.add_self_eq_zero] at hroot

/-- Unequal-residue example over `𝔽₂[X] / ⟨1 + X + X^2⟩` (lines 338–341): setting `s = 1`
and `ℓ = X` gives `ℓ^3 = 1` and `(a, b, c) ≡ (1, X^2, X) (mod p)`, so all three `t = 0` shifted
minors vanish modulo `p`. -/
theorem secIIIC_residue_example {a b c : (ZMod 2)[X]}
    (ha : secIIICp ∣ a - 1) (hb : secIIICp ∣ b - X ^ 2) (hc : secIIICp ∣ c - X) :
    let I := Ideal.span ({secIIICp} : Set (ZMod 2)[X])
    let ℓ : (ZMod 2)[X] ⧸ I := Ideal.Quotient.mk I X
    ℓ ≠ 0 ∧ ℓ ^ 3 = 1 ∧
      Ideal.Quotient.mk I a = 1 ∧
      Ideal.Quotient.mk I b = ℓ ^ 2 ∧
      Ideal.Quotient.mk I c = ℓ ∧
      secIIICp ∣ shiftMinor1 a b c ∧
      secIIICp ∣ shiftMinor2 0 a b c ∧
      secIIICp ∣ shiftMinor3 0 a b c := by
  dsimp only
  let I := Ideal.span ({secIIICp} : Set (ZMod 2)[X])
  let mk : (ZMod 2)[X] →+* ((ZMod 2)[X] ⧸ I) := Ideal.Quotient.mk I
  have hp_deg : secIIICp.natDegree = 2 := by
    rw [← bpoly_seven, natDegree_bpoly (by decide)]; decide
  have hℓ_ne : mk X ≠ 0 := by
    intro h0
    have hdvd : secIIICp ∣ X := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hle := Polynomial.natDegree_le_of_dvd hdvd X_ne_zero
    rw [hp_deg, Polynomial.natDegree_X] at hle
    omega
  have hℓ3 : mk X ^ 3 = 1 := by
    rw [← map_pow, ← map_one mk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨X + 1, ?_⟩
    have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
    calc (X : (ZMod 2)[X]) ^ 3 - 1
        = (X : (ZMod 2)[X]) ^ 3 - 1 + 2 * (X ^ 2 + X + 1) := by rw [h2, zero_mul, add_zero]
      _ = secIIICp * (X + 1) := by rw [secIIICp]; ring
  have hka : mk a = 1 := by rw [← map_one mk, Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact ha
  have hkb : mk b = mk X ^ 2 := by
    rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact hb
  have hkc : mk c = mk X := by rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact hc
  have hnotall : ¬ (secIIICp ∣ a ∧ secIIICp ∣ b ∧ secIIICp ∣ c) := by
    rintro ⟨ha0, _, _⟩
    have h0 : mk a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ha0)
    rw [hka] at h0
    have hd1 : secIIICp ∣ (1 : (ZMod 2)[X]) :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using h0))
    exact secIIIC_p_irreducible.not_isUnit (isUnit_of_dvd_one hd1)
  have hdvd7 : secIIICp ∣ polyModulus 3 := by
    refine ⟨X + 1, ?_⟩
    have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
    calc polyModulus 3
        = polyModulus 3 + 2 * (X ^ 2 + X) := by rw [h2, zero_mul, add_zero]
      _ = secIIICp * (X + 1) := by rw [polyModulus_def, secIIICp]; ring
  have h1ne : (1 : (ZMod 2)[X] ⧸ I) ≠ 0 := by
    intro h0
    have hd1 : secIIICp ∣ (1 : (ZMod 2)[X]) :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using h0))
    exact secIIIC_p_irreducible.not_isUnit (isUnit_of_dvd_one hd1)
  have hminors := (shiftMinors_zero_dvd_iff_exists_unity (N := 3) secIIIC_p_irreducible hdvd7
    a b c hnotall).mpr
    ⟨(1 : (ZMod 2)[X] ⧸ I), mk X, h1ne, hℓ_ne, hℓ3, hka, by simpa using hkb, by simpa using hkc⟩
  exact ⟨hℓ_ne, hℓ3, hka, hkb, hkc, hminors⟩

end Papers.arxiv_2610_19459
