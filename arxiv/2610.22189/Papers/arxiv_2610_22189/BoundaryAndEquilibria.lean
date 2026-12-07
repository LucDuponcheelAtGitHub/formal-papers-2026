module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Romano, Ole Morten Aamo, "The role of
   distributed friction dynamics on heave-induced motion of offshore drilling systems:
   modelling, analysis, and simulations", arXiv:2610.22189 (v3),
   https://arxiv.org/abs/2610.22189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2610_22189.Characteristics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Boundary Maps and Stationary Equilibria

Affine boundary maps of Section 3.1 and Appendix B.2, `ℓ^1` boundary bounds,
and stationary equilibria of Appendix B.1 of `arXiv:2610.22189v3` under
standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2610_22189

open Set Real Matrix MeasureTheory

/-! ### 1. Characteristic boundary packing, linear boundary maps, and `ℓ^1` estimates -/

private lemma wPos_apply (w : Fin 8 → ℝ) (i : Fin 4) : wPos w i = w ⟨i.1, by omega⟩ := rfl
private lemma wNeg_apply (w : Fin 8 → ℝ) (i : Fin 4) : wNeg w i = w ⟨i.1 + 4, by omega⟩ := rfl
private lemma zerothOrderCompatible_def {nU : ℕ}
    (H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ))
    (w₀ : ℝ → Fin 8 → ℝ) (U₀ : Fin nU → ℝ) : ZerothOrderCompatible H w₀ U₀ ↔
      (∀ i : Fin 4, wPos (w₀ 0) i = wPos (H (wPos (w₀ 1)) (wNeg (w₀ 0)) U₀) i) ∧
      (∀ i : Fin 4, wNeg (w₀ 1) i = wNeg (H (wPos (w₀ 1)) (wNeg (w₀ 0)) U₀) i) := Iff.rfl

/-- Stacked characteristic boundary vector `[a; b] ∈ ℝ^8` built from `a, b ∈ ℝ^4`. -/
@[expose] def packBoundaryVec (a b : Fin 4 → ℝ) : Fin 8 → ℝ := fun m ↦
  if h : m.1 < 4 then a ⟨m.1, h⟩ else b ⟨m.1 - 4, by omega⟩
/-- Extracting `wPos` from `packBoundaryVec a b` recovers `a`. -/
@[simp] theorem wPos_packBoundaryVec (a b : Fin 4 → ℝ) : wPos (packBoundaryVec a b) = a := by
  ext i; simp [wPos_apply, packBoundaryVec, i.isLt]
/-- Extracting `wNeg` from `packBoundaryVec a b` recovers `b`. -/
@[simp] theorem wNeg_packBoundaryVec (a b : Fin 4 → ℝ) : wNeg (packBoundaryVec a b) = b := by
  ext i; have hi : ¬(i.1 + 4 < 4) := by omega
  simp [wNeg_apply, packBoundaryVec, hi]
/-- Re-packing `wPos w` and `wNeg w` recovers `w ∈ ℝ^8`. -/
@[simp] theorem packBoundaryVec_wPos_wNeg (w : Fin 8 → ℝ) :
    packBoundaryVec (wPos w) (wNeg w) = w := by
  ext m; by_cases hm : m.1 < 4
  · simp [packBoundaryVec, hm, wPos_apply]
  · simp only [packBoundaryVec, hm, ↓reduceDIte, wNeg_apply]; congr 1; ext; simp; omega
/-- Packing two zero vectors in `ℝ^4` yields `0 ∈ ℝ^8`. -/
@[simp] theorem packBoundaryVec_zero : packBoundaryVec 0 0 = 0 := by
  ext m; by_cases hm : m.1 < 4 <;> simp [packBoundaryVec, hm]
/-- `packBoundaryVec` commutes with componentwise subtraction. -/
@[simp] theorem packBoundaryVec_sub (a₁ a₂ b₁ b₂ : Fin 4 → ℝ) :
    packBoundaryVec (a₁ - a₂) (b₁ - b₂) = packBoundaryVec a₁ b₁ - packBoundaryVec a₂ b₂ := by
  ext m; by_cases hm : m.1 < 4 <;> simp [packBoundaryVec, hm]
/-- `ZerothOrderCompatible` is equivalent to `[w₀^+(0); w₀^-(1)] = H(w₀^+(1), w₀^-(0), U₀)`. -/
theorem zerothOrderCompatible_iff_packBoundaryVec {nU : ℕ}
    (H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ))
    (w₀ : ℝ → Fin 8 → ℝ) (U₀ : Fin nU → ℝ) : ZerothOrderCompatible H w₀ U₀ ↔
      packBoundaryVec (wPos (w₀ 0)) (wNeg (w₀ 1)) = H (wPos (w₀ 1)) (wNeg (w₀ 0)) U₀ := by
  rw [zerothOrderCompatible_def]
  refine ⟨fun ⟨hpos, hneg⟩ ↦ funext fun m ↦ ?_, fun heq ↦
    ⟨fun i ↦ by simpa using congr_fun (congr_arg wPos heq) i,
      fun i ↦ by simpa using congr_fun (congr_arg wNeg heq) i⟩⟩
  by_cases hm : m.1 < 4
  · simpa [packBoundaryVec, hm, wPos_apply] using hpos ⟨m.1, hm⟩
  · have hm_eq : (⟨m.1 - 4 + 4, by omega⟩ : Fin 8) = m := by ext; simp; omega
    simpa [packBoundaryVec, hm, wNeg_apply, hm_eq] using hneg ⟨m.1 - 4, by omega⟩
/-- Additivity of the canonical `ℓ^1` norm across `packBoundaryVec a b`. -/
theorem norm_toLp_one_packBoundaryVec (a b : Fin 4 → ℝ) :
    ‖WithLp.toLp 1 (packBoundaryVec a b)‖ = ‖WithLp.toLp 1 a‖ + ‖WithLp.toLp 1 b‖ := by
  simp only [PiLp.norm_eq_of_L1, Real.norm_eq_abs]
  rw [Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_four]; simp [packBoundaryVec]; ring

/-- Affine boundary map `H(a, b, U) = Hmat [a; b] + Bmat U`. -/
@[expose] def linearBoundaryMap (Hmat : Matrix (Fin 8) (Fin 8) ℝ) (Bmat : Matrix (Fin 8) (Fin 3) ℝ)
    (a b : Fin 4 → ℝ) (U : Fin 3 → ℝ) : Fin 8 → ℝ := Hmat *ᵥ packBoundaryVec a b + Bmat *ᵥ U
/-- Maximum `ℓ^1` column-sum constant `L_H = max_c ∑_r |H_{r,c}|` for `linearBoundaryMap`. -/
@[expose] def linearBoundaryLipConst (Hmat : Matrix (Fin 8) (Fin 8) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun c : Fin 8 ↦ ∑ r : Fin 8, |Hmat r c|
/-- Nonnegativity of `linearBoundaryLipConst Hmat`. -/
theorem linearBoundaryLipConst_nonneg (Hmat : Matrix (Fin 8) (Fin 8) ℝ) :
    0 ≤ linearBoundaryLipConst Hmat :=
  (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
    (Finset.le_sup' (fun c : Fin 8 ↦ ∑ r : Fin 8, |Hmat r c|) (Finset.mem_univ 0))
/-- Joint continuity of `linearBoundaryMap Hmat Bmat` on `ℝ^4 × ℝ^4 × ℝ^3`. -/
theorem continuous_linearBoundaryMap (Hmat : Matrix (Fin 8) (Fin 8) ℝ)
    (Bmat : Matrix (Fin 8) (Fin 3) ℝ) :
    Continuous fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 3 → ℝ) ↦
      linearBoundaryMap Hmat Bmat p.1 p.2.1 p.2.2 := by
  have hpack : Continuous fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 3 → ℝ) ↦
      packBoundaryVec p.1 p.2.1 := continuous_pi fun c ↦ by
    by_cases hc : c.1 < 4 <;> simp only [packBoundaryVec, hc, ↓reduceDIte]
    · exact (continuous_apply (⟨c.1, hc⟩ : Fin 4)).comp continuous_fst
    · exact (continuous_apply (⟨c.1 - 4, by omega⟩ : Fin 4)).comp
        (continuous_fst.comp continuous_snd)
  refine continuous_pi fun r ↦ ?_
  simp only [linearBoundaryMap, Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_eight,
    Fin.sum_univ_three]; fun_prop

private lemma sum_abs_mulVec_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    (∑ r : Fin m, |(M *ᵥ v) r|) ≤ ∑ r : Fin m, ∑ c : Fin n, |M r c| * |v c| :=
  Finset.sum_le_sum fun r _ ↦ by
    simpa only [mulVec, dotProduct, abs_mul] using
      Finset.abs_sum_le_sum_abs (fun c : Fin n ↦ M r c * v c) Finset.univ
/-- Global `ℓ^1(ℝ^8)` Lipschitz bound for `linearBoundaryMap`. -/
theorem norm_linearBoundaryMap_sub_le (Hmat : Matrix (Fin 8) (Fin 8) ℝ)
    (Bmat : Matrix (Fin 8) (Fin 3) ℝ) (a₁ a₂ b₁ b₂ : Fin 4 → ℝ) (U : Fin 3 → ℝ) :
    ‖WithLp.toLp 1 (linearBoundaryMap Hmat Bmat a₁ b₁ U -
        linearBoundaryMap Hmat Bmat a₂ b₂ U)‖ ≤
      linearBoundaryLipConst Hmat * ‖WithLp.toLp 1 (packBoundaryVec (a₁ - a₂) (b₁ - b₂))‖ := by
  let v := packBoundaryVec (a₁ - a₂) (b₁ - b₂)
  have hsub : linearBoundaryMap Hmat Bmat a₁ b₁ U - linearBoundaryMap Hmat Bmat a₂ b₂ U =
      Hmat *ᵥ v := by
    simp only [linearBoundaryMap, v, packBoundaryVec_sub, add_sub_add_right_eq_sub, ← mulVec_sub]
  rw [hsub]; simp only [PiLp.norm_eq_of_L1, Real.norm_eq_abs]
  calc (∑ r : Fin 8, |(Hmat *ᵥ v) r|) ≤ ∑ r : Fin 8, ∑ c : Fin 8, |Hmat r c| * |v c| :=
        sum_abs_mulVec_le Hmat v
    _ = ∑ c : Fin 8, (∑ r : Fin 8, |Hmat r c|) * |v c| := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ c : Fin 8, linearBoundaryLipConst Hmat * |v c| :=
        Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun k : Fin 8 ↦ ∑ r : Fin 8, |Hmat r k|) (Finset.mem_univ c))
          (abs_nonneg _)
    _ = linearBoundaryLipConst Hmat * ∑ c : Fin 8, |v c| := (Finset.mul_sum _ _ _).symm
/-- Uniform `ℓ^1(ℝ^8)` bound on `linearBoundaryMap Hmat Bmat 0 0 (U t)`. -/
theorem norm_linearBoundaryMap_zero_le (Hmat : Matrix (Fin 8) (Fin 8) ℝ)
    (Bmat : Matrix (Fin 8) (Fin 3) ℝ) {U : ℝ → Fin 3 → ℝ} {MU : ℝ}
    (hU : ∀ t, 0 ≤ t → ∀ j : Fin 3, |U t j| ≤ MU) {t : ℝ} (ht : 0 ≤ t) :
    ‖WithLp.toLp 1 (linearBoundaryMap Hmat Bmat 0 0 (U t))‖ ≤
      (∑ r : Fin 8, ∑ j : Fin 3, |Bmat r j|) * MU := by
  have h0 : linearBoundaryMap Hmat Bmat 0 0 (U t) = Bmat *ᵥ U t := by simp [linearBoundaryMap]
  rw [h0]; simp only [PiLp.norm_eq_of_L1, Real.norm_eq_abs]
  refine (sum_abs_mulVec_le Bmat (U t)).trans ((Finset.sum_le_sum fun r _ ↦
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hU t ht j) (abs_nonneg _)).trans_eq ?_)
  simp_rw [← Finset.sum_mul]

/-! ### 2. Open-pipe and closed-pipe boundary matrices -/

namespace WellboreGeometry

variable (G : WellboreGeometry)

private lemma As_eq_sub (z : ℝ) : G.As z = G.Ai z - G.Ap z := rfl

/-- Open-pipe denominator `Z_0 = Z_s (A_a(1) + A_b(0) + A_p(1)) + Z_f A_s(1)`
(`manuscript.tex:1939`). -/
def openPipeZ0 : ℝ := G.Zs * (G.Aa 1 + G.Ab 0 + G.Ap 1) + G.Zf * G.As 1
/-- Open-pipe impedance `Z_1 = Z_s (A_a(1) - A_b(0) + A_p(1)) + Z_f A_s(1)`
(`manuscript.tex:1940`). -/
def openPipeZ1 : ℝ := G.Zs * (G.Aa 1 - G.Ab 0 + G.Ap 1) + G.Zf * G.As 1
/-- Open-pipe impedance `Z_2 = Z_s (A_a(1) + A_b(0) - A_p(1)) + Z_f A_s(1)`
(`manuscript.tex:1941`). -/
def openPipeZ2 : ℝ := G.Zs * (G.Aa 1 + G.Ab 0 - G.Ap 1) + G.Zf * G.As 1
/-- Open-pipe impedance `Z_3 = -Z_s (A_a(1) - A_b(0) - A_p(1)) + Z_f A_s(1)`
(`manuscript.tex:1942`). -/
def openPipeZ3 : ℝ := -G.Zs * (G.Aa 1 - G.Ab 0 - G.Ap 1) + G.Zf * G.As 1
/-- Open-pipe impedance `Z_4 = Z_s (A_a(1) + A_b(0) + A_p(1)) - Z_f A_s(1)`
(`manuscript.tex:1943`). -/
def openPipeZ4 : ℝ := G.Zs * (G.Aa 1 + G.Ab 0 + G.Ap 1) - G.Zf * G.As 1
/-- Strict positivity of the open-pipe impedance denominator `Z_0`. -/
theorem hOpenPipeZ0_pos : 0 < G.openPipeZ0 := by
  unfold openPipeZ0
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  positivity [G.hZs_pos, G.hZf_pos, G.hAa_pos 1 h1, G.hAb_pos 0 h0, G.hAp_pos h1, G.hAs_pos h1]
/-- Explicit `8 × 8` open-pipe boundary matrix `H`. -/
def openPipeHMatrix : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 4 => 1 | 1, 5 => 1 | 3, 7 => -1 | 6, 2 => -1
    | 2, 0 => 2 * G.Zs * G.Ab 0 / G.openPipeZ0 | 2, 1 => 2 * G.Zs * G.Ab 0 / G.openPipeZ0
    | 2, 3 => 2 * G.Zs * G.Ab 0 * G.As 1 / G.openPipeZ0 | 2, 6 => G.openPipeZ1 / G.openPipeZ0
    | 4, 0 => G.openPipeZ2 / G.openPipeZ0 | 4, 1 => -(2 * G.Zs * G.Ap 1 / G.openPipeZ0)
    | 4, 3 => -(2 * G.Zs * G.Ap 1 * G.As 1 / G.openPipeZ0)
    | 4, 6 => 2 * G.Zs * G.Ap 1 / G.openPipeZ0 | 5, 0 => -(2 * G.Zs * G.Aa 1 / G.openPipeZ0)
    | 5, 1 => G.openPipeZ3 / G.openPipeZ0 | 5, 3 => -(2 * G.Zs * G.Aa 1 * G.As 1 / G.openPipeZ0)
    | 5, 6 => 2 * G.Zs * G.Aa 1 / G.openPipeZ0 | 7, 0 => -(2 * G.Zf / G.openPipeZ0)
    | 7, 1 => -(2 * G.Zf / G.openPipeZ0) | 7, 3 => G.openPipeZ4 / G.openPipeZ0
    | 7, 6 => 2 * G.Zf / G.openPipeZ0 | _, _ => 0
/-- Shared `8 × 3` boundary input matrix `B`. -/
def pipeBMatrix : Matrix (Fin 8) (Fin 3) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 0 => 2 * G.Ap 0 / G.Zf | 1, 0 => 2 * G.Aa 0 / G.Zf | 3, 1 => 2 | _, _ => 0
/-- Linear boundary map `H(a, b, U) = H_{open} [a; b] + B U`. -/
def openPipeBoundaryMap : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 3 → ℝ) → (Fin 8 → ℝ) :=
  linearBoundaryMap G.openPipeHMatrix G.pipeBMatrix

/-- Closed-pipe impedance combinations `Z_0, ..., Z_{10}`. -/
def closedPipeZ : Fin 11 → ℝ
  | 0 => G.Zs * G.As 1 * (G.Aa 1 + G.Ab 0) + G.Zf * (G.Ap 1 * (G.Aa 1 + G.Ab 0) + G.Ai 1 ^ 2)
  | 1 => 2 * G.Ab 0 * (G.Zs * G.As 1 + G.Zf * G.Ap 1) | 2 => 2 * G.Zs * G.Ab 0 * G.As 1 * G.Ai 1
  | 3 => G.Zs * G.As 1 * (G.Aa 1 - G.Ab 0) + G.Zf * (G.Ap 1 * (G.Aa 1 - G.Ab 0) + G.Ai 1 ^ 2)
  | 4 => G.Zs * G.As 1 * (G.Aa 1 + G.Ab 0) - G.Zf * (G.Ap 1 * (G.Aa 1 + G.Ab 0) - G.Ai 1 ^ 2)
  | 5 => 2 * G.Zs * G.Ap 1 * G.As 1 * (G.Aa 1 + G.Ab 0)
  | 6 => -G.Zs * G.As 1 * (G.Aa 1 - G.Ab 0) - G.Zf * (G.Ap 1 * (G.Aa 1 - G.Ab 0) - G.Ai 1 ^ 2)
  | 7 => 2 * G.Zs * G.Aa 1 * G.As 1 * G.Ai 1 | 9 => 2 * G.Zf * (G.Aa 1 + G.Ab 0)
  | 8 => 2 * G.Aa 1 * (G.Zs * G.As 1 + G.Zf * G.Ap 1)
  | 10 => G.Zs * G.As 1 * (G.Aa 1 + G.Ab 0) - G.Zf * (G.Ap 1 * (G.Aa 1 + G.Ab 0) + G.Ai 1 ^ 2)
/-- Strict positivity of the closed-pipe impedance denominator `Z_0 = closedPipeZ 0`. -/
theorem hClosedPipeZ0_pos : 0 < G.closedPipeZ 0 := by
  simp only [closedPipeZ]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  positivity [G.hZs_pos, G.hZf_pos, G.hAs_pos h1, G.hAa_pos 1 h1, G.hAb_pos 0 h0, G.hAp_pos h1,
    G.hAi_pos h1]
/-- Explicit `8 × 8` closed-pipe boundary matrix `H`. -/
def closedPipeHMatrix : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 4 => 1 | 1, 5 => 1 | 3, 7 => -1 | 6, 2 => -1
    | 2, 0 => 2 * G.Zf * G.Ab 0 * G.Ai 1 / G.closedPipeZ 0
    | 2, 1 => G.closedPipeZ 1 / G.closedPipeZ 0 | 2, 3 => G.closedPipeZ 2 / G.closedPipeZ 0
    | 2, 6 => G.closedPipeZ 3 / G.closedPipeZ 0 | 4, 0 => -(G.closedPipeZ 4 / G.closedPipeZ 0)
    | 4, 1 => -(2 * G.Zf * G.Ai 1 * G.Ap 1 / G.closedPipeZ 0)
    | 4, 3 => G.closedPipeZ 5 / G.closedPipeZ 0
    | 4, 6 => 2 * G.Zf * G.Ai 1 * G.Ap 1 / G.closedPipeZ 0
    | 5, 0 => -(2 * G.Zf * G.Aa 1 * G.Ai 1 / G.closedPipeZ 0)
    | 5, 1 => G.closedPipeZ 6 / G.closedPipeZ 0 | 5, 3 => -(G.closedPipeZ 7 / G.closedPipeZ 0)
    | 5, 6 => G.closedPipeZ 8 / G.closedPipeZ 0 | 7, 0 => G.closedPipeZ 9 / G.closedPipeZ 0
    | 7, 1 => -(2 * G.Zf * G.Ai 1 / G.closedPipeZ 0) | 7, 3 => G.closedPipeZ 10 / G.closedPipeZ 0
    | 7, 6 => 2 * G.Zf * G.Ai 1 / G.closedPipeZ 0 | _, _ => 0
/-- Linear boundary map `H(a, b, U) = H_{closed} [a; b] + B U`. -/
def closedPipeBoundaryMap : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 3 → ℝ) → (Fin 8 → ℝ) :=
  linearBoundaryMap G.closedPipeHMatrix G.pipeBMatrix

private lemma zerothOrderCompatible_pipeBMatrix_iff (Hmat : Matrix (Fin 8) (Fin 8) ℝ)
    (w : ℝ → Fin 8 → ℝ) (U : Fin 3 → ℝ) :
    ZerothOrderCompatible (linearBoundaryMap Hmat G.pipeBMatrix) w U ↔
      let v := Hmat *ᵥ packBoundaryVec (wPos (w 1)) (wNeg (w 0))
      (w 0 0 = v 0 + 2 * G.Ap 0 / G.Zf * U 0 ∧ w 0 1 = v 1 + 2 * G.Aa 0 / G.Zf * U 0 ∧
        w 0 2 = v 2 ∧ w 0 3 = v 3 + 2 * U 1) ∧
      (w 1 4 = v 4 ∧ w 1 5 = v 5 ∧ w 1 6 = v 6 ∧ w 1 7 = v 7) := by
  have hf4 : ∀ P : Fin 4 → Prop, (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := fun P ↦
    ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩
  have hB : ∀ r : Fin 8, (G.pipeBMatrix *ᵥ U) r =
      ![2 * G.Ap 0 / G.Zf * U 0, 2 * G.Aa 0 / G.Zf * U 0, 0, 2 * U 1, 0, 0, 0, 0] r := fun r ↦ by
    fin_cases r <;> simp [pipeBMatrix, mulVec, dotProduct, Fin.sum_univ_three]
  rw [zerothOrderCompatible_def, hf4, hf4]
  simp only [wPos_apply, wNeg_apply, linearBoundaryMap, Pi.add_apply, hB]; dsimp; simp [add_zero]
private lemma satisfiesCommonBC_zero_iff (w : ℝ → Fin 8 → ℝ) (U : Fin 3 → ℝ) :
    G.SatisfiesCommonBC (fun z ↦ G.LMatrix z *ᵥ w z) U 0 ↔
      let u := fun z ↦ G.LMatrix z *ᵥ w z
      w 0 1 = w 0 5 + 2 * G.Aa 0 / G.Zf * U 0 ∧ w 0 0 = w 0 4 + 2 * G.Ap 0 / G.Zf * U 0 ∧
      w 0 3 = -w 0 7 + 2 * U 1 ∧ w 1 6 = -w 1 2 ∧ u 0 4 = u 1 2 ∧
      G.As 1 * u 1 6 = -G.Ai 1 * u 1 2 + G.Ap 1 * u 1 0 ∧
      u 0 5 = u 1 3 + u 1 1 + G.As 1 * u 1 7 := by
  have hz0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hZf : G.Zf ≠ 0 := G.hZf_pos.ne'
  have hAs1 : G.As 1 ≠ 0 := (G.hAs_pos ⟨zero_le_one, le_rfl⟩).ne'
  have hAp0 : G.Ap 0 ≠ 0 := (G.hAp_pos hz0).ne'; have hAa0 : G.Aa 0 ≠ 0 := (G.hAa_pos 0 hz0).ne'
  obtain ⟨hL00, _, hL02, _, _, _, _, hL07⟩ := G.LMatrix_mulVec_apply 0 (w 0)
  have hL15 := (G.LMatrix_mulVec_apply 1 (w 1)).2.2.2.2.2.1
  change ((G.LMatrix 0 *ᵥ w 0) 2 = U 0 ∧ (G.LMatrix 0 *ᵥ w 0) 0 = U 0 ∧
    (G.LMatrix 0 *ᵥ w 0) 7 = U 1 ∧ (G.LMatrix 1 *ᵥ w 1) 5 = 0 ∧ _ ∧
    _ = (0 * U 2 - _ + _) / G.As 1 ∧ _) ↔ _
  dsimp only
  refine and_congr
    (by rw [hL02]; constructor <;> (intro h; field_simp [hZf, hAa0] at h ⊢; linarith))
    (and_congr (by rw [hL00]; constructor <;> (intro h; field_simp [hZf, hAp0] at h ⊢; linarith))
    (and_congr (by rw [hL07]; constructor <;> (intro h; linarith))
    (and_congr (by rw [hL15]; constructor <;> (intro h; linarith))
    (and_congr Iff.rfl (and_congr ?_ Iff.rfl)))))
  constructor <;> (intro h; field_simp [hAs1] at h ⊢; linarith)

/-- Exact bidirectional equivalence between `SatisfiesOpenPipeBC` at `u(z) = L(z) w(z)` and
`ZerothOrderCompatible G.openPipeBoundaryMap w U`. -/
theorem satisfiesOpenPipeBC_iff_openPipeBoundaryMap (w : ℝ → Fin 8 → ℝ) (U : Fin 3 → ℝ) :
    G.SatisfiesOpenPipeBC (fun z ↦ G.LMatrix z *ᵥ w z) U ↔
      ZerothOrderCompatible G.openPipeBoundaryMap w U := by
  have hz0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hz1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hZf : G.Zf ≠ 0 := G.hZf_pos.ne'; have hZs : G.Zs ≠ 0 := G.hZs_pos.ne'
  have hAb0 : G.Ab 0 ≠ 0 := (G.hAb_pos 0 hz0).ne'; have hAp1 : G.Ap 1 ≠ 0 := (G.hAp_pos hz1).ne'
  have hAa1 : G.Aa 1 ≠ 0 := (G.hAa_pos 1 hz1).ne'; have hAs1 : G.As 1 ≠ 0 := (G.hAs_pos hz1).ne'
  have hZ0 : G.openPipeZ0 ≠ 0 := G.hOpenPipeZ0_pos.ne'
  obtain ⟨_, _, _, _, hL04, hL05, _, _⟩ := G.LMatrix_mulVec_apply 0 (w 0)
  obtain ⟨hL10, hL11, hL12, hL13, _, _, hL16, hL17⟩ := G.LMatrix_mulVec_apply 1 (w 1)
  rw [openPipeBoundaryMap, G.zerothOrderCompatible_pipeBMatrix_iff]
  conv_rhs =>
    dsimp only; simp [openPipeHMatrix, packBoundaryVec, wPos_apply, wNeg_apply, mulVec,
      dotProduct, Fin.sum_univ_eight]
  change G.SatisfiesCommonBC (fun z ↦ G.LMatrix z *ᵥ w z) U 0 ∧
    (G.LMatrix 1 *ᵥ w 1) 2 = (G.LMatrix 1 *ᵥ w 1) 0 ↔ _
  rw [G.satisfiesCommonBC_zero_iff]; dsimp only; constructor
  · rintro ⟨⟨hw01, hw00, hw03, hw16, hpb0, hσ1, hqb0⟩, hopen⟩
    let p1 := (G.LMatrix 1 *ᵥ w 1) 0
    have hσ1_p : (G.LMatrix 1 *ᵥ w 1) 6 = -p1 := by
      rw [hopen, G.As_eq_sub 1] at hσ1; apply mul_left_cancel₀ hAs1; rw [G.As_eq_sub 1]; linarith
    have hw02 : w 0 2 = w 0 6 + 2 * G.Ab 0 / G.Zf * p1 := by
      have hp := hpb0.trans hopen; rw [hL04] at hp; field_simp [hZf, hAb0] at hp ⊢; linarith
    have hw14 : w 1 4 = w 1 0 - 2 * G.Ap 1 / G.Zf * p1 := by
      have hp := hL10.symm; change _ = p1 at hp; field_simp [hZf, hAp1] at hp ⊢; linarith
    have hw15 : w 1 5 = w 1 1 - 2 * G.Aa 1 / G.Zf * p1 := by
      have hp := hL12.symm.trans hopen; field_simp [hZf, hAa1] at hp ⊢; linarith
    have hw17 : w 1 7 = w 1 3 - 2 / G.Zs * p1 := by
      rw [hL16] at hσ1_p; field_simp [hZs] at hσ1_p ⊢; linarith
    have hp1_sol : G.openPipeZ0 * p1 =
        G.Zf * G.Zs * (w 1 0 + w 1 1 + G.As 1 * w 1 3 - w 0 6) := by
      rw [hL05, hL13, hL11, hL17, hw02, hw14, hw15, hw17] at hqb0
      unfold openPipeZ0; field_simp [hZf, hZs] at hqb0; linarith
    refine ⟨⟨hw00, hw01, ?_, hw03⟩, ⟨?_, ?_, hw16, ?_⟩⟩ <;>
      simp only [hw02, hw14, hw15, hw17] <;> field_simp [hZf, hZs, hZ0]
    · unfold openPipeZ1 openPipeZ0 at *; linear_combination 2 * G.Ab 0 * hp1_sol
    · unfold openPipeZ2 openPipeZ0 at *; linear_combination -2 * G.Ap 1 * hp1_sol
    · unfold openPipeZ3 openPipeZ0 at *; linear_combination -2 * G.Aa 1 * hp1_sol
    · unfold openPipeZ4 openPipeZ0 at *; linear_combination -2 * hp1_sol
  · rintro ⟨⟨hw00, hw01, hw02, hw03⟩, ⟨hw14, hw15, hw16, hw17⟩⟩
    refine ⟨⟨hw01, hw00, hw03, hw16, ?_, ?_, ?_⟩, ?_⟩
    · rw [hL04, hL12, hw02, hw15]; field_simp [hAb0, hAa1, hZ0]
      unfold openPipeZ1 openPipeZ3 openPipeZ0; ring
    · rw [hL16, hL12, hL10, hw17, hw15, hw14]; field_simp [hAa1, hAp1, hZ0]
      unfold openPipeZ4 openPipeZ3 openPipeZ2 openPipeZ0; rw [G.As_eq_sub 1]; ring
    · rw [hL05, hL13, hL11, hL17, hw02, hw15, hw14, hw17]; field_simp [hZ0]
      unfold openPipeZ1 openPipeZ3 openPipeZ2 openPipeZ4 openPipeZ0; ring
    · rw [hL12, hL10, hw15, hw14]; field_simp [hAa1, hAp1, hZ0]
      unfold openPipeZ3 openPipeZ2 openPipeZ0; ring

/-- Exact bidirectional equivalence between `SatisfiesClosedBitBC ... 0 Cd Abit` at
`u(z) = L(z) w(z)` and `ZerothOrderCompatible G.closedPipeBoundaryMap w U`. -/
theorem satisfiesClosedBitBC_zero_iff_closedPipeBoundaryMap (w : ℝ → Fin 8 → ℝ) (U : Fin 3 → ℝ)
    (Cd Abit : ℝ) : G.SatisfiesClosedBitBC (fun z ↦ G.LMatrix z *ᵥ w z) U 0 Cd Abit ↔
      ZerothOrderCompatible G.closedPipeBoundaryMap w U := by
  have hz0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hz1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hZf : G.Zf ≠ 0 := G.hZf_pos.ne'; have hAb0 : G.Ab 0 ≠ 0 := (G.hAb_pos 0 hz0).ne'
  have hAp1 : G.Ap 1 ≠ 0 := (G.hAp_pos hz1).ne'; have hAa1 : G.Aa 1 ≠ 0 := (G.hAa_pos 1 hz1).ne'
  have hZ0 : G.closedPipeZ 0 ≠ 0 := G.hClosedPipeZ0_pos.ne'
  obtain ⟨_, _, _, _, hL04, hL05, _, _⟩ := G.LMatrix_mulVec_apply 0 (w 0)
  obtain ⟨hL10, hL11, hL12, hL13, _, _, hL16, hL17⟩ := G.LMatrix_mulVec_apply 1 (w 1)
  rw [closedPipeBoundaryMap, G.zerothOrderCompatible_pipeBMatrix_iff]
  conv_rhs =>
    dsimp only; simp [closedPipeHMatrix, packBoundaryVec, wPos_apply, wNeg_apply, mulVec,
      dotProduct, Fin.sum_univ_eight]
  change G.SatisfiesCommonBC (fun z ↦ G.LMatrix z *ᵥ w z) U 0 ∧
    (G.LMatrix 1 *ᵥ w 1) 1 = G.Ap 1 * (G.LMatrix 1 *ᵥ w 1) 7 + 0 * Cd * Abit * _ ↔ _
  rw [G.satisfiesCommonBC_zero_iff]; dsimp only; simp only [zero_mul, add_zero]; constructor
  · rintro ⟨⟨hw01, hw00, hw03, hw16, hpb0, hσ1, hqb0⟩, hclosed⟩
    let pa1 := (G.LMatrix 1 *ᵥ w 1) 2; let v1 := (G.LMatrix 1 *ᵥ w 1) 7
    have hw02 : w 0 2 = w 0 6 + 2 * G.Ab 0 / G.Zf * pa1 := by
      have hp := hL04.symm.trans hpb0; field_simp [hZf, hAb0] at hp ⊢; linarith
    have hw15 : w 1 5 = w 1 1 - 2 * G.Aa 1 / G.Zf * pa1 := by
      have hp := hL12.symm; change _ = pa1 at hp; field_simp [hZf, hAa1] at hp ⊢; linarith
    have hw17 : w 1 7 = -w 1 3 + 2 * v1 := by have hv := hL17.symm; change _ = v1 at hv; linarith
    have hw14 : w 1 4 = -w 1 0 + 2 * G.Ap 1 * v1 := by
      have hc : (G.LMatrix 1 *ᵥ w 1) 1 = G.Ap 1 * v1 := hclosed; rw [hL11] at hc; linarith
    have heq1 : (G.Aa 1 + G.Ab 0) * pa1 - G.Zf * G.Ai 1 * v1 = G.Zf * (w 1 1 - w 0 6) := by
      rw [hL05, hL13, hclosed, hw02, hw15] at hqb0
      change _ = _ + G.Ap 1 * v1 + G.As 1 * v1 at hqb0
      rw [G.As_eq_sub 1] at hqb0; field_simp [hZf] at hqb0; linarith
    have heq2 : G.Ai 1 * pa1 + (G.Zs * G.As 1 + G.Zf * G.Ap 1) * v1 =
        G.Zf * w 1 0 + G.Zs * G.As 1 * w 1 3 := by
      change G.As 1 * _ = -G.Ai 1 * pa1 + _ at hσ1
      rw [hL16, hL10, hw17, hw14] at hσ1; field_simp [hAp1] at hσ1; linarith
    have hpa_sol : G.closedPipeZ 0 * pa1 =
        G.Zf * (G.Zf * G.Ai 1 * w 1 0 + (G.Zs * G.As 1 + G.Zf * G.Ap 1) * w 1 1 +
          G.Zs * G.As 1 * G.Ai 1 * w 1 3 - (G.Zs * G.As 1 + G.Zf * G.Ap 1) * w 0 6) := by
      simp only [closedPipeZ]
      linear_combination (G.Zs * G.As 1 + G.Zf * G.Ap 1) * heq1 + G.Zf * G.Ai 1 * heq2
    have hv1_sol : G.closedPipeZ 0 * v1 =
        G.Zf * (G.Aa 1 + G.Ab 0) * w 1 0 - G.Zf * G.Ai 1 * w 1 1 +
          G.Zs * G.As 1 * (G.Aa 1 + G.Ab 0) * w 1 3 + G.Zf * G.Ai 1 * w 0 6 := by
      simp only [closedPipeZ]; linear_combination -G.Ai 1 * heq1 + (G.Aa 1 + G.Ab 0) * heq2
    refine ⟨⟨hw00, hw01, ?_, hw03⟩, ⟨?_, ?_, hw16, ?_⟩⟩ <;>
      simp only [hw02, hw14, hw15, hw17] <;> field_simp [hZf, hZ0] <;> simp only [closedPipeZ] at *
    · linear_combination 2 * G.Ab 0 * hpa_sol
    · linear_combination 2 * G.Ap 1 * hv1_sol
    · linear_combination -2 * G.Aa 1 * hpa_sol
    · linear_combination 2 * hv1_sol
  · rintro ⟨⟨hw00, hw01, hw02, hw03⟩, ⟨hw14, hw15, hw16, hw17⟩⟩
    refine ⟨⟨hw01, hw00, hw03, hw16, ?_, ?_, ?_⟩, ?_⟩
    · rw [hL04, hL12, hw02, hw15]; field_simp [hAb0, hAa1, hZ0]; simp only [closedPipeZ]; ring
    · rw [hL16, hL12, hL10, hw17, hw15, hw14]; field_simp [hAa1, hAp1, hZ0]
      simp only [closedPipeZ, G.As_eq_sub 1]; ring
    · rw [hL05, hL13, hL11, hL17, hw02, hw15, hw14, hw17]; field_simp [hZ0]
      simp only [closedPipeZ, G.As_eq_sub 1]; ring
    · rw [hL11, hL17, hw14, hw17]; field_simp [hZ0]; simp only [closedPipeZ]; ring

/-- Global `ℓ^1(ℝ^8)` Lipschitz and `h_0` bounds for `G.openPipeBoundaryMap`. -/
theorem openPipeBoundaryMap_lipschitz_and_zero_bound (a₁ a₂ b₁ b₂ : Fin 4 → ℝ)
    {U : ℝ → Fin 3 → ℝ} {MU : ℝ} (hU : ∀ t, 0 ≤ t → ∀ j : Fin 3, |U t j| ≤ MU) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ linearBoundaryLipConst G.openPipeHMatrix ∧
      ‖WithLp.toLp 1 (G.openPipeBoundaryMap a₁ b₁ (U t) - G.openPipeBoundaryMap a₂ b₂ (U t))‖ ≤
        linearBoundaryLipConst G.openPipeHMatrix *
          ‖WithLp.toLp 1 (packBoundaryVec (a₁ - a₂) (b₁ - b₂))‖ ∧
      ‖WithLp.toLp 1 (G.openPipeBoundaryMap 0 0 (U t))‖ ≤
        (∑ r : Fin 8, ∑ j : Fin 3, |G.pipeBMatrix r j|) * MU :=
  ⟨linearBoundaryLipConst_nonneg _,
    norm_linearBoundaryMap_sub_le G.openPipeHMatrix G.pipeBMatrix a₁ a₂ b₁ b₂ (U t),
    norm_linearBoundaryMap_zero_le G.openPipeHMatrix G.pipeBMatrix hU ht⟩
/-- Global `ℓ^1(ℝ^8)` Lipschitz and `h_0` bounds for `G.closedPipeBoundaryMap`. -/
theorem closedPipeBoundaryMap_lipschitz_and_zero_bound (a₁ a₂ b₁ b₂ : Fin 4 → ℝ)
    {U : ℝ → Fin 3 → ℝ} {MU : ℝ} (hU : ∀ t, 0 ≤ t → ∀ j : Fin 3, |U t j| ≤ MU) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ linearBoundaryLipConst G.closedPipeHMatrix ∧
      ‖WithLp.toLp 1 (G.closedPipeBoundaryMap a₁ b₁ (U t) - G.closedPipeBoundaryMap a₂ b₂ (U t))‖ ≤
        linearBoundaryLipConst G.closedPipeHMatrix *
          ‖WithLp.toLp 1 (packBoundaryVec (a₁ - a₂) (b₁ - b₂))‖ ∧
      ‖WithLp.toLp 1 (G.closedPipeBoundaryMap 0 0 (U t))‖ ≤
        (∑ r : Fin 8, ∑ j : Fin 3, |G.pipeBMatrix r j|) * MU :=
  ⟨linearBoundaryLipConst_nonneg _,
    norm_linearBoundaryMap_sub_le G.closedPipeHMatrix G.pipeBMatrix a₁ a₂ b₁ b₂ (U t),
    norm_linearBoundaryMap_zero_le G.closedPipeHMatrix G.pipeBMatrix hU ht⟩

/-! ### 3. Stationary equilibria of open and closed pipes -/

private lemma hasDerivAt_integral_zero_to {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) : HasDerivAt (fun u ↦ ∫ ζ in (0 : ℝ)..u, f ζ) (f z) z :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (by rw [uIcc_of_le hz.1.le]; exact Icc_subset_Icc_right hz.2.le)).intervalIntegrable)
    ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo z hz)
    (hf.continuousAt (Icc_mem_nhds hz.1 hz.2))
private lemma hasDerivAt_integral_to_one {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) : HasDerivAt (fun u ↦ ∫ ζ in u..(1 : ℝ), f ζ) (-f z) z :=
  intervalIntegral.integral_hasDerivAt_left
    ((hf.mono (by rw [uIcc_of_le hz.2.le]; exact Icc_subset_Icc_left hz.1.le)).intervalIntegrable)
    ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo z hz)
    (hf.continuousAt (Icc_mem_nhds hz.1 hz.2))

/-- Stationary zero-velocity boundary input `U^* = [p_{atm}, 0, 0]^T`. -/
def stationaryInput (pAtm : ℝ) : Fin 3 → ℝ := ![pAtm, 0, 0]
/-- Stationary hydrostatic pipe/annulus pressure. -/
def stationaryPipePressure (pAtm z : ℝ) : ℝ :=
  pAtm + G.ρ * G.Ls * G.grav * ∫ ζ in (0 : ℝ)..z, Real.cos (G.θp ζ)
/-- Stationary hydrostatic bottom-hole pressure `p_b^*(z)`. -/
def stationaryBottomPressure (pAtm z : ℝ) : ℝ :=
  G.stationaryPipePressure pAtm 1 + G.ρ * G.Lb * G.grav * ∫ ζ in (0 : ℝ)..z, Real.cos (G.θb ζ)
/-- Logarithmic area-ratio exponent `α_4(z, z') = (1 / 2) ln(A_s(z) / A_s(z'))`
(`manuscript.tex:1878`). -/
def alpha4 (z z' : ℝ) : ℝ := (1 / 2) * Real.log (G.As z / G.As z')
/-- Integrating-factor axial stress printed in  (exact for constant `A_s`,
omitting the `(p_a A_i' - p_p A_p') / (ρ_s A_s L_s)` buoyancy term when `A_s` varies). -/
def paperStationaryStress (pAtm z : ℝ) : ℝ :=
  -G.stationaryPipePressure pAtm 1 * Real.exp (-2 * G.alpha4 z 1) +
    G.ρs * G.Ls * G.grav * ∫ ζ in z..(1 : ℝ), Real.exp (-2 * G.alpha4 z ζ) * Real.cos (G.θp ζ)
/-- Exact general stationary axial stress recovered from  and
`manuscript.tex:1893`. -/
def stationaryStress (pAtm z : ℝ) : ℝ :=
  -G.stationaryPipePressure pAtm z +
    (G.ρs - G.ρ) * G.Ls * G.grav / G.As z * ∫ ζ in z..(1 : ℝ), G.As ζ * Real.cos (G.θp ζ)
/-- Full stationary physical state `u^*(z) = [p_p^*, 0, p_p^*, 0, p_b^*, 0, σ^*, 0]^T`. -/
def stationaryState (pAtm z : ℝ) : Fin 8 → ℝ :=
  ![G.stationaryPipePressure pAtm z, 0, G.stationaryPipePressure pAtm z, 0,
    G.stationaryBottomPressure pAtm z, 0, G.stationaryStress pAtm z, 0]
/-- Candidate physical state substituting `paperStationaryStress` in the axial-stress slot. -/
def paperStationaryState (pAtm z : ℝ) : Fin 8 → ℝ :=
  ![G.stationaryPipePressure pAtm z, 0, G.stationaryPipePressure pAtm z, 0,
    G.stationaryBottomPressure pAtm z, 0, G.paperStationaryStress pAtm z, 0]

private lemma cos_θp_cont : ContinuousOn (fun ζ ↦ Real.cos (G.θp ζ)) (Icc 0 1) :=
  Real.continuous_cos.comp_continuousOn G.hθp_cont
private lemma cos_θb_cont : ContinuousOn (fun ζ ↦ Real.cos (G.θb ζ)) (Icc 0 1) :=
  Real.continuous_cos.comp_continuousOn G.hθb_cont
private lemma As_mul_cos_θp_cont : ContinuousOn (fun ζ ↦ G.As ζ * Real.cos (G.θp ζ)) (Icc 0 1) :=
  G.hAs_c1.continuousOn.mul G.cos_θp_cont
private lemma hasDerivAt_stationaryPipePressure (pAtm : ℝ) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (G.stationaryPipePressure pAtm) (G.ρ * G.Ls * G.grav * Real.cos (G.θp z)) z := by
  unfold stationaryPipePressure
  simpa using (hasDerivAt_integral_zero_to G.cos_θp_cont hz).const_mul
    (G.ρ * G.Ls * G.grav) |>.const_add pAtm
private lemma hasDerivAt_stationaryBottomPressure (pAtm : ℝ) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (G.stationaryBottomPressure pAtm) (G.ρ * G.Lb * G.grav * Real.cos (G.θb z)) z := by
  unfold stationaryBottomPressure
  simpa using (hasDerivAt_integral_zero_to G.cos_θb_cont hz).const_mul
    (G.ρ * G.Lb * G.grav) |>.const_add (G.stationaryPipePressure pAtm 1)

/-- Area-weighted pipe-pressure derivative `(A_p p_p^*)'(z)`. -/
theorem hasDerivAt_Ap_mul_stationaryPipePressure (pAtm : ℝ) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun ζ ↦ G.Ap ζ * G.stationaryPipePressure pAtm ζ)
      (G.ρ * G.Ls * G.grav * G.Ap z * Real.cos (G.θp z) +
        deriv G.Ap z * G.stationaryPipePressure pAtm z) z :=
  (((G.hAp_c1.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hz.1 hz.2)).hasDerivAt
    |>.mul (G.hasDerivAt_stationaryPipePressure pAtm hz)).congr_deriv (by ring)
/-- Area-weighted annulus-pressure derivative `(A_i p_a^*)'(z)`. -/
theorem hasDerivAt_Ai_mul_stationaryPipePressure (pAtm : ℝ) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun ζ ↦ G.Ai ζ * G.stationaryPipePressure pAtm ζ)
      (G.ρ * G.Ls * G.grav * G.Ai z * Real.cos (G.θp z) +
        deriv G.Ai z * G.stationaryPipePressure pAtm z) z :=
  (((G.hAi_c1.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hz.1 hz.2)).hasDerivAt
    |>.mul (G.hasDerivAt_stationaryPipePressure pAtm hz)).congr_deriv (by ring)
/-- Closed-form stationary effective tension `A_s(z) σ_e^*(z)` on `[0, 1]`
(`manuscript.tex:1893`). -/
theorem effectiveTension_stationaryState (pAtm : ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    G.effectiveTension (G.stationaryState pAtm z) z =
      (G.ρs - G.ρ) * G.Ls * G.grav * ∫ ζ in z..(1 : ℝ), G.As ζ * Real.cos (G.θp ζ) := by
  change G.As z * G.stationaryStress pAtm z + G.Ai z * G.stationaryPipePressure pAtm z -
    G.Ap z * G.stationaryPipePressure pAtm z = _
  unfold stationaryStress; have hAs : G.As z ≠ 0 := (G.hAs_pos hz).ne'
  field_simp [hAs]; rw [G.As_eq_sub z]; ring
/-- Spatial ODE `(A_s σ_e^*)'(z) = -(ρ_s - ρ) L_s g A_s(z) cos θ_p(z)` on `(0, 1)`. -/
theorem deriv_effectiveTension_stationaryState (pAtm : ℝ) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    deriv (fun ζ ↦ G.effectiveTension (G.stationaryState pAtm ζ) ζ) z =
      -(G.ρs - G.ρ) * G.Ls * G.grav * G.As z * Real.cos (G.θp z) := by
  have hev : (fun ζ ↦ G.effectiveTension (G.stationaryState pAtm ζ) ζ) =ᶠ[nhds z]
      fun ζ ↦ (G.ρs - G.ρ) * G.Ls * G.grav * ∫ s in ζ..(1 : ℝ), G.As s * Real.cos (G.θp s) := by
    filter_upwards [Icc_mem_nhds hz.1 hz.2] with ζ hζ
    exact G.effectiveTension_stationaryState pAtm hζ
  rw [(((hasDerivAt_integral_to_one G.As_mul_cos_θp_cont hz).const_mul
    ((G.ρs - G.ρ) * G.Ls * G.grav)).congr_of_eventuallyEq hev).deriv]; ring

private lemma axial_residual_of_quotient {n₁ n₂ : ℕ} {Dp Da : ℝ → ℝ → ℝ} (pAtm : ℝ)
    {σ N : ℝ → ℝ} {N' z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (hDp : Dp 0 z = 0) (hDa : Da 0 z = 0)
    (hσ_eq : ∀ u ∈ Icc (0 : ℝ) 1, σ u = N u / G.As u) (hN : HasDerivAt N N' z) :
    1 / (G.ρs * G.Ls) * deriv σ z + G.sourceString Dp Da (0 : FrBDIdx n₁ n₂ → ℝ)
        ![G.stationaryPipePressure pAtm z, 0, G.stationaryPipePressure pAtm z, 0,
          G.stationaryBottomPressure pAtm z, 0, σ z, 0] z =
      (N' + G.ρs * G.Ls * G.grav * G.As z * Real.cos (G.θp z) +
          G.stationaryPipePressure pAtm z * deriv G.As z) / (G.ρs * G.As z * G.Ls) := by
  have hnhds : Icc (0 : ℝ) 1 ∈ nhds z := Icc_mem_nhds hz.1 hz.2
  have hAs_ne : G.As z ≠ 0 := (G.hAs_pos (Ioo_subset_Icc_self hz)).ne'
  have hρs_ne : G.ρs ≠ 0 := G.hρs.ne'; have hLs_ne : G.Ls ≠ 0 := G.hLs.ne'
  have hAs := ((G.hAs_c1.differentiableOn one_ne_zero).differentiableAt hnhds).hasDerivAt
  have hdAs : deriv G.As z = deriv G.Ai z - deriv G.Ap z :=
    (((G.hAi_c1.differentiableOn one_ne_zero).differentiableAt hnhds).hasDerivAt.sub
      ((G.hAp_c1.differentiableOn one_ne_zero).differentiableAt hnhds).hasDerivAt).deriv
  have hev : σ =ᶠ[nhds z] fun u ↦ N u / G.As u := by
    filter_upwards [hnhds] with u hu using hσ_eq u hu
  have hdσ : deriv σ z = (N' * G.As z - N z * deriv G.As z) / G.As z ^ 2 :=
    ((hN.div hAs hAs_ne).congr_of_eventuallyEq hev).deriv
  change 1 / (G.ρs * G.Ls) * deriv σ z +
    (σ z / (G.ρs * G.As z * G.Ls) * derivWithin G.As (Icc 0 1) z +
      (G.normalContactLoad _ z * (0 : FrBDIdx n₁ n₂ → ℝ) (.inl ())) / (G.ρs * G.As z) +
      G.grav * Real.cos (G.θp z) + 1 / (G.ρs * G.As z * G.Ls) *
        (G.stationaryPipePressure pAtm z * derivWithin G.Ai (Icc 0 1) z -
          G.stationaryPipePressure pAtm z * derivWithin G.Ap (Icc 0 1) z) +
      (G.Ap z * Dp ((0 : ℝ) / G.Ap z - 0) z + G.Aa z *
        (G.dai z / (G.dao z + G.dai z) * Da ((0 : ℝ) / G.Aa z - _ * 0) z)) / (G.As z * G.ρs)) = _
  rw [hdσ, hσ_eq z (Ioo_subset_Icc_self hz), derivWithin_of_mem_nhds hnhds,
    derivWithin_of_mem_nhds hnhds, derivWithin_of_mem_nhds hnhds]
  simp only [Pi.zero_apply, mul_zero, zero_div, add_zero, sub_zero, hDp, hDa]
  field_simp [hρs_ne, hLs_ne, hAs_ne]; rw [hdAs]; ring

/-- `stationaryState pAtm` satisfies both open-pipe and closed-pipe / bit boundary conditions (for
all `kBit, Cd, Abit`) under `stationaryInput pAtm`. -/
theorem stationaryState_satisfiesBC (pAtm kBit Cd Abit : ℝ) :
    G.SatisfiesOpenPipeBC (G.stationaryState pAtm) (stationaryInput pAtm) ∧
    G.SatisfiesClosedBitBC (G.stationaryState pAtm) (stationaryInput pAtm) kBit Cd Abit := by
  have hAs1 : G.As 1 ≠ 0 := (G.hAs_pos ⟨zero_le_one, le_rfl⟩).ne'
  have hcommon : ∀ k : ℝ,
      G.SatisfiesCommonBC (G.stationaryState pAtm) (stationaryInput pAtm) k := fun k ↦ by
    refine ⟨by simp [stationaryState, stationaryInput, stationaryPipePressure],
      by simp [stationaryState, stationaryInput, stationaryPipePressure], rfl, rfl,
      by simp [stationaryState, stationaryBottomPressure], ?_,
      by change (0 : ℝ) = 0 + 0 + G.As 1 * 0; ring⟩
    change G.stationaryStress pAtm 1 = (k * 0 - G.Ai 1 * G.stationaryPipePressure pAtm 1 +
      G.Ap 1 * G.stationaryPipePressure pAtm 1) / G.As 1
    simp only [stationaryStress, intervalIntegral.integral_same, mul_zero, add_zero]
    field_simp [hAs1]; rw [G.As_eq_sub 1]; ring
  refine ⟨⟨hcommon 0, rfl⟩, ⟨hcommon kBit, ?_⟩⟩
  change (0 : ℝ) = G.Ap 1 * 0 + kBit * Cd * Abit *
    Real.sqrt (2 * max (G.stationaryPipePressure pAtm 1 - G.stationaryPipePressure pAtm 1) 0 / G.ρ)
  simp

/-- For arbitrary `C^1` variable areas in `WellboreGeometry` and any drag laws vanishing at zero
relative velocity, `(0, stationaryState pAtm)` is a classical `IsPhysicalPDESolution` on
`(0, 1) × (0, T)` and satisfies both open- and closed-pipe BCs. -/
theorem stationaryState_isPhysicalPDESolution {n₁ n₂ : ℕ} {Dp Da Db : ℝ → ℝ → ℝ}
    (hDp : ∀ z ∈ Ioo (0 : ℝ) 1, Dp 0 z = 0) (hDa : ∀ z ∈ Ioo (0 : ℝ) 1, Da 0 z = 0)
    (hDb : ∀ z ∈ Ioo (0 : ℝ) 1, Db 0 z = 0) (pAtm T Cd Abit : ℝ) :
    G.IsPhysicalPDESolution Dp Da Db (0 : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ)
      (fun z _ ↦ G.stationaryState pAtm z) T ∧
    G.SatisfiesOpenPipeBC (G.stationaryState pAtm) (stationaryInput pAtm) ∧
    G.SatisfiesClosedBitBC (G.stationaryState pAtm) (stationaryInput pAtm) 0 Cd Abit := by
  refine ⟨fun z hz t _ ↦ ?_, (G.stationaryState_satisfiesBC pAtm 0 Cd Abit).1,
    (G.stationaryState_satisfiesBC pAtm 0 Cd Abit).2⟩
  have hρ : G.ρ ≠ 0 := G.hρ.ne'; have hLs : G.Ls ≠ 0 := G.hLs.ne'; have hLb : G.Lb ≠ 0 := G.hLb.ne'
  have hdp_deriv := G.hasDerivAt_stationaryPipePressure pAtm hz
  have hdb_deriv := G.hasDerivAt_stationaryBottomPressure pAtm hz
  have hdp_dz := hdp_deriv.deriv
  have hdb_dz := hdb_deriv.deriv
  let N := fun u ↦ -G.As u * G.stationaryPipePressure pAtm u +
    (G.ρs - G.ρ) * G.Ls * G.grav * ∫ s in u..(1 : ℝ), G.As s * Real.cos (G.θp s)
  have hσ_eq : ∀ u ∈ Icc (0 : ℝ) 1, G.stationaryStress pAtm u = N u / G.As u := fun u hu ↦ by
    have hAu : G.As u ≠ 0 := (G.hAs_pos hu).ne'
    unfold stationaryStress; dsimp only [N]; field_simp [hAu]
  have hnhds : Icc (0 : ℝ) 1 ∈ nhds z := Icc_mem_nhds hz.1 hz.2
  have hAs_ne : G.As z ≠ 0 := (G.hAs_pos (Ioo_subset_Icc_self hz)).ne'
  have hAs := ((G.hAs_c1.differentiableOn one_ne_zero).differentiableAt hnhds).hasDerivAt
  have hN := (hAs.neg.mul hdp_deriv).add
    ((hasDerivAt_integral_to_one G.As_mul_cos_θp_cont hz).const_mul
      ((G.ρs - G.ρ) * G.Ls * G.grav))
  have hσ_diff : DifferentiableAt ℝ (G.stationaryStress pAtm) z := by
    have hev : G.stationaryStress pAtm =ᶠ[nhds z] fun u ↦ N u / G.As u := by
      filter_upwards [hnhds] with u hu using hσ_eq u hu
    exact ((hN.div hAs hAs_ne).congr_of_eventuallyEq hev).differentiableAt
  have hu_diff : ∀ m : Fin 8, DifferentiableAt ℝ (fun ζ ↦ G.stationaryState pAtm ζ m) z := by
    intro m; fin_cases m
    · exact hdp_deriv.differentiableAt
    · exact differentiableAt_const _
    · exact hdp_deriv.differentiableAt
    · exact differentiableAt_const _
    · exact hdb_deriv.differentiableAt
    · exact differentiableAt_const _
    · exact hσ_diff
    · exact differentiableAt_const _
  let c0 := hasDerivAt_const t (0 : ℝ)
  refine ⟨hu_diff, fun h ↦ absurd rfl h,
    by simpa [stationaryState] using hasDerivAt_const t _, c0.congr_deriv ?_,
    by simpa [stationaryState] using hasDerivAt_const t _, c0.congr_deriv ?_,
    by simpa [stationaryState] using hasDerivAt_const t _, c0.congr_deriv ?_,
    by simpa [stationaryState] using hasDerivAt_const t _, c0.congr_deriv ?_⟩
  · change 0 = -(G.Ap z / (G.ρ * G.Ls)) * deriv (G.stationaryPipePressure pAtm) z +
      (G.Ap z * G.grav * Real.cos (G.θp z) - G.Ap z / G.ρ * Dp ((0 : ℝ) / G.Ap z - 0) z)
    rw [hdp_dz]; simp only [zero_div, sub_zero, hDp z hz, mul_zero]; field_simp [hρ, hLs]; ring
  · change 0 = -(G.Aa z / (G.ρ * G.Ls)) * deriv (G.stationaryPipePressure pAtm) z +
      (G.Aa z * G.grav * Real.cos (G.θp z) - G.Aa z / G.ρ *
        (G.dai z / (G.dao z + G.dai z) * Da ((0 : ℝ) / G.Aa z - _ * 0) z +
          G.dao z / (G.dao z + G.dai z) * Da ((0 : ℝ) / G.Aa z - _ * 0) z))
    rw [hdp_dz]; simp only [zero_div, mul_zero, sub_zero, hDa z hz, add_zero]
    field_simp [hρ, hLs]; ring
  · change 0 = -(G.Ab z / (G.ρ * G.Lb)) * deriv (G.stationaryBottomPressure pAtm) z +
      (G.Ab z * G.grav * Real.cos (G.θb z) - G.Ab z / G.ρ * Db ((0 : ℝ) / G.Ab z) z)
    rw [hdb_dz]; simp only [zero_div, hDb z hz, mul_zero, sub_zero]; field_simp [hρ, hLb]; ring
  · change 0 = 1 / (G.ρs * G.Ls) * deriv (G.stationaryStress pAtm) z +
      G.sourceString Dp Da (0 : FrBDIdx n₁ n₂ → ℝ) (G.stationaryState pAtm z) z
    rw [stationaryState, G.axial_residual_of_quotient pAtm hz (hDp z hz) (hDa z hz) hσ_eq hN]
    dsimp; ring

private lemma exp_neg_two_alpha4 {z ζ : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    Real.exp (-2 * G.alpha4 z ζ) = G.As ζ / G.As z := by
  have hmul : -2 * G.alpha4 z ζ = -Real.log (G.As z / G.As ζ) := by unfold alpha4; ring
  rw [hmul, ← Real.log_inv, inv_div, Real.exp_log (div_pos (G.hAs_pos hζ) (G.hAs_pos hz))]

/-- When `A_s` is constant on `[0, 1]`, `stationaryStress` agrees with `paperStationaryStress`. -/
theorem stationaryStress_eq_paperStationaryStress_of_const_As
    (hAs_const : ∀ z ∈ Icc (0 : ℝ) 1, G.As z = G.As 1) (pAtm : ℝ) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) : G.stationaryStress pAtm z = G.paperStationaryStress pAtm z := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hAs1_ne : G.As 1 ≠ 0 := (G.hAs_pos h1).ne'
  have hint_paper : (∫ ζ in z..(1 : ℝ), Real.exp (-2 * G.alpha4 z ζ) * Real.cos (G.θp ζ)) =
      ∫ ζ in z..(1 : ℝ), Real.cos (G.θp ζ) :=
    intervalIntegral.integral_congr fun ζ hζ ↦ by
      rw [uIcc_of_le hz.2] at hζ
      rw [G.exp_neg_two_alpha4 hz ⟨hz.1.trans hζ.1, hζ.2⟩, hAs_const z hz,
        hAs_const ζ ⟨hz.1.trans hζ.1, hζ.2⟩, div_self hAs1_ne, one_mul]
  have hint_stat : (∫ ζ in z..(1 : ℝ), G.As ζ * Real.cos (G.θp ζ)) =
      G.As 1 * ∫ ζ in z..(1 : ℝ), Real.cos (G.θp ζ) := by
    rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun ζ hζ ↦ by
      rw [uIcc_of_le hz.2] at hζ; rw [hAs_const ζ ⟨hz.1.trans hζ.1, hζ.2⟩]
  have hp_adj : G.stationaryPipePressure pAtm 1 - G.stationaryPipePressure pAtm z =
      G.ρ * G.Ls * G.grav * ∫ ζ in z..(1 : ℝ), Real.cos (G.θp ζ) := by
    unfold stationaryPipePressure
    have h0z := (G.cos_θp_cont.mono
      (by rw [uIcc_of_le hz.1]; exact Icc_subset_Icc_right hz.2)).intervalIntegrable (μ := volume)
    have hz1 := (G.cos_θp_cont.mono
      (by rw [uIcc_of_le hz.2]; exact Icc_subset_Icc_left hz.1)).intervalIntegrable (μ := volume)
    rw [← intervalIntegral.integral_add_adjacent_intervals h0z hz1]; ring
  unfold stationaryStress paperStationaryStress
  rw [G.exp_neg_two_alpha4 hz h1, hAs_const z hz, div_self hAs1_ne, hint_paper, hint_stat]
  field_simp [hAs1_ne]; linear_combination hp_adj
/-- Exact interior axial-momentum residual `p_p^*(z) A_s'(z) / (ρ_s A_s(z) L_s)` of
`paperStationaryState` on `(0, 1)`. -/
theorem paperStationaryStress_axial_residual {n₁ n₂ : ℕ} {Dp Da : ℝ → ℝ → ℝ} (pAtm : ℝ) {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) (hDp : Dp 0 z = 0) (hDa : Da 0 z = 0) :
    1 / (G.ρs * G.Ls) * deriv (G.paperStationaryStress pAtm) z +
        G.sourceString Dp Da (0 : FrBDIdx n₁ n₂ → ℝ) (G.paperStationaryState pAtm z) z =
      G.stationaryPipePressure pAtm z * deriv G.As z / (G.ρs * G.As z * G.Ls) := by
  let N := fun u ↦ -G.stationaryPipePressure pAtm 1 * G.As 1 +
    G.ρs * G.Ls * G.grav * ∫ ζ in u..(1 : ℝ), G.As ζ * Real.cos (G.θp ζ)
  have hpaper_eq : ∀ u ∈ Icc (0 : ℝ) 1, G.paperStationaryStress pAtm u = N u / G.As u := by
    intro u hu; have hAu_ne : G.As u ≠ 0 := (G.hAs_pos hu).ne'
    have hint : (∫ ζ in u..(1 : ℝ), Real.exp (-2 * G.alpha4 u ζ) * Real.cos (G.θp ζ)) =
        (1 / G.As u) * ∫ ζ in u..(1 : ℝ), G.As ζ * Real.cos (G.θp ζ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
      rw [uIcc_of_le hu.2] at hζ; rw [G.exp_neg_two_alpha4 hu ⟨hu.1.trans hζ.1, hζ.2⟩]; ring
    unfold paperStationaryStress
    rw [G.exp_neg_two_alpha4 hu ⟨zero_le_one, le_rfl⟩, hint]; dsimp only [N]; field_simp [hAu_ne]
  have hN := ((hasDerivAt_integral_to_one G.As_mul_cos_θp_cont hz).const_mul
    (G.ρs * G.Ls * G.grav)).const_add (-G.stationaryPipePressure pAtm 1 * G.As 1)
  rw [paperStationaryState, G.axial_residual_of_quotient pAtm hz hDp hDa hpaper_eq hN]; ring

end WellboreGeometry

/-! ### 4. Tapered vertical wellbore counterexample -/

/-- Nominal constant-area `table1WellboreGeometry` satisfies
`stationaryStress pAtm z = paperStationaryStress pAtm z` on `[0, 1]`. -/
theorem table1_stationaryStress_eq_paperStationaryStress (pAtm : ℝ) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) : table1WellboreGeometry.stationaryStress pAtm z =
      table1WellboreGeometry.paperStationaryStress pAtm z :=
  table1WellboreGeometry.stationaryStress_eq_paperStationaryStress_of_const_As
    (fun _ _ ↦ rfl) pAtm hz
/-- Smoothly tapered vertical `WellboreGeometry` (`θ_p = θ_b = 0`, `d_p(z) = 1`,
`d_{a,i}(z) = 2 + z`, `d_{a,o}(z) = 4`, with `A_s'(z) > 0` on `[0, 1]`). -/
def taperedWellboreGeometry : WellboreGeometry where
  Ls := 1; Lb := 1; β := 1; ρ := 1; E := 1; ρs := 2; grav := 1
  dp := fun _ ↦ 1; dai := fun z ↦ 2 + z; dao := fun _ ↦ 4; db := fun _ ↦ 4
  Aa := fun z ↦ (Real.pi / 4) * (16 - (2 + z) ^ 2); Ab := fun _ ↦ 4 * Real.pi
  θp := fun _ ↦ 0; θb := fun _ ↦ 0
  hLs := zero_lt_one; hLb := zero_lt_one; hβ := zero_lt_one; hρ := zero_lt_one
  hE := zero_lt_one; hρs := zero_lt_two; hdp_pos := fun _ _ ↦ zero_lt_one
  hdai_gt_dp := fun z hz ↦ by linarith [hz.1]
  hdao_gt_dai := fun z hz ↦ by linarith [hz.2]
  hdb_pos := fun _ _ ↦ by norm_num
  hAa_pos := fun z hz ↦ by
    have hdiff : 0 < 16 - (2 + z) ^ 2 := by nlinarith [hz.1, hz.2]
    positivity [Real.pi_pos]
  hAb_pos := fun _ _ ↦ by positivity [Real.pi_pos]
  hdp_c1 := contDiffOn_const; hdai_c1 := contDiffOn_const.add contDiffOn_id
  hdao_c1 := contDiffOn_const; hdb_c1 := contDiffOn_const
  hAa_c1 := contDiffOn_const.mul (contDiffOn_const.sub ((contDiffOn_const.add contDiffOn_id).pow 2))
  hAb_c1 := contDiffOn_const; hθp_cont := continuousOn_const; hθb_cont := continuousOn_const
/-- On `taperedWellboreGeometry` with any positive atmospheric pressure `pAtm > 0`
(`manuscript.tex:455`) and zero drag at rest, `paperStationaryStress pAtm` has strictly positive
axial residual at `z = 1 / 2` (so `paperStationaryState pAtm` is not a stationary PDE solution on
`(0, 1) × (0, T)` for `T > 0`), whereas `stationaryState pAtm` satisfies all eight stationary PDEs
and both open- and closed-pipe boundary conditions. -/
theorem tapered_paperStationaryStress_not_equilibrium {n₁ n₂ : ℕ} {Dp Da Db : ℝ → ℝ → ℝ}
    (hDp : ∀ z ∈ Ioo (0 : ℝ) 1, Dp 0 z = 0) (hDa : ∀ z ∈ Ioo (0 : ℝ) 1, Da 0 z = 0)
    (hDb : ∀ z ∈ Ioo (0 : ℝ) 1, Db 0 z = 0) {pAtm : ℝ} (hpAtm : 0 < pAtm) {T : ℝ} (hT : 0 < T)
    (Cd Abit : ℝ) :
    1 / (taperedWellboreGeometry.ρs * taperedWellboreGeometry.Ls) *
        deriv (taperedWellboreGeometry.paperStationaryStress pAtm) (1 / 2) +
      taperedWellboreGeometry.sourceString Dp Da (0 : FrBDIdx n₁ n₂ → ℝ)
        (taperedWellboreGeometry.paperStationaryState pAtm (1 / 2)) (1 / 2) ≠ 0 ∧
    ¬taperedWellboreGeometry.IsPhysicalPDESolution Dp Da Db (0 : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ)
        (fun z _ ↦ taperedWellboreGeometry.paperStationaryState pAtm z) T ∧
    taperedWellboreGeometry.IsPhysicalPDESolution Dp Da Db (0 : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ)
        (fun z _ ↦ taperedWellboreGeometry.stationaryState pAtm z) T ∧
    taperedWellboreGeometry.SatisfiesOpenPipeBC
        (taperedWellboreGeometry.stationaryState pAtm) (WellboreGeometry.stationaryInput pAtm) ∧
    taperedWellboreGeometry.SatisfiesClosedBitBC
        (taperedWellboreGeometry.stationaryState pAtm) (WellboreGeometry.stationaryInput pAtm) 0 Cd
        Abit := by
  let G := taperedWellboreGeometry
  have hz : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hres := G.paperStationaryStress_axial_residual (n₁ := n₁) (n₂ := n₂) pAtm hz
    (hDp (1 / 2) hz) (hDa (1 / 2) hz)
  have hp_pos : 0 < G.stationaryPipePressure pAtm (1 / 2) := by
    have hval : G.stationaryPipePressure pAtm (1 / 2) = pAtm + 1 / 2 := by
      simp [G, taperedWellboreGeometry, WellboreGeometry.stationaryPipePressure]
    linarith
  have hdAs : deriv G.As (1 / 2) = 5 * Real.pi / 4 := by
    have hAs_eq : G.As = fun z ↦ (Real.pi / 4) * ((2 + z) * (2 + z)) - Real.pi / 4 := by
      ext z; change (Real.pi / 4) * (2 + z) ^ 2 - (Real.pi / 4) * 1 ^ 2 = _; ring
    rw [hAs_eq]
    have ht1 : HasDerivAt (fun z : ℝ ↦ 2 + z) 1 (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_add 2
    exact (((ht1.mul ht1).const_mul (Real.pi / 4)).sub
      (hasDerivAt_const (1 / 2 : ℝ) (Real.pi / 4))).deriv.trans (by ring)
  have hne : 1 / (G.ρs * G.Ls) * deriv (G.paperStationaryStress pAtm) (1 / 2) +
      G.sourceString Dp Da (0 : FrBDIdx n₁ n₂ → ℝ) (G.paperStationaryState pAtm (1 / 2)) (1 / 2) ≠
        0 := by
    rw [hres, hdAs]
    exact (div_pos (mul_pos hp_pos (by positivity [Real.pi_pos]))
      (mul_pos (mul_pos G.hρs (G.hAs_pos (Ioo_subset_Icc_self hz))) G.hLs)).ne'
  obtain ⟨hphys, hopen, hclosed⟩ := G.stationaryState_isPhysicalPDESolution
    (n₁ := n₁) (n₂ := n₂) hDp hDa hDb pAtm T Cd Abit
  refine ⟨hne, fun hsol ↦ hne ?_, hphys, hopen, hclosed⟩
  exact (hsol (1 / 2) hz (T / 2) ⟨by linarith, by linarith⟩).2.2.2.2.2.2.2.2.2.unique
    (hasDerivAt_const (T / 2) _)

end Papers.arxiv_2610_22189
