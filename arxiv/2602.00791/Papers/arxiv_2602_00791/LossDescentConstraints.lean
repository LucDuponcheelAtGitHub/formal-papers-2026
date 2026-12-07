module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahryar Zehtabi, Dong-Jun Han, Seyyedali
   Hosseinalipour, Christopher Brinton, "Sporadic Gradient Tracking over Directed Graphs: A
   Theoretical Perspective on Decentralized Federated Learning", arXiv:2602.00791 (v1),
   https://arxiv.org/abs/2602.00791. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00791.ResolventBounds

/-!
# Repaired Loss Descent Constraints (`Proposition 4.9`) for `Spod-GT`

Repaired `Proposition 4.9` (`lossDescent_constraints_sharp`) guaranteeing uniform positive descent
coefficients `qSharp * maxEta S 0 > 0` across every term of `globalF_expanded` (`Eq. (40)`) for
`arXiv:2602.00791v1`.

## Main declarations

* `lossGamma1`, `tauHatSharpB`, `rHatSharpB`, `quadLossCoeffSharp`, `remCoeff`,
  `lrBoundLossSharp`, `qSharp`: repaired `Proposition 4.9` parameters and step-size threshold.
* `lossDescent_constraints_sharp`: lower bounds every gradient-norm descent coefficient in
  `globalF_expanded` (`Eq. (40)`) by `qSharp * maxEta S 0 > 0`.

## Source correspondence

Corresponds to `example_paper.tex` (`Proposition 4.9`) and `appendix.tex`
(`Appendix G.2`, proof of `Proposition 4.9`).

## Formalization Notes

* Replaces `∑ Ψ^t ≤ (1 - ρ_Ψ)⁻¹` with `finTwo_resolvent_bounds` on `(I - Ψ'^(0))⁻¹`.
* Replaces `κ₈ ≤ max(φ̂) κ₄` and `κ₉` with explicit repaired bounds on `psiMatSharp`,
  `psi0VecSharp`, `gamma0Sharp`, and `gammaVecSharp` avoiding division by `ρ̃_B = 0`.
* Restores `min(φ̂_i π̂_i)` and `Γ₁ Γ₃ max(φ̂)` inside `p_i`, `B_i`, and `τ̂'_B`.
  See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section RepairedProp411

variable {m n : ℕ} {P : DecentralizedLoss m n} (G : GradDiversity P) {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)
  (R_A : Matrix.DirectedRouting M.A) (R_B : Matrix.DirectedRouting M.B)

/-- Repaired `Γ₁` parameter of `Proposition 4.9` matching `min(φ̂_i π̂_i)` and the exact
`(1 - ρ̃_B)⁻¹` resolvent row bound. -/
@[expose]
def lossGamma1 (Γ₂ : ℝ) : ℝ :=
  1 + (2048 / 3) * (Γ₂ * kappa7Sharp S R_B) / ((m : ℝ) * (1 - rhoTildeB S R_B))

lemma lossGamma1_def (Γ₂ : ℝ) :
    lossGamma1 S R_B Γ₂ =
      1 + (2048 / 3) * (Γ₂ * kappa7Sharp S R_B) / ((m : ℝ) * (1 - rhoTildeB S R_B)) := rfl

lemma one_lt_lossGamma1 (hB : rhoTildeB S R_B < 1) {Γ₂ : ℝ} (hΓ₂ : 1 < Γ₂) :
    1 < lossGamma1 S R_B Γ₂ := by
  have hm0 : (0 : ℝ) < m := by have hm := M.hm; exact_mod_cast (by omega : 0 < m)
  have hk7 := kappa7Sharp_pos S R_B hB
  rw [lossGamma1_def]
  have hpos : 0 < (2048 / 3 : ℝ) * (Γ₂ * kappa7Sharp S R_B) / ((m : ℝ) * (1 - rhoTildeB S R_B)) :=
    div_pos (mul_pos (by norm_num) (mul_pos (by linarith) hk7)) (mul_pos hm0 (sub_pos.mpr hB))
  linarith

/-- Repaired sporadic threshold `τ̂'_B` of `Proposition 4.9` with
`min(φ̂_i π̂_i) / (max(φ̂_i) Γ₁ Γ₃)`. -/
@[expose]
def tauHatSharpB (Γ₁ Γ₃ : ℝ) : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  let maxB := Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦ M.B e.1 e.2
  let wMin := Matrix.minVecEntry fun i ↦ phiHat S i * piHat S i
  let phiMax := Matrix.maxVecEntry (phiHat S)
  (2 * (m : ℝ) / (9 * ((m : ℝ) - 1) * kappa2 G S * Γ₁ * Γ₃ * maxB ^ 2)) *
    ((wMin * Matrix.minVecEntry (piHat S)) / (phiMax * Matrix.maxVecEntry (piHat S)))

lemma tauHatSharpB_def (Γ₁ Γ₃ : ℝ) : tauHatSharpB G S Γ₁ Γ₃ =
    have : NeZero m := ⟨by have hm := M.hm; omega⟩
    let maxB := Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦ M.B e.1 e.2
    let wMin := Matrix.minVecEntry fun i ↦ phiHat S i * piHat S i
    let phiMax := Matrix.maxVecEntry (phiHat S)
    (2 * (m : ℝ) / (9 * ((m : ℝ) - 1) * kappa2 G S * Γ₁ * Γ₃ * maxB ^ 2)) *
      ((wMin * Matrix.minVecEntry (piHat S)) / (phiMax * Matrix.maxVecEntry (piHat S))) := rfl

/-- Repaired threshold probability `r̂'_B = (1 + √max(0, 1 - τ̂'_B)) / 2` in `[1/2, 1)`. -/
@[expose]
def rHatSharpB (Γ₁ Γ₃ : ℝ) : ℝ :=
  (1 + Real.sqrt (max 0 (1 - tauHatSharpB G S Γ₁ Γ₃))) / 2

lemma rHatSharpB_def (Γ₁ Γ₃ : ℝ) : rHatSharpB G S Γ₁ Γ₃ =
    (1 + Real.sqrt (max 0 (1 - tauHatSharpB G S Γ₁ Γ₃))) / 2 := rfl

lemma tauHatSharpB_pos {Γ₁ Γ₃ : ℝ} (hΓ₁ : 0 < Γ₁) (hΓ₃ : 0 < Γ₃) :
    0 < tauHatSharpB G S Γ₁ Γ₃ := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hm0 : (0 : ℝ) < m := by have hm := M.hm; exact_mod_cast (by omega : 0 < m)
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm : (2 : ℝ) ≤ m := by exact_mod_cast M.hm
    linarith
  have hk2 : 0 < kappa2 G S := by linarith [kappa2_ge_three G S]
  have hmaxB : 0 < Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦ M.B e.1 e.2 :=
    (M.B_diag_pos 0).trans_le
      (Finset.le_sup' (f := fun e : Fin m × Fin m ↦ M.B e.1 e.2) (Finset.mem_univ (0, 0)))
  have hwMin : 0 < Matrix.minVecEntry fun i ↦ phiHat S i * piHat S i :=
    Matrix.minVecEntry_pos_of_pos fun i ↦ mul_pos (phiHat_pos S i) (piHat_pos S i)
  have hpiMin := Matrix.minVecEntry_pos_of_pos (piHat_pos S)
  have hphiMax := Matrix.maxVecEntry_pos_of_pos (phiHat_pos S)
  have hpiMax := Matrix.maxVecEntry_pos_of_pos (piHat_pos S)
  rw [tauHatSharpB_def]; positivity

lemma rHatSharpB_mem_Ico {Γ₁ Γ₃ : ℝ} (hΓ₁ : 0 < Γ₁) (hΓ₃ : 0 < Γ₃) :
    rHatSharpB G S Γ₁ Γ₃ ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  have hτ := tauHatSharpB_pos G S hΓ₁ hΓ₃
  rw [rHatSharpB_def]
  refine ⟨by linarith [Real.sqrt_nonneg (max 0 (1 - tauHatSharpB G S Γ₁ Γ₃))], ?_⟩
  have hlt : max 0 (1 - tauHatSharpB G S Γ₁ Γ₃) < 1 := max_lt zero_lt_one (by linarith)
  have hs : Real.sqrt (max 0 (1 - tauHatSharpB G S Γ₁ Γ₃)) < 1 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by simpa using hlt)
  linarith

/-- Total quadratic-in-`η_max` coefficient in `gamma0Sharp - (psi0VecSharp ᵥ* R) ⬝ᵥ gammaVecSharp`
under the `H₀ = lrBoundSharp / √2` cap. -/
@[expose]
def quadLossCoeffSharp : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  let H0 := lrBoundSharp S R_A R_B / Real.sqrt 2
  let phiMax := Matrix.maxVecEntry (phiHat S)
  let lin02 := 3 * phiMax * rhoTildeB S R_B / (2 * (m : ℝ))
  let d21 := kappa7Sharp S R_B * (2 * kappa4Sharp S + (m : ℝ) * kappa5Sharp S * rho0A S) +
    cB0 S R_B * (m : ℝ) * kappa1 S
  let r00 := 8 / (1 - rhoTildeA S R_A)
  let r11 := 16 / (1 - rhoTildeB S R_B)
  let r10 := 64 * d21 / ((1 - rhoTildeA S R_A) * (1 - rhoTildeB S R_B))
  let r01c := 64 * kappa6 S R_A * kappa3 S / ((1 - rhoTildeA S R_A) * (1 - rhoTildeB S R_B))
  let psi01Cap := (1 + 3 * rho0B S) / 2 * kappa1 S * phiMax * H0 +
    (globalLip P / 2) * (rho0A S + (m : ℝ) * kappa1 S * kappa3 S * H0 ^ 2)
  let psi02Cap := lin02 * H0 + (globalLip P / 2) * kappa3 S * H0 ^ 2
  let g1c := (m : ℝ) ^ 2 * kappa2 G S * kappa6 S R_A * kappa3 S
  let g2EtaCoeff := kappa7Sharp S R_B * kappa4Sharp S * g1c +
    (m : ℝ) * kappa7Sharp S R_B * kappa5Sharp S * kappa3 S * kappa2 G S
  let g2Cap := 4 * (m : ℝ) * kappa7Sharp S R_B * avgMixed1 G S +
    cB0 S R_B * (m : ℝ) ^ 2 * kappa2 G S + g2EtaCoeff * H0 ^ 2
  (globalLip P / 2) * (m : ℝ) ^ 2 * kappa2 G S * kappa3 S +
    psi01Cap * r00 * g1c + psi02Cap * r10 * g1c + psi01Cap * r01c * g2Cap +
    lin02 * H0 * r11 * g2EtaCoeff + (globalLip P / 2) * kappa3 S * r11 * g2Cap

lemma quadLossCoeffSharp_def : quadLossCoeffSharp G S R_A R_B =
    have : NeZero m := ⟨by have hm := M.hm; omega⟩
    let H0 := lrBoundSharp S R_A R_B / Real.sqrt 2
    let phiMax := Matrix.maxVecEntry (phiHat S)
    let lin02 := 3 * phiMax * rhoTildeB S R_B / (2 * (m : ℝ))
    let d21 := kappa7Sharp S R_B * (2 * kappa4Sharp S + (m : ℝ) * kappa5Sharp S * rho0A S) +
      cB0 S R_B * (m : ℝ) * kappa1 S
    let r00 := 8 / (1 - rhoTildeA S R_A)
    let r11 := 16 / (1 - rhoTildeB S R_B)
    let r10 := 64 * d21 / ((1 - rhoTildeA S R_A) * (1 - rhoTildeB S R_B))
    let r01c := 64 * kappa6 S R_A * kappa3 S / ((1 - rhoTildeA S R_A) * (1 - rhoTildeB S R_B))
    let psi01Cap := (1 + 3 * rho0B S) / 2 * kappa1 S * phiMax * H0 +
      (globalLip P / 2) * (rho0A S + (m : ℝ) * kappa1 S * kappa3 S * H0 ^ 2)
    let psi02Cap := lin02 * H0 + (globalLip P / 2) * kappa3 S * H0 ^ 2
    let g1c := (m : ℝ) ^ 2 * kappa2 G S * kappa6 S R_A * kappa3 S
    let g2EtaCoeff := kappa7Sharp S R_B * kappa4Sharp S * g1c +
      (m : ℝ) * kappa7Sharp S R_B * kappa5Sharp S * kappa3 S * kappa2 G S
    let g2Cap := 4 * (m : ℝ) * kappa7Sharp S R_B * avgMixed1 G S +
      cB0 S R_B * (m : ℝ) ^ 2 * kappa2 G S + g2EtaCoeff * H0 ^ 2
    (globalLip P / 2) * (m : ℝ) ^ 2 * kappa2 G S * kappa3 S +
      psi01Cap * r00 * g1c + psi02Cap * r10 * g1c + psi01Cap * r01c * g2Cap +
      lin02 * H0 * r11 * g2EtaCoeff + (globalLip P / 2) * kappa3 S * r11 * g2Cap := rfl

lemma quadLossCoeffSharp_pos (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1) :
    0 < quadLossCoeffSharp G S R_A R_B := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hm0 : (0 : ℝ) < m := by have hm := M.hm; exact_mod_cast (by omega : 0 < m)
  have hL := globalLip_pos (by have hm := M.hm; omega) P
  have hH0 : 0 < lrBoundSharp S R_A R_B / Real.sqrt 2 :=
    div_pos (lrBoundSharp_pos S R_A R_B hA hB) (Real.sqrt_pos.mpr zero_lt_two)
  have hphiMax := Matrix.maxVecEntry_pos_of_pos (phiHat_pos S)
  have hk1 := kappa1_pos S; have hk2 : 0 < kappa2 G S := by linarith [kappa2_ge_three G S]
  have hk3 := kappa3_pos S; have hk4s := kappa4Sharp_pos S; have hk5s := kappa5Sharp_pos S
  have hk6 := kappa6_pos S R_A hA; have hk7s := kappa7Sharp_pos S R_B hB
  have hrA := sub_pos.mpr hA; have hrB := sub_pos.mpr hB
  have hr0A := rho0A_nonneg S; have hr0B := rho0B_nonneg S; have hcB := cB0_nonneg S R_B
  have hrtB := rhoTildeB_nonneg S R_B; have hm1 := avgMixed1_nonneg G S
  rw [quadLossCoeffSharp_def]; dsimp only
  iterate 5 refine add_pos_of_pos_of_nonneg ?_ (by positivity)
  positivity

/-- Remaining linear descent factor `(m^2 / 2) (1 - 1 / Γ₁) (1 / Γ₃) min(φ̂_i π̂_i)`. -/
@[expose]
def remCoeff (Γ₂ Γ₃ : ℝ) : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  ((m : ℝ) ^ 2 / 2) * (1 - 1 / lossGamma1 S R_B Γ₂) * (1 / Γ₃) *
    Matrix.minVecEntry (fun i ↦ phiHat S i * piHat S i)

lemma remCoeff_def (Γ₂ Γ₃ : ℝ) : remCoeff S R_B Γ₂ Γ₃ =
    have : NeZero m := ⟨by have hm := M.hm; omega⟩
    ((m : ℝ) ^ 2 / 2) * (1 - 1 / lossGamma1 S R_B Γ₂) * (1 / Γ₃) *
      Matrix.minVecEntry (fun i ↦ phiHat S i * piHat S i) := rfl

/-- Repaired learning-rate bound for `Proposition 4.9`. -/
@[expose]
def lrBoundLossSharp (Γ₂ Γ₃ : ℝ) : ℝ :=
  min (lrBoundSharp S R_A R_B / Real.sqrt 2)
    (remCoeff S R_B Γ₂ Γ₃ / (4 * Γ₂ * quadLossCoeffSharp G S R_A R_B))

lemma lrBoundLossSharp_def (Γ₂ Γ₃ : ℝ) : lrBoundLossSharp G S R_A R_B Γ₂ Γ₃ =
    min (lrBoundSharp S R_A R_B / Real.sqrt 2)
      (remCoeff S R_B Γ₂ Γ₃ / (4 * Γ₂ * quadLossCoeffSharp G S R_A R_B)) := rfl

/-- Descent slope factor `q = (1 - 1 / Γ₂) remCoeff` of `Proposition 4.9`. -/
@[expose]
def qSharp (Γ₂ Γ₃ : ℝ) : ℝ := (1 - 1 / Γ₂) * remCoeff S R_B Γ₂ Γ₃

lemma qSharp_def (Γ₂ Γ₃ : ℝ) :
    qSharp S R_B Γ₂ Γ₃ = (1 - 1 / Γ₂) * remCoeff S R_B Γ₂ Γ₃ := rfl

lemma remCoeff_pos (hB : rhoTildeB S R_B < 1) {Γ₂ Γ₃ : ℝ} (hΓ₂ : 1 < Γ₂) (hΓ₃ : 1 < Γ₃) :
    0 < remCoeff S R_B Γ₂ Γ₃ := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hm0 : (0 : ℝ) < m := by have hm := M.hm; exact_mod_cast (by omega : 0 < m)
  have hΓ₁ := one_lt_lossGamma1 S R_B hB hΓ₂
  have hwMin : 0 < Matrix.minVecEntry fun i ↦ phiHat S i * piHat S i :=
    Matrix.minVecEntry_pos_of_pos fun i ↦ mul_pos (phiHat_pos S i) (piHat_pos S i)
  have h1 : 0 < 1 - 1 / lossGamma1 S R_B Γ₂ := sub_pos.mpr ((div_lt_one (by linarith)).mpr hΓ₁)
  rw [remCoeff_def]; positivity

lemma lrBoundLossSharp_pos (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1)
    {Γ₂ Γ₃ : ℝ} (hΓ₂ : 1 < Γ₂) (hΓ₃ : 1 < Γ₃) :
    0 < lrBoundLossSharp G S R_A R_B Γ₂ Γ₃ := by
  rw [lrBoundLossSharp_def]
  exact lt_min (div_pos (lrBoundSharp_pos S R_A R_B hA hB) (Real.sqrt_pos.mpr zero_lt_two))
    (div_pos (remCoeff_pos S R_B hB hΓ₂ hΓ₃)
      (mul_pos (mul_pos (by norm_num) (by linarith)) (quadLossCoeffSharp_pos G S R_A R_B hA hB)))

lemma qSharp_pos (hB : rhoTildeB S R_B < 1) {Γ₂ Γ₃ : ℝ} (hΓ₂ : 1 < Γ₂) (hΓ₃ : 1 < Γ₃) :
    0 < qSharp S R_B Γ₂ Γ₃ := by
  rw [qSharp_def]
  exact mul_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr hΓ₂))
    (remCoeff_pos S R_B hB hΓ₂ hΓ₃)

private lemma eta_pos_and_avg_ge {Γ₃ : ℝ} (hΓ₃ : 1 < Γ₃)
    (hhet : ∀ i, 1 / Γ₃ ≤ avgFin (S.η 0) / S.η 0 i) :
    (∀ i, 0 < S.η 0 i) ∧ 0 < maxEta S 0 ∧ (1 / Γ₃) * maxEta S 0 ≤ avgFin (S.η 0) := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hpos : ∀ i, 0 < S.η 0 i := fun i ↦ by
    rcases eq_or_lt_of_le (S.η_nonneg 0 i) with h0 | hlt
    · exfalso
      have hhet_i := hhet i
      rw [← h0, div_zero] at hhet_i
      have h13 : (0 : ℝ) < 1 / Γ₃ := by positivity
      linarith
    · exact hlt
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ :
    Finset (Fin m)).Nonempty) (S.η 0)
  have hmax_eq : maxEta S 0 = S.η 0 i₀ := by rw [maxEta_def, Matrix.maxVecEntry_def, ← hi₀]
  have hmax_pos : 0 < maxEta S 0 := hmax_eq ▸ hpos i₀
  have havg : (1 / Γ₃) * maxEta S 0 ≤ avgFin (S.η 0) := by
    rw [hmax_eq]
    exact (le_div_iff₀ (hpos i₀)).mp (hhet i₀)
  exact ⟨hpos, hmax_pos, havg⟩

private lemma avg_bounds_under_prop411 {Γ₁ Γ₃ : ℝ} (hΓ₁ : 1 < Γ₁) (hΓ₃ : 1 < Γ₃)
    (hp : ∀ i, 1 - (m : ℝ) * (@Matrix.minVecEntry (Fin m) _ ⟨⟨0, by have hm := M.hm; omega⟩⟩
        fun j ↦ phiHat S j * piHat S j) /
      (9 * Γ₁ * Γ₃ * (@Matrix.maxVecEntry (Fin m) _ ⟨⟨0, by have hm := M.hm; omega⟩⟩
        (phiHat S)) * G.δ₁ i ^ 2) ≤ S.p i)
    (hB_sz : ∀ i, (S.D i : ℝ) / (1 + (m : ℝ) * (@Matrix.minVecEntry (Fin m) _
        ⟨⟨0, by have hm := M.hm; omega⟩⟩ fun j ↦ phiHat S j * piHat S j) /
      (6 * Γ₁ * Γ₃ * (@Matrix.maxVecEntry (Fin m) _ ⟨⟨0, by have hm := M.hm; omega⟩⟩
        (phiHat S)) * S.σ₁ i ^ 2) * S.D i) ≤ S.B i)
    (hpHat : ∀ i j, rHatSharpB G S Γ₁ Γ₃ ≤ S.pHat i j) :
    let wMin := @Matrix.minVecEntry (Fin m) _ ⟨⟨0, by have hm := M.hm; omega⟩⟩
      fun j ↦ phiHat S j * piHat S j
    let phiMax := @Matrix.maxVecEntry (Fin m) _ ⟨⟨0, by have hm := M.hm; omega⟩⟩ (phiHat S)
    avgSigma1Sq S ≤ (m : ℝ) * wMin / (6 * Γ₁ * Γ₃ * phiMax) ∧
      avgDelta1Sq G S ≤ (m : ℝ) * wMin / (9 * Γ₁ * Γ₃ * phiMax) ∧
      3 * rho0B S * kappa2 G S ≤ (m : ℝ) * wMin / (3 * Γ₁ * Γ₃ * phiMax) := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hm0 : (0 : ℝ) < m := by have hm := M.hm; exact_mod_cast (by omega : 0 < m)
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm : (2 : ℝ) ≤ m := by exact_mod_cast M.hm
    linarith
  set wMin := Matrix.minVecEntry fun j ↦ phiHat S j * piHat S j
  set phiMax := Matrix.maxVecEntry (phiHat S)
  have hwMin : 0 < wMin :=
    Matrix.minVecEntry_pos_of_pos fun j ↦ mul_pos (phiHat_pos S j) (piHat_pos S j)
  have hphiMax : 0 < phiMax := Matrix.maxVecEntry_pos_of_pos (phiHat_pos S)
  have hpiMin := Matrix.minVecEntry_pos_of_pos (piHat_pos S)
  have hpiMax := Matrix.maxVecEntry_pos_of_pos (piHat_pos S)
  have hk2 : 0 < kappa2 G S := by linarith [kappa2_ge_three G S]
  have hsig : avgSigma1Sq S ≤ (m : ℝ) * wMin / (6 * Γ₁ * Γ₃ * phiMax) := by
    rw [avgSigma1Sq_def, avgFin_def]
    have hpt : ∀ i, S.σ₁ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i) ≤
        (m : ℝ) * wMin / (6 * Γ₁ * Γ₃ * phiMax) := fun i ↦ by
      have hBi_pos : (0 : ℝ) < S.B i := Nat.cast_pos.mpr (S.B_pos i)
      have hDi_pos : (0 : ℝ) < S.D i := Nat.cast_pos.mpr (S.D_pos i)
      have hσ_pos : 0 < S.σ₁ i := S.σ₁_pos i
      set c := (m : ℝ) * wMin / (6 * Γ₁ * Γ₃ * phiMax * S.σ₁ i ^ 2)
      have hc_pos : 0 < c := by positivity
      have h1c : 0 < 1 + c * S.D i := by positivity
      have hB_ge := hB_sz i
      change (S.D i : ℝ) / (1 + c * S.D i) ≤ (S.B i : ℝ) at hB_ge
      have hmul : (S.D i : ℝ) ≤ (S.B i : ℝ) * (1 + c * S.D i) := (div_le_iff₀ h1c).mp hB_ge
      have hsub : (S.D i : ℝ) - (S.B i : ℝ) ≤ c * ((S.B i : ℝ) * S.D i) := by linarith only [hmul]
      have hinv : ((S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i)) ≤ c := by
        have hpos_BD : 0 < (S.B i : ℝ) * S.D i := mul_pos hBi_pos hDi_pos
        have hdiv := (div_le_iff₀ hpos_BD).mpr hsub
        refine hdiv.trans_eq' ?_
        field_simp [hBi_pos.ne', hDi_pos.ne']
      have hσ_c : S.σ₁ i ^ 2 * c = (m : ℝ) * wMin / (6 * Γ₁ * Γ₃ * phiMax) := by
        dsimp [c]; field_simp [hσ_pos.ne', hphiMax.ne']
      have hnn : 0 ≤ S.σ₁ i ^ 2 * ((S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i)) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr hBi_pos.le) (sub_nonneg.mpr
          ((div_le_one hDi_pos).mpr (Nat.cast_le.mpr (S.B_le_D i)))))
      calc S.σ₁ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i)
          = S.p i * (S.σ₁ i ^ 2 * ((S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i))) := by ring
        _ ≤ 1 * (S.σ₁ i ^ 2 * c) :=
            mul_le_mul (S.p_le_one i) (mul_le_mul_of_nonneg_left hinv (sq_nonneg _)) hnn
              zero_le_one
        _ = _ := by rw [one_mul, hσ_c]
    calc (m : ℝ)⁻¹ * ∑ i, S.σ₁ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i)
        ≤ (m : ℝ)⁻¹ * ∑ _ : Fin m, (m : ℝ) * wMin / (6 * Γ₁ * Γ₃ * phiMax) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i)
            (inv_nonneg.mpr hm0.le)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm0.ne']
  have hdel : avgDelta1Sq G S ≤ (m : ℝ) * wMin / (9 * Γ₁ * Γ₃ * phiMax) := by
    rw [avgDelta1Sq_def, avgFin_def]
    have hpt : ∀ i, (1 - S.p i) * G.δ₁ i ^ 2 ≤ (m : ℝ) * wMin / (9 * Γ₁ * Γ₃ * phiMax) :=
      fun i ↦ by
        have hδ_pos : 0 < G.δ₁ i := G.δ₁_pos i
        have hp_i := hp i
        change 1 - (m : ℝ) * wMin / (9 * Γ₁ * Γ₃ * phiMax * G.δ₁ i ^ 2) ≤ S.p i at hp_i
        have h1p : 1 - S.p i ≤ (m : ℝ) * wMin / (9 * Γ₁ * Γ₃ * phiMax * G.δ₁ i ^ 2) := by
          linarith only [hp_i]
        calc (1 - S.p i) * G.δ₁ i ^ 2
            ≤ ((m : ℝ) * wMin / (9 * Γ₁ * Γ₃ * phiMax * G.δ₁ i ^ 2)) * G.δ₁ i ^ 2 :=
              mul_le_mul_of_nonneg_right h1p (sq_nonneg _)
          _ = (m : ℝ) * wMin / (9 * Γ₁ * Γ₃ * phiMax) := by field_simp [hδ_pos.ne']
    calc (m : ℝ)⁻¹ * ∑ i, (1 - S.p i) * G.δ₁ i ^ 2
        ≤ (m : ℝ)⁻¹ * ∑ _ : Fin m, (m : ℝ) * wMin / (9 * Γ₁ * Γ₃ * phiMax) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i)
            (inv_nonneg.mpr hm0.le)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm0.ne']
  have hrho : 3 * rho0B S * kappa2 G S ≤ (m : ℝ) * wMin / (3 * Γ₁ * Γ₃ * phiMax) := by
    set maxB := Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦ M.B e.1 e.2
    have hmaxB : 0 < maxB := (M.B_diag_pos 0).trans_le
      (Finset.le_sup' (f := fun e : Fin m × Fin m ↦ M.B e.1 e.2) (Finset.mem_univ (0, 0)))
    have hp_prod : ∀ i j, S.pHat i j * (1 - S.pHat i j) ≤
        tauHatSharpB G S Γ₁ Γ₃ / 4 := fun i j ↦ by
      have hx_lb : Real.sqrt (max 0 (1 - tauHatSharpB G S Γ₁ Γ₃)) ≤ 2 * S.pHat i j - 1 := by
        have h := hpHat i j
        unfold rHatSharpB at h
        linarith
      have hsq1 : max 0 (1 - tauHatSharpB G S Γ₁ Γ₃) ≤ (2 * S.pHat i j - 1) ^ 2 := by
        calc max 0 (1 - tauHatSharpB G S Γ₁ Γ₃)
            = Real.sqrt (max 0 (1 - tauHatSharpB G S Γ₁ Γ₃)) ^ 2 :=
              (Real.sq_sqrt (le_max_left _ _)).symm
          _ ≤ (2 * S.pHat i j - 1) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) hx_lb 2
      have hsq2 : 1 - tauHatSharpB G S Γ₁ Γ₃ ≤ (2 * S.pHat i j - 1) ^ 2 :=
        (le_max_right _ _).trans hsq1
      linarith only [hsq2, show 4 * (S.pHat i j * (1 - S.pHat i j)) =
        1 - (2 * S.pHat i j - 1) ^ 2 by ring]
    have hsup_le : (Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦
        M.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) ≤
        maxB ^ 2 * (tauHatSharpB G S Γ₁ Γ₃ / 4) := by
      refine Finset.sup'_le Finset.univ_nonempty _ fun e _ ↦ ?_
      have hBe_nn : 0 ≤ M.B e.1 e.2 := Matrix.nonneg_of_mem_colStochastic M.B_colStoch
      have hBe_le : M.B e.1 e.2 ≤ maxB :=
        Finset.le_sup' (f := fun f : Fin m × Fin m ↦ M.B f.1 f.2) (Finset.mem_univ e)
      have hp_nn : 0 ≤ S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2) :=
        mul_nonneg (S.pHat_pos e.1 e.2).le (sub_nonneg.mpr (S.pHat_le_one e.1 e.2))
      calc M.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)
          = M.B e.1 e.2 ^ 2 * (S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) := by ring
        _ ≤ maxB ^ 2 * (tauHatSharpB G S Γ₁ Γ₃ / 4) :=
            mul_le_mul (pow_le_pow_left₀ hBe_nn hBe_le 2) (hp_prod e.1 e.2) hp_nn (sq_nonneg _)
    have hrhoB : rho0B S ≤ (m : ℝ) * wMin / (9 * kappa2 G S * Γ₁ * Γ₃ * phiMax) := by
      rw [rho0B_def]
      calc 2 * ((m : ℝ) - 1) * (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
            Finset.univ.sup' Finset.univ_nonempty (fun e : Fin m × Fin m ↦
              M.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2))
          ≤ 2 * ((m : ℝ) - 1) * (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
              (maxB ^ 2 * (tauHatSharpB G S Γ₁ Γ₃ / 4)) :=
            mul_le_mul_of_nonneg_left hsup_le (by positivity)
        _ = (m : ℝ) * wMin / (9 * kappa2 G S * Γ₁ * Γ₃ * phiMax) := by
            unfold tauHatSharpB
            change 2 * ((m : ℝ) - 1) *
                (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
                (maxB ^ 2 *
                  ((2 * (m : ℝ) / (9 * ((m : ℝ) - 1) * kappa2 G S * Γ₁ * Γ₃ * maxB ^ 2)) *
                    ((wMin * Matrix.minVecEntry (piHat S)) /
                      (phiMax * Matrix.maxVecEntry (piHat S))) / 4)) =
              (m : ℝ) * wMin / (9 * kappa2 G S * Γ₁ * Γ₃ * phiMax)
            field_simp [hm1.ne', hk2.ne', hΓ₁.ne', (by linarith : Γ₃ ≠ 0), hmaxB.ne', hpiMin.ne',
              hphiMax.ne', hpiMax.ne']
            ring
    calc 3 * rho0B S * kappa2 G S
        ≤ 3 * ((m : ℝ) * wMin / (9 * kappa2 G S * Γ₁ * Γ₃ * phiMax)) * kappa2 G S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrhoB (by norm_num)) hk2.le
      _ = (m : ℝ) * wMin / (3 * Γ₁ * Γ₃ * phiMax) := by field_simp [hk2.ne']; ring
  exact ⟨hsig, hdel, hrho⟩

/-- Repaired `Proposition 4.9` (`proposition:loss`): under `lossGamma1`, `tauHatSharpB` /
`rHatSharpB`, `p_i`, `B_i`, learning-rate heterogeneity `1/Γ₃ ≤ avg(η)/η_i`, and
`η_i^(0) < lrBoundLossSharp`, every gradient-norm descent coefficient in `globalF_expanded`
(`Eq. (40)`) is bounded below by `qSharp * maxEta S 0 > 0`. -/
theorem lossDescent_constraints_sharp (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1)
    {Γ₂ Γ₃ : ℝ} (hΓ₂ : 1 < Γ₂) (hΓ₃ : 1 < Γ₃)
    (hconst : ∀ k i, S.η k i = S.η 0 i)
    (hhet : ∀ i, 1 / Γ₃ ≤ avgFin (S.η 0) / S.η 0 i)
    (hp : ∀ i, 1 - (m : ℝ) * (@Matrix.minVecEntry (Fin m) _ ⟨⟨0, by have hm := M.hm; omega⟩⟩
        fun j ↦ phiHat S j * piHat S j) /
      (9 * lossGamma1 S R_B Γ₂ * Γ₃ * (@Matrix.maxVecEntry (Fin m) _
        ⟨⟨0, by have hm := M.hm; omega⟩⟩ (phiHat S)) * G.δ₁ i ^ 2) ≤ S.p i)
    (hB_sz : ∀ i, (S.D i : ℝ) / (1 + (m : ℝ) * (@Matrix.minVecEntry (Fin m) _
        ⟨⟨0, by have hm := M.hm; omega⟩⟩ fun j ↦ phiHat S j * piHat S j) /
      (6 * lossGamma1 S R_B Γ₂ * Γ₃ * (@Matrix.maxVecEntry (Fin m) _
        ⟨⟨0, by have hm := M.hm; omega⟩⟩ (phiHat S)) * S.σ₁ i ^ 2) * S.D i) ≤ S.B i)
    (hpHat : ∀ i j, rHatSharpB G S (lossGamma1 S R_B Γ₂) Γ₃ ≤ S.pHat i j)
    (hη : ∀ i, S.η 0 i < lrBoundLossSharp G S R_A R_B Γ₂ Γ₃) :
    let R := ((1 : Matrix (Fin 2) (Fin 2) ℝ) - psiMatSharp S R_A R_B 0)⁻¹
    (0 < qSharp S R_B Γ₂ Γ₃ * maxEta S 0) ∧
      qSharp S R_B Γ₂ Γ₃ * maxEta S 0 ≤
        gamma0Sharp G S 0 - (psi0VecSharp S R_B 0 ᵥ* R) ⬝ᵥ gammaVecSharp G S R_A R_B 0 ∧
      (∀ k, qSharp S R_B Γ₂ Γ₃ * maxEta S 0 ≤ gamma0Sharp G S k) ∧
      (∀ r k, r < k →
        qSharp S R_B Γ₂ Γ₃ * maxEta S 0 ≤ gamma0Sharp G S r -
          (∑ s ∈ Finset.Icc (r + 1) k,
            psi0VecSharp S R_B s ᵥ* matProdLeft (psiMatSharp S R_A R_B) (r + 1) s) ⬝ᵥ
            gammaVecSharp G S R_A R_B r) := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hm0 : (0 : ℝ) < m := by have hm := M.hm; exact_mod_cast (by omega : 0 < m)
  set Γ₁ := lossGamma1 S R_B Γ₂
  have hΓ₁ : 1 < Γ₁ := one_lt_lossGamma1 S R_B hB hΓ₂
  have hΓ₁_pos : 0 < Γ₁ := by linarith
  have hΓ₂_pos : 0 < Γ₂ := by linarith
  have hΓ₃_pos : 0 < Γ₃ := by linarith
  set wMin := Matrix.minVecEntry fun i ↦ phiHat S i * piHat S i
  set phiMax := Matrix.maxVecEntry (phiHat S)
  have hwMin : 0 < wMin :=
    Matrix.minVecEntry_pos_of_pos fun i ↦ mul_pos (phiHat_pos S i) (piHat_pos S i)
  have hphiMax : 0 < phiMax := Matrix.maxVecEntry_pos_of_pos (phiHat_pos S)
  have hpiMin := Matrix.minVecEntry_pos_of_pos (piHat_pos S)
  obtain ⟨_, hmax_pos, havg_eta⟩ := eta_pos_and_avg_ge S hΓ₃ hhet
  have hη_half : ∀ i, S.η 0 i < lrBoundSharp S R_A R_B / Real.sqrt 2 := fun i ↦
    (hη i).trans_le (min_le_left _ _)
  have hmax_lt : maxEta S 0 < lrBoundLossSharp G S R_A R_B Γ₂ Γ₃ := by
    rw [maxEta_def, Matrix.maxVecEntry_def, Finset.sup'_lt_iff]
    exact fun i _ ↦ hη i
  have hmax_H0 : maxEta S 0 < lrBoundSharp S R_A R_B / Real.sqrt 2 :=
    hmax_lt.trans_le (min_le_left _ _)
  have hmax_quad : maxEta S 0 <
      remCoeff S R_B Γ₂ Γ₃ / (4 * Γ₂ * quadLossCoeffSharp G S R_A R_B) :=
    hmax_lt.trans_le (min_le_right _ _)
  obtain ⟨hsig, hdel, hrho⟩ := avg_bounds_under_prop411 G S hΓ₁ hΓ₃ hp hB_sz hpHat
  change 3 * rho0B S * kappa2 G S ≤ (m : ℝ) * wMin / (3 * Γ₁ * Γ₃ * phiMax) at hrho
  change avgSigma1Sq S ≤ (m : ℝ) * wMin / (6 * Γ₁ * Γ₃ * phiMax) at hsig
  change avgDelta1Sq G S ≤ (m : ℝ) * wMin / (9 * Γ₁ * Γ₃ * phiMax) at hdel
  obtain ⟨hR_nn, hR00, hR11, hR10, hR01⟩ := finTwo_resolvent_bounds S R_A R_B hA hB hη_half
  have hk1 := kappa1_pos S; have hk2 : 0 < kappa2 G S := by linarith [kappa2_ge_three G S]
  have hk3 := kappa3_pos S; have hk4s := kappa4Sharp_pos S; have hk5s := kappa5Sharp_pos S
  have hk6 := kappa6_pos S R_A hA; have hk7s := kappa7Sharp_pos S R_B hB
  have hrA := sub_pos.mpr hA; have hrB := sub_pos.mpr hB
  have hr0A := rho0A_nonneg S; have hr0B := rho0B_nonneg S; have hcB := cB0_nonneg S R_B
  have hrtB := rhoTildeB_nonneg S R_B; have hm1 := avgMixed1_nonneg G S
  set H0 := lrBoundSharp S R_A R_B / Real.sqrt 2
  set rem := remCoeff S R_B Γ₂ Γ₃
  set Cq := quadLossCoeffSharp G S R_A R_B
  have hCq_pos : 0 < Cq := quadLossCoeffSharp_pos G S R_A R_B hA hB
  have hrem_eq : rem = ((m : ℝ) ^ 2 / 2) * (1 - 1 / Γ₁) * (1 / Γ₃) * wMin := rfl
  have hg0_lb : rem * maxEta S 0 - (globalLip P / 2) * (m : ℝ) ^ 2 * kappa2 G S * kappa3 S *
      maxEta S 0 ^ 2 ≤ gamma0Sharp G S 0 := by
    have hmain : (m : ℝ) ^ 2 / 2 * (1 / Γ₃) * wMin * maxEta S 0 ≤
        (m : ℝ) / 2 * ((m : ℝ) * avgFin (fun i ↦ phiHat S i * piHat S i * S.η 0 i)) := by
      have hsum : wMin * (m : ℝ) * avgFin (S.η 0) ≤
          (m : ℝ) * avgFin (fun i ↦ phiHat S i * piHat S i * S.η 0 i) := by
        rw [avgFin_def, avgFin_def, mul_assoc wMin, mul_inv_cancel_left₀ hm0.ne',
          mul_inv_cancel_left₀ hm0.ne', Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (Matrix.minVecEntry_le _ i) (S.η_nonneg 0 i)
      have havg_w : (m : ℝ) * (1 / Γ₃) * wMin * maxEta S 0 ≤
          wMin * (m : ℝ) * avgFin (S.η 0) := by
        calc (m : ℝ) * (1 / Γ₃) * wMin * maxEta S 0
            = wMin * (m : ℝ) * ((1 / Γ₃) * maxEta S 0) := by ring
          _ ≤ wMin * (m : ℝ) * avgFin (S.η 0) :=
              mul_le_mul_of_nonneg_left havg_eta (by positivity)
      have hm_le := mul_le_mul_of_nonneg_left (havg_w.trans hsum)
        (div_nonneg hm0.le zero_le_two)
      linarith
    have hsub : (m : ℝ) / 2 * (maxPhiEta S 0 *
          (2 * avgSigma1Sq S + 3 * avgDelta1Sq G S + 3 * rho0B S * kappa2 G S)) ≤
        ((m : ℝ) ^ 2 / 2) * (1 / Γ₁) * (1 / Γ₃) * wMin * maxEta S 0 := by
      have hsum3 : 2 * avgSigma1Sq S + 3 * avgDelta1Sq G S + 3 * rho0B S * kappa2 G S ≤
          (m : ℝ) * wMin / (Γ₁ * Γ₃ * phiMax) := by
        have hid : 2 * ((m : ℝ) * wMin / (6 * Γ₁ * Γ₃ * phiMax)) +
            3 * ((m : ℝ) * wMin / (9 * Γ₁ * Γ₃ * phiMax)) +
            (m : ℝ) * wMin / (3 * Γ₁ * Γ₃ * phiMax) = (m : ℝ) * wMin / (Γ₁ * Γ₃ * phiMax) := by
          ring
        linarith only [hsig, hdel, hrho, hid]
      have hphi_le : maxPhiEta S 0 ≤ phiMax * maxEta S 0 := maxPhiEta_le S 0
      have hnn1 : 0 ≤ 2 * avgSigma1Sq S + 3 * avgDelta1Sq G S + 3 * rho0B S * kappa2 G S := by
        have := avgSigma1Sq_nonneg S; have := avgDelta1Sq_nonneg G S; positivity
      calc (m : ℝ) / 2 * (maxPhiEta S 0 *
            (2 * avgSigma1Sq S + 3 * avgDelta1Sq G S + 3 * rho0B S * kappa2 G S))
          ≤ (m : ℝ) / 2 * ((phiMax * maxEta S 0) * ((m : ℝ) * wMin / (Γ₁ * Γ₃ * phiMax))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hphi_le hsum3 hnn1 (by positivity)) (by positivity)
        _ = ((m : ℝ) ^ 2 / 2) * (1 / Γ₁) * (1 / Γ₃) * wMin * maxEta S 0 := by
            field_simp [hphiMax.ne', hΓ₁_pos.ne', hΓ₃_pos.ne']
    rw [gamma0Sharp_def, hrem_eq]
    linarith only [hmain, hsub, show ((m : ℝ) ^ 2 / 2) * (1 - 1 / Γ₁) * (1 / Γ₃) * wMin *
        maxEta S 0 = (m : ℝ) ^ 2 / 2 * (1 / Γ₃) * wMin * maxEta S 0 -
        ((m : ℝ) ^ 2 / 2) * (1 / Γ₁) * (1 / Γ₃) * wMin * maxEta S 0 by ring]
  set d21 := kappa7Sharp S R_B * (2 * kappa4Sharp S + (m : ℝ) * kappa5Sharp S * rho0A S) +
    cB0 S R_B * (m : ℝ) * kappa1 S
  set lin02 := 3 * phiMax * rhoTildeB S R_B / (2 * (m : ℝ))
  set r00 := 8 / (1 - rhoTildeA S R_A)
  set r11 := 16 / (1 - rhoTildeB S R_B)
  set r10 := 64 * d21 / ((1 - rhoTildeA S R_A) * (1 - rhoTildeB S R_B))
  set r01c := 64 * kappa6 S R_A * kappa3 S / ((1 - rhoTildeA S R_A) * (1 - rhoTildeB S R_B))
  set psi01Cap := (1 + 3 * rho0B S) / 2 * kappa1 S * phiMax * H0 +
    (globalLip P / 2) * (rho0A S + (m : ℝ) * kappa1 S * kappa3 S * H0 ^ 2)
  set psi02Cap := lin02 * H0 + (globalLip P / 2) * kappa3 S * H0 ^ 2
  set g1c := (m : ℝ) ^ 2 * kappa2 G S * kappa6 S R_A * kappa3 S
  set g2EtaCoeff := kappa7Sharp S R_B * kappa4Sharp S * g1c +
    (m : ℝ) * kappa7Sharp S R_B * kappa5Sharp S * kappa3 S * kappa2 G S
  set g2Cap := 4 * (m : ℝ) * kappa7Sharp S R_B * avgMixed1 G S +
    cB0 S R_B * (m : ℝ) ^ 2 * kappa2 G S + g2EtaCoeff * H0 ^ 2
  have hg1c_nn : 0 ≤ g1c := by dsimp [g1c]; positivity
  have hg2Cap_nn : 0 ≤ g2Cap := by dsimp [g2Cap, g2EtaCoeff, g1c]; positivity
  have hr10_nn : 0 ≤ r10 := by dsimp [r10, d21]; positivity
  have hr01c_nn : 0 ≤ r01c := by dsimp [r01c]; positivity
  have hpsi01_nn : 0 ≤ psi01Sharp S 0 := psi01Sharp_nonneg S 0
  have hpsi02_nn : 0 ≤ psi02Sharp S R_B 0 := psi02Sharp_nonneg S R_B 0
  have hmpe : maxPhiEta S 0 ≤ phiMax * H0 :=
    (maxPhiEta_le S 0).trans (mul_le_mul_of_nonneg_left hmax_H0.le hphiMax.le)
  have hsq_H0 : maxEta S 0 ^ 2 ≤ H0 ^ 2 := pow_le_pow_left₀ hmax_pos.le hmax_H0.le 2
  have hL_nn : 0 ≤ globalLip P / 2 :=
    div_nonneg (globalLip_pos (by have hm := M.hm; omega) P).le zero_le_two
  have hpsi01_cap : psi01Sharp S 0 ≤ psi01Cap := by
    rw [psi01Sharp_def]; dsimp only [psi01Cap]
    rw [mul_assoc ((1 + 3 * rho0B S) / 2 * kappa1 S) phiMax H0]; gcongr
  have hpsi02_cap : psi02Sharp S R_B 0 ≤ psi02Cap := by
    rw [psi02Sharp_def]; dsimp only [psi02Cap, lin02]
    have h1 : 3 * maxPhiEta S 0 * rhoTildeB S R_B / (2 * (m : ℝ)) ≤
        3 * phiMax * rhoTildeB S R_B / (2 * (m : ℝ)) * H0 := by
      calc 3 * maxPhiEta S 0 * rhoTildeB S R_B / (2 * (m : ℝ))
          ≤ 3 * (phiMax * H0) * rhoTildeB S R_B / (2 * (m : ℝ)) := by gcongr
        _ = 3 * phiMax * rhoTildeB S R_B / (2 * (m : ℝ)) * H0 := by ring
    exact add_le_add h1 (by gcongr)
  have hg1_eq : gamma1 G S R_A 0 = g1c * maxEta S 0 ^ 2 := rfl
  have hg2_eq : gamma2Sharp G S R_A R_B 0 =
      (4 * (m : ℝ) * kappa7Sharp S R_B * avgMixed1 G S + cB0 S R_B * (m : ℝ) ^ 2 * kappa2 G S) +
      g2EtaCoeff * maxEta S 0 ^ 2 := by
    rw [gamma2Sharp_def, hg1_eq]; dsimp [g2EtaCoeff]; ring
  have hg2_cap : gamma2Sharp G S R_A R_B 0 ≤ g2Cap := by
    rw [hg2_eq]
    dsimp only [g2Cap]
    have hsq : maxEta S 0 ^ 2 ≤ H0 ^ 2 := pow_le_pow_left₀ hmax_pos.le hmax_H0.le 2
    have hg2e_nn : 0 ≤ g2EtaCoeff := by dsimp [g2EtaCoeff, g1c]; positivity
    gcongr
  set R := ((1 : Matrix (Fin 2) (Fin 2) ℝ) - psiMatSharp S R_A R_B 0)⁻¹
  have hpsi0_dot_nn : 0 ≤ (psi0VecSharp S R_B 0 ᵥ* R) ⬝ᵥ gammaVecSharp G S R_A R_B 0 := by
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ ?_
    · change 0 ≤ ∑ i, psi0VecSharp S R_B 0 i * R i j
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (psi0VecSharp_nonneg S R_B 0 i) (hR_nn i j)
    · exact gammaVecSharp_nonneg G S R_A R_B hA hB 0 j
  have hpsi0_split : (psi0VecSharp S R_B 0 ᵥ* R) ⬝ᵥ gammaVecSharp G S R_A R_B 0 =
      psi01Sharp S 0 * R 0 0 * gamma1 G S R_A 0 +
      psi02Sharp S R_B 0 * R 1 0 * gamma1 G S R_A 0 +
      psi01Sharp S 0 * R 0 1 * gamma2Sharp G S R_A R_B 0 +
      psi02Sharp S R_B 0 * R 1 1 * gamma2Sharp G S R_A R_B 0 := by
    simp only [dotProduct, Matrix.vecMul, Fin.sum_univ_two, psi0VecSharp_zero, psi0VecSharp_one,
      gammaVecSharp_zero, gammaVecSharp_one]
    ring
  have hpsi01Cap_nn : 0 ≤ psi01Cap := hpsi01_nn.trans hpsi01_cap
  have hpsi02Cap_nn : 0 ≤ psi02Cap := hpsi02_nn.trans hpsi02_cap
  have hp1 : psi01Sharp S 0 * R 0 0 * gamma1 G S R_A 0 ≤
      (psi01Cap * r00 * g1c) * maxEta S 0 ^ 2 := by
    rw [hg1_eq]
    calc psi01Sharp S 0 * R 0 0 * (g1c * maxEta S 0 ^ 2)
        ≤ psi01Cap * r00 * (g1c * maxEta S 0 ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hpsi01_cap hR00 (hR_nn 0 0) hpsi01Cap_nn) (by positivity)
      _ = _ := by ring
  have hp2 : psi02Sharp S R_B 0 * R 1 0 * gamma1 G S R_A 0 ≤
      (psi02Cap * r10 * g1c) * maxEta S 0 ^ 2 := by
    rw [hg1_eq]
    calc psi02Sharp S R_B 0 * R 1 0 * (g1c * maxEta S 0 ^ 2)
        ≤ psi02Cap * r10 * (g1c * maxEta S 0 ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hpsi02_cap hR10 (hR_nn 1 0) hpsi02Cap_nn) (by positivity)
      _ = _ := by ring
  have hp3 : psi01Sharp S 0 * R 0 1 * gamma2Sharp G S R_A R_B 0 ≤
      (psi01Cap * r01c * g2Cap) * maxEta S 0 ^ 2 := by
    have hmul : psi01Sharp S 0 * R 0 1 ≤ psi01Cap * (r01c * maxEta S 0 ^ 2) :=
      mul_le_mul hpsi01_cap hR01 (hR_nn 0 1) hpsi01Cap_nn
    calc psi01Sharp S 0 * R 0 1 * gamma2Sharp G S R_A R_B 0
        ≤ (psi01Cap * (r01c * maxEta S 0 ^ 2)) * g2Cap :=
          mul_le_mul hmul hg2_cap (gamma2Sharp_nonneg G S R_A R_B hA hB 0)
            (mul_nonneg hpsi01Cap_nn (mul_nonneg hr01c_nn (sq_nonneg _)))
      _ = _ := by ring
  have hrem_id : rem / (4 * Γ₂) =
      (256 / 3) * (m : ℝ) * kappa7Sharp S R_B * wMin / (Γ₁ * Γ₃ * (1 - rhoTildeB S R_B)) := by
    rw [hrem_eq]
    have h1g : 1 - 1 / Γ₁ = ((2048 / 3) * (Γ₂ * kappa7Sharp S R_B) /
        ((m : ℝ) * (1 - rhoTildeB S R_B))) / Γ₁ := by
      dsimp [Γ₁, lossGamma1]; field_simp [hΓ₁_pos.ne']; ring
    rw [h1g]
    field_simp [hΓ₂_pos.ne', hΓ₁_pos.ne', hΓ₃_pos.ne', hm0.ne', hrB.ne']; ring
  have hlinA : (96 * phiMax * kappa7Sharp S R_B / (1 - rhoTildeB S R_B)) * avgMixed1 G S ≤
      rem / (4 * Γ₂) := by
    have hmix_le : avgMixed1 G S ≤ (8 / 9) * ((m : ℝ) * wMin / (Γ₁ * Γ₃ * phiMax)) := by
      calc avgMixed1 G S ≤ 2 * avgSigma1Sq S + 5 * avgDelta1Sq G S := avgMixed1_le G S
        _ ≤ 2 * ((m : ℝ) * wMin / (6 * Γ₁ * Γ₃ * phiMax)) +
              5 * ((m : ℝ) * wMin / (9 * Γ₁ * Γ₃ * phiMax)) := by gcongr
        _ = (8 / 9) * ((m : ℝ) * wMin / (Γ₁ * Γ₃ * phiMax)) := by ring
    rw [hrem_id]
    calc (96 * phiMax * kappa7Sharp S R_B / (1 - rhoTildeB S R_B)) * avgMixed1 G S
        ≤ (96 * phiMax * kappa7Sharp S R_B / (1 - rhoTildeB S R_B)) *
            ((8 / 9) * ((m : ℝ) * wMin / (Γ₁ * Γ₃ * phiMax))) :=
          mul_le_mul_of_nonneg_left hmix_le (by positivity)
      _ = _ := by field_simp [hphiMax.ne', hrB.ne', hΓ₁_pos.ne', hΓ₃_pos.ne']; ring
  have hlinB : (24 * (m : ℝ) * phiMax * rho0B S * kappa2 G S / (1 - rhoTildeB S R_B)) ≤
      rem / (4 * Γ₂) := by
    have hk7_ge : 4 * (m : ℝ) ≤ kappa7Sharp S R_B := by
      have hm_le_inv_pi : (m : ℝ) ≤ (Matrix.minVecEntry (piHat S))⁻¹ :=
        (le_inv_comm₀ hpiMin hm0).mp (by
          simpa using Matrix.minVecEntry_le_inv_card_of_sum_eq_one (piHat_sum S))
      rw [kappa7Sharp_def, le_div_iff₀ hrB]
      have hmp : 4 * (m : ℝ) ≤ 2 * ((Matrix.minVecEntry (piHat S))⁻¹ + m) := by linarith
      have hmul : 2 * ((Matrix.minVecEntry (piHat S))⁻¹ + m) * 1 ≤
          2 * ((Matrix.minVecEntry (piHat S))⁻¹ + m) * (1 + rhoTildeB S R_B) :=
        mul_le_mul_of_nonneg_left (by linarith only [hrtB]) (by positivity)
      have hsub : 4 * (m : ℝ) * (1 - rhoTildeB S R_B) ≤ 4 * (m : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith only [hrtB]) (by positivity)
      linarith only [hmp, hmul, hsub]
    have hrho_le : rho0B S * kappa2 G S ≤ (m : ℝ) * wMin / (9 * Γ₁ * Γ₃ * phiMax) := by
      calc rho0B S * kappa2 G S = (3 * rho0B S * kappa2 G S) / 3 := by ring
        _ ≤ ((m : ℝ) * wMin / (3 * Γ₁ * Γ₃ * phiMax)) / 3 :=
            div_le_div_of_nonneg_right hrho (by norm_num)
        _ = (m : ℝ) * wMin / (9 * Γ₁ * Γ₃ * phiMax) := by ring
    calc 24 * (m : ℝ) * phiMax * rho0B S * kappa2 G S / (1 - rhoTildeB S R_B)
        = (24 * (m : ℝ) * phiMax / (1 - rhoTildeB S R_B)) * (rho0B S * kappa2 G S) := by ring
      _ ≤ (24 * (m : ℝ) * phiMax / (1 - rhoTildeB S R_B)) *
            ((m : ℝ) * wMin / (9 * Γ₁ * Γ₃ * phiMax)) :=
          mul_le_mul_of_nonneg_left hrho_le (by positivity)
      _ = (2 / 3) * (m : ℝ) * (4 * (m : ℝ)) * wMin / (Γ₁ * Γ₃ * (1 - rhoTildeB S R_B)) := by
          field_simp [hphiMax.ne', hrB.ne', hΓ₁_pos.ne', hΓ₃_pos.ne']; ring
      _ ≤ (256 / 3) * (m : ℝ) * kappa7Sharp S R_B * wMin / (Γ₁ * Γ₃ * (1 - rhoTildeB S R_B)) := by
          gcongr; norm_num
      _ = rem / (4 * Γ₂) := hrem_id.symm
  have hp4 : psi02Sharp S R_B 0 * R 1 1 * gamma2Sharp G S R_A R_B 0 ≤
      (rem / (2 * Γ₂)) * maxEta S 0 +
      (lin02 * H0 * r11 * g2EtaCoeff + (globalLip P / 2) * kappa3 S * r11 * g2Cap) *
        maxEta S 0 ^ 2 := by
    have hL : 0 ≤ globalLip P / 2 :=
      div_nonneg (globalLip_pos (by have hm := M.hm; omega) P).le zero_le_two
    have hlead : lin02 * maxEta S 0 * r11 *
        (4 * (m : ℝ) * kappa7Sharp S R_B * avgMixed1 G S + cB0 S R_B * (m : ℝ) ^ 2 * kappa2 G S) ≤
        (rem / (2 * Γ₂)) * maxEta S 0 := by
      have ha : lin02 * maxEta S 0 * r11 * (4 * (m : ℝ) * kappa7Sharp S R_B * avgMixed1 G S) ≤
          (rem / (4 * Γ₂)) * maxEta S 0 := by
        have hid : lin02 * maxEta S 0 * r11 * (4 * (m : ℝ) * kappa7Sharp S R_B * avgMixed1 G S) =
            ((96 * phiMax * kappa7Sharp S R_B / (1 - rhoTildeB S R_B)) * avgMixed1 G S *
              rhoTildeB S R_B) * maxEta S 0 := by
          dsimp [lin02, r11]; field_simp [hm0.ne', hrB.ne']; ring
        have hlt1 : (96 * phiMax * kappa7Sharp S R_B / (1 - rhoTildeB S R_B)) * avgMixed1 G S *
              rhoTildeB S R_B ≤
            (96 * phiMax * kappa7Sharp S R_B / (1 - rhoTildeB S R_B)) * avgMixed1 G S :=
          mul_le_of_le_one_right (by positivity) hB.le
        rw [hid]
        exact mul_le_mul_of_nonneg_right (hlt1.trans hlinA) hmax_pos.le
      have hb : lin02 * maxEta S 0 * r11 * (cB0 S R_B * (m : ℝ) ^ 2 * kappa2 G S) ≤
          (rem / (4 * Γ₂)) * maxEta S 0 := by
        have hid : lin02 * maxEta S 0 * r11 * (cB0 S R_B * (m : ℝ) ^ 2 * kappa2 G S) =
            (24 * (m : ℝ) * phiMax * (rhoTildeB S R_B * cB0 S R_B) * kappa2 G S /
              (1 - rhoTildeB S R_B)) * maxEta S 0 := by
          dsimp [lin02, r11]; field_simp [hm0.ne', hrB.ne']; ring
        have hrc : 24 * (m : ℝ) * phiMax * (rhoTildeB S R_B * cB0 S R_B) * kappa2 G S /
              (1 - rhoTildeB S R_B) ≤
            24 * (m : ℝ) * phiMax * rho0B S * kappa2 G S / (1 - rhoTildeB S R_B) := by
          gcongr; exact rhoTildeB_mul_cB0_le S R_B hB
        rw [hid]
        exact mul_le_mul_of_nonneg_right (hrc.trans hlinB) hmax_pos.le
      linarith only [ha, hb, show rem / (4 * Γ₂) * maxEta S 0 + rem / (4 * Γ₂) * maxEta S 0 =
        rem / (2 * Γ₂) * maxEta S 0 by ring]
    have hpart1 : psi02Sharp S R_B 0 ≤ lin02 * maxEta S 0 + (globalLip P / 2) * kappa3 S *
        maxEta S 0 ^ 2 := by
      rw [psi02Sharp_def]
      have hmpe := maxPhiEta_le S 0
      dsimp [lin02]
      calc 3 * maxPhiEta S 0 * rhoTildeB S R_B / (2 * (m : ℝ)) +
            (globalLip P / 2) * kappa3 S * maxEta S 0 ^ 2
          ≤ 3 * (phiMax * maxEta S 0) * rhoTildeB S R_B / (2 * (m : ℝ)) +
              (globalLip P / 2) * kappa3 S * maxEta S 0 ^ 2 := by gcongr
        _ = 3 * phiMax * rhoTildeB S R_B / (2 * (m : ℝ)) * maxEta S 0 +
              (globalLip P / 2) * kappa3 S * maxEta S 0 ^ 2 := by ring
    have hmid : lin02 * maxEta S 0 * r11 * (g2EtaCoeff * maxEta S 0 ^ 2) ≤
        (lin02 * H0 * r11 * g2EtaCoeff) * maxEta S 0 ^ 2 := by
      have hm_le := hmax_H0.le
      have hlin_nn : 0 ≤ lin02 := by dsimp [lin02]; positivity
      have hr11_nn : 0 ≤ r11 := by dsimp [r11]; positivity
      have hg2e_nn : 0 ≤ g2EtaCoeff := by dsimp [g2EtaCoeff, g1c]; positivity
      calc lin02 * maxEta S 0 * r11 * (g2EtaCoeff * maxEta S 0 ^ 2)
          ≤ lin02 * H0 * r11 * (g2EtaCoeff * maxEta S 0 ^ 2) := by gcongr
        _ = _ := by ring
    have htail : ((globalLip P / 2) * kappa3 S * maxEta S 0 ^ 2) * r11 *
          gamma2Sharp G S R_A R_B 0 ≤
        ((globalLip P / 2) * kappa3 S * r11 * g2Cap) * maxEta S 0 ^ 2 := by
      have hr11_nn : 0 ≤ r11 := by dsimp [r11]; positivity
      calc ((globalLip P / 2) * kappa3 S * maxEta S 0 ^ 2) * r11 * gamma2Sharp G S R_A R_B 0
          ≤ ((globalLip P / 2) * kappa3 S * maxEta S 0 ^ 2) * r11 * g2Cap := by gcongr
        _ = _ := by ring
    have hsub1 : psi02Sharp S R_B 0 * R 1 1 * gamma2Sharp G S R_A R_B 0 ≤
        (lin02 * maxEta S 0 + (globalLip P / 2) * kappa3 S * maxEta S 0 ^ 2) * r11 *
          gamma2Sharp G S R_A R_B 0 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hpart1 hR11 (hR_nn 1 1) (by dsimp [lin02]; positivity))
        (gamma2Sharp_nonneg G S R_A R_B hA hB 0)
    have hexp : (lin02 * maxEta S 0 + (globalLip P / 2) * kappa3 S * maxEta S 0 ^ 2) * r11 *
          gamma2Sharp G S R_A R_B 0 =
        lin02 * maxEta S 0 * r11 *
          (4 * (m : ℝ) * kappa7Sharp S R_B * avgMixed1 G S +
            cB0 S R_B * (m : ℝ) ^ 2 * kappa2 G S) +
        lin02 * maxEta S 0 * r11 * (g2EtaCoeff * maxEta S 0 ^ 2) +
        ((globalLip P / 2) * kappa3 S * maxEta S 0 ^ 2) * r11 * gamma2Sharp G S R_A R_B 0 := by
      rw [hg2_eq]; ring
    linarith only [hsub1, hexp, hlead, hmid, htail]
  have hquad_eta : Cq * maxEta S 0 ^ 2 ≤ (rem / (4 * Γ₂)) * maxEta S 0 := by
    have h1 := mul_le_mul_of_nonneg_left hmax_quad.le hCq_pos.le
    have h2 : Cq * (rem / (4 * Γ₂ * Cq)) = rem / (4 * Γ₂) := by
      field_simp [hΓ₂_pos.ne', hCq_pos.ne']
    rw [h2] at h1
    calc Cq * maxEta S 0 ^ 2 = (Cq * maxEta S 0) * maxEta S 0 := by ring
      _ ≤ (rem / (4 * Γ₂)) * maxEta S 0 := mul_le_mul_of_nonneg_right h1 hmax_pos.le
  have hmain_lb : qSharp S R_B Γ₂ Γ₃ * maxEta S 0 ≤
      gamma0Sharp G S 0 - (psi0VecSharp S R_B 0 ᵥ* R) ⬝ᵥ gammaVecSharp G S R_A R_B 0 := by
    have hsum_all : (globalLip P / 2) * (m : ℝ) ^ 2 * kappa2 G S * kappa3 S * maxEta S 0 ^ 2 +
        (psi0VecSharp S R_B 0 ᵥ* R) ⬝ᵥ gammaVecSharp G S R_A R_B 0 ≤
        rem / (2 * Γ₂) * maxEta S 0 + Cq * maxEta S 0 ^ 2 := by
      have hCq_eq : Cq = (globalLip P / 2) * (m : ℝ) ^ 2 * kappa2 G S * kappa3 S +
          psi01Cap * r00 * g1c + psi02Cap * r10 * g1c + psi01Cap * r01c * g2Cap +
          lin02 * H0 * r11 * g2EtaCoeff + (globalLip P / 2) * kappa3 S * r11 * g2Cap := rfl
      rw [hpsi0_split, hCq_eq]
      linarith only [hp1, hp2, hp3, hp4]
    have hq_le : qSharp S R_B Γ₂ Γ₃ ≤ rem - rem / (2 * Γ₂) - rem / (4 * Γ₂) := by
      rw [qSharp_def]
      have hrem_pos := (remCoeff_pos S R_B hB hΓ₂ hΓ₃).le
      have hdiv : 3 / (4 * Γ₂) ≤ 1 / Γ₂ :=
        (div_le_div_iff₀ (by positivity) hΓ₂_pos).mpr (by linarith)
      nlinarith only [hrem_pos, hdiv,
        show rem - rem / (2 * Γ₂) - rem / (4 * Γ₂) = (1 - 3 / (4 * Γ₂)) * rem by ring]
    linarith only [hg0_lb, hsum_all, hquad_eta, mul_le_mul_of_nonneg_right hq_le hmax_pos.le]
  have hpos_q : 0 < qSharp S R_B Γ₂ Γ₃ * maxEta S 0 :=
    mul_pos (qSharp_pos S R_B hB hΓ₂ hΓ₃) hmax_pos
  have hc_eq := constLR_scalars_eq G S R_A R_B hconst
  refine ⟨hpos_q, hmain_lb, fun k ↦ ?_, fun r k _ ↦ ?_⟩
  · rw [(hc_eq k).2.2.2.2.2.2.2.2.2.2.2.1]; linarith only [hmain_lb, hpsi0_dot_nn]
  · rw [(hc_eq r).2.2.2.2.2.2.2.2.2.2.2.1, (hc_eq r).2.2.2.2.2.1]
    have hprod_const : ∀ lo hi, matProdLeft (psiMatSharp S R_A R_B) lo hi =
        matProdLeft (fun _ ↦ psiMatSharp S R_A R_B 0) lo hi := fun lo hi ↦ by
      induction hi with
      | zero => rfl
      | succ hi ih =>
        by_cases h : hi + 1 ≤ lo
        · rw [matProdLeft_of_le _ h, matProdLeft_of_le _ h]
        · rw [matProdLeft_succ _ (by omega), matProdLeft_succ _ (by omega),
            (hc_eq hi).2.2.2.1, ih]
    have hspec : Matrix.perronRoot (psiMatSharp S R_A R_B 0) < 1 :=
      (spectralRadius_psiMatSharp_lt_one S R_A R_B hA hB 0 fun i ↦ (hη_half i).trans_le
        (div_le_self (lrBoundSharp_pos S R_A R_B hA hB).le
          (Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)))).2
    have hsum_le : ∀ j, (∑ s ∈ Finset.Icc (r + 1) k,
          psi0VecSharp S R_B s ᵥ* matProdLeft (psiMatSharp S R_A R_B) (r + 1) s) j ≤
        (psi0VecSharp S R_B 0 ᵥ* R) j := fun j ↦ by
      rw [Finset.sum_congr rfl fun s _ ↦ by
        rw [(hc_eq s).2.2.2.2.2.2.2.2.2.1, hprod_const]]
      exact sum_Icc_vecMul_matProdLeft_le (psi0VecSharp_nonneg S R_B 0)
        (psiMatSharp_nonneg S R_A R_B hA hB 0) hspec r k j
    have hdot_le : (∑ s ∈ Finset.Icc (r + 1) k,
          psi0VecSharp S R_B s ᵥ* matProdLeft (psiMatSharp S R_A R_B) (r + 1) s) ⬝ᵥ
          gammaVecSharp G S R_A R_B 0 ≤
        (psi0VecSharp S R_B 0 ᵥ* R) ⬝ᵥ gammaVecSharp G S R_A R_B 0 :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hsum_le j)
        (gammaVecSharp_nonneg G S R_A R_B hA hB 0 j)
    linarith only [hmain_lb, hdot_le]

end RepairedProp411

end

end Papers.arxiv_2602_00791
