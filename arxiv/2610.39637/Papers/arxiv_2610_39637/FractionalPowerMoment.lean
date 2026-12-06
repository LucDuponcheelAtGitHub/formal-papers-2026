module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39637.FractionalPowerWindow

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# First and Second Moment Bounds and Complete Resolution of Question 4.13 (`thm_413_iff`)

This module completes the unconditional formalization of Section 11
(`sections/integers_B.tex`, lines 329–342 and
431–526) of Shisheng Li and Yong Su, *Solutions to several problems on infinite sumset
configurations* (`arXiv:2610.39637v1`), under standard Lean axioms:

* **Fejér window polynomials (`fracPowerWindowFn`) and complement majorants
  (`fracPowerMajorantUn`)**: first-moment (`moment_one_fejer`) and good-pair second-moment
  (`moment_two_good_fejer`) asymptotic estimates on `[-X₀, X₀]`.
* **Dyadic bad-set measure decay (`volume_fracPowerBadSet_le`,
  `tendsto_volume_fracPowerBadSet`)**: Markov inequality bound on `(G - N)^2 / N^2 + U / N` and
  quantitative polynomial-in-`2^{r θ}` decay as `r → ∞` for every `γ > 0` with `γ ∉ ℤ`.
* **Unconditional main theorems (`thm_413_a`, `thm_413_iff`, `thm_413`)**:
  - `thm_413_a`: if `γ > 0` and `γ ∉ ℤ`, then for Lebesgue-almost every
    `x ∈ ℝ`, `fracPowerSet γ x` is thick (`Set.IsThick`) and hence contains `sumset B C` for
    infinite subsets `B, C ⊆ posNatSet`.
  - `thm_413_iff`: for `γ > 0`, `fracPowerSet γ x` contains an infinite
    sumset `B + C` (`B, C ⊆ posNatSet` infinite) for Lebesgue-almost every `x ∈ ℝ` if and only if
    `∀ d : ℕ, 1 ≤ d → γ ≠ (d : ℝ)`.

## Main declarations

* `Papers.arxiv_2610_39637.fracPowerWindowFn`, `Papers.arxiv_2610_39637.fracPowerMajorantUn`:
  trigonometric window polynomial `F_n` and off-event majorant `U_n`.
* `Papers.arxiv_2610_39637.volume_fracPowerBadSet_le`: explicit Lebesgue measure bound on
  `fracPowerBadSet γ L X₀ r` for a dyadic block `[2^r, 2^{r + 1})`.
* `Papers.arxiv_2610_39637.tendsto_volume_fracPowerBadSet`:
  `volume (fracPowerBadSet γ L X₀ r) → 0` as `r → ∞` for non-integer `γ > 0`.
* `Papers.arxiv_2610_39637.thm_413_a`: almost-everywhere thickness and infinite-sumset
  containment for non-integer `γ > 0`.
* `Papers.arxiv_2610_39637.thm_413_iff`: complete characterization answering Question 4.13.
* `Papers.arxiv_2610_39637.thm_413`: full three-part statement combining parts (a), (b), and the
  necessary-and-sufficient condition.

## Source correspondence

* `sections/integers_B.tex` (`\label{IB:thm:413}`, lines 329–342, 431–526).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Real Set Topology

namespace Papers.arxiv_2610_39637

/-! ### Window polynomials `F_n`, off-event majorants `U_n`, and moment estimates -/

/-- Phase shifts `α_0 = 3 η_N / 8` (center of `[η_N / 4, η_N / 2]`) and `α_j = 0` for `j ≥ 1`. -/
noncomputable def fracPowerShift (γ : ℝ) (N : ℕ) (j : Fin (⌊γ⌋₊ + 1)) : ℝ :=
  if (j : ℕ) = 0 then 3 * fracPowerEta N / 8 else 0

lemma fracPowerShift_def (γ : ℝ) (N : ℕ) (j : Fin (⌊γ⌋₊ + 1)) :
    fracPowerShift γ N j = if (j : ℕ) = 0 then 3 * fracPowerEta N / 8 else 0 := by
  rfl

/-- Nonnegative trigonometric polynomial window
`F_n(x) = ∏_{j ≤ ⌊γ⌋₊} K_Q(c_j(n) x - α_j)` concentrated near `fracPowerGoodEvent γ L N n`. -/
noncomputable def fracPowerWindowFn (γ : ℝ) (Q N n : ℕ) (x : ℝ) : ℝ :=
  ∏ j : Fin (⌊γ⌋₊ + 1), fejerKernel Q (fracPowerCoeff γ j (n : ℝ) * x - fracPowerShift γ N j)

lemma fracPowerWindowFn_def (γ : ℝ) (Q N n : ℕ) (x : ℝ) :
    fracPowerWindowFn γ Q N n x =
      ∏ j : Fin (⌊γ⌋₊ + 1),
        fejerKernel Q (fracPowerCoeff γ j (n : ℝ) * x - fracPowerShift γ N j) := by
  rfl

/-- Degree vector `(Q, ..., Q)` with the `j₀`-th entry replaced by `1`. -/
noncomputable def fracPowerDegVec (γ : ℝ) (Q : ℕ) (j₀ : Fin (⌊γ⌋₊ + 1)) : Fin (⌊γ⌋₊ + 1) → ℕ :=
  Function.update (fun _ ↦ Q) j₀ 1

lemma fracPowerDegVec_def (γ : ℝ) (Q : ℕ) (j₀ : Fin (⌊γ⌋₊ + 1)) :
    fracPowerDegVec γ Q j₀ = Function.update (fun _ ↦ Q) j₀ 1 := by
  rfl

/-- Off-event majorant
`U_n(x) = ∑_{j₀ ≤ ⌊γ⌋₊} (4 Q ρ_N^2)⁻¹ ∏_{j ≤ ⌊γ⌋₊} K_{Q'(j₀, j)}(c_j(n) x - α_j)`. -/
noncomputable def fracPowerMajorantUn (γ : ℝ) (L Q N n : ℕ) (x : ℝ) : ℝ :=
  ∑ j₀ : Fin (⌊γ⌋₊ + 1),
    1 / (4 * (Q : ℝ) * fracPowerRho γ L N ^ 2) *
      ∏ j : Fin (⌊γ⌋₊ + 1),
        fejerKernel (fracPowerDegVec γ Q j₀ j)
          (fracPowerCoeff γ j (n : ℝ) * x - fracPowerShift γ N j)

lemma fracPowerMajorantUn_def (γ : ℝ) (L Q N n : ℕ) (x : ℝ) :
    fracPowerMajorantUn γ L Q N n x =
      ∑ j₀ : Fin (⌊γ⌋₊ + 1),
        1 / (4 * (Q : ℝ) * fracPowerRho γ L N ^ 2) *
          ∏ j : Fin (⌊γ⌋₊ + 1),
            fejerKernel (fracPowerDegVec γ Q j₀ j)
              (fracPowerCoeff γ j (n : ℝ) * x - fracPowerShift γ N j) := by
  rfl

private lemma continuous_fracPowerWindowFn (γ : ℝ) (Q N n : ℕ) :
    Continuous (fracPowerWindowFn γ Q N n) := by
  have h : fracPowerWindowFn γ Q N n =
      fun x ↦ ∏ j : Fin (⌊γ⌋₊ + 1),
        fejerKernel Q (fracPowerCoeff γ j (n : ℝ) * x - fracPowerShift γ N j) :=
    funext (fracPowerWindowFn_def γ Q N n)
  rw [h]
  exact continuous_finsetProd _ fun j _ ↦
    (continuous_fejerKernel Q).comp ((continuous_const.mul continuous_id).sub continuous_const)

private lemma continuous_fracPowerMajorantUn (γ : ℝ) (L Q N n : ℕ) :
    Continuous (fracPowerMajorantUn γ L Q N n) := by
  have h : fracPowerMajorantUn γ L Q N n =
      fun x ↦ ∑ j₀ : Fin (⌊γ⌋₊ + 1),
        1 / (4 * (Q : ℝ) * fracPowerRho γ L N ^ 2) *
          ∏ j : Fin (⌊γ⌋₊ + 1),
            fejerKernel (fracPowerDegVec γ Q j₀ j)
              (fracPowerCoeff γ j (n : ℝ) * x - fracPowerShift γ N j) :=
    funext (fracPowerMajorantUn_def γ L Q N n)
  rw [h]
  refine continuous_finsetSum _ fun j₀ _ ↦ continuous_const.mul ?_
  exact continuous_finsetProd _ fun j _ ↦
    (continuous_fejerKernel _).comp ((continuous_const.mul continuous_id).sub continuous_const)

private lemma fracPowerWindowFn_nonneg (γ : ℝ) (Q N n : ℕ) (x : ℝ) :
    0 ≤ fracPowerWindowFn γ Q N n x := by
  rw [fracPowerWindowFn_def]
  exact Finset.prod_nonneg fun _ _ ↦ fejerKernel_nonneg _ _

private lemma fracPowerWindowFn_le {γ : ℝ} {Q : ℕ} (hQ : 1 ≤ Q) (N n : ℕ) (x : ℝ) :
    fracPowerWindowFn γ Q N n x ≤ (Q : ℝ) ^ (⌊γ⌋₊ + 1) := by
  rw [fracPowerWindowFn_def]
  calc
    ∏ j : Fin (⌊γ⌋₊ + 1),
        fejerKernel Q (fracPowerCoeff γ j (n : ℝ) * x - fracPowerShift γ N j)
      ≤ ∏ _j : Fin (⌊γ⌋₊ + 1), (Q : ℝ) := by
        gcongr with j
        · exact fun _ _ ↦ fejerKernel_nonneg _ _
        · exact fejerKernel_le hQ _
    _ = (Q : ℝ) ^ (⌊γ⌋₊ + 1) := by simp

private lemma fracPowerMajorantUn_nonneg {γ : ℝ} {L N : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N) (Q n : ℕ)
    (x : ℝ) : 0 ≤ fracPowerMajorantUn γ L Q N n x := by
  rw [fracPowerMajorantUn_def]
  have hρ := fracPowerRho_pos (γ := γ) hL hN
  exact Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ fejerKernel_nonneg _ _)

private lemma exists_far_coord_of_notMem_goodEvent {γ : ℝ} {L N : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N)
    (n : ℕ) {x : ℝ} (hx : x ∉ fracPowerGoodEvent γ L N n) :
    ∃ j₀ : Fin (⌊γ⌋₊ + 1), ∀ m : ℤ,
      fracPowerRho γ L N ≤
        |fracPowerCoeff γ j₀ (n : ℝ) * x - fracPowerShift γ N j₀ - (m : ℝ)| := by
  have hη := fracPowerEta_pos hN
  have hη1 := fracPowerEta_lt_one hN
  have hρ := fracPowerRho_le_eta_div_eight (γ := γ) hL hN
  rw [fracPowerGoodEvent_def, Set.mem_ofPred, not_and_or] at hx
  push Not at hx
  rcases hx with h0 | ⟨j, hj1, hjk, hj⟩
  · refine ⟨⟨0, by omega⟩, fun m ↦ ?_⟩
    rw [fracPowerShift_def]
    simp only [↓reduceIte]
    set t := fracPowerCoeff γ 0 (n : ℝ) * x
    have hf := Int.floor_add_fract t
    have hf0 := Int.fract_nonneg t
    have hf1 := Int.fract_lt_one t
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at h0
    refine hρ.trans ?_
    obtain hz | hz | hz : ⌊t⌋ - m ≤ -1 ∨ ⌊t⌋ - m = 0 ∨ 1 ≤ ⌊t⌋ - m := by omega
    · have hcast : ((⌊t⌋ - m : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hz
      push_cast at hcast
      exact le_abs.mpr (Or.inr (by linarith))
    · have hcast : ((⌊t⌋ - m : ℤ) : ℝ) = 0 := by exact_mod_cast hz
      push_cast at hcast
      rcases h0 with h0 | h0
      · exact le_abs.mpr (Or.inr (by linarith))
      · exact le_abs.mpr (Or.inl (by linarith))
    · have hcast : (1 : ℝ) ≤ ((⌊t⌋ - m : ℤ) : ℝ) := by exact_mod_cast hz
      push_cast at hcast
      exact le_abs.mpr (Or.inl (by linarith))
  · refine ⟨⟨j, by omega⟩, fun m ↦ ?_⟩
    have hj0 : j ≠ 0 := by omega
    rw [fracPowerShift_def]
    simp only [hj0, ↓reduceIte, sub_zero]
    exact hj.le.trans (round_le _ m)

/-- Outside `fracPowerGoodEvent γ L N n`, the window `F_n(x)` is majorized by `U_n(x)`. -/
lemma fracPowerWindowFn_le_Un {γ : ℝ} {L Q N : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (n : ℕ) {x : ℝ} (hx : x ∉ fracPowerGoodEvent γ L N n) :
    fracPowerWindowFn γ Q N n x ≤ fracPowerMajorantUn γ L Q N n x := by
  obtain ⟨j₀, hj₀⟩ := exists_far_coord_of_notMem_goodEvent hL hN n hx
  have hρ := fracPowerRho_pos (γ := γ) hL hN
  have h1 : fejerKernel Q (fracPowerCoeff γ j₀ (n : ℝ) * x - fracPowerShift γ N j₀) ≤
      1 / (4 * (Q : ℝ) * fracPowerRho γ L N ^ 2) :=
    fejerKernel_out hQ hρ hj₀
  rw [fracPowerWindowFn_def, fracPowerMajorantUn_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  refine le_trans ?_ (Finset.single_le_sum (f := fun j₀ ↦
    1 / (4 * (Q : ℝ) * fracPowerRho γ L N ^ 2) *
      ∏ j, fejerKernel (fracPowerDegVec γ Q j₀ j)
        (fracPowerCoeff γ j (n : ℝ) * x - fracPowerShift γ N j))
    (fun _ _ ↦ mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ fejerKernel_nonneg _ _))
    (Finset.mem_univ j₀))
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), fracPowerDegVec_def,
    Function.update_self, fejerKernel_one, one_mul]
  have hrest : ∏ j ∈ Finset.univ.erase j₀,
        fejerKernel (Function.update (fun _ ↦ Q) j₀ 1 j)
          (fracPowerCoeff γ j (n : ℝ) * x - fracPowerShift γ N j) =
      ∏ j ∈ Finset.univ.erase j₀,
        fejerKernel Q (fracPowerCoeff γ j (n : ℝ) * x - fracPowerShift γ N j) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest]
  exact mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun _ _ ↦ fejerKernel_nonneg _ _)

/-- First-moment estimate for a Fejér product with degrees `1 ≤ Q'_j ≤ Q` on `[-X₀, X₀]`. -/
lemma moment_one_fejer {γ : ℝ} (Q N n : ℕ) (Q' : Fin (⌊γ⌋₊ + 1) → ℕ)
    (hQ' : ∀ j, 1 ≤ Q' j ∧ Q' j ≤ Q) (X₀ : ℝ) {T₁ : ℝ} (hT₁ : 0 < T₁)
    (hfreq : ∀ ℓ : Fin (⌊γ⌋₊ + 1) → ℤ, ℓ ≠ 0 → (∀ j, |ℓ j| < (Q : ℤ)) →
      T₁ ≤ |fracPowerXi γ (n : ℝ) ℓ|) :
    |(∫ x in (-X₀)..X₀,
        ∏ j, fejerKernel (Q' j) (fracPowerCoeff γ j (n : ℝ) * x - fracPowerShift γ N j)) -
      2 * X₀| ≤ (Q : ℝ) ^ (⌊γ⌋₊ + 1) / (Real.pi * T₁) := by
  have h := trig_integral_fejerKernel
    (fun j : Fin (⌊γ⌋₊ + 1) ↦ fracPowerCoeff γ j (n : ℝ)) (fracPowerShift γ N) Q'
    (fun j ↦ (hQ' j).1) X₀ hT₁ fun d hd hd0 ↦ by
      rw [← fracPowerXi_def]
      exact hfreq d hd0 fun j ↦ (hd j).trans_le (by exact_mod_cast (hQ' j).2)
  refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  calc
    ∏ j, (Q' j : ℝ) ≤ ∏ _j : Fin (⌊γ⌋₊ + 1), (Q : ℝ) := by
      gcongr with j
      exact_mod_cast (hQ' j).2
    _ = (Q : ℝ) ^ (⌊γ⌋₊ + 1) := by simp

/-- Second-moment estimate on `[-X₀, X₀]` for a good pair `(n, n')`. -/
lemma moment_two_good_fejer {γ : ℝ} {Q : ℕ} (hQ : 1 ≤ Q) (N n n' : ℕ) (X₀ : ℝ) {T : ℝ}
    (hT : 0 < T) (hg : fracPowerGoodPair γ Q T n n') :
    |(∫ x in (-X₀)..X₀, fracPowerWindowFn γ Q N n x * fracPowerWindowFn γ Q N n' x) -
      2 * X₀| ≤ (Q : ℝ) ^ (2 * (⌊γ⌋₊ + 1)) / (Real.pi * T) := by
  rw [fracPowerGoodPair_def] at hg
  have h := trig_integral_fejerKernel (fracPowerPairFreq γ n n')
    (Sum.elim (fracPowerShift γ N) (fracPowerShift γ N)) (fun _ ↦ Q) (fun _ ↦ hQ) X₀ hT hg
  have heq : ∀ x : ℝ, fracPowerWindowFn γ Q N n x * fracPowerWindowFn γ Q N n' x =
      ∏ i, fejerKernel ((fun _ ↦ Q) i)
        (fracPowerPairFreq γ n n' i * x -
          Sum.elim (fracPowerShift γ N) (fracPowerShift γ N) i) := fun x ↦ by
    rw [Fintype.prod_sum_type, fracPowerWindowFn_def, fracPowerWindowFn_def, fracPowerPairFreq_def]
    rfl
  simp_rw [heq]
  refine h.trans (le_of_eq ?_)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  ring_nf

/-! ### Dyadic bad-set measure bound and asymptotic decay -/

/-- Explicit Lebesgue measure bound on `fracPowerBadSet γ L X₀ r` (`N = 2^r`) via first/second
moments and Markov's inequality on `(G - N)^2 / N^2 + U / N`. -/
theorem volume_fracPowerBadSet_le {γ : ℝ} {L : ℕ} (hL : 1 ≤ L) {X₀ : ℝ} (hX₀ : 0 < X₀)
    (r N Q : ℕ) (hN : N = 2 ^ r) (hQ : 1 ≤ Q) {T T₁ D : ℝ} (hT : 0 < T) (hTT₁ : T ≤ T₁)
    (hD : 0 ≤ D)
    (hfreq : ∀ n ∈ Finset.Ico N (2 * N), ∀ ℓ : Fin (⌊γ⌋₊ + 1) → ℤ, ℓ ≠ 0 →
      (∀ j, |ℓ j| < (Q : ℤ)) → T₁ ≤ |fracPowerXi γ (n : ℝ) ℓ|)
    (hcount : ∀ ℓ' : Fin (⌊γ⌋₊ + 1) → ℤ, ℓ' ≠ 0 → (∀ j, |ℓ' j| < (Q : ℤ)) → ∀ A : ℝ,
      (((Finset.Ico N (2 * N)).filter
        (fun n' : ℕ ↦ |A + fracPowerXi γ (n' : ℝ) ℓ'| < T)).card : ℝ) ≤ D) :
    volume (fracPowerBadSet γ L X₀ r) ≤ ENNReal.ofReal (4 / 3 *
      ((Q : ℝ) ^ (2 * (⌊γ⌋₊ + 1)) / (Real.pi * T) +
        2 * ((Q : ℝ) ^ (⌊γ⌋₊ + 1) / (Real.pi * T₁)) +
        ((N : ℝ) * (2 * (Q : ℝ)) ^ (2 * (⌊γ⌋₊ + 1)) * D) *
          ((Q : ℝ) ^ (⌊γ⌋₊ + 1) * (2 * X₀ + (Q : ℝ) ^ (⌊γ⌋₊ + 1) / (Real.pi * T₁))) /
            (N : ℝ) ^ 2 +
        ((⌊γ⌋₊ : ℝ) + 1) * (2 * X₀ + (Q : ℝ) ^ (⌊γ⌋₊ + 1) / (Real.pi * T₁)) /
          (4 * (Q : ℝ) * fracPowerRho γ L N ^ 2))) := by
  classical
  have hN1 : 1 ≤ N := by
    rw [hN]
    exact Nat.one_le_two_pow
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hT₁ : 0 < T₁ := hT.trans_le hTT₁
  have hρ := fracPowerRho_pos (γ := γ) hL hN1
  set K := ⌊γ⌋₊
  set I := Finset.Ico N (2 * N) with hI
  have hIcard : (I.card : ℝ) = (N : ℝ) := by
    rw [hI, Nat.card_Ico, show 2 * N - N = N by omega]
  set V := 2 * X₀ with hV
  set ε₁ := (Q : ℝ) ^ (K + 1) / (Real.pi * T₁)
  set ε₂ := (Q : ℝ) ^ (2 * (K + 1)) / (Real.pi * T)
  have hε₁0 : 0 ≤ ε₁ := by positivity
  have hε₂0 : 0 ≤ ε₂ := by positivity
  set ρ := fracPowerRho γ L N
  set G : ℝ → ℝ := fun x ↦ ∑ n ∈ I, fracPowerWindowFn γ Q N n x with hG
  set U : ℝ → ℝ := fun x ↦ ∑ n ∈ I, fracPowerMajorantUn γ L Q N n x with hU
  have hGc : Continuous G :=
    continuous_finsetSum _ fun n _ ↦ continuous_fracPowerWindowFn γ Q N n
  have hUc : Continuous U :=
    continuous_finsetSum _ fun n _ ↦ continuous_fracPowerMajorantUn γ L Q N n
  have hii : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume (-X₀) X₀ :=
    fun f hf ↦ hf.intervalIntegrable (μ := volume) (-X₀) X₀
  have hconst : ∀ c : ℝ, ∫ _x in (-X₀)..X₀, c = V * c := fun c ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul, hV]
    ring
  have hF1 : ∀ n ∈ I, |(∫ x in (-X₀)..X₀, fracPowerWindowFn γ Q N n x) - V| ≤ ε₁ := by
    intro n hn
    have hm := moment_one_fejer Q N n (fun _ ↦ Q) (fun _ ↦ ⟨hQ, le_rfl⟩) X₀ hT₁ (hfreq n hn)
    simpa only [fracPowerWindowFn_def] using hm
  have hG1 : (N : ℝ) * (V - ε₁) ≤ ∫ x in (-X₀)..X₀, G x := by
    rw [hG, intervalIntegral.integral_finsetSum fun n _ ↦
      hii _ (continuous_fracPowerWindowFn γ Q N n)]
    calc
      (N : ℝ) * (V - ε₁) = ∑ _n ∈ I, (V - ε₁) := by
        rw [Finset.sum_const, nsmul_eq_mul, hIcard]
      _ ≤ _ := Finset.sum_le_sum fun n hn ↦ by linarith [(abs_le.mp (hF1 n hn)).1]
  have hpair : ∀ p ∈ I ×ˢ I,
      (∫ x in (-X₀)..X₀, fracPowerWindowFn γ Q N p.1 x * fracPowerWindowFn γ Q N p.2 x) ≤
        (V + ε₂) +
          (if ¬ fracPowerGoodPair γ Q T p.1 p.2 then (Q : ℝ) ^ (K + 1) * (V + ε₁) else 0) := by
    intro p hp
    rw [Finset.mem_product] at hp
    by_cases hg : fracPowerGoodPair γ Q T p.1 p.2
    · have hite : (if ¬ fracPowerGoodPair γ Q T p.1 p.2 then
          (Q : ℝ) ^ (K + 1) * (V + ε₁) else 0) = 0 := by
        split_ifs
        rfl
      rw [hite, add_zero]
      linarith [(abs_le.mp (moment_two_good_fejer hQ N p.1 p.2 X₀ hT hg)).2]
    · have hite : (if ¬ fracPowerGoodPair γ Q T p.1 p.2 then
          (Q : ℝ) ^ (K + 1) * (V + ε₁) else 0) = (Q : ℝ) ^ (K + 1) * (V + ε₁) := by
        split_ifs
        rfl
      rw [hite]
      have h1 : (∫ x in (-X₀)..X₀,
            fracPowerWindowFn γ Q N p.1 x * fracPowerWindowFn γ Q N p.2 x) ≤
          ∫ x in (-X₀)..X₀, fracPowerWindowFn γ Q N p.1 x * (Q : ℝ) ^ (K + 1) :=
        intervalIntegral.integral_mono_on (by linarith)
          (hii _ ((continuous_fracPowerWindowFn γ Q N p.1).mul
            (continuous_fracPowerWindowFn γ Q N p.2)))
          (hii _ ((continuous_fracPowerWindowFn γ Q N p.1).mul continuous_const)) fun x _ ↦
            mul_le_mul_of_nonneg_left (fracPowerWindowFn_le hQ N p.2 x)
              (fracPowerWindowFn_nonneg γ Q N p.1 x)
      rw [intervalIntegral.integral_mul_const] at h1
      have h2 := (abs_le.mp (hF1 p.1 hp.1)).2
      have hV0 : 0 ≤ V + ε₂ := by positivity
      have hQK : (0 : ℝ) ≤ (Q : ℝ) ^ (K + 1) := by positivity
      nlinarith
  have hbad := bad_pair_card_le (γ := γ) N Q hD hTT₁ hfreq hcount
  set nb := (((I ×ˢ I).filter (fun p : ℕ × ℕ ↦ ¬ fracPowerGoodPair γ Q T p.1 p.2)).card : ℝ)
    with hnb
  have hG2 : (∫ x in (-X₀)..X₀, G x ^ 2) ≤
      (N : ℝ) ^ 2 * (V + ε₂) + nb * ((Q : ℝ) ^ (K + 1) * (V + ε₁)) := by
    have he : ∀ x, G x ^ 2 =
        ∑ p ∈ I ×ˢ I, fracPowerWindowFn γ Q N p.1 x * fracPowerWindowFn γ Q N p.2 x := fun x ↦ by
      rw [hG, sq, Finset.sum_mul_sum, Finset.sum_product]
    simp_rw [he]
    rw [intervalIntegral.integral_finsetSum fun p _ ↦
      hii _ ((continuous_fracPowerWindowFn γ Q N p.1).mul
        (continuous_fracPowerWindowFn γ Q N p.2))]
    refine (Finset.sum_le_sum hpair).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_product, nsmul_eq_mul,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hnb]
    push_cast
    rw [hIcard]
    ring
  have hvar : (∫ x in (-X₀)..X₀, (G x - (N : ℝ)) ^ 2) ≤
      (N : ℝ) ^ 2 * (ε₂ + 2 * ε₁) + nb * ((Q : ℝ) ^ (K + 1) * (V + ε₁)) := by
    have he : ∀ x, (G x - (N : ℝ)) ^ 2 = G x ^ 2 - 2 * (N : ℝ) * G x + (N : ℝ) ^ 2 :=
      fun _ ↦ by ring
    simp_rw [he]
    have i1 : IntervalIntegrable (fun x ↦ G x ^ 2 - 2 * (N : ℝ) * G x) volume (-X₀) X₀ :=
      hii _ (by fun_prop)
    have i2 : IntervalIntegrable (fun x ↦ G x ^ 2) volume (-X₀) X₀ := hii _ (by fun_prop)
    have i3 : IntervalIntegrable (fun x ↦ 2 * (N : ℝ) * G x) volume (-X₀) X₀ :=
      hii _ (by fun_prop)
    have i4 : IntervalIntegrable (fun _ ↦ (N : ℝ) ^ 2) volume (-X₀) X₀ := hii _ (by fun_prop)
    rw [intervalIntegral.integral_add i1 i4, intervalIntegral.integral_sub i2 i3,
      intervalIntegral.integral_const_mul, hconst]
    nlinarith
  have hU1 : (∫ x in (-X₀)..X₀, U x) ≤
      (N : ℝ) * (((K : ℝ) + 1) * (V + ε₁) / (4 * (Q : ℝ) * ρ ^ 2)) := by
    rw [hU, intervalIntegral.integral_finsetSum fun n _ ↦
      hii _ (continuous_fracPowerMajorantUn γ L Q N n)]
    calc
      ∑ n ∈ I, (∫ x in (-X₀)..X₀, fracPowerMajorantUn γ L Q N n x)
        ≤ ∑ _n ∈ I, ((K : ℝ) + 1) * (V + ε₁) / (4 * (Q : ℝ) * ρ ^ 2) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hUn_eq : fracPowerMajorantUn γ L Q N n = fun x ↦
              ∑ j₀ : Fin (K + 1), 1 / (4 * (Q : ℝ) * ρ ^ 2) *
                ∏ j, fejerKernel (fracPowerDegVec γ Q j₀ j)
                  (fracPowerCoeff γ j (n : ℝ) * x - fracPowerShift γ N j) :=
            funext (fracPowerMajorantUn_def γ L Q N n)
          rw [hUn_eq]
          have hc : ∀ j₀ : Fin (K + 1), Continuous (fun x ↦ 1 / (4 * (Q : ℝ) * ρ ^ 2) *
              ∏ j, fejerKernel (fracPowerDegVec γ Q j₀ j)
                (fracPowerCoeff γ j (n : ℝ) * x - fracPowerShift γ N j)) := fun j₀ ↦
            continuous_const.mul (continuous_finsetProd _ fun _ _ ↦ (continuous_fejerKernel _).comp
              ((continuous_const.mul continuous_id).sub continuous_const))
          rw [intervalIntegral.integral_finsetSum fun j₀ _ ↦ hii _ (hc j₀)]
          calc
            ∑ j₀ : Fin (K + 1), (∫ x in (-X₀)..X₀, 1 / (4 * (Q : ℝ) * ρ ^ 2) *
                  ∏ j, fejerKernel (fracPowerDegVec γ Q j₀ j)
                    (fracPowerCoeff γ j (n : ℝ) * x - fracPowerShift γ N j))
              ≤ ∑ _j₀ : Fin (K + 1), 1 / (4 * (Q : ℝ) * ρ ^ 2) * (V + ε₁) := by
                refine Finset.sum_le_sum fun j₀ _ ↦ ?_
                rw [intervalIntegral.integral_const_mul]
                have hdeg : ∀ j, 1 ≤ fracPowerDegVec γ Q j₀ j ∧ fracPowerDegVec γ Q j₀ j ≤ Q := by
                  intro j
                  rw [fracPowerDegVec_def]
                  by_cases hj : j = j₀
                  · rw [hj, Function.update_self]
                    exact ⟨le_rfl, hQ⟩
                  · rw [Function.update_of_ne hj]
                    exact ⟨hQ, le_rfl⟩
                have hm := (abs_le.mp
                  (moment_one_fejer Q N n (fracPowerDegVec γ Q j₀) hdeg X₀ hT₁ (hfreq n hn))).2
                exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = ((K : ℝ) + 1) * (V + ε₁) / (4 * (Q : ℝ) * ρ ^ 2) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                push_cast
                ring
      _ = (N : ℝ) * (((K : ℝ) + 1) * (V + ε₁) / (4 * (Q : ℝ) * ρ ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hIcard]
  set W : ℝ → ℝ := fun x ↦ (G x - (N : ℝ)) ^ 2 / (N : ℝ) ^ 2 + U x / (N : ℝ) with hW
  have hWc : Continuous W :=
    ((hGc.sub continuous_const).pow 2).div_const _ |>.add (hUc.div_const _)
  have hW0 : ∀ x, 0 ≤ W x := fun x ↦ by
    have hU0 : 0 ≤ U x := Finset.sum_nonneg fun n _ ↦ fracPowerMajorantUn_nonneg hL hN1 Q n x
    rw [hW]
    positivity
  have hbadW : fracPowerBadSet γ L X₀ r ⊆ {x | 3 / 4 ≤ W x} ∩ Set.Icc (-X₀) X₀ := by
    intro x hx
    rw [fracPowerBadSet_def] at hx
    refine ⟨?_, hx.1⟩
    have hGU : G x ≤ U x := Finset.sum_le_sum fun n hn ↦ by
      rw [hI, Finset.mem_Ico] at hn
      have hnot := hx.2 n (by rw [← hN]; exact hn.1) (by rw [pow_succ, ← hN]; omega)
      rw [← hN] at hnot
      exact fracPowerWindowFn_le_Un hL hN1 hQ n hnot
    have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
    change 3 / 4 ≤ (G x - (N : ℝ)) ^ 2 / (N : ℝ) ^ 2 + U x / (N : ℝ)
    have e1 : (G x - (N : ℝ)) ^ 2 / (N : ℝ) ^ 2 = ((G x - (N : ℝ)) / (N : ℝ)) ^ 2 :=
      (div_pow _ _ _).symm
    have e2 : 1 + (G x - (N : ℝ)) / (N : ℝ) ≤ U x / (N : ℝ) := by
      rw [show (1 : ℝ) + (G x - (N : ℝ)) / (N : ℝ) = G x / (N : ℝ) by field_simp; ring]
      exact div_le_div_of_nonneg_right hGU hN0.le
    rw [e1]
    nlinarith [sq_nonneg ((G x - (N : ℝ)) / (N : ℝ) + 1 / 2)]
  set μ := volume.restrict (Set.Icc (-X₀) X₀) with hμ
  have hWint : Integrable W μ := hWc.integrableOn_Icc
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall hW0) hWint (3 / 4)
  have hint_eq : ∫ x, W x ∂μ = ∫ x in (-X₀)..X₀, W x := by
    rw [hμ, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
  have hWbound : (∫ x in (-X₀)..X₀, W x) ≤
      (ε₂ + 2 * ε₁) + nb * ((Q : ℝ) ^ (K + 1) * (V + ε₁)) / (N : ℝ) ^ 2 +
        ((K : ℝ) + 1) * (V + ε₁) / (4 * (Q : ℝ) * ρ ^ 2) := by
    have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
    have i1 : IntervalIntegrable (fun x ↦ (G x - (N : ℝ)) ^ 2 / (N : ℝ) ^ 2) volume (-X₀) X₀ :=
      hii _ (by fun_prop)
    have i2 : IntervalIntegrable (fun x ↦ U x / (N : ℝ)) volume (-X₀) X₀ :=
      hii _ (by fun_prop)
    rw [hW, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_div,
      intervalIntegral.integral_div]
    have h1 : (∫ x in (-X₀)..X₀, (G x - (N : ℝ)) ^ 2) / (N : ℝ) ^ 2 ≤
        (ε₂ + 2 * ε₁) + nb * ((Q : ℝ) ^ (K + 1) * (V + ε₁)) / (N : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
      linarith
    have h2 : (∫ x in (-X₀)..X₀, U x) / (N : ℝ) ≤
        ((K : ℝ) + 1) * (V + ε₁) / (4 * (Q : ℝ) * ρ ^ 2) := by
      rw [div_le_iff₀ hN0]
      linarith
    linarith
  have hfin : μ {x | 3 / 4 ≤ W x} ≠ ⊤ := by
    refine ((measure_mono (Set.subset_univ _)).trans_lt ?_).ne
    rw [hμ, Measure.restrict_apply_univ]
    exact measure_Icc_lt_top
  calc
    volume (fracPowerBadSet γ L X₀ r) ≤ volume ({x | 3 / 4 ≤ W x} ∩ Set.Icc (-X₀) X₀) :=
      measure_mono hbadW
    _ ≤ μ {x | 3 / 4 ≤ W x} := Measure.le_restrict_apply _ _
    _ = ENNReal.ofReal (μ.real {x | 3 / 4 ≤ W x}) := (ENNReal.ofReal_toReal hfin).symm
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hint_eq] at hmarkov
      have hnbb : nb * ((Q : ℝ) ^ (K + 1) * (V + ε₁)) ≤
          ((N : ℝ) * (2 * (Q : ℝ)) ^ (2 * (K + 1)) * D) * ((Q : ℝ) ^ (K + 1) * (V + ε₁)) :=
        mul_le_mul_of_nonneg_right hbad (by positivity)
      have hdivb : nb * ((Q : ℝ) ^ (K + 1) * (V + ε₁)) / (N : ℝ) ^ 2 ≤
          ((N : ℝ) * (2 * (Q : ℝ)) ^ (2 * (K + 1)) * D) * ((Q : ℝ) ^ (K + 1) * (V + ε₁)) /
            (N : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hnbb (by positivity)
      linarith

/-- Algebraic decay bound on the four error terms of `volume_fracPowerBadSet_le` under the scale
choice `u = N^θ`, `Q = ⌊u^4⌋₊`, `T = u^{16(k + 1)}`, `T₁ = (b / 2) u^{32(k + 1)}`. -/
private lemma dyadic_rhs_le_div_sq {γ X₀ u b b' : ℝ} {L N Q : ℕ} (hL : 1 ≤ L) (hN1 : 1 ≤ N)
    (hQ1 : 1 ≤ Q) (hX₀ : 0 < X₀) (hb : 0 < b) (hb' : 0 < b') (hu2 : 2 ≤ u)
    (hu : u = (N : ℝ) ^ ((γ - (⌊γ⌋₊ : ℝ)) / (32 * ((⌊γ⌋₊ : ℝ) + 1))))
    (hς0 : 0 < γ - (⌊γ⌋₊ : ℝ)) (hς1 : γ - (⌊γ⌋₊ : ℝ) < 1)
    (hQu : (Q : ℝ) ≤ u ^ 4) (hQl : u ^ 4 / 2 ≤ (Q : ℝ)) :
    let k := ⌊γ⌋₊
    let ς := γ - (k : ℝ)
    let θ := ς / (32 * ((k : ℝ) + 1))
    let T := u ^ (16 * (k + 1))
    let T₁ := b / 2 * u ^ (32 * (k + 1))
    let δ := b' / 2 * (2 * (N : ℝ)) ^ (ς - 1)
    let D := 2 * T / δ + 1
    let c₁ := 2 / (Real.pi * b)
    let c₂ := 4 / (b' * (2 : ℝ) ^ (ς - 1))
    let c₃ := (4 : ℝ) ^ θ / θ
    let A3 := (4 : ℝ) ^ (k + 1) * (2 * X₀ + c₁) * (c₂ + 1)
    let A4 := ((k : ℝ) + 1) * (2 * X₀ + c₁) * (16 * ((k : ℝ) + 1) * (L : ℝ) ^ k) ^ 2 * c₃ ^ 2 / 2
    let C := 4 / 3 * (1 / Real.pi + 2 * c₁ + A3 + A4)
    4 / 3 *
      ((Q : ℝ) ^ (2 * (k + 1)) / (Real.pi * T) +
        2 * ((Q : ℝ) ^ (k + 1) / (Real.pi * T₁)) +
        ((N : ℝ) * (2 * (Q : ℝ)) ^ (2 * (k + 1)) * D) *
          ((Q : ℝ) ^ (k + 1) * (2 * X₀ + (Q : ℝ) ^ (k + 1) / (Real.pi * T₁))) / (N : ℝ) ^ 2 +
        ((k : ℝ) + 1) * (2 * X₀ + (Q : ℝ) ^ (k + 1) / (Real.pi * T₁)) /
          (4 * (Q : ℝ) * fracPowerRho γ L N ^ 2)) ≤ C / u ^ 2 := by
  intro k ς θ T T₁ δ D c₁ c₂ c₃ A3 A4 C
  have hx1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hx0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hθ0 : 0 < θ := by positivity
  have hupow : ∀ i j : ℕ, i ≤ j → u ^ i ≤ u ^ j := fun i j h ↦ pow_le_pow_right₀ hu1 h
  have hxς : (N : ℝ) ^ ς = u ^ (32 * (k + 1)) := by
    rw [hu, ← Real.rpow_mul_natCast hx0.le]
    congr 1
    dsimp [θ, ς, k]
    push_cast
    field_simp
  have hxu : u ^ (32 * (k + 1)) ≤ (N : ℝ) := by
    rw [← hxς]
    calc
      (N : ℝ) ^ ς ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hς1.le
      _ = (N : ℝ) := Real.rpow_one _
  set m := k + 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hA30 : 0 ≤ A3 := by positivity
  have hT0 : 0 < T := by positivity
  have hT₁0 : 0 < T₁ := by positivity
  have hupa : ∀ i j l : ℕ, i = j + l → u ^ i = u ^ j * u ^ l := fun i j l h ↦ by rw [h, pow_add]
  have hQk : (Q : ℝ) ^ m ≤ u ^ (4 * m) := by
    rw [pow_mul u 4 m]
    exact pow_le_pow_left₀ hQ0.le hQu _
  have hQk2 : (Q : ℝ) ^ (2 * m) ≤ u ^ (8 * m) := by
    rw [show 8 * m = 4 * (2 * m) by ring, pow_mul u 4 (2 * m)]
    exact pow_le_pow_left₀ hQ0.le hQu _
  have hε₁ : (Q : ℝ) ^ m / (Real.pi * T₁) ≤ c₁ / u ^ 2 := by
    calc
      (Q : ℝ) ^ m / (Real.pi * T₁) ≤ u ^ (4 * m) / (Real.pi * T₁) := by gcongr
      _ = c₁ / u ^ (28 * m) := by
          dsimp [T₁, c₁]
          rw [← hm, hupa (32 * m) (4 * m) (28 * m) (by ring)]
          field_simp
      _ ≤ c₁ / u ^ 2 := div_le_div_of_nonneg_left hc₁0 (by positivity) (hupow 2 _ (by omega))
  have hε₁' : (Q : ℝ) ^ m / (Real.pi * T₁) ≤ c₁ :=
    hε₁.trans (div_le_self hc₁0 (one_le_pow₀ hu1))
  have hε₂ : (Q : ℝ) ^ (2 * m) / (Real.pi * T) ≤ (1 / Real.pi) / u ^ 2 := by
    calc
      (Q : ℝ) ^ (2 * m) / (Real.pi * T) ≤ u ^ (8 * m) / (Real.pi * T) := by gcongr
      _ = (1 / Real.pi) / u ^ (8 * m) := by
          dsimp [T]
          rw [← hm, hupa (16 * m) (8 * m) (8 * m) (by ring)]
          field_simp
      _ ≤ (1 / Real.pi) / u ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (hupow 2 _ (by omega))
  have hδN : δ * (N : ℝ) = b' / 2 * (2 : ℝ) ^ (ς - 1) * u ^ (32 * m) := by
    dsimp [δ]
    rw [Real.mul_rpow (by norm_num) hx0.le, ← hxς, Real.rpow_sub_one hx0.ne']
    field_simp
  have hDN : D / (N : ℝ) ≤ (c₂ + 1) / u ^ (16 * m) := by
    have he : D / (N : ℝ) = c₂ / u ^ (16 * m) + 1 / (N : ℝ) := by
      dsimp [D, T, c₂]
      rw [add_div, div_div, hδN, ← hm, hupa (32 * m) (16 * m) (16 * m) (by ring)]
      field_simp
      ring
    have h1 : 1 / (N : ℝ) ≤ 1 / u ^ (16 * m) :=
      one_div_le_one_div_of_le (by positivity) ((hupow _ _ (by omega)).trans hxu)
    rw [he, add_div]
    linarith only [h1]
  have hP : (2 * (Q : ℝ)) ^ (2 * m) * (Q : ℝ) ^ m ≤ (4 : ℝ) ^ m * u ^ (12 * m) := by
    have h4 : (2 * (Q : ℝ)) ^ (2 * m) = (4 : ℝ) ^ m * (Q : ℝ) ^ (2 * m) := by
      rw [mul_pow, pow_mul]
      norm_num
    rw [h4, hupa (12 * m) (8 * m) (4 * m) (by ring), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hQk2 hQk (by positivity) (by positivity))
      (by positivity)
  have hE : 2 * X₀ + (Q : ℝ) ^ m / (Real.pi * T₁) ≤ 2 * X₀ + c₁ := by linarith only [hε₁']
  have h3 : ((N : ℝ) * (2 * (Q : ℝ)) ^ (2 * m) * D) *
      ((Q : ℝ) ^ m * (2 * X₀ + (Q : ℝ) ^ m / (Real.pi * T₁))) / (N : ℝ) ^ 2 ≤ A3 / u ^ 2 := by
    have he : ((N : ℝ) * (2 * (Q : ℝ)) ^ (2 * m) * D) *
        ((Q : ℝ) ^ m * (2 * X₀ + (Q : ℝ) ^ m / (Real.pi * T₁))) / (N : ℝ) ^ 2 =
        ((2 * (Q : ℝ)) ^ (2 * m) * (Q : ℝ) ^ m) *
          (2 * X₀ + (Q : ℝ) ^ m / (Real.pi * T₁)) * (D / (N : ℝ)) := by
      field_simp
    rw [he]
    calc
      ((2 * (Q : ℝ)) ^ (2 * m) * (Q : ℝ) ^ m) *
          (2 * X₀ + (Q : ℝ) ^ m / (Real.pi * T₁)) * (D / (N : ℝ))
        ≤ ((4 : ℝ) ^ m * u ^ (12 * m)) * (2 * X₀ + c₁) * ((c₂ + 1) / u ^ (16 * m)) := by gcongr
      _ = A3 / u ^ (4 * m) := by
          dsimp [A3]
          rw [← hm, hupa (16 * m) (12 * m) (4 * m) (by ring)]
          field_simp
      _ ≤ A3 / u ^ 2 := div_le_div_of_nonneg_left hA30 (by positivity) (hupow 2 (4 * m) (by omega))
  have hlog0 : 0 < Real.log (4 * (N : ℝ)) := Real.log_pos (by linarith only [hx1])
  have hlog : Real.log (4 * (N : ℝ)) ≤ c₃ * u := by
    have hl := Real.log_le_rpow_div (x := 4 * (N : ℝ)) (by positivity) hθ0
    rw [Real.mul_rpow (by norm_num) hx0.le] at hl
    have hu' : (N : ℝ) ^ θ = u := hu.symm
    rw [hu'] at hl
    dsimp [c₃]
    calc
      Real.log (4 * (N : ℝ)) ≤ (4 : ℝ) ^ θ * u / θ := hl
      _ = (4 : ℝ) ^ θ / θ * u := by ring
  have hρ_inv : 1 / fracPowerRho γ L N ^ 2 =
      (16 * ((k : ℝ) + 1) * (L : ℝ) ^ k) ^ 2 * Real.log (4 * (N : ℝ)) ^ 2 := by
    rw [fracPowerRho_def, fracPowerEta_def]
    dsimp [k]
    field_simp
  have h4 : ((k : ℝ) + 1) * (2 * X₀ + (Q : ℝ) ^ m / (Real.pi * T₁)) /
      (4 * (Q : ℝ) * fracPowerRho γ L N ^ 2) ≤ A4 / u ^ 2 := by
    have hρ0 := fracPowerRho_pos (γ := γ) hL hN1
    have he : ((k : ℝ) + 1) * (2 * X₀ + (Q : ℝ) ^ m / (Real.pi * T₁)) /
        (4 * (Q : ℝ) * fracPowerRho γ L N ^ 2) =
        ((k : ℝ) + 1) * (2 * X₀ + (Q : ℝ) ^ m / (Real.pi * T₁)) /
          (4 * (Q : ℝ)) * (1 / fracPowerRho γ L N ^ 2) := by
      field_simp
    rw [he, hρ_inv]
    have hl2 : Real.log (4 * (N : ℝ)) ^ 2 ≤ (c₃ * u) ^ 2 := pow_le_pow_left₀ hlog0.le hlog 2
    calc
      ((k : ℝ) + 1) * (2 * X₀ + (Q : ℝ) ^ m / (Real.pi * T₁)) / (4 * (Q : ℝ)) *
          ((16 * ((k : ℝ) + 1) * (L : ℝ) ^ k) ^ 2 * Real.log (4 * (N : ℝ)) ^ 2)
        ≤ ((k : ℝ) + 1) * (2 * X₀ + c₁) / (4 * (u ^ 4 / 2)) *
            ((16 * ((k : ℝ) + 1) * (L : ℝ) ^ k) ^ 2 * (c₃ * u) ^ 2) := by gcongr
      _ = A4 / u ^ 2 := by
          dsimp [A4]
          field_simp
          ring
  have eC : C / u ^ 2 = 4 / 3 * ((1 / Real.pi) / u ^ 2 + 2 * (c₁ / u ^ 2) + A3 / u ^ 2 +
      A4 / u ^ 2) := by
    dsimp [C]
    field_simp
  rw [eC]
  gcongr ?_ * ?_
  linarith only [hε₁, hε₂, h3, h4]

/-- For every non-integer `γ > 0`, block length `L ≥ 1`, and radius `X₀ > 0`,
`volume (fracPowerBadSet γ L X₀ r) → 0` as `r → ∞`. -/
theorem tendsto_volume_fracPowerBadSet {γ : ℝ} (hγ : 0 < γ) (hγZ : ∀ m : ℤ, γ ≠ (m : ℝ))
    {L : ℕ} (hL : 1 ≤ L) {X₀ : ℝ} (hX₀ : 0 < X₀) :
    Tendsto (fun r ↦ volume (fracPowerBadSet γ L X₀ r)) atTop (𝓝 0) := by
  obtain ⟨b, B, hb, _, hfr⟩ := fracPowerFreq_lower_bound hγZ
  obtain ⟨b', B', hb', _, hdfr⟩ := fracPowerDFreq_lower_bound hγZ
  set k := ⌊γ⌋₊ with hk
  set ς := γ - (k : ℝ) with hς
  have hkγ : (k : ℝ) ≤ γ := Nat.floor_le hγ.le
  have hkne : (k : ℝ) ≠ γ := fun h ↦ hγZ k (by rw [← h]; norm_cast)
  have hς0 : 0 < ς := sub_pos.mpr (lt_of_le_of_ne hkγ hkne)
  have hς1 : ς < 1 := by
    rw [hς]
    linarith [Nat.lt_floor_add_one γ]
  set θ := ς / (32 * ((k : ℝ) + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  set c₁ := 2 / (Real.pi * b)
  set c₂ := 4 / (b' * (2 : ℝ) ^ (ς - 1))
  set c₃ := (4 : ℝ) ^ θ / θ
  set A3 := (4 : ℝ) ^ (k + 1) * (2 * X₀ + c₁) * (c₂ + 1)
  set A4 := ((k : ℝ) + 1) * (2 * X₀ + c₁) * (16 * ((k : ℝ) + 1) * (L : ℝ) ^ k) ^ 2 * c₃ ^ 2 / 2
  set C := 4 / 3 * (1 / Real.pi + 2 * c₁ + A3 + A4)
  set M := max 2 (max (2 / b) (max (2 * ((k : ℝ) + 1) * B / b) (2 * ((k : ℝ) + 1) * B' / b')))
  have key : ∀ r : ℕ, M ≤ ((2 ^ r : ℕ) : ℝ) ^ θ →
      volume (fracPowerBadSet γ L X₀ r) ≤
        ENNReal.ofReal (C / (((2 ^ r : ℕ) : ℝ) ^ θ) ^ 2) := by
    intro r hMu
    set N : ℕ := 2 ^ r
    set u : ℝ := (N : ℝ) ^ θ with hu
    have hN1 : 1 ≤ N := Nat.one_le_two_pow
    have hx1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hx0 : (0 : ℝ) < (N : ℝ) := by linarith
    have hu2 : 2 ≤ u := (le_max_left _ _).trans hMu
    have hu1 : 1 ≤ u := by linarith
    have hub : 2 / b ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hMu
    have huB : 2 * ((k : ℝ) + 1) * B / b ≤ u :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hMu
    have huB' : 2 * ((k : ℝ) + 1) * B' / b' ≤ u :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hMu
    have hupow : ∀ i j : ℕ, i ≤ j → u ^ i ≤ u ^ j := fun i j h ↦ pow_le_pow_right₀ hu1 h
    have hxς : (N : ℝ) ^ ς = u ^ (32 * (k + 1)) := by
      rw [hu, ← Real.rpow_mul_natCast hx0.le]
      congr 1
      rw [hθ]
      push_cast
      field_simp
    have hxu : u ^ (32 * (k + 1)) ≤ (N : ℝ) := by
      rw [← hxς]
      calc
        (N : ℝ) ^ ς ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hς1.le
        _ = (N : ℝ) := Real.rpow_one _
    set Q : ℕ := ⌊u ^ 4⌋₊
    have hu16 : (16 : ℝ) ≤ u ^ 4 := by
      have hp := pow_le_pow_left₀ (by norm_num) hu2 4
      norm_num at hp
      linarith
    have hQu : (Q : ℝ) ≤ u ^ 4 := Nat.floor_le (by positivity)
    have hQl : u ^ 4 / 2 ≤ (Q : ℝ) := by
      have hfl := Nat.lt_floor_add_one (u ^ 4)
      linarith
    have hQ1 : 1 ≤ Q := by
      have h1R : (1 : ℝ) ≤ (Q : ℝ) := by linarith
      exact_mod_cast h1R
    have hQ0 : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
    have hcond : ∀ B₀ b₀ : ℝ, 0 < b₀ → 2 * ((k : ℝ) + 1) * B₀ / b₀ ≤ u →
        ∀ s : ℝ, (N : ℝ) ≤ s → 2 * ((k : ℝ) + 1) * (Q : ℝ) * B₀ ≤ b₀ * s := by
      intro B₀ b₀ hb₀ hu' s hs
      have h1 : 2 * ((k : ℝ) + 1) * B₀ ≤ u * b₀ := (div_le_iff₀ hb₀).mp hu'
      have h2 : u ^ 5 ≤ (N : ℝ) := (hupow 5 _ (by omega)).trans hxu
      rcases le_or_gt 0 (2 * ((k : ℝ) + 1) * B₀) with hB₀ | hB₀
      · calc
          2 * ((k : ℝ) + 1) * (Q : ℝ) * B₀ = 2 * ((k : ℝ) + 1) * B₀ * (Q : ℝ) := by ring
          _ ≤ u * b₀ * u ^ 4 := mul_le_mul h1 hQu hQ0.le (by positivity)
          _ = b₀ * u ^ 5 := by ring
          _ ≤ b₀ * s := by
              gcongr
              linarith
      · have hbs0 : 0 ≤ b₀ * s := mul_nonneg hb₀.le (by linarith)
        nlinarith
    set T : ℝ := u ^ (16 * (k + 1)) with hT
    set T₁ : ℝ := b / 2 * u ^ (32 * (k + 1)) with hT₁
    set δ : ℝ := b' / 2 * (2 * (N : ℝ)) ^ (ς - 1) with hδ
    set D : ℝ := 2 * T / δ + 1 with hD
    have hT0 : 0 < T := by positivity
    have hδ0 : 0 < δ := by positivity
    have hD0 : 0 ≤ D := by positivity
    have hTT₁ : T ≤ T₁ := by
      have h1 : 1 ≤ b / 2 * u ^ (16 * (k + 1)) := by
        have h2b : 2 / b ≤ u ^ (16 * (k + 1)) :=
          hub.trans (by simpa using hupow 1 _ (by omega))
        rw [div_le_iff₀ hb] at h2b
        linarith
      calc
        T = 1 * u ^ (16 * (k + 1)) := by rw [hT]; ring
        _ ≤ b / 2 * u ^ (16 * (k + 1)) * u ^ (16 * (k + 1)) := by gcongr
        _ = T₁ := by
            rw [hT₁, show 32 * (k + 1) = 16 * (k + 1) + 16 * (k + 1) by ring, pow_add]
            ring
    have hfreq : ∀ n ∈ Finset.Ico N (2 * N), ∀ ℓ : Fin (k + 1) → ℤ, ℓ ≠ 0 →
        (∀ j, |ℓ j| < (Q : ℤ)) → T₁ ≤ |fracPowerXi γ (n : ℝ) ℓ| := by
      intro n hn ℓ hℓ hℓQ
      rw [Finset.mem_Ico] at hn
      have hn1 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
      have hℓQ' : ∀ j, |(ℓ j : ℝ)| ≤ (Q : ℝ) := fun j ↦ by
        have hj := hℓQ j
        rw [← Int.cast_abs]
        exact_mod_cast hj.le
      have hxi := hfr (Q : ℝ) (n : ℝ) ℓ hℓ hℓQ' (hx1.trans hn1) (hcond B b hb huB (n : ℝ) hn1)
      have h2 : (N : ℝ) ^ ς ≤ (n : ℝ) ^ ς := Real.rpow_le_rpow hx0.le hn1 hς0.le
      rw [hxς] at h2
      calc
        T₁ = b / 2 * u ^ (32 * (k + 1)) := hT₁
        _ ≤ b / 2 * (n : ℝ) ^ ς := by gcongr
        _ ≤ |fracPowerXi γ (n : ℝ) ℓ| := hxi
    have hcount : ∀ ℓ' : Fin (k + 1) → ℤ, ℓ' ≠ 0 → (∀ j, |ℓ' j| < (Q : ℤ)) → ∀ A : ℝ,
        (((Finset.Ico N (2 * N)).filter
          (fun n' : ℕ ↦ |A + fracPowerXi γ (n' : ℝ) ℓ'| < T)).card : ℝ) ≤ D := by
      intro ℓ' hℓ' hℓQ A
      have hℓQ' : ∀ j, |(ℓ' j : ℝ)| ≤ (Q : ℝ) := fun j ↦ by
        have hj := hℓQ j
        rw [← Int.cast_abs]
        exact_mod_cast hj.le
      rw [hD]
      refine count_close_fracPowerXi γ hN1 ℓ' A T δ hT0.le hδ0 fun s hs1 hs2 ↦ ?_
      have hd := hdfr (Q : ℝ) s ℓ' hℓ' hℓQ' (hx1.trans hs1) (hcond B' b' hb' huB' s hs1)
      have h2 : (2 * (N : ℝ)) ^ (ς - 1) ≤ s ^ (ς - 1) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hs2 (by linarith)
      calc
        δ = b' / 2 * (2 * (N : ℝ)) ^ (ς - 1) := hδ
        _ ≤ b' / 2 * s ^ (ς - 1) := by gcongr
        _ ≤ |fracPowerDXi γ s ℓ'| := hd
    have hmain :=
      volume_fracPowerBadSet_le (γ := γ) hL hX₀ r N Q rfl hQ1 hT0 hTT₁ hD0 hfreq hcount
    refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
    exact dyadic_rhs_le_div_sq hL hN1 hQ1 hX₀ hb hb' hu2 hu hς0 hς1 hQu hQl
  have hu_lim : Tendsto (fun r : ℕ ↦ ((2 ^ r : ℕ) : ℝ) ^ θ) atTop atTop :=
    (tendsto_rpow_atTop hθ0).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
  have hlim : Tendsto (fun r : ℕ ↦ ENNReal.ofReal (C / (((2 ^ r : ℕ) : ℝ) ^ θ) ^ 2)) atTop
      (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal
      (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hu_lim))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hu_lim.eventually_ge_atTop M] with r hr using key r hr

/-! ### Unconditional resolution of Question 4.13 (`thm_413_a`, `thm_413_iff`, `thm_413`) -/

/-- Almost-everywhere thickness clause of `thm_413_a`: if `γ > 0` and `γ ∉ ℤ`, then for
Lebesgue-almost every `x ∈ ℝ`, `fracPowerSet γ x` is thick (`Set.IsThick`). -/
theorem thm_413_a_isThick {γ : ℝ} (hγ : 0 < γ) (hγZ : ∀ m : ℤ, γ ≠ (m : ℝ)) :
    ∀ᵐ x : ℝ, (fracPowerSet γ x).IsThick :=
  ae_isThick_fracPowerSet_of_tendsto_badSet γ fun _ hL _ hX₀ ↦
    tendsto_volume_fracPowerBadSet hγ hγZ hL hX₀

/-- Infinite-sumset clause of `thm_413_a`: if `γ > 0` and `γ ∉ ℤ`, then for Lebesgue-almost every
`x ∈ ℝ`, `fracPowerSet γ x` contains `sumset B C` for infinite subsets `B, C ⊆ posNatSet`. -/
theorem thm_413_a_sumset {γ : ℝ} (hγ : 0 < γ) (hγZ : ∀ m : ℤ, γ ≠ (m : ℝ)) :
    ∀ᵐ x : ℝ, ∃ B C : Set ℕ,
      B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧
        sumset B C ⊆ fracPowerSet γ x :=
  ae_sumset_fracPowerSet_of_tendsto_badSet γ fun _ hL _ hX₀ ↦
    tendsto_volume_fracPowerBadSet hγ hγZ hL hX₀

/-- **Non-integer exponent theorem (`thm_413_a`)**: if `γ > 0` and `γ ∉ ℤ`,
then for Lebesgue-almost every `x ∈ ℝ`, `fracPowerSet γ x` is thick and hence contains `sumset B C`
for some infinite subsets `B, C ⊆ posNatSet`. -/
theorem thm_413_a {γ : ℝ} (hγ : 0 < γ) (hγZ : ∀ m : ℤ, γ ≠ (m : ℝ)) :
    (∀ᵐ x : ℝ, (fracPowerSet γ x).IsThick) ∧
      ∀ᵐ x : ℝ, ∃ B C : Set ℕ,
        B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧
          sumset B C ⊆ fracPowerSet γ x := by
  exact ⟨thm_413_a_isThick hγ hγZ, thm_413_a_sumset hγ hγZ⟩

private lemma ae_irrational_real : ∀ᵐ x : ℝ, Irrational x := by
  have hsub : {x : ℝ | ¬ Irrational x} ⊆ Set.range ((↑) : ℚ → ℝ) := fun x hx ↦ by
    simpa [Irrational] using hx
  exact measure_mono_null hsub ((Set.countable_range _).measure_zero volume)

/-- **Complete characterization for Question 4.13 (`thm_413_iff`)**: for
`γ > 0`, `fracPowerSet γ x` contains an infinite sumset `B + C` (`B, C ⊆ posNatSet` infinite) for
Lebesgue-almost every `x ∈ ℝ` if and only if `γ` is not a positive integer
(`∀ d : ℕ, 1 ≤ d → γ ≠ (d : ℝ)`). -/
theorem thm_413_iff {γ : ℝ} (hγ : 0 < γ) :
    (∀ᵐ x : ℝ, ∃ B C : Set ℕ,
      B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧
        sumset B C ⊆ fracPowerSet γ x) ↔
      ∀ d : ℕ, 1 ≤ d → γ ≠ (d : ℝ) := by
  constructor
  · intro h d _ hγd
    obtain ⟨x, ⟨B, C, _, _, hBinf, hCinf, hsub⟩, hx⟩ := (h.and ae_irrational_real).exists
    rw [hγd] at hsub
    exact thm_413_b_sumset d hx hBinf hCinf hsub
  · intro h
    refine thm_413_a_sumset hγ fun m hm ↦ ?_
    rcases Int.eq_nat_or_neg m with ⟨d, rfl | rfl⟩
    · rcases eq_or_ne d 0 with rfl | hd0
      · simp at hm
        linarith
      · exact h d (by omega) (by simpa using hm)
    · have hpos : (0 : ℝ) < ((-(d : ℤ) : ℤ) : ℝ) := hm ▸ hγ
      push_cast at hpos
      linarith [Nat.cast_nonneg (α := ℝ) d]

/-- Natural-number form of `thm_413_iff` (`∀ d : ℕ, γ ≠ (d : ℝ)`). -/
theorem thm_413_iff_nat {γ : ℝ} (hγ : 0 < γ) :
    (∀ᵐ x : ℝ, ∃ B C : Set ℕ,
      B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧
        sumset B C ⊆ fracPowerSet γ x) ↔
      ∀ d : ℕ, γ ≠ (d : ℝ) := by
  rw [thm_413_iff hγ]
  constructor
  · intro h d hγd
    rcases eq_or_ne d 0 with rfl | hd0
    · simp at hγd
      linarith
    · exact h d (by omega) hγd
  · exact fun h d _ ↦ h d

/-- **Combined main theorem of Section 11 (`thm_413`)**: for `γ > 0`,
(a) if `γ ∉ ℤ` then for almost every `x ∈ ℝ`, `fracPowerSet γ x` is thick and contains `B + C` for
infinite `B, C ⊆ posNatSet`;
(b) if `γ = d ∈ ℕ_{≥ 1}` and `x` is irrational then `fracPowerSet γ x` contains no `B + F` with
`B ⊆ posNatSet` infinite and `F ⊆ ℤ`, `|F| = d + 1` (hence no infinite sumset `B + C`); and
consequently `fracPowerSet γ x` contains an infinite sumset `B + C` for almost every `x ∈ ℝ` if
and only if `∀ d : ℕ, 1 ≤ d → γ ≠ (d : ℝ)`. -/
theorem thm_413 {γ : ℝ} (hγ : 0 < γ) :
    ((∀ m : ℤ, γ ≠ (m : ℝ)) →
      (∀ᵐ x : ℝ, (fracPowerSet γ x).IsThick) ∧
        ∀ᵐ x : ℝ, ∃ B C : Set ℕ,
          B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧
            sumset B C ⊆ fracPowerSet γ x) ∧
      (∀ d : ℕ, 1 ≤ d → γ = (d : ℝ) → ∀ x : ℝ, Irrational x →
        (∀ B : Set ℕ, B ⊆ posNatSet → B.Infinite →
          ∀ F : Set ℤ, F.ncard = d + 1 →
            ¬ sumset (((↑) : ℕ → ℤ) '' B) F ⊆ ((↑) : ℕ → ℤ) '' fracPowerSet γ x) ∧
          ∀ B C : Set ℕ, B ⊆ posNatSet → C ⊆ posNatSet → B.Infinite → C.Infinite →
            ¬ sumset B C ⊆ fracPowerSet γ x) ∧
      ((∀ᵐ x : ℝ, ∃ B C : Set ℕ,
          B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧
            sumset B C ⊆ fracPowerSet γ x) ↔
        ∀ d : ℕ, 1 ≤ d → γ ≠ (d : ℝ)) := by
  refine ⟨fun hγZ ↦ thm_413_a hγ hγZ, ?_, thm_413_iff hγ⟩
  intro d _ hγd x hx
  rw [hγd]
  exact thm_413_b d hx

end Papers.arxiv_2610_39637
