module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghislain Fourier, "Makhlin polytopes are
   Demazure string polytopes", arXiv:2608.23431, https://arxiv.org/abs/2608.23431. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23431.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Makhlin Comparison, B/C Similarity Identification, and Diagonal Cancellation

Formalizes the translation parity at the last fundamental weight, the explicit diagonal
comparison between Makhlin's type-`B_n` polytope and the type-`C_n` FFLV polytope, the spin
direction relation in orthonormal `ε`-coordinates, the identification of the `B/C` string-cone
similarity `Γ_n` with `2 D_n⁻¹` in FFLV coordinates, the short-diagonal coordinate count `n`
versus `N - n = n^2 - n`, and the diagonal cancellation algebra for `U_n = D_n X_n D_n⁻¹` and
`c_λ = (1 / 2) D_n t_{n, μ}`. All proofs in this module use strictly standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_23431

open scoped Matrix Pointwise
open TauCeti TauCeti.DynkinType LatticePolytope DemazureString PaperLib.DemazureString

section PrivateHelpers

private lemma list_sum_map_two_mul {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map (fun a ↦ 2 * f a)).sum = 2 * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma sum_filter_ge_cWeightOfBWeightR {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ)
    (i : ℕ) (hi : i ≤ n - 1) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ (k : ℕ)), cWeightOfBWeightR n lam k =
      2 * ((∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ (k : ℕ) ∧ (k : ℕ) + 1 < n),
          lam k) +
        lam ⟨n - 1, Nat.sub_lt hn one_pos⟩ / 2) := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn one_pos⟩
  have hsplit : Finset.univ.filter (fun k : Fin n ↦ i ≤ (k : ℕ)) =
      insert lastIdx
        (Finset.univ.filter (fun k : Fin n ↦ i ≤ (k : ℕ) ∧ (k : ℕ) + 1 < n)) := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hk
      by_cases hlt : (k : ℕ) + 1 < n
      · exact Or.inr ⟨hk, hlt⟩
      · exact Or.inl (Fin.ext (by dsimp [lastIdx]; omega))
    · rintro (rfl | ⟨hk, _⟩)
      · exact hi
      · exact hk
  have hnot : lastIdx ∉
      Finset.univ.filter (fun k : Fin n ↦ i ≤ (k : ℕ) ∧ (k : ℕ) + 1 < n) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro _
    dsimp [lastIdx]
    omega
  rw [hsplit, Finset.sum_insert hnot]
  have hlast : cWeightOfBWeightR n lam lastIdx = lam lastIdx := by
    rw [cWeightOfBWeightR_apply,
      ite_eq_right_iff.mpr (fun h ↦ by dsimp [lastIdx] at h; omega)]
  have hcongr :
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ (k : ℕ) ∧ (k : ℕ) + 1 < n),
          cWeightOfBWeightR n lam k =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ (k : ℕ) ∧ (k : ℕ) + 1 < n),
          2 * lam k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rw [cWeightOfBWeightR_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hk.2 h)]
  rw [hlast, hcongr, ← Finset.mul_sum]
  ring

private lemma cflLinearMatrix_conj_entry (n : ℕ) (c₁ c₂ : FFLVIdx n) :
    (if c₁.isShortDiag then (2 : ℝ) else 1) * (cflLinearMatrix n c₁ c₂ : ℝ) /
        (if c₂.isShortDiag then (2 : ℝ) else 1) =
      (compositeIntMatrix n c₁ c₂ : ℝ) := by
  by_cases hc₂ : c₂.isShortDiag
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc₂ h), cflLinearMatrix_shortDiag_col n c₁ hc₂,
      compositeIntMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hc₂ h)]
    by_cases heq : c₁ = c₂
    · subst heq
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hc₂ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, le_rfl⟩ h)]
      norm_num
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
      by_cases hlt : c₁.col = c₂.col ∧ c₁.row.1 < c₂.row.1
      · have hnot₁ : ¬ c₁.isShortDiag := by
          rw [FFLVIdx.isShortDiag_iff]
          have h2 : (c₂.row : ℕ) + c₂.col = 2 * n - 2 :=
            (FFLVIdx.isShortDiag_iff c₂).mp hc₂
          have hcol : (c₁.col : ℕ) = c₂.col := congrArg Fin.val hlt.1
          omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot₁),
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hlt.1, hlt.2.le⟩ h)]
        norm_num
      · have hnot : ¬ (c₁.col = c₂.col ∧ c₁.row.1 ≤ c₂.row.1) := by
          rintro ⟨hcol, hle⟩
          exact hlt ⟨hcol, lt_of_le_of_ne hle fun hrow ↦ heq (FFLVIdx.ext (Fin.ext hrow) hcol)⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
        norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc₂), compositeIntMatrix_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hc₂)]
    split_ifs <;> push_cast <;> ring

end PrivateHelpers

section TranslationParity

/-- On any short-diagonal coordinate `c.isShortDiag`, the Cleusters--Fourier--Lerner
fundamental translation `cflTranslation n (Pi.single ⟨n - 1, _⟩ 1)` at the last fundamental
weight evaluates to `1` (`\label{lem:translation}`). -/
theorem cflTranslation_last_shortDiag {n : ℕ} (hn : 0 < n) {c : FFLVIdx n}
    (hc : c.isShortDiag) :
    cflTranslation n (Pi.single ⟨n - 1, Nat.sub_lt hn one_pos⟩ 1) c = 1 := by
  rw [cflTranslation_single, cflFundamentalTranslation_last hn c,
    ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]

/-- Off the short diagonal (`¬ c.isShortDiag`), every nonzero entry of the translation vector
`cflTranslation n (Pi.single ⟨n - 1, _⟩ 1)` equals `2` (`\label{lem:translation}`). -/
theorem cflTranslation_last_offShortDiag_ne_zero {n : ℕ} (hn : 0 < n) {c : FFLVIdx n}
    (hc : ¬ c.isShortDiag)
    (hne : cflTranslation n (Pi.single ⟨n - 1, Nat.sub_lt hn one_pos⟩ 1) c ≠ 0) :
    cflTranslation n (Pi.single ⟨n - 1, Nat.sub_lt hn one_pos⟩ 1) c = 2 := by
  rw [cflTranslation_single, cflFundamentalTranslation_last hn c,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hc)] at hne ⊢
  split_ifs at hne ⊢
  · rfl
  · exact absurd rfl hne

/-- Every off-short-diagonal coordinate of `cflFundamentalTranslation n ⟨n - 1, _⟩` is
divisible by `2` in `ℤ`. -/
theorem two_dvd_cflFundamentalTranslation_last {n : ℕ} (hn : 0 < n) {c : FFLVIdx n}
    (hc : ¬ c.isShortDiag) :
    2 ∣ cflFundamentalTranslation n ⟨n - 1, Nat.sub_lt hn one_pos⟩ c := by
  rw [cflFundamentalTranslation_last hn c, ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
  split_ifs
  · exact dvd_refl 2
  · exact dvd_zero 2

/-- Real cast of the composite fundamental translation `compositeFundTranslation n i c`, showing
the exact rescaling `D_n` for `i + 1 < n` and `(1 / 2) D_n` for `i + 1 = n`. -/
theorem compositeFundTranslation_cast {n : ℕ} (i : Fin n) (c : FFLVIdx n) :
    (compositeFundTranslation n i c : ℝ) =
      if i.1 + 1 < n then
        (if c.isShortDiag then 2 else 1) * (cflFundamentalTranslation n i c : ℝ)
      else
        (if c.isShortDiag then 1 else (1 / 2 : ℝ)) * (cflFundamentalTranslation n i c : ℝ) := by
  rw [compositeFundTranslation_def]
  by_cases hi : i.1 + 1 < n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    split_ifs <;> simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
    by_cases hc : c.isShortDiag
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hc h), one_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      have hi_eq : i = ⟨n - 1, Nat.sub_lt hn one_pos⟩ :=
        Fin.ext (by dsimp only; have := i.isLt; omega)
      obtain ⟨m, hm⟩ := two_dvd_cflFundamentalTranslation_last hn hc
      rw [← hi_eq] at hm
      rw [hm, Int.mul_ediv_cancel_left m (by norm_num : (2 : ℤ) ≠ 0)]
      push_cast
      ring

end TranslationParity

section MakhlinComparison

/-- For every symplectic Dyck path `d` and coordinate vector `q`, evaluating the type-`C` Dyck
sum at `(makhlinHalfDiagEquiv n).symm q = 2 D_n⁻¹ q` doubles the type-`B` Dyck sum `dyckSumB d q`.
-/
theorem dyckSumC_makhlinHalfDiagEquiv_symm (n : ℕ) (d : SymplecticDyckPath n)
    (q : FFLVIdx n → ℝ) :
    dyckSumC d ((makhlinHalfDiagEquiv n).symm q) = 2 * dyckSumB d q := by
  rw [dyckSumC_def, dyckSumB_def, ← list_sum_map_two_mul]
  congr 1
  refine List.map_congr_left fun c _ ↦ ?_
  rw [makhlinHalfDiagEquiv_symm_apply, dyckWeightB_apply]
  split_ifs <;> ring

/-- Evaluating the type-`C` Dyck bound at `cWeightOfBWeightR n lam` doubles the type-`B` Dyck
bound `dyckBoundB lam d` for every symplectic Dyck path `d`. -/
theorem dyckBoundC_cWeightOfBWeightR (n : ℕ) (lam : Fin n → ℝ) (d : SymplecticDyckPath n) :
    dyckBoundC (cWeightOfBWeightR n lam) d = 2 * dyckBoundB lam d := by
  have hn : 0 < n := d.endCell.rank_pos
  have hstart_le : d.startRow ≤ n - 1 :=
    d.startRow_def ▸ Nat.le_pred_of_lt d.startCell.row.isLt
  rw [dyckBoundC_def, dyckBoundB_def]
  dsimp only
  by_cases hdiag : (d.endCell.row : ℕ) = d.endCell.col
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdiag h)]
    by_cases hlt : (d.endCell.row : ℕ) + 1 < n
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hdiag, hlt⟩ h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hk_lt : (k : ℕ) + 1 < n := lt_of_le_of_lt (Nat.add_le_add_right hk.2 1) hlt
      rw [cWeightOfBWeightR_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hk_lt h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hlt)]
      have hrow_eq : (d.endCell.row : ℕ) = n - 1 := by
        have := d.endCell.row.isLt
        omega
      have hfilter :
          Finset.univ.filter (fun k : Fin n ↦ d.startRow ≤ (k : ℕ) ∧ (k : ℕ) ≤ d.endCell.row) =
            Finset.univ.filter (fun k : Fin n ↦ d.startRow ≤ (k : ℕ)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := k.isLt
        omega
      rw [hfilter, sum_filter_ge_cWeightOfBWeightR hn lam d.startRow hstart_le]
      split_ifs
      rfl
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdiag),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hdiag),
      sum_filter_ge_cWeightOfBWeightR hn lam d.startRow hstart_le]
    split_ifs
    rfl

/-- Membership equivalence between `makhlinPolytope n lam` and `fflvPolytope n` at
`cWeightOfBWeightR n lam` under `(makhlinHalfDiagEquiv n).symm`. -/
theorem mem_makhlinPolytope_iff_makhlinHalfDiagEquiv_symm_mem_fflvPolytope (n : ℕ)
    (lam : Fin n → ℝ) (q : FFLVIdx n → ℝ) :
    q ∈ makhlinPolytope n lam ↔
      (makhlinHalfDiagEquiv n).symm q ∈ fflvPolytope n (cWeightOfBWeightR n lam) := by
  rw [mem_makhlinPolytope_iff, mem_fflvPolytope_iff]
  refine and_congr ?_ (forall_congr' fun d ↦ ?_)
  · refine forall_congr' fun c ↦ ?_
    rw [makhlinHalfDiagEquiv_symm_apply]
    split_ifs <;> constructor <;> intro h <;> linarith
  · rw [dyckSumC_makhlinHalfDiagEquiv_symm, dyckBoundC_cWeightOfBWeightR]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Explicit polytope equality (`\label{prop:MakhlinC}`):
`P_{\mathrm{Mak}}^{B_n}(\lambda) = ((1 / 2) D_n)(P_{\mathrm{FFLV}}^{C_n}(\mu))`. -/
theorem makhlinPolytope_eq_halfDiag_image_fflvPolytope (n : ℕ) (lam : Fin n → ℝ) :
    makhlinPolytope n lam =
      makhlinHalfDiagEquiv n '' fflvPolytope n (cWeightOfBWeightR n lam) := by
  ext q
  rw [mem_makhlinPolytope_iff_makhlinHalfDiagEquiv_symm_mem_fflvPolytope, Set.mem_image]
  constructor
  · intro hq
    exact ⟨(makhlinHalfDiagEquiv n).symm q, hq, (makhlinHalfDiagEquiv n).apply_symm_apply q⟩
  · rintro ⟨p, hp, rfl⟩
    simpa only [LinearEquiv.symm_apply_apply] using hp

/-- Explicit scaled image identity (`\label{prop:MakhlinC}`):
`P_{\mathrm{Mak}}^{B_n}(\lambda) = (1 / 2) • D_n(P_{\mathrm{FFLV}}^{C_n}(\mu))`. -/
theorem makhlinPolytope_eq_half_diag_image_fflvPolytope (n : ℕ) (lam : Fin n → ℝ) :
    makhlinPolytope n lam =
      (1 / 2 : ℝ) • (makhlinDiagEquiv n '' fflvPolytope n (cWeightOfBWeightR n lam)) := by
  rw [makhlinPolytope_eq_halfDiag_image_fflvPolytope]
  ext q
  simp only [Set.mem_image, Set.mem_smul_set]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨makhlinDiagEquiv n p, ⟨p, hp, rfl⟩, (makhlinHalfDiagEquiv_eq_half_smul n p).symm⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, makhlinHalfDiagEquiv_eq_half_smul n p⟩

/-- Inverse image identity
`2 D_n⁻¹(P_{\mathrm{Mak}}^{B_n}(\lambda)) = P_{\mathrm{FFLV}}^{C_n}(\mu)`. -/
theorem makhlinHalfDiagEquiv_symm_image_makhlinPolytope (n : ℕ) (lam : Fin n → ℝ) :
    (makhlinHalfDiagEquiv n).symm '' makhlinPolytope n lam =
      fflvPolytope n (cWeightOfBWeightR n lam) := by
  ext p
  rw [Set.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (mem_makhlinPolytope_iff_makhlinHalfDiagEquiv_symm_mem_fflvPolytope n lam q).mp hq
  · intro hp
    refine ⟨makhlinHalfDiagEquiv n p, ?_, (makhlinHalfDiagEquiv n).symm_apply_apply p⟩
    rw [mem_makhlinPolytope_iff_makhlinHalfDiagEquiv_symm_mem_fflvPolytope,
      LinearEquiv.symm_apply_apply]
    exact hp

/-- Spin-direction coordinate identity `μ_i = 2 λ_i` in orthonormal `ε`-coordinates. -/
theorem epsCoordOfCWeight_cWeightOfBWeightR (n : ℕ) (lam : Fin n → ℝ) (i : Fin n) :
    epsCoordOfCWeight n (cWeightOfBWeightR n lam) i = 2 * epsCoordOfBWeight n lam i := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hi : (i : ℕ) ≤ n - 1 := Nat.le_pred_of_lt i.isLt
  rw [epsCoordOfCWeight_def, epsCoordOfBWeight_def,
    sum_filter_ge_cWeightOfBWeightR hn lam i.1 hi]
  split_ifs
  rfl

end MakhlinComparison

section SimilarityAndCancellation

/-- Identification `Γ_n = 2 D_n⁻¹` (`\label{lem:GammaD}`) between the `B/C` string-cone
similarity map in FFLV coordinates and `(makhlinHalfDiagEquiv n).symm`. -/
theorem gammaFFLVEquiv_eq_makhlinHalfDiagEquiv_symm (n : ℕ) :
    gammaFFLVEquiv n = (makhlinHalfDiagEquiv n).symm := by
  ext x c
  rw [gammaFFLVEquiv_apply, makhlinHalfDiagEquiv_symm_apply]
  have h1 :
      bcSimilarityFactor (2 * n - 1)
          ((cflDemazureWord n)[(cflWordIdxEquiv n c : ℕ)]'(cflWordIdxEquiv n c).2) = 1 ↔
        c.isShortDiag := by
    have hidx : (cflWordIdxEquiv n c : ℕ) = (fflvCoordEquiv n c : ℕ) :=
      cflWordIdxEquiv_apply n c
    simpa only [hidx] using bcSimilarityFactor_cflDemazureWord_eq_one_iff n c
  by_cases hc : c.isShortDiag
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), h1.mpr hc, Nat.cast_one, one_mul]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
    have hne :
        bcSimilarityFactor (2 * n - 1)
            ((cflDemazureWord n)[(cflWordIdxEquiv n c : ℕ)]'(cflWordIdxEquiv n c).2) ≠ 1 :=
      fun h ↦ hc (h1.mp h)
    have htwo :
        bcSimilarityFactor (2 * n - 1)
            ((cflDemazureWord n)[(cflWordIdxEquiv n c : ℕ)]'(cflWordIdxEquiv n c).2) = 2 := by
      rw [bcSimilarityFactor_def] at hne ⊢
      split_ifs at hne ⊢
      · rfl
      · exact absurd rfl hne
    rw [htwo]
    norm_num

/-- Equivalent scaling form `Γ_n x = 2 • D_n⁻¹ x`. -/
theorem gammaFFLVEquiv_apply_eq_two_smul_diag_symm (n : ℕ) (x : FFLVIdx n → ℝ) :
    gammaFFLVEquiv n x = (2 : ℝ) • (makhlinDiagEquiv n).symm x := by
  rw [gammaFFLVEquiv_eq_makhlinHalfDiagEquiv_symm]
  ext c
  simp only [makhlinHalfDiagEquiv_symm_apply, Pi.smul_apply, smul_eq_mul,
    makhlinDiagEquiv_symm_apply]
  split_ifs <;> ring

/-- Exactly `n` coordinates of `FFLVIdx n` lie on the short diagonal `c.isShortDiag`. -/
theorem card_fflvIdx_isShortDiag (n : ℕ) :
    (Finset.univ.filter (FFLVIdx.isShortDiag (n := n))).card = n := by
  rw [← Fintype.card_subtype]
  have e : {c : FFLVIdx n // c.isShortDiag} ≃ Fin n :=
    { toFun := fun c ↦ c.1.row
      invFun := fun r ↦
        ⟨{ row := r
           col := ⟨2 * n - 2 - r.1, by have := r.isLt; omega⟩
           row_le_col := by dsimp only; have := r.isLt; omega
           sum_le := by dsimp only; have := r.isLt; omega },
          by rw [FFLVIdx.isShortDiag_iff]; dsimp only; have := r.isLt; omega⟩
      left_inv := fun ⟨c, hc⟩ ↦ by
        rw [FFLVIdx.isShortDiag_iff] at hc
        exact Subtype.ext (FFLVIdx.ext rfl (Fin.ext (by dsimp; omega)))
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Exactly `n^2 - n` coordinates of `FFLVIdx n` lie off the short diagonal `¬ c.isShortDiag`. -/
theorem card_fflvIdx_not_isShortDiag (n : ℕ) :
    (Finset.univ.filter (fun c : FFLVIdx n ↦ ¬ c.isShortDiag)).card = n ^ 2 - n := by
  have hsum :
      (Finset.univ.filter (FFLVIdx.isShortDiag (n := n))).card +
          (Finset.univ.filter (fun c : FFLVIdx n ↦ ¬ c.isShortDiag)).card =
        (Finset.univ : Finset (FFLVIdx n)).card :=
    Finset.card_filter_add_card_filter_not (FFLVIdx.isShortDiag (n := n))
  rw [card_fflvIdx_isShortDiag, Finset.card_univ, card_fflvIdx] at hsum
  omega

/-- Matrix conjugation identity `D_n X_n D_n⁻¹ x = U_n x` on `FFLVIdx n → ℝ`. -/
theorem makhlinDiagEquiv_cflLinearMatrix_makhlinDiagEquiv_symm (n : ℕ) (x : FFLVIdx n → ℝ) :
    makhlinDiagEquiv n
        (((cflLinearMatrix n).map (Int.cast : ℤ → ℝ)) *ᵥ (makhlinDiagEquiv n).symm x) =
      ((compositeIntMatrix n).map (Int.cast : ℤ → ℝ)) *ᵥ x := by
  ext c₁
  rw [makhlinDiagEquiv_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, makhlinDiagEquiv_symm_apply]
  have hfactor :
      (if c₁.isShortDiag then 2 * ∑ c₂, (cflLinearMatrix n c₁ c₂ : ℝ) *
            (if c₂.isShortDiag then x c₂ / 2 else x c₂)
        else ∑ c₂, (cflLinearMatrix n c₁ c₂ : ℝ) *
            (if c₂.isShortDiag then x c₂ / 2 else x c₂)) =
        ∑ c₂, ((if c₁.isShortDiag then (2 : ℝ) else 1) * (cflLinearMatrix n c₁ c₂ : ℝ) /
            (if c₂.isShortDiag then (2 : ℝ) else 1)) * x c₂ := by
    by_cases hc₁ : c₁.isShortDiag
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc₁ h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc₁ h)]
      split_ifs <;> ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc₁)]
      refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc₁)]
      split_ifs <;> ring
  rw [hfactor]
  refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
  rw [cflLinearMatrix_conj_entry]

/-- Composite translation identity `(1 / 2) D_n t_{n, μ} = c_λ` in `FFLVIdx n → ℝ`. -/
theorem makhlinHalfDiagEquiv_cflTranslation (n : ℕ) (lam : Fin n → ℤ) :
    makhlinHalfDiagEquiv n (intCast (cflTranslation n (cWeightOfBWeight n lam))) =
      intCast (compositeTranslation n lam) := by
  ext c
  rw [makhlinHalfDiagEquiv_apply, intCast_apply, intCast_apply, cflTranslation_apply,
    compositeTranslation_apply]
  push_cast
  have hleft :
      (if c.isShortDiag then ∑ i : Fin n,
            (cWeightOfBWeight n lam i : ℝ) * (cflFundamentalTranslation n i c : ℝ)
        else (∑ i : Fin n,
            (cWeightOfBWeight n lam i : ℝ) * (cflFundamentalTranslation n i c : ℝ)) / 2) =
        ∑ i : Fin n, (if c.isShortDiag then 1 else (1 / 2 : ℝ)) *
            ((cWeightOfBWeight n lam i : ℝ) * (cflFundamentalTranslation n i c : ℝ)) := by
    by_cases hc : c.isShortDiag
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), one_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc), div_eq_mul_one_div, one_div, mul_comm,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
  rw [hleft]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cWeightOfBWeight_apply, compositeFundTranslation_cast]
  split_ifs <;> push_cast <;> ring

/-- Diagonal cancellation identity (`\label{rem:cancellation}`):
`Γ_n⁻¹(X_n(2 D_n⁻¹ q) + t_{n, μ}) = Φ_{n, λ}(q)`. -/
theorem gammaFFLVEquiv_symm_cflAffineEquiv_makhlinHalfDiagEquiv_symm (n : ℕ) (lam : Fin n → ℤ)
    (q : FFLVIdx n → ℝ) :
    (gammaFFLVEquiv n).symm
        (cflAffineEquiv n (cWeightOfBWeight n lam) ((makhlinHalfDiagEquiv n).symm q)) =
      phiFFLVEquiv n lam q := by
  have hsymm : (gammaFFLVEquiv n).symm = makhlinHalfDiagEquiv n := by
    rw [gammaFFLVEquiv_eq_makhlinHalfDiagEquiv_symm, LinearEquiv.symm_symm]
  have hhalf_symm : (makhlinHalfDiagEquiv n).symm q = (2 : ℝ) • (makhlinDiagEquiv n).symm q := by
    rw [← gammaFFLVEquiv_eq_makhlinHalfDiagEquiv_symm]
    exact gammaFFLVEquiv_apply_eq_two_smul_diag_symm n q
  rw [hsymm, cflAffineEquiv_apply, map_add, makhlinHalfDiagEquiv_cflTranslation,
    makhlinHalfDiagEquiv_eq_half_smul, hhalf_symm, Matrix.mulVec_smul, map_smul, smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
    makhlinDiagEquiv_cflLinearMatrix_makhlinDiagEquiv_symm, phiFFLVEquiv_apply]

/-- Additivity of the composite affine map `Φ_{n, λ + ν}(x + y) = Φ_{n, λ}(x) + Φ_{n, ν}(y)`. -/
theorem phiFFLVEquiv_add_apply (n : ℕ) (lam₁ lam₂ : Fin n → ℤ) (x y : FFLVIdx n → ℝ) :
    phiFFLVEquiv n (lam₁ + lam₂) (x + y) =
      phiFFLVEquiv n lam₁ x + phiFFLVEquiv n lam₂ y := by
  simp only [phiFFLVEquiv_apply, Matrix.mulVec_add, map_add, intCast_add]
  abel

/-- Every composite affine equivalence `phiFFLVEquiv n lam` is unimodular. -/
theorem isUnimodularAffineEquiv_phiFFLVEquiv (n : ℕ) (lam : Fin n → ℤ) :
    IsUnimodularAffineEquiv (phiFFLVEquiv n lam) := by
  rw [phiFFLVEquiv_def]
  exact isUnimodularAffineEquiv_matrixAffineEquiv (compositeLinearGL n)
    (compositeTranslation n lam)

end SimilarityAndCancellation

end Papers.arxiv_2608_23431
