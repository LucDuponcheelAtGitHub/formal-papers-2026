module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Kontogiannis, Vasilis Pollatos,
   Panayotis Mertikopoulos, Ioannis Panageas, "Efficient Swap Regret Minimization in
   Combinatorial Bandits", arXiv:2602.02087 (v1), https://arxiv.org/abs/2602.02087. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02087.ComBandCore

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Online Mirror Descent and Swap-Regret Guarantees for `Swap-ComBand`

This module completes the formalization of `Lazy-ComBand` and `Swap-ComBand` (building on
`Papers.arxiv_2602_02087.ComBandCore`) for Kontogiannis, Pollatos, Mertikopoulos, and Panageas,
*Efficient Swap Regret Minimization in Combinatorial Bandits* (`arXiv:2602.02087v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_02087.lazyComBandTildePMF_omd_pointwise`,
  `Papers.arxiv_2602_02087.lazyComBand_omd_expectation`: pointwise and expected Online Mirror
  Descent / multiplicative-weights inequalities on $\Delta(\mathcal{A})$ (`lem: omd_comband`).
- `Papers.arxiv_2602_02087.lazyComBand_externalRegret_le_of_card_le`,
  `Papers.arxiv_2602_02087.lazyComBand_externalRegret_le`,
  `Papers.arxiv_2602_02087.lazyComBand_externalRegret_le_of_two_le`: external-regret bounds
  $H^k H^{2/3} (m d + m^2 \log d / \lambda_{\min} + 2)$ for `Lazy-ComBand`
  (`thm:comband_no_regret_`).
- `Papers.arxiv_2602_02087.swapComBand_combSwapRegret_le_explicit_of_card_le`,
  `Papers.arxiv_2602_02087.swapComBand_combSwapRegret_le_explicit_gPaper_of_card_le`,
  `Papers.arxiv_2602_02087.swapComBand_combSwapRegret_le_of_card_le`,
  `Papers.arxiv_2602_02087.swapComBand_noSwapRegret`,
  `Papers.arxiv_2602_02087.swapComBand_noSwapRegret_of_two_le`,
  `Papers.arxiv_2602_02087.swapComBand_spanner_noSwapRegret`,
  `Papers.arxiv_2602_02087.swapComBand_spanner_anytime_noSwapRegret`: explicit and asymptotic
  $O(T \log(d \log T) / \log T)$ swap-regret guarantees for `Swap-ComBand`
  (`thm: swap_lazy_comband`), the barycentric-spanner specialization, and its anytime Doubling Trick
  counterpart.

## Source correspondence

- `appendix.tex:882–888`:
  `lazyComBandTildePMF_omd_pointwise`, `lazyComBand_omd_expectation`.
- `appendix.tex:892–940`:
  `lazyComBand_externalRegret_le_of_card_le`, `lazyComBand_externalRegret_le`,
  `lazyComBand_externalRegret_le_of_two_le`.
- `appendix.tex:945–984` (Theorem G.5 & Remark) & `6-Applications.tex:20–23`:
  `swapComBand_combSwapRegret_le_explicit_of_card_le`,
  `swapComBand_combSwapRegret_le_explicit_gPaper_of_card_le`,
  `swapComBand_combSwapRegret_le_of_card_le`, `swapComBand_noSwapRegret`,
  `swapComBand_noSwapRegret_of_two_le`, `swapComBand_spanner_noSwapRegret`,
  `swapComBand_spanner_anytime_noSwapRegret`.

## Formalization Notes

None in this module (note `appendix.tex:916` uses $|\mathcal{A}| \le d^m$, which requires either
nonzero binary actions or $m \ge 2, d \ge 2$ when $0 \in \mathcal{A}$ as witnessed by
`exists_isCombActionSet_one_card_gt_pow` in `ComBCPCounterexample.lean`, and the barycentric
spanner specialization uses the conditional $1 / (4 d^3)$ eigenvalue hypothesis established in
`SpectralVariance.lean`).
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2602_02087

/-! ### 1. Online Mirror Descent on $\Delta(\mathcal{A})$ (Lemma G.3) -/

private theorem real_exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hb := Real.exp_bound hx (n := 2) (by decide : 0 < 2)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hb
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, Nat.factorial_one, pow_one,
    Nat.succ_eq_add_one, Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat, sq_abs] at hb
  have hle := (abs_sub_le_iff.mp hb).1
  linarith [sq_nonneg x]

private def omdPrefix {d H : ℕ} (X : Fin H → Fin d → ℝ) (n : ℕ) (hn : n ≤ H) :
    Fin n → Fin d → ℝ :=
  fun s ↦ X ⟨s.1, lt_of_lt_of_le s.2 hn⟩

private noncomputable def omdZ {d H : ℕ} (A : Finset (Fin d → ℝ)) (η : ℝ)
    (X : Fin H → Fin d → ℝ) (n : ℕ) (hn : n ≤ H) : ℝ :=
  ∑ M : A, Real.exp (η * ∑ s : Fin n, dotProduct (omdPrefix X n hn s) M.1)

private noncomputable def omdL1 {d H : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty) (η : ℝ)
    (X : Fin H → Fin d → ℝ) (n : ℕ) (hn : n ≤ H) : ℝ :=
  ∑ s : Fin n, ∑ M : A,
    (lazyComBandTildePMF hA η (omdPrefix X s.1 (lt_of_lt_of_le s.2 hn).le) M).toReal *
      dotProduct (X ⟨s.1, lt_of_lt_of_le s.2 hn⟩) M.1

private noncomputable def omdL2 {d H : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty) (η : ℝ)
    (X : Fin H → Fin d → ℝ) (n : ℕ) (hn : n ≤ H) : ℝ :=
  ∑ s : Fin n, ∑ M : A,
    (lazyComBandTildePMF hA η (omdPrefix X s.1 (lt_of_lt_of_le s.2 hn).le) M).toReal *
      (dotProduct (X ⟨s.1, lt_of_lt_of_le s.2 hn⟩) M.1) ^ 2

private theorem omdL1_succ {d H : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty) (η : ℝ)
    (X : Fin H → Fin d → ℝ) {n : ℕ} (hn1 : n + 1 ≤ H) :
    omdL1 hA η X (n + 1) hn1 =
      omdL1 hA η X n (Nat.le_of_succ_le hn1) +
        ∑ M : A, (lazyComBandTildePMF hA η (omdPrefix X n (Nat.le_of_succ_le hn1)) M).toReal *
          dotProduct (X ⟨n, hn1⟩) M.1 := by
  dsimp only [omdL1]
  rw [Fin.sum_univ_castSucc]
  rfl

private theorem omdL2_succ {d H : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty) (η : ℝ)
    (X : Fin H → Fin d → ℝ) {n : ℕ} (hn1 : n + 1 ≤ H) :
    omdL2 hA η X (n + 1) hn1 =
      omdL2 hA η X n (Nat.le_of_succ_le hn1) +
        ∑ M : A, (lazyComBandTildePMF hA η (omdPrefix X n (Nat.le_of_succ_le hn1)) M).toReal *
          (dotProduct (X ⟨n, hn1⟩) M.1) ^ 2 := by
  dsimp only [omdL2]
  rw [Fin.sum_univ_castSucc]
  rfl

private theorem omdZ_succ_eq {d H : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty) (η : ℝ)
    (X : Fin H → Fin d → ℝ) {n : ℕ} (hn1 : n + 1 ≤ H) :
    omdZ A η X (n + 1) hn1 =
      omdZ A η X n (Nat.le_of_succ_le hn1) *
        ∑ M : A, (lazyComBandTildePMF hA η (omdPrefix X n (Nat.le_of_succ_le hn1)) M).toReal *
          Real.exp (η * dotProduct (X ⟨n, hn1⟩) M.1) := by
  have : Nonempty A := hA.to_subtype
  let hn : n ≤ H := Nat.le_of_succ_le hn1
  have hZpos : 0 < omdZ A η X n hn :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [Finset.mul_sum]
  dsimp only [omdZ]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have hsum_split :
      ∑ s : Fin (n + 1), dotProduct (omdPrefix X (n + 1) hn1 s) M.1 =
        (∑ s : Fin n, dotProduct (omdPrefix X n hn s) M.1) + dotProduct (X ⟨n, hn1⟩) M.1 := by
    rw [Fin.sum_univ_castSucc]
    rfl
  have hpM : (lazyComBandTildePMF hA η (omdPrefix X n hn) M).toReal =
      Real.exp (η * ∑ s : Fin n, dotProduct (omdPrefix X n hn s) M.1) / omdZ A η X n hn := by
    rw [toReal_lazyComBandTildePMF_apply]
    dsimp only [omdZ]
  rw [hsum_split, mul_add, Real.exp_add, hpM]
  dsimp only [omdZ] at hZpos ⊢
  field_simp [hZpos.ne']

private theorem omdZ_le {d H : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty)
    {η : ℝ} (hη : 0 < η) (X : Fin H → Fin d → ℝ)
    (hbound : ∀ (h : Fin H) (M : A), η * |dotProduct (X h) M.1| ≤ 1) :
    ∀ (n : ℕ) (hn : n ≤ H),
      omdZ A η X n hn ≤
        (A.card : ℝ) * Real.exp (η * omdL1 hA η X n hn + η ^ 2 * omdL2 hA η X n hn) := by
  intro n
  induction n with
  | zero =>
    intro hn
    simp [omdZ, omdL1, omdL2]
  | succ n ih =>
    intro hn1
    have hn : n ≤ H := Nat.le_of_succ_le hn1
    let hcur : Fin H := ⟨n, hn1⟩
    let p : PMF A := lazyComBandTildePMF hA η (omdPrefix X n hn)
    let lin : ℝ := ∑ M : A, (p M).toReal * dotProduct (X hcur) M.1
    let quad : ℝ := ∑ M : A, (p M).toReal * (dotProduct (X hcur) M.1) ^ 2
    have hsum_exp_le :
        ∑ M : A, (p M).toReal * Real.exp (η * dotProduct (X hcur) M.1) ≤
          Real.exp (η * lin + η ^ 2 * quad) := by
      have hlin :
          ∑ M : A, (p M).toReal * Real.exp (η * dotProduct (X hcur) M.1) ≤
            ∑ M : A, (p M).toReal *
              (1 + η * dotProduct (X hcur) M.1 + (η * dotProduct (X hcur) M.1) ^ 2) := by
        refine Finset.sum_le_sum fun M _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        refine real_exp_le_one_add_add_sq ?_
        rw [abs_mul, abs_of_pos hη]
        exact hbound hcur M
      have hsum_eq :
          ∑ M : A, (p M).toReal *
              (1 + η * dotProduct (X hcur) M.1 + (η * dotProduct (X hcur) M.1) ^ 2) =
            1 + (η * lin + η ^ 2 * quad) := by
        dsimp only [lin, quad]
        simp_rw [mul_add, Finset.sum_add_distrib, mul_one, PMF.sum_toReal_eq_one p,
          Finset.mul_sum, add_assoc]
        congr 1
        congr 1
        · exact Finset.sum_congr rfl fun M _ ↦ by ring
        · exact Finset.sum_congr rfl fun M _ ↦ by ring
      calc
        ∑ M : A, (p M).toReal * Real.exp (η * dotProduct (X hcur) M.1)
          ≤ 1 + (η * lin + η ^ 2 * quad) := hlin.trans_eq hsum_eq
        _ ≤ Real.exp (η * lin + η ^ 2 * quad) := by
            linarith [Real.add_one_le_exp (η * lin + η ^ 2 * quad)]
    have hexp_mul :
        Real.exp (η * omdL1 hA η X n hn + η ^ 2 * omdL2 hA η X n hn) *
            Real.exp (η * lin + η ^ 2 * quad) =
          Real.exp (η * omdL1 hA η X (n + 1) hn1 + η ^ 2 * omdL2 hA η X (n + 1) hn1) := by
      rw [← Real.exp_add, omdL1_succ hA η X hn1, omdL2_succ hA η X hn1]
      dsimp only [lin, quad, p, hcur]
      congr 1; ring
    rw [omdZ_succ_eq hA η X hn1]
    calc
      omdZ A η X n hn * ∑ M : A, (p M).toReal * Real.exp (η * dotProduct (X hcur) M.1)
        ≤ ((A.card : ℝ) * Real.exp (η * omdL1 hA η X n hn + η ^ 2 * omdL2 hA η X n hn)) *
            Real.exp (η * lin + η ^ 2 * quad) :=
          mul_le_mul (ih hn) hsum_exp_le
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
            (by positivity)
      _ = (A.card : ℝ) *
            Real.exp (η * omdL1 hA η X (n + 1) hn1 + η ^ 2 * omdL2 hA η X (n + 1) hn1) := by
          rw [mul_assoc, hexp_mul]

private theorem exp_sum_le_omdZ {d H : ℕ} {A : Finset (Fin d → ℝ)} (η : ℝ)
    (X : Fin H → Fin d → ℝ) {Mstar : Fin d → ℝ} (hM : Mstar ∈ A) :
    Real.exp (η * ∑ h : Fin H, dotProduct (X h) Mstar) ≤ omdZ A η X H le_rfl := by
  have heq : ∑ s : Fin H, dotProduct (omdPrefix X H le_rfl s) Mstar =
      ∑ h : Fin H, dotProduct (X h) Mstar := by
    dsimp only [omdPrefix]
  dsimp only [omdZ]
  rw [← heq]
  exact Finset.single_le_sum (f := fun M : A ↦
      Real.exp (η * ∑ s : Fin H, dotProduct (omdPrefix X H le_rfl s) M.1))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ ⟨Mstar, hM⟩)

private theorem omdL1_eq {d H : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty) (η : ℝ)
    (X : Fin H → Fin d → ℝ) :
    omdL1 hA η X H le_rfl =
      ∑ h : Fin H, ∑ M : A,
        (lazyComBandTildePMF hA η (fun s : Fin h.1 ↦ X ⟨s.1, lt_trans s.2 h.2⟩) M).toReal *
          dotProduct (X h) M.1 := by
  dsimp only [omdL1, omdPrefix]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ rfl

private theorem omdL2_eq {d H : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty) (η : ℝ)
    (X : Fin H → Fin d → ℝ) :
    omdL2 hA η X H le_rfl =
      ∑ h : Fin H, ∑ M : A,
        (lazyComBandTildePMF hA η (fun s : Fin h.1 ↦ X ⟨s.1, lt_trans s.2 h.2⟩) M).toReal *
          (dotProduct (X h) M.1) ^ 2 := by
  dsimp only [omdL2, omdPrefix]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Pointwise Online Mirror Descent / Hedge inequality for `lazyComBandTildePMF` on any sequence
$X : \mathrm{Fin}\,H \to \mathbb{R}^d$ satisfying $\eta |X_h \cdot M| \le 1$. -/
theorem lazyComBandTildePMF_omd_pointwise {d H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) {η : ℝ} (hη : 0 < η) (X : Fin H → Fin d → ℝ)
    (hbound : ∀ (h : Fin H) (M : A), η * |dotProduct (X h) M.1| ≤ 1)
    {Mstar : Fin d → ℝ} (hM : Mstar ∈ A) :
    ∑ h : Fin H, dotProduct (X h) Mstar -
        ∑ h : Fin H, ∑ M : A,
          (lazyComBandTildePMF hA η (fun s : Fin h.1 ↦ X ⟨s.1, lt_trans s.2 h.2⟩) M).toReal *
            dotProduct (X h) M.1 ≤
      η * ∑ h : Fin H, ∑ M : A,
          (lazyComBandTildePMF hA η (fun s : Fin h.1 ↦ X ⟨s.1, lt_trans s.2 h.2⟩) M).toReal *
            (dotProduct (X h) M.1) ^ 2 +
        Real.log (A.card : ℝ) / η := by
  have : Nonempty A := hA.to_subtype
  have hsingle := exp_sum_le_omdZ η X hM
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hlog :
      Real.exp (η * ∑ h : Fin H, dotProduct (X h) Mstar) ≤
        Real.exp (Real.log (A.card : ℝ) +
          (η * omdL1 hA η X H le_rfl + η ^ 2 * omdL2 hA η X H le_rfl)) := by
    rw [Real.exp_add, Real.exp_log hcard_pos]
    exact hsingle.trans (omdZ_le hA hη X hbound H le_rfl)
  have hexp := Real.exp_le_exp.mp hlog
  have hdiv :
      ∑ h : Fin H, dotProduct (X h) Mstar ≤
        Real.log (A.card : ℝ) / η + omdL1 hA η X H le_rfl + η * omdL2 hA η X H le_rfl := by
    have hmul := mul_le_mul_of_nonneg_left hexp (inv_pos.mpr hη).le
    calc
      ∑ h : Fin H, dotProduct (X h) Mstar
        = η⁻¹ * (η * ∑ h : Fin H, dotProduct (X h) Mstar) := by field_simp [hη.ne']
      _ ≤ η⁻¹ * (Real.log (A.card : ℝ) +
            (η * omdL1 hA η X H le_rfl + η ^ 2 * omdL2 hA η X H le_rfl)) := hmul
      _ = Real.log (A.card : ℝ) / η + omdL1 hA η X H le_rfl + η * omdL2 hA η X H le_rfl := by
          field_simp [hη.ne']; ring
  rw [← omdL1_eq hA η X, ← omdL2_eq hA η X]
  linarith

/-- Lemma G.3 (`lem: omd_comband`): expected Online Mirror Descent inequality on aggregated
reward estimates $\widetilde{X}_{k,l,h}$ under `multiScaleMasterLearner`. -/
theorem lazyComBand_omd_expectation {d T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H)
    {η : ℝ} (hη : 0 < η) (R : Fin T → Fin d → ℝ) (k : Fin K) (l : ℕ)
    (hbound : ∀ (ω : Fin T → A) (h : Fin H) (M : A),
      η * |dotProduct (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) M.1| ≤ 1)
    {Mstar : Fin d → ℝ} (hM : Mstar ∈ A) :
    ∑ ω : Fin T → A,
        (banditTrajectoryPMF (multiScaleMasterLearner T K H hK hH scaleAlg) R ω).toReal *
          (∑ h : Fin H,
              dotProduct (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) Mstar -
            ∑ h : Fin H, ∑ M : A,
              (scaleTildePolicy hA hK hH scaleAlg η R k l h ω M).toReal *
                dotProduct (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) M.1) ≤
      η * ∑ ω : Fin T → A,
          (banditTrajectoryPMF (multiScaleMasterLearner T K H hK hH scaleAlg) R ω).toReal *
            ∑ h : Fin H, ∑ M : A,
              (scaleTildePolicy hA hK hH scaleAlg η R k l h ω M).toReal *
                (dotProduct (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) M.1) ^ 2 +
        Real.log (A.card : ℝ) / η := by
  let master := multiScaleMasterLearner T K H hK hH scaleAlg
  calc
    ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal * _
      ≤ ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
          (η * ∑ h : Fin H, ∑ M : A,
              (scaleTildePolicy hA hK hH scaleAlg η R k l h ω M).toReal *
                (dotProduct (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) M.1) ^ 2 +
            Real.log (A.card : ℝ) / η) := by
        refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        simpa only [scaleTildePolicy_def] using
          lazyComBandTildePMF_omd_pointwise hA hη
            (fun h : Fin H ↦ aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω)
            (hbound ω) hM
    _ = _ := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm _ η, ← Finset.mul_sum,
          ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        dsimp only [master]

/-! ### 2. `Lazy-ComBand` External Regret (Theorem G.4) -/

/-- General per-interval external-regret guarantee for `Lazy-ComBand` when $|\mathcal{A}| \le
d^m$ (Theorem G.4, `thm:comband_no_regret_`). -/
theorem lazyComBand_externalRegret_le_of_card_le {d m T K H : ℕ}
    {A : Finset (Fin d → ℝ)} (hA : IsCombActionSet m A) (hd : 2 ≤ d) (hK : 1 ≤ K) (hH : 1 ≤ H)
    {scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H}
    {μ : PMF A} (hμ : IsSpanningExplorationDist A μ)
    (hcard : A.card ≤ d ^ m)
    (k : Fin K) (l : ℕ)
    (hspec : scaleAlg k l =
      lazyComBandPolicy hA.nonempty μ (lazyComBandGamma_nonneg H) (lazyComBandGamma_le_one hH)
        (lazyComBandEta H k.1 m (minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ))))
    (hdom : ∀ (k' : Fin K) (l' : ℕ) (h : Fin H) (prev : Fin h.1 → Fin d → ℝ) (M : A),
      lazyComBandGamma H * (μ M).toReal ≤ (scaleAlg k' l' h prev M).toReal)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) :
    lazyIntervalExternalRegret hA.nonempty T K H hK hH scaleAlg k l R ≤
      (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3) *
        swapComBand_g m d (minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) := by
  let lamMin := minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)
  let γ := lazyComBandGamma H
  let η := lazyComBandEta H k.1 m lamMin
  let master := multiScaleMasterLearner T K H hK hH scaleAlg
  let p := banditTrajectoryPMF master R
  have hm1 : 1 ≤ m := hA.one_le_of_spanning hμ
  have hlam : 0 < lamMin := minNonzeroEigenvalue_coOccurrenceMatrix_pos hμ
  have hγ_pos : 0 < γ := lazyComBandGamma_pos hH
  have hγ_le1 : γ ≤ 1 := lazyComBandGamma_le_one hH
  have hη_pos : 0 < η := lazyComBandEta_pos hH hm1 hlam
  have hHp : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hmp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hH13 : (0 : ℝ) < (H : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hHp _
  have hH23 : (0 : ℝ) < (H : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hHp _
  obtain ⟨Mstar, hMstar_mem, hMstar_eq⟩ :=
    Finset.exists_mem_eq_sup' hA.nonempty
      (fun Mstar ↦ ∑ h : Fin H, dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) Mstar)
  have hsplit_ω : ∀ ω : Fin T → A,
      (∑ h : Fin H, dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) Mstar -
          ∑ h : Fin H, ∑ M : A,
            (scaleMetaDayPolicy K H hK hH scaleAlg R k l h ω M).toReal *
              dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1) ≤
        (∑ h : Fin H, dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) Mstar -
            ∑ h : Fin H, ∑ M : A,
              (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
                dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1) +
          2 * γ * (H : ℝ) ^ (k.1 + 1) := by
    intro ω
    have hgamma_term :
        γ * (∑ h : Fin H, ∑ M : A,
              (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
                dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1 -
            ∑ h : Fin H, ∑ M : A, (μ M).toReal *
              dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1) ≤
          2 * γ * (H : ℝ) ^ (k.1 + 1) := by
      have hbd1 : ∀ h : Fin H,
          ∑ M : A, (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
              dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1 ≤ (H : ℝ) ^ k.1 := by
        intro h
        calc
          ∑ M : A, (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
              dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1
            ≤ ∑ M : A, (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
                (H : ℝ) ^ k.1 := by
              refine Finset.sum_le_sum fun M _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              have hbdM :
                  dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1 ≤
                    (H : ℝ) ^ (k.1 + 1 - 1) :=
                (dotProduct_aggTrueReward_bounds hR M.2).2
              rwa [Nat.add_sub_cancel] at hbdM
          _ = (H : ℝ) ^ k.1 := by
              rw [← Finset.sum_mul, PMF.sum_toReal_eq_one _, one_mul]
      have hbd2 : ∀ h : Fin H,
          0 ≤ ∑ M : A, (μ M).toReal *
            dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1 := fun h ↦
        Finset.sum_nonneg fun M _ ↦
          mul_nonneg ENNReal.toReal_nonneg (dotProduct_aggTrueReward_bounds hR M.2).1
      have hsum1 :
          ∑ h : Fin H, ∑ M : A,
              (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
                dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1 ≤
            (H : ℝ) ^ (k.1 + 1) := by
        calc
          ∑ h : Fin H, _ ≤ ∑ _h : Fin H, (H : ℝ) ^ k.1 := Finset.sum_le_sum fun h _ ↦ hbd1 h
          _ = (H : ℝ) ^ (k.1 + 1) := by simp [pow_succ']
      have hsum2 :
          0 ≤ ∑ h : Fin H, ∑ M : A, (μ M).toReal *
            dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1 :=
        Finset.sum_nonneg fun h _ ↦ hbd2 h
      calc
        γ * (_ - _) ≤ γ * ((H : ℝ) ^ (k.1 + 1) - 0) :=
          mul_le_mul_of_nonneg_left (sub_le_sub hsum1 hsum2) hγ_pos.le
        _ ≤ 2 * γ * (H : ℝ) ^ (k.1 + 1) := by nlinarith [hγ_pos, pow_pos hHp (k.1 + 1)]
    have heq_mix :
        ∑ h : Fin H, ∑ M : A,
            (scaleMetaDayPolicy K H hK hH scaleAlg R k l h ω M).toReal *
              dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1 =
          (1 - γ) * (∑ h : Fin H, ∑ M : A,
              (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
                dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1) +
            γ * (∑ h : Fin H, ∑ M : A, (μ M).toReal *
              dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1) := by
      simp_rw [toReal_scaleMetaDayPolicy_lazyComBand hA.nonempty hK hH scaleAlg μ hγ_pos.le hγ_le1
        η R k l hspec, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hreg_exp :
      lazyIntervalExternalRegret hA.nonempty T K H hK hH scaleAlg k l R ≤
        (∑ ω : Fin T → A, (p ω).toReal *
            (∑ h : Fin H, dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) Mstar -
              ∑ h : Fin H, ∑ M : A,
                (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
                  dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1)) +
          2 * γ * (H : ℝ) ^ (k.1 + 1) := by
    let bestVal : ℝ := ∑ h : Fin H, dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) Mstar
    let metaLoss : (Fin T → A) → ℝ := fun ω ↦
      ∑ h : Fin H, ∑ M : A,
        (scaleMetaDayPolicy K H hK hH scaleAlg R k l h ω M).toReal *
          dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1
    let tildeLoss : (Fin T → A) → ℝ := fun ω ↦
      ∑ h : Fin H, ∑ M : A,
        (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
          dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1
    rw [lazyIntervalExternalRegret_def, hMstar_eq]
    change bestVal - ∑ ω : Fin T → A, (p ω).toReal * metaLoss ω ≤
      (∑ ω : Fin T → A, (p ω).toReal * (bestVal - tildeLoss ω)) + 2 * γ * (H : ℝ) ^ (k.1 + 1)
    calc
      bestVal - ∑ ω : Fin T → A, (p ω).toReal * metaLoss ω
        = ∑ ω : Fin T → A, (p ω).toReal * (bestVal - metaLoss ω) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one p,
            one_mul]
      _ ≤ ∑ ω : Fin T → A,
            (p ω).toReal * (bestVal - tildeLoss ω + 2 * γ * (H : ℝ) ^ (k.1 + 1)) :=
          Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hsplit_ω ω) ENNReal.toReal_nonneg
      _ = (∑ ω : Fin T → A, (p ω).toReal * (bestVal - tildeLoss ω)) +
            2 * γ * (H : ℝ) ^ (k.1 + 1) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one p,
            one_mul]
  have hunbiased :
      (∑ ω : Fin T → A, (p ω).toReal *
          (∑ h : Fin H, dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) Mstar -
            ∑ h : Fin H, ∑ M : A,
              (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
                dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1)) =
        ∑ ω : Fin T → A, (p ω).toReal *
          (∑ h : Fin H,
              dotProduct (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) Mstar -
            ∑ h : Fin H, ∑ M : A,
              (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
                dotProduct (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) M.1) := by
    have hA1 : ∀ h : Fin H,
        ∑ ω : Fin T → A, (p ω).toReal *
            dotProduct (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) Mstar =
          ∑ ω : Fin T → A, (p ω).toReal *
            dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) Mstar := fun h ↦
      aggEstReward_unbiased_fixed hK hH hγ_pos hμ hdom R k l h.1 hMstar_mem
    have hA2 : ∀ h : Fin H,
        ∑ ω : Fin T → A, (p ω).toReal * ∑ M : A,
            (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
              dotProduct (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) M.1 =
          ∑ ω : Fin T → A, (p ω).toReal * ∑ M : A,
            (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
              dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1 := fun h ↦
      lazyComBand_aggEstReward_unbiased hA.nonempty hK hH hγ_pos hμ hdom η R k l h
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun h _ ↦ (hA1 h).symm
    · rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      simpa only [Finset.mul_sum] using (hA2 h).symm
  have hη_bound : ∀ (ω : Fin T → A) (h : Fin H) (M : A),
      η * |dotProduct (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) M.1| ≤ 1 := by
    intro ω h M
    calc
      η * |dotProduct (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) M.1|
        ≤ η * ((H : ℝ) ^ k.1 * (m : ℝ) / (γ * lamMin)) :=
          mul_le_mul_of_nonneg_left
            (lazyComBand_aggEstReward_abs_le hA hK hH hγ_pos hμ hdom hR k l h.1 ω M.2)
            hη_pos.le
      _ ≤ 1 := lazyComBandEta_mul_bound_le_one hH hm1 hlam
  have homd := lazyComBand_omd_expectation hA.nonempty hK hH scaleAlg hη_pos R k l hη_bound
    hMstar_mem
  have hvar_sum :
      ∑ ω : Fin T → A, (p ω).toReal * ∑ h : Fin H, ∑ M : A,
          (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
            (dotProduct (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) M.1) ^ 2 ≤
        (H : ℝ) * ((H : ℝ) ^ (2 * k.1) * (m : ℝ) * (d : ℝ) / (γ * lamMin)) := by
    have hsplit_sum :
        ∑ ω : Fin T → A, (p ω).toReal * ∑ h : Fin H, ∑ M : A,
            (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
              (dotProduct (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) M.1) ^ 2 =
          ∑ h : Fin H, ∑ ω : Fin T → A, (p ω).toReal * ∑ M : A,
            (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
              (dotProduct (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) M.1) ^ 2 := by
      have h1 : ∀ ω : Fin T → A,
          (p ω).toReal * ∑ h : Fin H, ∑ M : A,
              (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
                (dotProduct (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) M.1) ^ 2 =
            ∑ h : Fin H, (p ω).toReal * ∑ M : A,
              (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
                (dotProduct (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) M.1) ^ 2 :=
        fun ω ↦ Finset.mul_sum _ _ _
      simp_rw [h1]
      exact Finset.sum_comm
    calc
      ∑ ω : Fin T → A, (p ω).toReal * ∑ h : Fin H, ∑ M : A,
          (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
            (dotProduct (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) M.1) ^ 2
        = ∑ h : Fin H, ∑ ω : Fin T → A, (p ω).toReal * ∑ M : A,
            (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
              (dotProduct (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) M.1) ^ 2 :=
          hsplit_sum
      _ ≤ ∑ _h : Fin H, ((H : ℝ) ^ (2 * k.1) * (m : ℝ) * (d : ℝ) / (γ * lamMin)) :=
          Finset.sum_le_sum fun h _ ↦
            lazyComBand_aggEstReward_variance_le hA hK hH hγ_pos hμ hdom hR η k l h
      _ = (H : ℝ) * ((H : ℝ) ^ (2 * k.1) * (m : ℝ) * (d : ℝ) / (γ * lamMin)) := by simp
  have hlog_card : Real.log (A.card : ℝ) ≤ (m : ℝ) * Real.log (d : ℝ) := by
    calc
      Real.log (A.card : ℝ) ≤ Real.log ((d ^ m : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hA.nonempty.card_pos) (by exact_mod_cast hcard)
      _ = (m : ℝ) * Real.log (d : ℝ) := by rw [Nat.cast_pow, Real.log_pow]
  have hH23_mul : (H : ℝ) ^ ((2 : ℝ) / 3) * (H : ℝ) ^ ((1 : ℝ) / 3) = (H : ℝ) := by
    rw [← Real.rpow_add hHp]; norm_num
  have hterm1 :
      η * ((H : ℝ) * ((H : ℝ) ^ (2 * k.1) * (m : ℝ) * (d : ℝ) / (γ * lamMin))) ≤
        (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3) * ((m : ℝ) * (d : ℝ)) := by
    have hm_le : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hH13_sq : (H : ℝ) ^ ((1 : ℝ) / 3) * (H : ℝ) ^ ((1 : ℝ) / 3) = (H : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hHp]; norm_num
    have hH_mul : (H : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 3) =
        (H : ℝ) ^ ((2 : ℝ) / 3) * (H : ℝ) ^ ((2 : ℝ) / 3) := by
      calc (H : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 3)
          = ((H : ℝ) ^ ((2 : ℝ) / 3) * (H : ℝ) ^ ((1 : ℝ) / 3)) * (H : ℝ) ^ ((1 : ℝ) / 3) := by
              rw [hH23_mul]
        _ = (H : ℝ) ^ ((2 : ℝ) / 3) * ((H : ℝ) ^ ((1 : ℝ) / 3) * (H : ℝ) ^ ((1 : ℝ) / 3)) := by
              ring
        _ = (H : ℝ) ^ ((2 : ℝ) / 3) * (H : ℝ) ^ ((2 : ℝ) / 3) := by rw [hH13_sq]
    have hnum : (H : ℝ) * (H : ℝ) ^ (2 * k.1) * (H : ℝ) ^ ((1 : ℝ) / 3) =
        ((H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3)) *
          ((H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3)) := by
      calc
        (H : ℝ) * (H : ℝ) ^ (2 * k.1) * (H : ℝ) ^ ((1 : ℝ) / 3)
          = ((H : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 3)) * ((H : ℝ) ^ k.1 * (H : ℝ) ^ k.1) := by
              rw [two_mul, pow_add]; ring
        _ = ((H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3)) *
              ((H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3)) := by
              rw [hH_mul]; ring
    have hpow_alg :
        (H : ℝ) * (H : ℝ) ^ (2 * k.1) * (H : ℝ) ^ ((1 : ℝ) / 3) /
            ((H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3)) =
          (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [hnum]
      exact mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero k.1 hHp.ne') hH23.ne')
    have heq_d :
        η * ((H : ℝ) * ((H : ℝ) ^ (2 * k.1) * (m : ℝ) * (d : ℝ) / (γ * lamMin))) =
          (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3) * (d : ℝ) := by
      have hleft :
          η * ((H : ℝ) * ((H : ℝ) ^ (2 * k.1) * (m : ℝ) * (d : ℝ) / (γ * lamMin))) =
            ((H : ℝ) * (H : ℝ) ^ (2 * k.1) * (H : ℝ) ^ ((1 : ℝ) / 3) /
              ((H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3))) * (d : ℝ) := by
        simp only [η, lazyComBandEta_def, γ, lazyComBandGamma_def]
        field_simp [hHp.ne', hmp.ne', hlam.ne', hH13.ne', hH23.ne']
      rw [hleft, hpow_alg]
    rw [heq_d]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Nat.cast_nonneg d) hm_le) (by positivity)
  have hterm2 :
      Real.log (A.card : ℝ) / η ≤
        (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3) * ((m : ℝ) ^ 2 * Real.log (d : ℝ) / lamMin) := by
    have heq :
        ((m : ℝ) * Real.log (d : ℝ)) / η =
          (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3) * ((m : ℝ) ^ 2 * Real.log (d : ℝ) / lamMin) := by
      simp only [η, lazyComBandEta_def]
      field_simp [hHp.ne', hmp.ne', hlam.ne', hH23.ne']
    exact (div_le_div_of_nonneg_right hlog_card hη_pos.le).trans_eq heq
  have hterm3 :
      2 * γ * (H : ℝ) ^ (k.1 + 1) = (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3) * 2 := by
    have hpow_split : (H : ℝ) ^ (k.1 + 1) =
        (H : ℝ) ^ k.1 * ((H : ℝ) ^ ((2 : ℝ) / 3) * (H : ℝ) ^ ((1 : ℝ) / 3)) := by
      rw [pow_succ, hH23_mul]
    rw [hpow_split]
    simp only [γ, lazyComBandGamma_def]
    field_simp [hH13.ne']
  rw [swapComBand_g_def]
  calc
    lazyIntervalExternalRegret hA.nonempty T K H hK hH scaleAlg k l R
      ≤ (∑ ω : Fin T → A, (p ω).toReal * _) + 2 * γ * (H : ℝ) ^ (k.1 + 1) := hreg_exp
    _ = (∑ ω : Fin T → A, (p ω).toReal * _) + 2 * γ * (H : ℝ) ^ (k.1 + 1) := by rw [hunbiased]
    _ ≤ (η * ∑ ω : Fin T → A, (p ω).toReal * _ + Real.log (A.card : ℝ) / η) +
          2 * γ * (H : ℝ) ^ (k.1 + 1) := add_le_add homd le_rfl
    _ ≤ (η * ((H : ℝ) * ((H : ℝ) ^ (2 * k.1) * (m : ℝ) * (d : ℝ) / (γ * lamMin))) +
          Real.log (A.card : ℝ) / η) + 2 * γ * (H : ℝ) ^ (k.1 + 1) := by gcongr
    _ ≤ (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3) * ((m : ℝ) * (d : ℝ)) +
          (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3) * ((m : ℝ) ^ 2 * Real.log (d : ℝ) / lamMin) +
          (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3) * 2 := by
        linarith [hterm1, hterm2, hterm3]
    _ = (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3) *
          ((m : ℝ) * (d : ℝ) + (m : ℝ) ^ 2 * Real.log (d : ℝ) / lamMin + 2) := by ring

/-- Theorem G.4 (`thm:comband_no_regret_`) for `Lazy-ComBand` over nonzero binary actions:
external regret of `Lazy-ComBand_{k,l}` is at most $H^k H^{2/3} (m d + m^2 \log d /
\lambda_{\min} + 2)$. -/
theorem lazyComBand_externalRegret_le {d m T K H : ℕ}
    {A : Finset (Fin d → ℝ)} (hA : IsCombActionSet m A) (hd : 2 ≤ d) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (hnonzero : ∀ M ∈ A, M ≠ 0) {μ : PMF A} (hμ : IsSpanningExplorationDist A μ)
    (k : Fin K) (l : ℕ) {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) :
    lazyIntervalExternalRegret hA.nonempty T K H hK hH
        (swapComBandScaleAlg hA.nonempty hH m μ
          (minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ))) k l R ≤
      (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3) *
        swapComBand_g m d (minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) :=
  lazyComBand_externalRegret_le_of_card_le hA hd hK hH hμ
    (card_le_pow_of_isCombActionSet_nonzero hA (hA.one_le_of_spanning hμ) hnonzero)
    k l (swapComBandScaleAlg_apply _ _ _ _ _ k l)
    (fun _ _ h' prev M ↦ by
      rw [swapComBandScaleAlg_apply]
      exact mul_le_toReal_lazyComBandPolicy _ _ _ _ _ h' prev M) hR

/-- Theorem G.4 (`thm:comband_no_regret_`) when $2 \le m$ and $2 \le d$ (allowing $0 \in A$). -/
theorem lazyComBand_externalRegret_le_of_two_le {d m T K H : ℕ}
    {A : Finset (Fin d → ℝ)} (hA : IsCombActionSet m A) (hd : 2 ≤ d) (hm : 2 ≤ m)
    (hK : 1 ≤ K) (hH : 1 ≤ H) {μ : PMF A} (hμ : IsSpanningExplorationDist A μ)
    (k : Fin K) (l : ℕ) {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) :
    lazyIntervalExternalRegret hA.nonempty T K H hK hH
        (swapComBandScaleAlg hA.nonempty hH m μ
          (minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ))) k l R ≤
      (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3) *
        swapComBand_g m d (minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) :=
  lazyComBand_externalRegret_le_of_card_le hA hd hK hH hμ
    (card_le_pow_of_isCombActionSet_two_le hA hd hm)
    k l (swapComBandScaleAlg_apply _ _ _ _ _ k l)
    (fun _ _ h' prev M ↦ by
      rw [swapComBandScaleAlg_apply]
      exact mul_le_toReal_lazyComBandPolicy _ _ _ _ _ h' prev M) hR

/-! ### 3. `Swap-ComBand` Swap Regret, Spanner Bound, and Anytime Corollary (Theorem G.5) -/

private theorem log_three_gt_one' : 1 < Real.log 3 :=
  (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])

private theorem half_le_log_two' : (1 : ℝ) / 2 ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have hexp_pos : 0 < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
  have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    calc Real.exp ((1 : ℝ) / 2) ^ 2
        = Real.exp ((1 : ℝ) / 2 + (1 : ℝ) / 2) := by rw [sq, ← Real.exp_add]
      _ = Real.exp 1 := by norm_num
      _ ≤ 4 := by linarith [Real.exp_one_lt_d9]
      _ = (2 : ℝ) ^ 2 := by norm_num
  nlinarith

private theorem log_two_le_one' : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem one_lt_log_of_three_le {T : ℕ} (hT : 3 ≤ T) : 1 < Real.log (T : ℝ) :=
  lt_of_lt_of_le log_three_gt_one' (Real.log_le_log (by norm_num) (by exact_mod_cast hT))

private theorem half_le_log_mul_log {d T : ℕ} (hd : 2 ≤ d) (hT : 3 ≤ T) :
    (1 : ℝ) / 2 ≤ Real.log ((d : ℝ) * Real.log (T : ℝ)) := by
  have hlogT1 : 1 < Real.log (T : ℝ) := one_lt_log_of_three_le hT
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  exact half_le_log_two'.trans (Real.log_le_log (by norm_num) (by nlinarith))

private theorem le_max_two_nat (n : ℕ) : 1 ≤ max 2 n :=
  le_trans (by decide : 1 ≤ 2) (le_max_left 2 n)

private theorem swapComBand_combSwapRegret_le_explicit_aux {d m T : ℕ}
    {A : Finset (Fin d → ℝ)} (hA : IsCombActionSet m A) (hd : 2 ≤ d) (hT : 3 ≤ T)
    (hcard : A.card ≤ d ^ m) {μ : PMF A} (hμ : IsSpanningExplorationDist A μ)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) (gParam : ℝ)
    (hg_ge : swapComBand_g m d (minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) ≤ gParam) :
    let lamMin := minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)
    let H := max 2 (Nat.floor ((Nat.floor (Real.log (T : ℝ)) : ℝ) ^ 3 * gParam ^ 3))
    combSwapRegret hA.nonempty
        (swapComBandLearner (H := H) hA.nonempty (one_le_swapComBandK T H)
          (le_max_two_nat _) m μ lamMin) R ≤
      (4 + 6 * Real.log (Real.log (T : ℝ)) + 6 * Real.log gParam) *
        (T : ℝ) / Real.log (T : ℝ) := by
  intro lamMin H
  let K := swapComBandK T H
  have hH1 : 1 ≤ H := le_max_two_nat _
  have hH2 : 2 ≤ H := le_max_left _ _
  have hm1 : 1 ≤ m := hA.one_le_of_spanning hμ
  have hlam : 0 < lamMin := minNonzeroEigenvalue_coOccurrenceMatrix_pos hμ
  have hg4_base : 4 ≤ swapComBand_g m d lamMin := four_le_swapComBand_g hm1 hd hlam
  have hg4 : 4 ≤ gParam := hg4_base.trans hg_ge
  have hg_pos : 0 < gParam := by linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hlogT1 : 1 < Real.log (T : ℝ) := one_lt_log_of_three_le hT
  have hlogT_pos : 0 < Real.log (T : ℝ) := lt_trans zero_lt_one hlogT1
  let fT : ℕ := Nat.floor (Real.log (T : ℝ))
  have hfT1 : 1 ≤ fT := Nat.le_floor (by simpa using hlogT1.le)
  have hfT_pos : (0 : ℝ) < (fT : ℝ) := by exact_mod_cast hfT1
  have hfT_le : (fT : ℝ) ≤ Real.log (T : ℝ) := Nat.floor_le hlogT_pos.le
  have hhalf_logT : Real.log (T : ℝ) / 2 ≤ (fT : ℝ) := by
    rcases lt_or_ge (Real.log (T : ℝ)) 2 with hlt2 | hge2
    · have : fT = 1 := by
        apply le_antisymm _ hfT1
        exact Nat.le_of_lt_succ (Nat.floor_lt hlogT_pos.le |>.mpr (by exact_mod_cast hlt2))
      rw [this]; norm_num; linarith
    · linarith [Nat.lt_floor_add_one (Real.log (T : ℝ))]
  let u : ℝ := (fT : ℝ) * gParam
  have hu4 : 4 ≤ u := by nlinarith [show (1 : ℝ) ≤ (fT : ℝ) from by exact_mod_cast hfT1]
  have hu2 : 16 ≤ u ^ 2 := by nlinarith
  have hu3 : 64 ≤ u ^ 3 := by nlinarith
  have hH_eq : H = Nat.floor (u ^ 3) := by
    have hu3_eq : (Nat.floor (Real.log (T : ℝ)) : ℝ) ^ 3 * gParam ^ 3 = u ^ 3 := by
      dsimp only [u, fT]
      ring
    dsimp only [H]
    rw [hu3_eq]
    exact max_eq_right (le_trans (by decide : 2 ≤ 64) (Nat.le_floor hu3))
  have hH_ge64 : 64 ≤ H := by
    rw [hH_eq]
    exact Nat.le_floor hu3
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  have hH_le_u3 : (H : ℝ) ≤ u ^ 3 := by
    rw [hH_eq]
    exact Nat.floor_le (by positivity)
  have hH_gt : (63 / 64 : ℝ) * u ^ 3 ≤ (H : ℝ) := by
    have h1 : u ^ 3 - 1 < (H : ℝ) := by
      rw [hH_eq]
      linarith [Nat.lt_floor_add_one (u ^ 3)]
    nlinarith
  have hH_le_full : (H : ℝ) ≤ (Real.log (T : ℝ)) ^ 3 * gParam ^ 3 := by
    have hu_le : u ≤ Real.log (T : ℝ) * gParam := mul_le_mul_of_nonneg_right hfT_le hg_pos.le
    exact hH_le_u3.trans (by
      calc u ^ 3 ≤ (Real.log (T : ℝ) * gParam) ^ 3 := pow_le_pow_left₀ (by positivity) hu_le 3
        _ = (Real.log (T : ℝ)) ^ 3 * gParam ^ 3 := by ring)
  have hlogH_pos : 0 < Real.log (H : ℝ) := by
    have : (1 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 1 < H)
    exact Real.log_pos this
  have hlogH_le :
      Real.log (H : ℝ) ≤ 3 * Real.log (Real.log (T : ℝ)) + 3 * Real.log gParam := by
    calc Real.log (H : ℝ)
        ≤ Real.log ((Real.log (T : ℝ)) ^ 3 * gParam ^ 3) := Real.log_le_log hH_pos hH_le_full
      _ = Real.log ((Real.log (T : ℝ)) ^ 3) + Real.log (gParam ^ 3) :=
          Real.log_mul (pow_ne_zero 3 hlogT_pos.ne') (pow_ne_zero 3 hg_pos.ne')
      _ = 3 * Real.log (Real.log (T : ℝ)) + 3 * Real.log gParam := by
          rw [Real.log_pow, Real.log_pow]; push_cast; ring
  have h63_u_le_H13 : (63 / 64 : ℝ) * u ≤ (H : ℝ) ^ ((1 : ℝ) / 3) := by
    have hcube : ((63 / 64 : ℝ) * u) ^ 3 ≤ (H : ℝ) := by
      have h63_pow : ((63 / 64 : ℝ) ^ 3 : ℝ) ≤ 63 / 64 := by norm_num
      calc ((63 / 64 : ℝ) * u) ^ 3 = (63 / 64 : ℝ) ^ 3 * u ^ 3 := by ring
        _ ≤ (63 / 64 : ℝ) * u ^ 3 := mul_le_mul_of_nonneg_right h63_pow (by positivity)
        _ ≤ (H : ℝ) := hH_gt
    have hpow : (((63 / 64 : ℝ) * u) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) ≤ (H : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) hcube (by norm_num)
    have hcancel : (((63 / 64 : ℝ) * u) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = (63 / 64 : ℝ) * u := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hH13_pos : (0 : ℝ) < (H : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hH_pos _
  have hg_div_H13 : gParam / (H : ℝ) ^ ((1 : ℝ) / 3) ≤ (64 / 63 : ℝ) / (fT : ℝ) := by
    rw [div_le_div_iff₀ hH13_pos hfT_pos]
    calc gParam * (fT : ℝ)
        = (64 / 63 : ℝ) * ((63 / 64 : ℝ) * u) := by dsimp [u]; ring
      _ ≤ (64 / 63 : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left h63_u_le_H13 (by norm_num)
  by_cases hratio : Real.log (T : ℝ) / Real.log (H : ℝ) < 2
  · have hT_lt_logH : (T : ℝ) ≤ 2 * Real.log (H : ℝ) * (T : ℝ) / Real.log (T : ℝ) := by
      have h1 : 1 ≤ 2 * Real.log (H : ℝ) / Real.log (T : ℝ) :=
        (one_le_div hlogT_pos).mpr (by rw [div_lt_iff₀ hlogH_pos] at hratio; linarith)
      calc (T : ℝ) = 1 * (T : ℝ) := (one_mul _).symm
        _ ≤ (2 * Real.log (H : ℝ) / Real.log (T : ℝ)) * (T : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hT_pos.le
        _ = 2 * Real.log (H : ℝ) * (T : ℝ) / Real.log (T : ℝ) := by ring
    calc
      combSwapRegret hA.nonempty (swapComBandLearner hA.nonempty _ _ m μ lamMin) R
        ≤ (T : ℝ) := combSwapRegret_le_horizon hA.nonempty _ hR
      _ ≤ 2 * Real.log (H : ℝ) * (T : ℝ) / Real.log (T : ℝ) := hT_lt_logH
      _ ≤ (4 + 6 * Real.log (Real.log (T : ℝ)) + 6 * Real.log gParam) *
            (T : ℝ) / Real.log (T : ℝ) := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hT_pos.le)
            hlogT_pos.le
          linarith [hlogH_le]
  · push Not at hratio
    have hK_eq : K = Nat.floor (Real.log (T : ℝ) / Real.log (H : ℝ)) := by
      dsimp only [K]
      rw [swapComBandK_def]
      exact max_eq_right (Nat.le_floor (by linarith))
    have hK2 : 2 ≤ K := by
      rw [hK_eq]
      exact Nat.le_floor hratio
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hHK_le_T : (H : ℝ) ^ K ≤ (T : ℝ) := by
      have hK_le_ratio : (K : ℝ) ≤ Real.log (T : ℝ) / Real.log (H : ℝ) := by
        rw [hK_eq]
        exact Nat.floor_le (by positivity)
      have hmul : (K : ℝ) * Real.log (H : ℝ) ≤ Real.log (T : ℝ) :=
        (le_div_iff₀ hlogH_pos).mp hK_le_ratio
      rw [← Real.log_le_log_iff (pow_pos hH_pos K) hT_pos, Real.log_pow]
      exact hmul
    have hH_K1_le : (H : ℝ) ^ (K - 1) ≤ (T : ℝ) / (H : ℝ) := by
      rw [le_div_iff₀ hH_pos, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ K)]
      exact hHK_le_T
    have hdecomp := multiScale_combSwapRegret_le_of_interval_bound hA.nonempty
      (one_le_swapComBandK T H) hH1 hH2 (swapComBandScaleAlg hA.nonempty hH1 m μ lamMin) hR
      hg_pos.le
      (fun k _ l _ ↦ by
        calc
          lazyIntervalExternalRegret hA.nonempty T K H (one_le_swapComBandK T H) hH1
              (swapComBandScaleAlg hA.nonempty hH1 m μ lamMin) k l R
            ≤ (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3) * swapComBand_g m d lamMin :=
              lazyComBand_externalRegret_le_of_card_le hA hd (one_le_swapComBandK T H) hH1
                hμ hcard k l (swapComBandScaleAlg_apply _ _ _ _ _ k l)
                (fun _ _ h' prev M ↦ by
                  rw [swapComBandScaleAlg_apply]
                  exact mul_le_toReal_lazyComBandPolicy _ _ _ _ _ h' prev M) hR
          _ ≤ (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3) * gParam :=
              mul_le_mul_of_nonneg_left hg_ge (by positivity)
          _ = gParam * (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3) := by ring)
    have hterm12 :
        (T : ℝ) * gParam / (H : ℝ) ^ ((1 : ℝ) / 3) +
            2 * gParam * (H : ℝ) ^ (K - 1) / ((K : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 3)) ≤
          4 * (T : ℝ) / Real.log (T : ℝ) := by
      have hterm2_le :
          2 * gParam * (H : ℝ) ^ (K - 1) / ((K : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 3)) ≤
            (1 / 64 : ℝ) * ((T : ℝ) * (gParam / (H : ℝ) ^ ((1 : ℝ) / 3))) := by
        have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
        have hH_ge64_real : (64 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_ge64
        calc
          2 * gParam * (H : ℝ) ^ (K - 1) / ((K : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 3))
            ≤ 2 * gParam * ((T : ℝ) / (H : ℝ)) / (2 * (H : ℝ) ^ ((1 : ℝ) / 3)) := by
              refine div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left hH_K1_le (by positivity))
                (by positivity) (mul_le_mul_of_nonneg_right hK_ge2 hH13_pos.le)
          _ = (1 / (H : ℝ)) * ((T : ℝ) * (gParam / (H : ℝ) ^ ((1 : ℝ) / 3))) := by
              field_simp [hH_pos.ne', hH13_pos.ne']
          _ ≤ (1 / 64 : ℝ) * ((T : ℝ) * (gParam / (H : ℝ) ^ ((1 : ℝ) / 3))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact one_div_le_one_div_of_le (by norm_num) hH_ge64_real
      calc
        (T : ℝ) * gParam / (H : ℝ) ^ ((1 : ℝ) / 3) +
            2 * gParam * (H : ℝ) ^ (K - 1) / ((K : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 3))
          ≤ (65 / 64 : ℝ) * ((T : ℝ) * (gParam / (H : ℝ) ^ ((1 : ℝ) / 3))) := by
            linarith [show (T : ℝ) * gParam / (H : ℝ) ^ ((1 : ℝ) / 3) =
              (T : ℝ) * (gParam / (H : ℝ) ^ ((1 : ℝ) / 3)) from by ring]
        _ ≤ (65 / 64 : ℝ) * ((T : ℝ) * ((64 / 63 : ℝ) / (fT : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_div_H13 hT_pos.le)
              (by norm_num)
        _ = (65 / 63 : ℝ) * ((T : ℝ) / (fT : ℝ)) := by ring
        _ ≤ (65 / 63 : ℝ) * (2 * (T : ℝ) / Real.log (T : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            rw [div_le_div_iff₀ hfT_pos hlogT_pos]
            nlinarith [hhalf_logT]
        _ = (130 / 63 : ℝ) * ((T : ℝ) / Real.log (T : ℝ)) := by ring
        _ ≤ 4 * ((T : ℝ) / Real.log (T : ℝ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hT_pos.le hlogT_pos.le)
        _ = 4 * (T : ℝ) / Real.log (T : ℝ) := by ring
    have hterm3 :
        (T : ℝ) / (K : ℝ) ≤
          (6 * Real.log (Real.log (T : ℝ)) + 6 * Real.log gParam) *
            (T : ℝ) / Real.log (T : ℝ) := by
      have hK_ge_half : Real.log (T : ℝ) / (2 * Real.log (H : ℝ)) ≤ (K : ℝ) := by
        have h1 : Real.log (T : ℝ) / Real.log (H : ℝ) < (K : ℝ) + 1 := by
          rw [hK_eq]; exact Nat.lt_floor_add_one _
        linarith [show Real.log (T : ℝ) / (2 * Real.log (H : ℝ)) =
          (Real.log (T : ℝ) / Real.log (H : ℝ)) / 2 from by ring]
      calc
        (T : ℝ) / (K : ℝ)
          ≤ (T : ℝ) / (Real.log (T : ℝ) / (2 * Real.log (H : ℝ))) :=
            div_le_div_of_nonneg_left hT_pos.le (div_pos hlogT_pos (by positivity)) hK_ge_half
        _ = 2 * Real.log (H : ℝ) * (T : ℝ) / Real.log (T : ℝ) := by
            field_simp [hlogT_pos.ne', hlogH_pos.ne']
        _ ≤ (6 * Real.log (Real.log (T : ℝ)) + 6 * Real.log gParam) *
              (T : ℝ) / Real.log (T : ℝ) := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hT_pos.le)
              hlogT_pos.le
            linarith [hlogH_le]
    rw [swapComBandLearner_def]
    calc
      combSwapRegret hA.nonempty
          (multiScaleMasterLearner T K H (one_le_swapComBandK T H) hH1
            (swapComBandScaleAlg hA.nonempty hH1 m μ lamMin)) R
        ≤ (T : ℝ) * gParam / (H : ℝ) ^ ((1 : ℝ) / 3) +
            2 * gParam * (H : ℝ) ^ (K - 1) / ((K : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 3)) +
            (T : ℝ) / (K : ℝ) := hdecomp
      _ ≤ 4 * (T : ℝ) / Real.log (T : ℝ) +
            (6 * Real.log (Real.log (T : ℝ)) + 6 * Real.log gParam) *
              (T : ℝ) / Real.log (T : ℝ) := add_le_add hterm12 hterm3
      _ = (4 + 6 * Real.log (Real.log (T : ℝ)) + 6 * Real.log gParam) *
            (T : ℝ) / Real.log (T : ℝ) := by ring

private theorem swapComBand_log_coeff_le {d T : ℕ} (hd : 2 ≤ d) (hT : 3 ≤ T)
    {gParam : ℝ} (hg4 : 4 ≤ gParam) :
    (4 + 6 * Real.log (Real.log (T : ℝ)) + 6 * Real.log gParam) * (T : ℝ) / Real.log (T : ℝ) ≤
      (14 + 12 * Real.log gParam) * (T : ℝ) * Real.log ((d : ℝ) * Real.log (T : ℝ)) /
        Real.log (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hlogT_pos : 0 < Real.log (T : ℝ) := lt_trans zero_lt_one (one_lt_log_of_three_le hT)
  have hhalf : (1 : ℝ) / 2 ≤ Real.log ((d : ℝ) * Real.log (T : ℝ)) :=
    half_le_log_mul_log hd hT
  have hlog_logT_le : Real.log (Real.log (T : ℝ)) ≤ Real.log ((d : ℝ) * Real.log (T : ℝ)) :=
    Real.log_le_log hlogT_pos
      (le_mul_of_one_le_left hlogT_pos.le (by exact_mod_cast (by omega : 1 ≤ d)))
  have hlogg_nonneg : 0 ≤ Real.log gParam := Real.log_nonneg (by linarith)
  have hcoeff :
      4 + 6 * Real.log (Real.log (T : ℝ)) + 6 * Real.log gParam ≤
        (14 + 12 * Real.log gParam) * Real.log ((d : ℝ) * Real.log (T : ℝ)) := by
    have h1 : (1 : ℝ) ≤ 2 * Real.log ((d : ℝ) * Real.log (T : ℝ)) := by linarith
    have h6g : 6 * Real.log gParam ≤
        12 * Real.log gParam * Real.log ((d : ℝ) * Real.log (T : ℝ)) := by
      nlinarith
    linarith
  calc
    (4 + 6 * Real.log (Real.log (T : ℝ)) + 6 * Real.log gParam) * (T : ℝ) / Real.log (T : ℝ)
      ≤ ((14 + 12 * Real.log gParam) * Real.log ((d : ℝ) * Real.log (T : ℝ))) *
          (T : ℝ) / Real.log (T : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hT_pos.le) hlogT_pos.le
    _ = (14 + 12 * Real.log gParam) * (T : ℝ) * Real.log ((d : ℝ) * Real.log (T : ℝ)) /
          Real.log (T : ℝ) := by ring

private theorem swapComBandLearner_congr_H {d T H₁ H₂ : ℕ} {A : Finset (Fin d → ℝ)}
    (hne : A.Nonempty) (hK₁ : 1 ≤ swapComBandK T H₁) (hH₁ : 1 ≤ H₁)
    (hK₂ : 1 ≤ swapComBandK T H₂) (hH₂ : 1 ≤ H₂) (hEq : H₁ = H₂) (m : ℕ) (μ : PMF A)
    (lamMin : ℝ) :
    swapComBandLearner (T := T) hne hK₁ hH₁ m μ lamMin =
      swapComBandLearner (T := T) hne hK₂ hH₂ m μ lamMin := by
  subst hEq
  rfl

/-- Explicit swap-regret bound of `Swap-ComBand` (`appendix.tex:974`):
$(4 + 6 \log \log T + 6 \log g) T / \log T$, valid for all $T \ge 3$ and $d \ge 2$ when
$|\mathcal{A}| \le d^m$. -/
theorem swapComBand_combSwapRegret_le_explicit_of_card_le {d m T : ℕ}
    {A : Finset (Fin d → ℝ)} (hA : IsCombActionSet m A) (hd : 2 ≤ d) (hT : 3 ≤ T)
    (hcard : A.card ≤ d ^ m) {μ : PMF A} (hμ : IsSpanningExplorationDist A μ)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) :
    let lamMin := minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)
    let H := swapComBandH T m d lamMin
    combSwapRegret hA.nonempty
        (swapComBandLearner hA.nonempty (one_le_swapComBandK T H)
          (one_le_swapComBandH T m d lamMin) m μ lamMin) R ≤
      (4 + 6 * Real.log (Real.log (T : ℝ)) + 6 * Real.log (swapComBand_g m d lamMin)) *
        (T : ℝ) / Real.log (T : ℝ) := by
  dsimp only
  have haux := swapComBand_combSwapRegret_le_explicit_aux hA hd hT hcard hμ hR _ le_rfl
  dsimp only at haux
  rwa [swapComBandLearner_congr_H hA.nonempty (one_le_swapComBandK T _)
    (one_le_swapComBandH T m d _) (one_le_swapComBandK T _) (le_max_two_nat _)
    (swapComBandH_def T m d _)]

/-- Explicit swap-regret bound using `swapComBand_gPaper` in the upper bound with
$H = \mathrm{swapComBandH}$. -/
theorem swapComBand_combSwapRegret_le_explicit_gPaper_of_card_le {d m T : ℕ}
    {A : Finset (Fin d → ℝ)} (hA : IsCombActionSet m A) (hd : 2 ≤ d) (hT : 3 ≤ T)
    (hcard : A.card ≤ d ^ m) {μ : PMF A} (hμ : IsSpanningExplorationDist A μ)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) :
    let lamMin := minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)
    combSwapRegret hA.nonempty
        (swapComBandLearner hA.nonempty (one_le_swapComBandK T (swapComBandH T m d lamMin))
          (one_le_swapComBandH T m d lamMin) m μ lamMin) R ≤
      (4 + 6 * Real.log (Real.log (T : ℝ)) + 6 * Real.log (swapComBand_gPaper m d lamMin)) *
        (T : ℝ) / Real.log (T : ℝ) := by
  intro lamMin
  have hm1 : 1 ≤ m := hA.one_le_of_spanning hμ
  have hlam : 0 < lamMin := minNonzeroEigenvalue_coOccurrenceMatrix_pos hμ
  have hg4 : 4 ≤ swapComBand_g m d lamMin := four_le_swapComBand_g hm1 hd hlam
  have hg_le : swapComBand_g m d lamMin ≤ swapComBand_gPaper m d lamMin :=
    swapComBand_g_le_gPaper hm1 lamMin
  have hlog_le :
      Real.log (swapComBand_g m d lamMin) ≤ Real.log (swapComBand_gPaper m d lamMin) :=
    Real.log_le_log (by linarith) hg_le
  have hlogT_pos : 0 < Real.log (T : ℝ) := lt_trans zero_lt_one (one_lt_log_of_three_le hT)
  calc
    combSwapRegret hA.nonempty (swapComBandLearner hA.nonempty _ _ m μ lamMin) R
      ≤ (4 + 6 * Real.log (Real.log (T : ℝ)) + 6 * Real.log (swapComBand_g m d lamMin)) *
          (T : ℝ) / Real.log (T : ℝ) :=
        swapComBand_combSwapRegret_le_explicit_of_card_le hA hd hT hcard hμ hR
    _ ≤ (4 + 6 * Real.log (Real.log (T : ℝ)) + 6 * Real.log (swapComBand_gPaper m d lamMin)) *
          (T : ℝ) / Real.log (T : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg T)) hlogT_pos.le

/-- Explicit swap-regret bound of `Swap-ComBand` matching `appendix.tex:946–948`, where
$H = \max(2, \lfloor \lfloor \log T \rfloor^3 g_{\mathrm{paper}}^3 \rfloor)$ uses
`swapComBand_gPaper` ($m^2 d + m^2 \log d / \lambda_{\min} + 2 m$) inside $H$. -/
theorem swapComBand_combSwapRegret_le_gPaper_of_card_le {d m T : ℕ}
    {A : Finset (Fin d → ℝ)} (hA : IsCombActionSet m A) (hd : 2 ≤ d) (hT : 3 ≤ T)
    (hcard : A.card ≤ d ^ m) {μ : PMF A} (hμ : IsSpanningExplorationDist A μ)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) :
    let lamMin := minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)
    let gPaper := swapComBand_gPaper m d lamMin
    let H := max 2 (Nat.floor ((Nat.floor (Real.log (T : ℝ)) : ℝ) ^ 3 * gPaper ^ 3))
    combSwapRegret hA.nonempty
        (swapComBandLearner (H := H) hA.nonempty (one_le_swapComBandK T H)
          (le_trans (Nat.le_succ 1) (le_max_left 2 _)) m μ lamMin) R ≤
      (4 + 6 * Real.log (Real.log (T : ℝ)) + 6 * Real.log gPaper) *
        (T : ℝ) / Real.log (T : ℝ) :=
  swapComBand_combSwapRegret_le_explicit_aux hA hd hT hcard hμ hR
    (swapComBand_gPaper m d _) (swapComBand_g_le_gPaper (hA.one_le_of_spanning hμ) _)

/-- Explicit $O(T \log(d \log T) / \log T)$ swap-regret bound of `Swap-ComBand` with constant
$14 + 12 \log g(m, d, \lambda_{\min})$. -/
theorem swapComBand_combSwapRegret_le_of_card_le {d m T : ℕ}
    {A : Finset (Fin d → ℝ)} (hA : IsCombActionSet m A) (hd : 2 ≤ d) (hT : 3 ≤ T)
    (hcard : A.card ≤ d ^ m) {μ : PMF A} (hμ : IsSpanningExplorationDist A μ)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) :
    let lamMin := minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)
    combSwapRegret hA.nonempty
        (swapComBandLearner hA.nonempty (one_le_swapComBandK T (swapComBandH T m d lamMin))
          (one_le_swapComBandH T m d lamMin) m μ lamMin) R ≤
      (14 + 12 * Real.log (swapComBand_g m d lamMin)) * (T : ℝ) *
        Real.log ((d : ℝ) * Real.log (T : ℝ)) / Real.log (T : ℝ) :=
  (swapComBand_combSwapRegret_le_explicit_of_card_le hA hd hT hcard hμ hR).trans
    (swapComBand_log_coeff_le hd hT (four_le_swapComBand_g (hA.one_le_of_spanning hμ) hd
      (minNonzeroEigenvalue_coOccurrenceMatrix_pos hμ)))

/-- Explicit $O(T \log(d \log T) / \log T)$ swap-regret bound of `Swap-ComBand`
(`thm: swap_lazy_comband`, `appendix.tex:946–948`) with `swapComBand_gPaper` inside $H$. -/
theorem swapComBand_gPaper_combSwapRegret_le_of_card_le {d m T : ℕ}
    {A : Finset (Fin d → ℝ)} (hA : IsCombActionSet m A) (hd : 2 ≤ d) (hT : 3 ≤ T)
    (hcard : A.card ≤ d ^ m) {μ : PMF A} (hμ : IsSpanningExplorationDist A μ)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) :
    let lamMin := minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)
    let gPaper := swapComBand_gPaper m d lamMin
    let H := max 2 (Nat.floor ((Nat.floor (Real.log (T : ℝ)) : ℝ) ^ 3 * gPaper ^ 3))
    combSwapRegret hA.nonempty
        (swapComBandLearner (H := H) hA.nonempty (one_le_swapComBandK T H)
          (le_trans (Nat.le_succ 1) (le_max_left 2 _)) m μ lamMin) R ≤
      (14 + 12 * Real.log gPaper) * (T : ℝ) *
        Real.log ((d : ℝ) * Real.log (T : ℝ)) / Real.log (T : ℝ) :=
  (swapComBand_combSwapRegret_le_gPaper_of_card_le hA hd hT hcard hμ hR).trans
    (swapComBand_log_coeff_le hd hT
      ((four_le_swapComBand_g (hA.one_le_of_spanning hμ) hd
        (minNonzeroEigenvalue_coOccurrenceMatrix_pos hμ)).trans
        (swapComBand_g_le_gPaper (hA.one_le_of_spanning hμ) _)))

/-- Theorem G.5 (`thm: swap_lazy_comband`): `Swap-ComBand` achieves $O(T \log(d \log T) / \log T)$
swap regret for nonzero binary combinatorial action sets. -/
theorem swapComBand_noSwapRegret {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) (hd : 2 ≤ d) (hnonzero : ∀ M ∈ A, M ≠ 0)
    {μ : PMF A} (hμ : IsSpanningExplorationDist A μ) :
    let lamMin := minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)
    ∃ C > (0 : ℝ), ∀ {T : ℕ}, 3 ≤ T → ∀ {R : Fin T → Fin d → ℝ}, IsValidRewardSeq A R →
      let H := swapComBandH T m d lamMin
      combSwapRegret hA.nonempty
          (swapComBandLearner hA.nonempty (one_le_swapComBandK T H)
            (one_le_swapComBandH T m d lamMin) m μ lamMin) R ≤
        C * (T : ℝ) * Real.log ((d : ℝ) * Real.log (T : ℝ)) / Real.log (T : ℝ) := by
  intro lamMin
  have hm1 : 1 ≤ m := hA.one_le_of_spanning hμ
  have hg4 : 4 ≤ swapComBand_g m d lamMin :=
    four_le_swapComBand_g hm1 hd (minNonzeroEigenvalue_coOccurrenceMatrix_pos hμ)
  have hC : 0 < 14 + 12 * Real.log (swapComBand_g m d lamMin) := by
    have : 0 ≤ Real.log (swapComBand_g m d lamMin) := Real.log_nonneg (by linarith)
    linarith
  refine ⟨14 + 12 * Real.log (swapComBand_g m d lamMin), hC, fun {T} hT {R} hR ↦ ?_⟩
  exact swapComBand_combSwapRegret_le_of_card_le hA hd hT
    (card_le_pow_of_isCombActionSet_nonzero hA hm1 hnonzero) hμ hR

/-- Theorem G.5 (`thm: swap_lazy_comband`) when $2 \le m$ and $2 \le d$ (allowing $0 \in A$). -/
theorem swapComBand_noSwapRegret_of_two_le {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) (hd : 2 ≤ d) (hm : 2 ≤ m)
    {μ : PMF A} (hμ : IsSpanningExplorationDist A μ) :
    let lamMin := minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)
    ∃ C > (0 : ℝ), ∀ {T : ℕ}, 3 ≤ T → ∀ {R : Fin T → Fin d → ℝ}, IsValidRewardSeq A R →
      let H := swapComBandH T m d lamMin
      combSwapRegret hA.nonempty
          (swapComBandLearner hA.nonempty (one_le_swapComBandK T H)
            (one_le_swapComBandH T m d lamMin) m μ lamMin) R ≤
        C * (T : ℝ) * Real.log ((d : ℝ) * Real.log (T : ℝ)) / Real.log (T : ℝ) := by
  intro lamMin
  have hg4 : 4 ≤ swapComBand_g m d lamMin :=
    four_le_swapComBand_g (by omega) hd (minNonzeroEigenvalue_coOccurrenceMatrix_pos hμ)
  have hC : 0 < 14 + 12 * Real.log (swapComBand_g m d lamMin) := by
    have : 0 ≤ Real.log (swapComBand_g m d lamMin) := Real.log_nonneg (by linarith)
    linarith
  refine ⟨14 + 12 * Real.log (swapComBand_g m d lamMin), hC, fun {T} hT {R} hR ↦ ?_⟩
  exact swapComBand_combSwapRegret_le_of_card_le hA hd hT
    (card_le_pow_of_isCombActionSet_two_le hA hd hm) hμ hR

/-- Remark (`appendix.tex:981–984`): when $\mu$ is the uniform distribution over a
$2$-approximate barycentric spanner satisfying the John-type eigenvalue condition
$\exists \mu', \lambda_{\min}(\Sigma(\mu')) \ge 1 / d$, `Swap-ComBand` satisfies
$\mathrm{Swap}_T \le 80 T \log(d \log T) / \log T$ uniformly across dimensions $d \ge 2$,
action sizes $m \le d$, and horizons $T \ge 3$. -/
theorem swapComBand_spanner_noSwapRegret {d m T : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) (hd : 2 ≤ d) (hnonzero : ∀ M ∈ A, M ≠ 0)
    {b : Fin d → Fin d → ℝ}
    (hb : Optimization.IsApproxBarycentricSpanner 2 (A : Set (Fin d → ℝ)) b)
    (hspan : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤)
    (hjohn : ∃ μ' : PMF A,
      1 / (d : ℝ) ≤ minEigenvalue (le_trans (by decide : 1 ≤ 2) hd)
        (isHermitian_coOccurrenceMatrix μ'))
    (hT : 3 ≤ T) {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) :
    let hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 2) hd
    let μ := spannerUniformPMF hd1 hb hspan
    let lamMin := minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)
    let H := swapComBandH T m d lamMin
    combSwapRegret hA.nonempty
        (swapComBandLearner hA.nonempty (one_le_swapComBandK T H)
          (one_le_swapComBandH T m d lamMin) m μ lamMin) R ≤
      80 * (T : ℝ) * Real.log ((d : ℝ) * Real.log (T : ℝ)) / Real.log (T : ℝ) := by
  intro hd1 μ lamMin _H
  have hμ : IsSpanningExplorationDist A μ :=
    isSpanningExplorationDist_spannerUniformPMF hd1 hb hspan
  have hm1 : 1 ≤ m := hA.one_le_of_spanning hμ
  have hlam_ge : 1 / (4 * (d : ℝ) ^ 3) ≤ lamMin := by
    dsimp only [lamMin, μ]
    rw [minNonzeroEigenvalue_spannerUniformPMF_eq hd1 hb hspan]
    exact spanner_minEigenvalue_ge_inv_four_cube_of_exists hd1 hb hspan hjohn
  have hlam_pos : 0 < lamMin := lt_of_lt_of_le (by positivity) hlam_ge
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hm_le_d : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hA.le_dim
  have hlogd_nonneg : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by linarith)
  have hlogd_le_d : Real.log (d : ℝ) ≤ (d : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ))]
  have hg_le : swapComBand_g m d lamMin ≤ 6 * (d : ℝ) ^ 6 := by
    rw [swapComBand_g_def]
    have h1 : (m : ℝ) * (d : ℝ) ≤ (d : ℝ) ^ 6 := by
      have hd2_le_6 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 6 :=
        pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 6)
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have h2 : (m : ℝ) ^ 2 * Real.log (d : ℝ) / lamMin ≤ 4 * (d : ℝ) ^ 6 := by
      have hdiv : (m : ℝ) ^ 2 * Real.log (d : ℝ) / lamMin ≤
          ((d : ℝ) ^ 2 * (d : ℝ)) / (1 / (4 * (d : ℝ) ^ 3)) := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) hlam_ge
        exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_d 2) hlogd_le_d
          hlogd_nonneg (by positivity)
      have hpow_eq : ((d : ℝ) ^ 2 * (d : ℝ)) / (1 / (4 * (d : ℝ) ^ 3)) = 4 * (d : ℝ) ^ 6 := by
        rw [div_div_eq_mul_div, div_one]; ring
      exact hdiv.trans_eq hpow_eq
    have h3 : (2 : ℝ) ≤ (d : ℝ) ^ 6 := by
      have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ 6 := by norm_num
      exact h2p.trans (pow_le_pow_left₀ (by norm_num) hd_real 6)
    linarith
  have hg4 : 4 ≤ swapComBand_g m d lamMin := four_le_swapComBand_g hm1 hd hlam_pos
  have hlogg_le : Real.log (swapComBand_g m d lamMin) ≤ 3 + 6 * Real.log (d : ℝ) := by
    calc Real.log (swapComBand_g m d lamMin)
        ≤ Real.log (6 * (d : ℝ) ^ 6) := Real.log_le_log (by linarith) hg_le
      _ = Real.log 6 + Real.log ((d : ℝ) ^ 6) :=
          Real.log_mul (by norm_num) (pow_ne_zero 6 (by linarith))
      _ = Real.log 6 + 6 * Real.log (d : ℝ) := by rw [Real.log_pow]; push_cast; ring
      _ ≤ Real.log ((2 : ℝ) ^ 3) + 6 * Real.log (d : ℝ) :=
          add_le_add (Real.log_le_log (by norm_num) (by norm_num)) le_rfl
      _ = 3 * Real.log 2 + 6 * Real.log (d : ℝ) := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 3 + 6 * Real.log (d : ℝ) := by linarith [log_two_le_one']
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hlogT1 : 1 < Real.log (T : ℝ) := one_lt_log_of_three_le hT
  have hlogT_pos : 0 < Real.log (T : ℝ) := lt_trans zero_lt_one hlogT1
  have hhalf : (1 : ℝ) / 2 ≤ Real.log ((d : ℝ) * Real.log (T : ℝ)) :=
    half_le_log_mul_log hd hT
  have hlog_logT_nonneg : 0 ≤ Real.log (Real.log (T : ℝ)) := Real.log_nonneg hlogT1.le
  have hsum_logs : Real.log (Real.log (T : ℝ)) + Real.log (d : ℝ) =
      Real.log ((d : ℝ) * Real.log (T : ℝ)) := by
    rw [← Real.log_mul hlogT_pos.ne' (by linarith : (d : ℝ) ≠ 0), mul_comm]
  have hcoeff :
      4 + 6 * Real.log (Real.log (T : ℝ)) + 6 * Real.log (swapComBand_g m d lamMin) ≤
        80 * Real.log ((d : ℝ) * Real.log (T : ℝ)) := by
    calc
      4 + 6 * Real.log (Real.log (T : ℝ)) + 6 * Real.log (swapComBand_g m d lamMin)
        ≤ 22 + 36 * (Real.log (Real.log (T : ℝ)) + Real.log (d : ℝ)) := by
          linarith [hlogg_le, hlog_logT_nonneg]
      _ = 22 + 36 * Real.log ((d : ℝ) * Real.log (T : ℝ)) := by rw [hsum_logs]
      _ ≤ 44 * Real.log ((d : ℝ) * Real.log (T : ℝ)) +
            36 * Real.log ((d : ℝ) * Real.log (T : ℝ)) := by nlinarith [hhalf]
      _ = 80 * Real.log ((d : ℝ) * Real.log (T : ℝ)) := by ring
  calc
    combSwapRegret hA.nonempty (swapComBandLearner hA.nonempty _ _ m μ lamMin) R
      ≤ (4 + 6 * Real.log (Real.log (T : ℝ)) + 6 * Real.log (swapComBand_g m d lamMin)) *
          (T : ℝ) / Real.log (T : ℝ) :=
        swapComBand_combSwapRegret_le_explicit_of_card_le hA hd hT
          (card_le_pow_of_isCombActionSet_nonzero hA hm1 hnonzero) hμ hR
    _ ≤ (80 * Real.log ((d : ℝ) * Real.log (T : ℝ))) * (T : ℝ) / Real.log (T : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hT_pos.le) hlogT_pos.le
    _ = 80 * (T : ℝ) * Real.log ((d : ℝ) * Real.log (T : ℝ)) / Real.log (T : ℝ) := by ring

/-- Horizon-free anytime Doubling Trick guarantee for spanner-initialized `Swap-ComBand`
(`lem:anytime_` + `thm: swap_lazy_comband`). -/
theorem swapComBand_spanner_anytime_noSwapRegret {d m T : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) (hd : 2 ≤ d) (hnonzero : ∀ M ∈ A, M ≠ 0)
    {b : Fin d → Fin d → ℝ}
    (hb : Optimization.IsApproxBarycentricSpanner 2 (A : Set (Fin d → ℝ)) b)
    (hspan : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤)
    (hjohn : ∃ μ' : PMF A,
      1 / (d : ℝ) ≤ minEigenvalue (le_trans (by decide : 1 ≤ 2) hd)
        (isHermitian_coOccurrenceMatrix μ'))
    (hT : 3 ≤ T) {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) :
    let hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 2) hd
    let μ := spannerUniformPMF hd1 hb hspan
    let lamMin := minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)
    let algFam : (N : ℕ) → BanditLearner A N := fun N ↦
      let H := swapComBandH N m d lamMin
      swapComBandLearner hA.nonempty (one_le_swapComBandK N H)
        (one_le_swapComBandH N m d lamMin) m μ lamMin
    combSwapRegret hA.nonempty (doublingTrickLearner algFam T) R ≤
      doublingTrickRegretConst 80 3 * (T : ℝ) *
        Real.log ((d : ℝ) * Real.log (T : ℝ)) / Real.log (T : ℝ) := by
  intro hd1 μ lamMin algFam
  exact combSwapRegret_doublingTrickLearner_le_explicit hA.nonempty hd (by norm_num) 3 algFam
    (fun N hN _ hRN ↦ swapComBand_spanner_noSwapRegret hA hd hnonzero hb hspan hjohn hN hRN)
    hT hR

end Papers.arxiv_2602_02087
