module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Scholten,
   "Long Time Behaviour of the Two-Component Becker--Döring System",
   arXiv:2609.29891 (v2), https://arxiv.org/abs/2609.29891v2.
   Original paper copyright (c) 2026 Jens Scholten, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/


public import Papers.arxiv_2609_29891.DissipationWeights
public import Papers.arxiv_2609_29891.TreePoincare

/-!
# Level-Adapted Edge Weights and $(M_{r,s}, N_{r,s})$ Bounds

This module formalizes the canonical level-adapted spanning-tree edge weights under discrete
level log-concavity, the counterexample to Lemma `eres` under the literal cross-ratio
`IsLiteralLogConcaveLevel`, and the inductive $(M_{r,s}, N_{r,s})$ bounds in terms of level-sum
ratios $m_n$ (§2.2.2) from Jens Scholten, *Long Time Behaviour of the Two-Component
Becker--Döring System*, `arXiv:2609.29891v2`.

## Main declarations

* `literalConcaveCounterexampleQ`,
  `not_exists_pos_edge_weights_literalConcave`: valid partition function satisfying
  `IsLiteralLogConcaveLevel` at every level for which no positive normalized edge weights satisfy
  the level-ratio identity at $n = 2$.
* `canonicalEdgeEr`, `existsUnique_edge_weights_of_isLogConcaveLevel`:
  existence and uniqueness of positive normalized level-adapted edge weights under
  `IsLogConcaveLevel`.
* `frsWeight`, `concavityTreeEdgeWeight`, `mnEstimatesConst`, `mnEstimatesConst_congr`,
  `MNEstimates_with_const`, `MNEstimates`: inductive volume weights $f_{r,s}$ and uniform bounds on
  $\mathbb{E}[T_{r,s}\bar{c}]$ and $f_{r,s}\bar{c}_{r,s}\mathbb{E}[P^{r,s}(1/(f\bar{c}))]$ in terms
  of products of $m_n$.

## Source correspondence

* Level-adapted edge weights and $(M_{r,s}, N_{r,s})$ estimates (`eres`, `MNEstimates`,
  Lemmas 2.11--2.12): `LogSobolevInequality.tex` §2.2.2, `lemmas/eres.tex`, `proofs/eres.tex`,
  `lemmas/MNEstimates.tex`, `proofs/MNEstimates.tex`.

## Formalization Notes

* **Statement discrepancy in Equation `(2.6)` (`LogSobolevInequality.tex`, line 73,
  `arXiv:2609.29891v2`)**: `not_exists_pos_edge_weights_literalConcave` shows that the
  literal cross-ratio `IsLiteralLogConcaveLevel` does not imply existence of positive
  edge weights in Lemma `eres`, whereas
  `existsUnique_edge_weights_of_isLogConcaveLevel` establishes Lemma `eres` under the
  repaired cross-ratio `IsLogConcaveLevel`.
-/

public section

namespace Papers.arxiv_2609_29891

/-! ### Level-Adapted Edge Weights, Counterexample, and $(M_{r,s}, N_{r,s})$ Bounds -/

/-- Counterexample partition function $Q_{r,s} = 1$ for $r + s \le 2$ and $Q_{r,s} = 10^r$ for
$r + s \ge 3$, satisfying `IsLiteralLogConcaveLevel` at every level while admitting no positive
normalized edge weights at $n = 2$. -/
@[expose]
def literalConcaveCounterexampleQ (p : ℕ × ℕ) : ℝ :=
  if p.1 + p.2 ≤ 2 then 1 else (10 : ℝ) ^ p.1

lemma literalConcaveCounterexampleQ_def (p : ℕ × ℕ) :
    literalConcaveCounterexampleQ p = if p.1 + p.2 ≤ 2 then 1 else (10 : ℝ) ^ p.1 := rfl

/-- `literalConcaveCounterexampleQ` satisfies monomer normalization, root bounds, boundary
combinatorial bounds, and `IsLiteralLogConcaveLevel` for every $n \ge 1$, yet admits no positive
normalized edge weights on level $3$ solving the level-ratio identity at $n = 2$ for $z = w = 1$. -/
theorem not_exists_pos_edge_weights_literalConcave :
    literalConcaveCounterexampleQ (1, 0) = 1 ∧
    literalConcaveCounterexampleQ (0, 1) = 1 ∧
    HasRootBounds literalConcaveCounterexampleQ ∧
    HasBoundaryCombBounds literalConcaveCounterexampleQ 1000 1000 ∧
    (∀ n ≥ 1, IsLiteralLogConcaveLevel literalConcaveCounterexampleQ n) ∧
    ¬ ∃ (erF esF : ℕ × ℕ → ℝ) (m : ℝ),
      erF (0, 3) = 0 ∧ esF (3, 0) = 0 ∧
      (∀ p ∈ omegaEq 3, erF p + esF p = 1) ∧
      (∀ p ∈ omegaEq 2,
        0 < erF (p.1 + 1, p.2) ∧ 0 < esF (p.1, p.2 + 1) ∧
        erF (p.1 + 1, p.2) *
            (equil literalConcaveCounterexampleQ 1 1 (p.1 + 1, p.2) /
              equil literalConcaveCounterexampleQ 1 1 p) +
          esF (p.1, p.2 + 1) *
            (equil literalConcaveCounterexampleQ 1 1 (p.1, p.2 + 1) /
              equil literalConcaveCounterexampleQ 1 1 p) = m) := by
  let Q := literalConcaveCounterexampleQ
  have hQpos : ∀ p ∈ Omega, 0 < Q p := fun p _ ↦ by
    dsimp [Q, literalConcaveCounterexampleQ]; split_ifs <;> positivity
  refine ⟨by norm_num [literalConcaveCounterexampleQ],
    by norm_num [literalConcaveCounterexampleQ], ?_, ?_, ?_, ?_⟩
  · refine ⟨hQpos, ⟨1, zero_lt_one, 3, fun p _ _ ↦ ?_⟩,
      ⟨10, by norm_num, 3, fun p hp_om _ ↦ ?_⟩⟩
    · have hge1 : (1 : ℝ) ≤ Q p := by
        dsimp [Q, literalConcaveCounterexampleQ]
        split_ifs <;> [exact le_rfl; exact one_le_pow₀ (by norm_num)]
      exact Real.one_le_rpow hge1 (by positivity)
    · have hn_pos : (0 : ℝ) < ((p.1 + p.2 : ℕ) : ℝ) :=
        by exact_mod_cast (lt_of_lt_of_le zero_lt_one (mem_Omega_iff.mp hp_om))
      have hle10 : Q p ≤ (10 : ℝ) ^ (p.1 + p.2) := by
        dsimp [Q, literalConcaveCounterexampleQ]
        split_ifs
        · exact one_le_pow₀ (by norm_num)
        · exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
      calc
        Q p ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))
            ≤ ((10 : ℝ) ^ (p.1 + p.2)) ^ (1 / ((p.1 + p.2 : ℕ) : ℝ)) :=
              Real.rpow_le_rpow (hQpos p hp_om).le hle10 (by positivity)
        _ = 10 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  · refine ⟨by norm_num, by norm_num, fun p hp ↦ ?_⟩
    have hp1 : 1 ≤ p.1 + p.2 := mem_Omega_iff.mp hp
    have hden_pos : (0 : ℝ) < ((p.1 + p.2 + 1 : ℕ) : ℝ) := by positivity
    have hfracR : ((p.1 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hden_pos).mpr (by exact_mod_cast (by omega : p.1 + 1 ≤ p.1 + p.2 + 1))
    have hfracS : ((p.2 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hden_pos).mpr (by exact_mod_cast (by omega : p.2 + 1 ≤ p.1 + p.2 + 1))
    have hloR : (1 : ℝ) / 1000 ≤ Q p / Q (p.1 + 1, p.2) := by
      rcases (by omega : p.1 + p.2 = 1 ∨ p.1 + p.2 = 2 ∨ 3 ≤ p.1 + p.2) with h1 | h2 | h3
      · have hle2 : (p.1 + 1) + p.2 ≤ 2 := by omega
        simp [Q, literalConcaveCounterexampleQ, h1, hle2]; norm_num
      · have hgt2 : ¬ (p.1 + 1) + p.2 ≤ 2 := by omega
        have hp_le2 : p.1 ≤ 2 := by omega
        have hpow_le : (10 : ℝ) ^ (p.1 + 1) ≤ 1000 :=
          calc (10 : ℝ) ^ (p.1 + 1) ≤ (10 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
            _ = 1000 := by norm_num
        simp only [Q, literalConcaveCounterexampleQ, show p.1 + p.2 ≤ 2 by omega, ↓reduceIte, hgt2]
        exact one_div_le_one_div_of_le (by positivity) hpow_le
      · have hn1 : ¬ p.1 + p.2 ≤ 2 := by omega
        have hn2 : ¬ (p.1 + 1) + p.2 ≤ 2 := by omega
        simp only [Q, literalConcaveCounterexampleQ, hn1, hn2, ↓reduceIte, pow_succ]
        have : (10 : ℝ) ^ p.1 ≠ 0 := by positivity
        field_simp [this]; norm_num
    have hloS : (1 : ℝ) / 1000 ≤ Q p / Q (p.1, p.2 + 1) := by
      rcases (by omega : p.1 + p.2 = 1 ∨ p.1 + p.2 = 2 ∨ 3 ≤ p.1 + p.2) with h1 | h2 | h3
      · have hle2 : p.1 + (p.2 + 1) ≤ 2 := by omega
        simp [Q, literalConcaveCounterexampleQ, h1, hle2]; norm_num
      · have hgt2 : ¬ p.1 + (p.2 + 1) ≤ 2 := by omega
        have hpow_le : (10 : ℝ) ^ p.1 ≤ 1000 :=
          calc (10 : ℝ) ^ p.1 ≤ (10 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
            _ = 1000 := by norm_num
        simp only [Q, literalConcaveCounterexampleQ, show p.1 + p.2 ≤ 2 by omega, ↓reduceIte, hgt2]
        exact one_div_le_one_div_of_le (by positivity) hpow_le
      · have hn1 : ¬ p.1 + p.2 ≤ 2 := by omega
        have hn2 : ¬ p.1 + (p.2 + 1) ≤ 2 := by omega
        simp only [Q, literalConcaveCounterexampleQ, hn1, hn2, ↓reduceIte]
        rw [div_self (by positivity)]; norm_num
    exact ⟨(by calc (1 / 1000 : ℝ) * ((p.1 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ)
        = (1 / 1000) * (((p.1 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (1 / 1000) * 1 := mul_le_mul_of_nonneg_left hfracR (by norm_num)
      _ ≤ Q p / Q (p.1 + 1, p.2) := by linarith),
      (by calc (1 / 1000 : ℝ) * ((p.2 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ)
        = (1 / 1000) * (((p.2 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (1 / 1000) * 1 := mul_le_mul_of_nonneg_left hfracS (by norm_num)
      _ ≤ Q p / Q (p.1, p.2 + 1) := by linarith)⟩
  · intro n hn
    rw [isLiteralLogConcaveLevel_def]
    rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | hn3
    · refine ⟨fun k r hkr hr ↦ ?_, fun k r hkr hr ↦ by omega⟩
      have hk : k = 0 := by omega
      have hr1 : r = 1 := by omega
      subst hk hr1; norm_num [Q, literalConcaveCounterexampleQ]
    · refine ⟨fun k r hkr hr ↦ ?_, fun k r hkr hr ↦ ?_⟩
      · have h1 : r + (2 - r) ≤ 2 := by omega
        have h2 : k + (2 - k) ≤ 2 := by omega
        have h3 : ¬ k + (3 - k) ≤ 2 := by omega
        have h4 : ¬ r + (3 - r) ≤ 2 := by omega
        simp only [literalConcaveCounterexampleQ, h1, h2, h3, h4, ↓reduceIte, one_mul, mul_one]
        exact pow_le_pow_right₀ (by norm_num) hkr.le
      · have hk : k = 0 := by omega
        have hr1 : r = 1 := by omega
        subst hk hr1; norm_num [literalConcaveCounterexampleQ]
    · refine ⟨fun k r hkr hr ↦ ?_, fun k r hkr hr ↦ ?_⟩
      · have h1 : ¬ r + (n - r) ≤ 2 := by omega
        have h2 : ¬ k + (n + 1 - k) ≤ 2 := by omega
        have h3 : ¬ r + (n + 1 - r) ≤ 2 := by omega
        have h4 : ¬ k + (n - k) ≤ 2 := by omega
        simp [literalConcaveCounterexampleQ, h1, h2, h3, h4]
      · have h1 : ¬ (r + 1) + (n - r - 1) ≤ 2 := by omega
        have h2 : ¬ k + (n - k) ≤ 2 := by omega
        have h3 : ¬ r + (n - r) ≤ 2 := by omega
        have h4 : ¬ (k + 1) + (n - k - 1) ≤ 2 := by omega
        simp only [literalConcaveCounterexampleQ, h1, h2, h3, h4, ↓reduceIte, pow_succ]
        linarith
  · rintro ⟨erF, esF, m, her03, hes30, hsum3, heq2⟩
    have hs03 := hsum3 (0, 3) (by simp)
    have hs12 := hsum3 (1, 2) (by simp)
    have hs21 := hsum3 (2, 1) (by simp)
    have hs30 := hsum3 (3, 0) (by simp)
    obtain ⟨_, _, h02⟩ := heq2 (0, 2) (by simp)
    obtain ⟨_, hes12_pos, h11⟩ := heq2 (1, 1) (by simp)
    obtain ⟨_, _, h20⟩ := heq2 (2, 0) (by simp)
    norm_num [equil_apply, literalConcaveCounterexampleQ] at h02 h11 h20
    linarith

/-- Canonical horizontal edge weight $e_{r,s}$ on level $m = r + s \ge 2$ adapted to $\bar{c}^{z,w}$
via the partial-sum formula $e_{r,s} = \bigl(\sum_{k=r}^m \bar{c}^{z,w}_{k,m-k} - m_{r+s}
\sum_{k=r}^{m-1} \bar{c}^{z,w}_{k,m-1-k}\bigr) / \bar{c}^{z,w}_{r,s}$. -/
@[expose]
noncomputable def canonicalEdgeEr (Q : ℕ × ℕ → ℝ) (z w : ℝ) (p : ℕ × ℕ) : ℝ :=
  let m := p.1 + p.2
  if m < 2 ∨ p.1 = 0 then 0
  else
    ((∑ k ∈ Finset.Icc p.1 m, equil Q z w (k, m - k)) -
      levelSumRatio Q z w m * (∑ k ∈ Finset.Icc p.1 (m - 1), equil Q z w (k, m - 1 - k))) /
      equil Q z w p

lemma canonicalEdgeEr_def (Q : ℕ × ℕ → ℝ) (z w : ℝ) (p : ℕ × ℕ) :
    canonicalEdgeEr Q z w p =
      let m := p.1 + p.2
      if m < 2 ∨ p.1 = 0 then 0
      else
        ((∑ k ∈ Finset.Icc p.1 m, equil Q z w (k, m - k)) -
          levelSumRatio Q z w m * (∑ k ∈ Finset.Icc p.1 (m - 1), equil Q z w (k, m - 1 - k))) /
          equil Q z w p := rfl

@[simp, grind =]
lemma canonicalEdgeEr_zero_fst (Q : ℕ × ℕ → ℝ) (z w : ℝ) (s : ℕ) :
    canonicalEdgeEr Q z w (0, s) = 0 := by simp [canonicalEdgeEr]

private lemma equil_pos {Q : ℕ × ℕ → ℝ} {z w : ℝ} (hQ : ∀ p ∈ Omega, 0 < Q p)
    (hz : 0 < z) (hw : 0 < w) {p : ℕ × ℕ} (hp : p ∈ Omega) : 0 < equil Q z w p :=
  mul_pos (mul_pos (pow_pos hz _) (pow_pos hw _)) (hQ p hp)

private lemma sum_omegaEq_eq_Icc {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ × ℕ → M) :
    ∑ p ∈ omegaEq n, f p = ∑ k ∈ Finset.Icc 0 n, f (k, n - k) := by
  rw [sum_omegaEq, Nat.range_succ_eq_Icc_zero]

lemma canonicalEdgeEr_zero_snd {Q : ℕ × ℕ → ℝ} {z w : ℝ} (hQ : ∀ p ∈ Omega, 0 < Q p)
    (hz : 0 < z) (hw : 0 < w) {m : ℕ} (hm : 2 ≤ m) :
    canonicalEdgeEr Q z w (m, 0) = 1 := by
  have hm_not : ¬ (m + 0 < 2 ∨ m = 0) := by omega
  have hIcc_empty : Finset.Icc m (m + 0 - 1) = ∅ := by simp; omega
  have hpos : 0 < equil Q z w (m, 0) := equil_pos hQ hz hw (by simp; omega)
  rw [canonicalEdgeEr_def]
  dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm_not, hIcc_empty, Nat.add_zero, Finset.Icc_self,
    Finset.sum_singleton, Finset.sum_empty, mul_zero, sub_zero, Nat.sub_self, div_self hpos.ne']

/-- Existence and uniqueness of positive normalized level-adapted edge weights $(e_{r,s},
\dot{e}_{r,s})$ on level $n + 1$ solving the level-ratio identity for $\bar{c}^{z,w}$ under
`IsLogConcaveLevel Q n` ($n \ge 1$). -/
theorem existsUnique_edge_weights_of_isLogConcaveLevel {Q : ℕ × ℕ → ℝ} {z w : ℝ} {n : ℕ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hz : 0 < z) (hw : 0 < w)
    (hn : 1 ≤ n) (hConc : IsLogConcaveLevel Q n) :
    (canonicalEdgeEr Q z w (0, n + 1) = 0 ∧
      1 - canonicalEdgeEr Q z w (n + 1, 0) = 0 ∧
      ∀ p ∈ omegaEq n,
        0 < canonicalEdgeEr Q z w (p.1 + 1, p.2) ∧
        0 < 1 - canonicalEdgeEr Q z w (p.1, p.2 + 1) ∧
        canonicalEdgeEr Q z w (p.1 + 1, p.2) *
            (equil Q z w (p.1 + 1, p.2) / equil Q z w p) +
          (1 - canonicalEdgeEr Q z w (p.1, p.2 + 1)) *
            (equil Q z w (p.1, p.2 + 1) / equil Q z w p) =
          levelSumRatio Q z w (n + 1)) ∧
    ∀ (er' : ℕ × ℕ → ℝ) (m' : ℝ),
      er' (0, n + 1) = 0 → 1 - er' (n + 1, 0) = 0 →
      (∀ p ∈ omegaEq n,
        er' (p.1 + 1, p.2) * (equil Q z w (p.1 + 1, p.2) / equil Q z w p) +
          (1 - er' (p.1, p.2 + 1)) * (equil Q z w (p.1, p.2 + 1) / equil Q z w p) = m') →
      m' = levelSumRatio Q z w (n + 1) ∧
        ∀ p ∈ omegaEq (n + 1), er' p = canonicalEdgeEr Q z w p := by
  let c := equil Q z w
  have hc_pos : ∀ p : ℕ × ℕ, 1 ≤ p.1 + p.2 → 0 < c p :=
    fun p hp ↦ equil_pos hQ hz hw (mem_Omega_iff.mpr hp)
  have hSn_pos : 0 < ∑ k ∈ Finset.Icc 0 n, c (k, n - k) :=
    Finset.sum_pos (fun k hk ↦ hc_pos _ (by have := (Finset.mem_Icc.mp hk).2; omega))
      ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hm_eq : levelSumRatio Q z w (n + 1) =
      (∑ k ∈ Finset.Icc 0 (n + 1), c (k, n + 1 - k)) / (∑ k ∈ Finset.Icc 0 n, c (k, n - k)) := by
    rw [levelSumRatio_def, show n + 1 - 1 = n by omega, sum_omegaEq_eq_Icc, sum_omegaEq_eq_Icc]
  have her_mul : ∀ r : ℕ, r ≤ n + 1 →
      canonicalEdgeEr Q z w (r, n + 1 - r) * c (r, n + 1 - r) =
        if r = 0 then 0
        else (∑ k ∈ Finset.Icc r (n + 1), c (k, n + 1 - k)) -
          levelSumRatio Q z w (n + 1) * (∑ k ∈ Finset.Icc r n, c (k, n - k)) := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0; simp
    · have hm_eq' : r + (n + 1 - r) = n + 1 := by omega
      have hnot : ¬ (r + (n + 1 - r) < 2 ∨ r = 0) := by omega
      have hc_ne := (hc_pos (r, n + 1 - r) (by omega)).ne'
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr0, canonicalEdgeEr_def]
      dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hm_eq',
        show n + 1 - 1 = n by omega, div_mul_cancel₀ _ hc_ne]
  have hIcc_cons : ∀ a b : ℕ, a ≤ b → Finset.Icc a b = insert a (Finset.Icc (a + 1) b) :=
    fun a b hab ↦ by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hstep_id : ∀ p ∈ omegaEq n,
      canonicalEdgeEr Q z w (p.1 + 1, p.2) * (c (p.1 + 1, p.2) / c p) +
        (1 - canonicalEdgeEr Q z w (p.1, p.2 + 1)) * (c (p.1, p.2 + 1) / c p) =
        levelSumRatio Q z w (n + 1) := by
    intro ⟨r, s⟩ hp
    have hrs : r + s = n := mem_omegaEq_iff.mp hp
    have hs_eq : s = n - r := by omega
    have hs1_eq : s + 1 = n + 1 - r := by omega
    have hr1_eq : n - r = n + 1 - (r + 1) := by omega
    subst hs_eq
    have hcp_ne := (hc_pos (r, n - r) (by omega)).ne'
    suffices canonicalEdgeEr Q z w (r + 1, n - r) * c (r + 1, n - r) +
        (1 - canonicalEdgeEr Q z w (r, n - r + 1)) * c (r, n - r + 1) =
        levelSumRatio Q z w (n + 1) * c (r, n - r) by
      calc
        canonicalEdgeEr Q z w (r + 1, n - r) * (c (r + 1, n - r) / c (r, n - r)) +
            (1 - canonicalEdgeEr Q z w (r, n - r + 1)) * (c (r, n - r + 1) / c (r, n - r))
            = (canonicalEdgeEr Q z w (r + 1, n - r) * c (r + 1, n - r) +
                (1 - canonicalEdgeEr Q z w (r, n - r + 1)) * c (r, n - r + 1)) / c (r, n - r) := by
              ring
        _ = levelSumRatio Q z w (n + 1) := by rw [this, mul_div_cancel_right₀ _ hcp_ne]
    have h1 := her_mul (r + 1) (by omega)
    rw [← hr1_eq] at h1
    have h2 := her_mul r (by omega)
    rw [← hs1_eq] at h2
    have hsplit1 : ∑ k ∈ Finset.Icc r (n + 1), c (k, n + 1 - k) =
        c (r, n - r + 1) + ∑ k ∈ Finset.Icc (r + 1) (n + 1), c (k, n + 1 - k) := by
      rw [hIcc_cons r (n + 1) (by omega), Finset.sum_insert (by simp), hs1_eq]
    have hsplit2 : ∑ k ∈ Finset.Icc r n, c (k, n - k) =
        c (r, n - r) + ∑ k ∈ Finset.Icc (r + 1) n, c (k, n - k) := by
      rw [hIcc_cons r n (by omega), Finset.sum_insert (by simp)]
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Nat.zero_add, Nat.sub_zero, Nat.succ_ne_zero, ↓reduceIte]
        at h1 h2 hsplit1 hsplit2 ⊢
      have htot : ∑ k ∈ Finset.Icc 0 (n + 1), c (k, n + 1 - k) =
          levelSumRatio Q z w (n + 1) * ∑ k ∈ Finset.Icc 0 n, c (k, n - k) := by
        rw [hm_eq, div_mul_cancel₀ _ hSn_pos.ne']
      rw [canonicalEdgeEr_zero_fst, sub_zero, one_mul, h1]
      rw [hsplit1, hsplit2] at htot
      linarith
    · simp only [Nat.succ_ne_zero, ↓reduceIte, hr0] at h1 h2
      have hexp : (1 - canonicalEdgeEr Q z w (r, n - r + 1)) * c (r, n - r + 1) =
          c (r, n - r + 1) - canonicalEdgeEr Q z w (r, n - r + 1) * c (r, n - r + 1) := by ring
      rw [hexp, h1, h2, hsplit1, hsplit2]; ring
  obtain ⟨hConc1, hConc2⟩ := isLogConcaveLevel_def.mp hConc
  have hcConc1 : ∀ l k : ℕ, l < k → k ≤ n →
      c (k, n - k) * c (l, n + 1 - l) ≤ c (k, n + 1 - k) * c (l, n - l) := by
    intro l k hlk hkn
    have hQ_ineq := hConc1 l k hlk hkn
    have hzp : 0 ≤ z ^ (k + l) * w ^ (2 * n + 1 - k - l) := by positivity
    have hL : c (k, n - k) * c (l, n + 1 - l) =
        z ^ (k + l) * w ^ (2 * n + 1 - k - l) * (Q (k, n - k) * Q (l, n + 1 - l)) := by
      simp only [c, equil_apply]
      calc
        z ^ k * w ^ (n - k) * Q (k, n - k) * (z ^ l * w ^ (n + 1 - l) * Q (l, n + 1 - l))
            = (z ^ k * z ^ l) * (w ^ (n - k) * w ^ (n + 1 - l)) *
                (Q (k, n - k) * Q (l, n + 1 - l)) := by ring
        _ = z ^ (k + l) * w ^ (2 * n + 1 - k - l) * (Q (k, n - k) * Q (l, n + 1 - l)) := by
              rw [← pow_add, ← pow_add, show (n - k) + (n + 1 - l) = 2 * n + 1 - k - l by omega]
    have hR : c (k, n + 1 - k) * c (l, n - l) =
        z ^ (k + l) * w ^ (2 * n + 1 - k - l) * (Q (k, n + 1 - k) * Q (l, n - l)) := by
      simp only [c, equil_apply]
      calc
        z ^ k * w ^ (n + 1 - k) * Q (k, n + 1 - k) * (z ^ l * w ^ (n - l) * Q (l, n - l))
            = (z ^ k * z ^ l) * (w ^ (n + 1 - k) * w ^ (n - l)) *
                (Q (k, n + 1 - k) * Q (l, n - l)) := by ring
        _ = z ^ (k + l) * w ^ (2 * n + 1 - k - l) * (Q (k, n + 1 - k) * Q (l, n - l)) := by
              rw [← pow_add, ← pow_add, show (n + 1 - k) + (n - l) = 2 * n + 1 - k - l by omega]
    rw [hL, hR]; exact mul_le_mul_of_nonneg_left hQ_ineq hzp
  have hcConc2 : ∀ l k : ℕ, l < k → k ≤ n →
      c (k + 1, n - k) * c (l, n - l) ≤ c (k, n - k) * c (l + 1, n - l) := by
    intro l k hlk hkn
    have hQ_ineq := hConc2 l k hlk hkn
    have hzp : 0 ≤ z ^ (k + l + 1) * w ^ (2 * n - k - l) := by positivity
    have hL : c (k + 1, n - k) * c (l, n - l) =
        z ^ (k + l + 1) * w ^ (2 * n - k - l) * (Q (k + 1, n - k) * Q (l, n - l)) := by
      simp only [c, equil_apply]
      calc
        z ^ (k + 1) * w ^ (n - k) * Q (k + 1, n - k) * (z ^ l * w ^ (n - l) * Q (l, n - l))
            = (z ^ (k + 1) * z ^ l) * (w ^ (n - k) * w ^ (n - l)) *
                (Q (k + 1, n - k) * Q (l, n - l)) := by ring
        _ = z ^ (k + l + 1) * w ^ (2 * n - k - l) * (Q (k + 1, n - k) * Q (l, n - l)) := by
              rw [← pow_add, ← pow_add, show (k + 1) + l = k + l + 1 by omega,
                show (n - k) + (n - l) = 2 * n - k - l by omega]
    have hR : c (k, n - k) * c (l + 1, n - l) =
        z ^ (k + l + 1) * w ^ (2 * n - k - l) * (Q (k, n - k) * Q (l + 1, n - l)) := by
      simp only [c, equil_apply]
      calc
        z ^ k * w ^ (n - k) * Q (k, n - k) * (z ^ (l + 1) * w ^ (n - l) * Q (l + 1, n - l))
            = (z ^ k * z ^ (l + 1)) * (w ^ (n - k) * w ^ (n - l)) *
                (Q (k, n - k) * Q (l + 1, n - l)) := by ring
        _ = z ^ (k + l + 1) * w ^ (2 * n - k - l) * (Q (k, n - k) * Q (l + 1, n - l)) := by
              rw [← pow_add, ← pow_add, show k + (l + 1) = k + l + 1 by omega,
                show (n - k) + (n - l) = 2 * n - k - l by omega]
    rw [hL, hR]; exact mul_le_mul_of_nonneg_left hQ_ineq hzp
  have hpos_er : ∀ p ∈ omegaEq n, 0 < canonicalEdgeEr Q z w (p.1 + 1, p.2) := by
    rintro ⟨r, s⟩ hp
    dsimp only
    have hrs : r + s = n := mem_omegaEq_iff.mp hp
    have hs_eq : s = n - r := by omega
    subst hs_eq
    have hr_le : r ≤ n := by omega
    have h1 := her_mul (r + 1) (by omega)
    rw [show n + 1 - (r + 1) = n - r by omega,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero r)] at h1
    have hc_pos_r1 := hc_pos (r + 1, n - r) (by omega)
    suffices 0 < (canonicalEdgeEr Q z w (r + 1, n - r) * c (r + 1, n - r)) *
        (∑ l ∈ Finset.Icc 0 n, c (l, n - l)) by
      have hpos_mul : 0 < canonicalEdgeEr Q z w (r + 1, n - r) *
          (c (r + 1, n - r) * ∑ l ∈ Finset.Icc 0 n, c (l, n - l)) := by linarith
      exact (mul_pos_iff_of_pos_right (mul_pos hc_pos_r1 hSn_pos)).mp hpos_mul
    have hcancel : levelSumRatio Q z w (n + 1) * (∑ k ∈ Finset.Icc (r + 1) n, c (k, n - k)) *
        (∑ l ∈ Finset.Icc 0 n, c (l, n - l)) =
        (∑ k ∈ Finset.Icc 0 (n + 1), c (k, n + 1 - k)) *
          (∑ k ∈ Finset.Icc (r + 1) n, c (k, n - k)) := by
      rw [hm_eq]; field_simp [hSn_pos.ne']
    rw [h1, sub_mul, hcancel]
    have hpart_n : Finset.Icc 0 n = Finset.Icc 0 r ∪ Finset.Icc (r + 1) n := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj_n : Disjoint (Finset.Icc 0 r) (Finset.Icc (r + 1) n) := by
      rw [Finset.disjoint_left]; simp only [Finset.mem_Icc]; omega
    have hpart_n1 : Finset.Icc 0 (n + 1) = Finset.Icc 0 r ∪ Finset.Icc (r + 1) (n + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj_n1 : Disjoint (Finset.Icc 0 r) (Finset.Icc (r + 1) (n + 1)) := by
      rw [Finset.disjoint_left]; simp only [Finset.mem_Icc]; omega
    rw [hpart_n, Finset.sum_union hdisj_n, hpart_n1, Finset.sum_union hdisj_n1]
    have hsplit_top : ∑ k ∈ Finset.Icc (r + 1) (n + 1), c (k, n + 1 - k) =
        (∑ k ∈ Finset.Icc (r + 1) n, c (k, n + 1 - k)) + c (n + 1, 0) := by
      have hu : Finset.Icc (r + 1) (n + 1) = insert (n + 1) (Finset.Icc (r + 1) n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hu, Finset.sum_insert (by simp)]; simp [add_comm]
    have hdom : (∑ l ∈ Finset.Icc 0 r, c (l, n + 1 - l)) *
          (∑ k ∈ Finset.Icc (r + 1) n, c (k, n - k)) ≤
        (∑ k ∈ Finset.Icc (r + 1) n, c (k, n + 1 - k)) *
          (∑ l ∈ Finset.Icc 0 r, c (l, n - l)) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
      refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun l hl ↦ ?_
      have hk_b := Finset.mem_Icc.mp hk
      have hl_b := Finset.mem_Icc.mp hl
      simpa [mul_comm] using hcConc1 l k (by omega) hk_b.2
    have hstrict : 0 < c (n + 1, 0) * ∑ l ∈ Finset.Icc 0 r, c (l, n - l) :=
      mul_pos (hc_pos (n + 1, 0) (by omega))
        (Finset.sum_pos (fun l hl ↦ hc_pos _ (by have := (Finset.mem_Icc.mp hl).2; omega))
          ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩)
    calc
      0 < c (n + 1, 0) * ∑ l ∈ Finset.Icc 0 r, c (l, n - l) := hstrict
      _ ≤ ((∑ k ∈ Finset.Icc (r + 1) n, c (k, n + 1 - k)) + c (n + 1, 0)) *
            (∑ l ∈ Finset.Icc 0 r, c (l, n - l)) -
          (∑ l ∈ Finset.Icc 0 r, c (l, n + 1 - l)) *
            (∑ k ∈ Finset.Icc (r + 1) n, c (k, n - k)) := by linarith
      _ = (∑ k ∈ Finset.Icc (r + 1) (n + 1), c (k, n + 1 - k)) *
            (∑ l ∈ Finset.Icc 0 r, c (l, n - l) + ∑ l ∈ Finset.Icc (r + 1) n, c (l, n - l)) -
          (∑ k ∈ Finset.Icc 0 r, c (k, n + 1 - k) +
              ∑ k ∈ Finset.Icc (r + 1) (n + 1), c (k, n + 1 - k)) *
            (∑ l ∈ Finset.Icc (r + 1) n, c (l, n - l)) := by rw [← hsplit_top]; ring
  have hpos_es : ∀ p ∈ omegaEq n, 0 < 1 - canonicalEdgeEr Q z w (p.1, p.2 + 1) := by
    rintro ⟨r, s⟩ hp
    dsimp only
    have hrs : r + s = n := mem_omegaEq_iff.mp hp
    have hs_eq : s = n - r := by omega
    subst hs_eq
    by_cases hr0 : r = 0
    · subst hr0; simp
    · have hr1 : 1 ≤ r := by omega
      have hr_le : r ≤ n := by omega
      have h2 := her_mul r (by omega)
      rw [show n + 1 - r = n - r + 1 by omega,
        ite_eq_right_iff.mpr fun h ↦ absurd h hr0] at h2
      have hc_pos_s1 := hc_pos (r, n - r + 1) (by omega)
      suffices 0 < ((1 - canonicalEdgeEr Q z w (r, n - r + 1)) * c (r, n - r + 1)) *
          (∑ l ∈ Finset.Icc 0 n, c (l, n - l)) by
        have hpos_mul : 0 < (1 - canonicalEdgeEr Q z w (r, n - r + 1)) *
            (c (r, n - r + 1) * ∑ l ∈ Finset.Icc 0 n, c (l, n - l)) := by linarith
        exact (mul_pos_iff_of_pos_right (mul_pos hc_pos_s1 hSn_pos)).mp hpos_mul
      have hexp : (1 - canonicalEdgeEr Q z w (r, n - r + 1)) * c (r, n - r + 1) =
          c (r, n - r + 1) - canonicalEdgeEr Q z w (r, n - r + 1) * c (r, n - r + 1) := by ring
      have hcancel : levelSumRatio Q z w (n + 1) * (∑ k ∈ Finset.Icc r n, c (k, n - k)) *
          (∑ l ∈ Finset.Icc 0 n, c (l, n - l)) =
          (∑ k ∈ Finset.Icc 0 (n + 1), c (k, n + 1 - k)) *
            (∑ k ∈ Finset.Icc r n, c (k, n - k)) := by
        rw [hm_eq]; field_simp [hSn_pos.ne']
      rw [hexp, h2, sub_sub_eq_add_sub, sub_mul, add_mul, hcancel]
      have hsplit_r : ∑ k ∈ Finset.Icc r (n + 1), c (k, n + 1 - k) =
          c (r, n - r + 1) + ∑ k ∈ Finset.Icc (r + 1) (n + 1), c (k, n + 1 - k) := by
        rw [hIcc_cons r (n + 1) (by omega), Finset.sum_insert (by simp),
          show n + 1 - r = n - r + 1 by omega]
      have hpart_n : Finset.Icc 0 n = Finset.Icc 0 (r - 1) ∪ Finset.Icc r n := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj_n : Disjoint (Finset.Icc 0 (r - 1)) (Finset.Icc r n) := by
        rw [Finset.disjoint_left]; simp only [Finset.mem_Icc]; omega
      have hpart_n1 : Finset.Icc 0 (n + 1) = Finset.Icc 0 r ∪ Finset.Icc (r + 1) (n + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj_n1 : Disjoint (Finset.Icc 0 r) (Finset.Icc (r + 1) (n + 1)) := by
        rw [Finset.disjoint_left]; simp only [Finset.mem_Icc]; omega
      have hsplit_0r : ∑ j ∈ Finset.Icc 0 r, c (j, n + 1 - j) =
          c (0, n + 1) + ∑ l ∈ Finset.Icc 0 (r - 1), c (l + 1, n - l) := by
        have hu : Finset.Icc 0 r = insert 0 (Finset.Icc 1 r) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hu, Finset.sum_insert (by simp)]
        congr 1
        refine Finset.sum_bij (fun j _ ↦ j - 1)
          (fun j hj ↦ by
            have := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun j₁ hj₁ j₂ hj₂ h ↦ by
            have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
          (fun l hl ↦ ⟨l + 1, by
            have := Finset.mem_Icc.mp hl; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          fun j hj ↦ ?_
        have hj_b := Finset.mem_Icc.mp hj
        congr 1; ext <;> dsimp <;> omega
      have hshift_top : ∑ j ∈ Finset.Icc (r + 1) (n + 1), c (j, n + 1 - j) =
          ∑ k ∈ Finset.Icc r n, c (k + 1, n - k) := by
        refine Finset.sum_bij (fun j _ ↦ j - 1)
          (fun j hj ↦ by
            have := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun j₁ hj₁ j₂ hj₂ h ↦ by
            have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
          (fun k hk ↦ ⟨k + 1, by
            have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          fun j hj ↦ ?_
        have hj_b := Finset.mem_Icc.mp hj
        congr 1; ext <;> dsimp <;> omega
      have hdom : (∑ k ∈ Finset.Icc r n, c (k + 1, n - k)) *
            (∑ l ∈ Finset.Icc 0 (r - 1), c (l, n - l)) ≤
          (∑ l ∈ Finset.Icc 0 (r - 1), c (l + 1, n - l)) *
            (∑ k ∈ Finset.Icc r n, c (k, n - k)) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
        refine Finset.sum_le_sum fun l hl ↦ Finset.sum_le_sum fun k hk ↦ ?_
        have hl_b := Finset.mem_Icc.mp hl
        have hk_b := Finset.mem_Icc.mp hk
        simpa [mul_comm] using hcConc2 l k (by omega) hk_b.2
      have hstrict : 0 < c (0, n + 1) * ∑ k ∈ Finset.Icc r n, c (k, n - k) :=
        mul_pos (hc_pos (0, n + 1) (by omega))
          (Finset.sum_pos (fun k hk ↦ hc_pos _ (by have := (Finset.mem_Icc.mp hk).2; omega))
            ⟨r, Finset.mem_Icc.mpr ⟨le_rfl, hr_le⟩⟩)
      rw [hsplit_r, hpart_n, Finset.sum_union hdisj_n, hpart_n1, Finset.sum_union hdisj_n1,
        hsplit_0r, hshift_top]
      nlinarith
  refine ⟨⟨canonicalEdgeEr_zero_fst Q z w (n + 1),
    by rw [canonicalEdgeEr_zero_snd hQ hz hw (by omega), sub_self],
    fun p hp ↦ ⟨hpos_er p hp, hpos_es p hp, hstep_id p hp⟩⟩, ?_⟩
  intro er' m' her0 hes_end heq'
  have hm'_eq : m' = levelSumRatio Q z w (n + 1) := by
    have hsum_lin : ∀ p ∈ omegaEq n,
        er' (p.1 + 1, p.2) * c (p.1 + 1, p.2) + (1 - er' (p.1, p.2 + 1)) * c (p.1, p.2 + 1) =
          m' * c p := fun p hp ↦ by
      have hcp_ne := (hc_pos p (by have := mem_omegaEq_iff.mp hp; omega)).ne'
      have h : er' (p.1 + 1, p.2) * (c (p.1 + 1, p.2) / c p) +
          (1 - er' (p.1, p.2 + 1)) * (c (p.1, p.2 + 1) / c p) = m' := heq' p hp
      have hL : (er' (p.1 + 1, p.2) * (c (p.1 + 1, p.2) / c p) +
          (1 - er' (p.1, p.2 + 1)) * (c (p.1, p.2 + 1) / c p)) * c p =
          er' (p.1 + 1, p.2) * c (p.1 + 1, p.2) +
            (1 - er' (p.1, p.2 + 1)) * c (p.1, p.2 + 1) := by field_simp [hcp_ne]
      rw [← hL, h]
    have hsum_eq := Finset.sum_congr rfl hsum_lin
    rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_omegaEq_eq_Icc, sum_omegaEq_eq_Icc,
      sum_omegaEq_eq_Icc] at hsum_eq
    dsimp only at hsum_eq
    have hS1 : ∑ k ∈ Finset.Icc 0 n, er' (k + 1, n - k) * c (k + 1, n - k) =
        ∑ j ∈ Finset.Icc 0 (n + 1), er' (j, n + 1 - j) * c (j, n + 1 - j) := by
      have hu : Finset.Icc 0 (n + 1) = insert 0 (Finset.Icc 1 (n + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hu, Finset.sum_insert (by simp), Nat.sub_zero, her0, zero_mul, zero_add]
      refine Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ by have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - 1, by
          have := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          by have := Finset.mem_Icc.mp hj; omega⟩)
        fun k hk ↦ ?_
      have := Finset.mem_Icc.mp hk
      rw [show n + 1 - (k + 1) = n - k by omega]
    have hS2 : ∑ k ∈ Finset.Icc 0 n, (1 - er' (k, n - k + 1)) * c (k, n - k + 1) =
        ∑ j ∈ Finset.Icc 0 (n + 1), (1 - er' (j, n + 1 - j)) * c (j, n + 1 - j) := by
      have hu : Finset.Icc 0 (n + 1) = insert (n + 1) (Finset.Icc 0 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hu, Finset.sum_insert (by simp), show n + 1 - (n + 1) = 0 by omega, hes_end, zero_mul,
        zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have := Finset.mem_Icc.mp hk
      rw [show n - k + 1 = n + 1 - k by omega]
    rw [hS1, hS2, ← Finset.sum_add_distrib] at hsum_eq
    have htot : ∑ x ∈ Finset.Icc 0 (n + 1),
        (er' (x, n + 1 - x) * c (x, n + 1 - x) +
          (1 - er' (x, n + 1 - x)) * c (x, n + 1 - x)) =
        ∑ x ∈ Finset.Icc 0 (n + 1), c (x, n + 1 - x) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [htot] at hsum_eq
    rw [hm_eq, hsum_eq, mul_div_cancel_right₀ _ hSn_pos.ne']
  refine ⟨hm'_eq, ?_⟩
  have hind : ∀ r : ℕ, r ≤ n + 1 →
      er' (r, n + 1 - r) = canonicalEdgeEr Q z w (r, n + 1 - r) := by
    intro r
    induction r with
    | zero => intro _; simp [her0]
    | succ r ih =>
      intro hr1
      have hp_mem : (r, n - r) ∈ omegaEq n := mem_omegaEq_iff.mpr (by omega)
      have he1 := heq' (r, n - r) hp_mem
      have he2 := hstep_id (r, n - r) hp_mem
      rw [hm'_eq, show n - r + 1 = n + 1 - r by omega, ih (by omega)] at he1
      rw [show n - r + 1 = n + 1 - r by omega] at he2
      have hdiff : (er' (r + 1, n - r) - canonicalEdgeEr Q z w (r + 1, n - r)) *
          (c (r + 1, n - r) / c (r, n - r)) = 0 := by linarith
      have hratio_ne : c (r + 1, n - r) / c (r, n - r) ≠ 0 :=
        (div_pos (hc_pos _ (by omega)) (hc_pos _ (by omega))).ne'
      have hsub := (mul_eq_zero.mp hdiff).resolve_right hratio_ne
      rw [show n + 1 - (r + 1) = n - r by omega]
      linarith
  rintro ⟨r, s⟩ hp
  have hrs : r + s = n + 1 := mem_omegaEq_iff.mp hp
  have hs_eq : s = n + 1 - r := by omega
  subst hs_eq
  exact hind r (by omega)

/-- Auxiliary step-count recursion for $1 / f_{r,s}$ starting from $d_{r,s}$ on level $N$. -/
@[expose]
def frsInvAux (erF esF d : ℕ × ℕ → ℝ) : ℕ → ℕ × ℕ → ℝ
  | 0, p => d p
  | k + 1, p =>
      erF (p.1 + 1, p.2) * frsInvAux erF esF d k (p.1 + 1, p.2) +
        esF (p.1, p.2 + 1) * frsInvAux erF esF d k (p.1, p.2 + 1)

/-- Reciprocal volume weight $1 / f_{r,s}$ defined inductively downward from level $N$. -/
@[expose]
def frsInv {N : ℕ} (e : TreeEdge N → ℝ) (d : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  frsInvAux (er e) (es e) d (N - (p.1 + p.2)) p

lemma frsInv_def {N : ℕ} (e : TreeEdge N → ℝ) (d : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    frsInv e d p = frsInvAux (er e) (es e) d (N - (p.1 + p.2)) p := rfl

lemma frsInv_of_sum_eq {N : ℕ} (e : TreeEdge N → ℝ) (d : ℕ × ℕ → ℝ) {p : ℕ × ℕ}
    (hN : p.1 + p.2 = N) : frsInv e d p = d p := by
  rw [frsInv_def e d p, hN, Nat.sub_self, frsInvAux]

lemma frsInv_of_sum_lt {N : ℕ} (e : TreeEdge N → ℝ) (d : ℕ × ℕ → ℝ) {p : ℕ × ℕ}
    (hlt : p.1 + p.2 < N) :
    frsInv e d p =
      er e (p.1 + 1, p.2) * frsInv e d (p.1 + 1, p.2) +
        es e (p.1, p.2 + 1) * frsInv e d (p.1, p.2 + 1) := by
  rw [frsInv_def e d p, show N - (p.1 + p.2) = (N - (p.1 + p.2 + 1)) + 1 by omega, frsInvAux,
    frsInv_def, frsInv_def, show (p.1 + 1) + p.2 = p.1 + p.2 + 1 by omega,
    show p.1 + (p.2 + 1) = p.1 + p.2 + 1 by omega]

/-- Inductive volume weight $f_{r,s} = (1 / f_{r,s})^{-1}$ solving the backward convex-combination
recursion from terminal boundary values $1 / f_{r,s} = d_{r,s}$ on $r + s = N$. -/
@[expose]
noncomputable def frsWeight {N : ℕ} (e : TreeEdge N → ℝ) (d : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  (frsInv e d p)⁻¹

lemma frsWeight_def {N : ℕ} (e : TreeEdge N → ℝ) (d : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    frsWeight e d p = (frsInv e d p)⁻¹ := rfl

lemma frsInv_pos {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f)
    {d : ℕ × ℕ → ℝ} (hd : ∀ p ∈ omegaLe N, 0 < d p) :
    ∀ p ∈ omegaLe N, 0 < frsInv e d p := by
  suffices ∀ k : ℕ, ∀ p ∈ omegaLe N, N - (p.1 + p.2) = k → 0 < frsInv e d p by
    exact fun p hp ↦ this (N - (p.1 + p.2)) p hp rfl
  intro k
  induction k with
  | zero =>
    intro p hp hk
    have hN : p.1 + p.2 = N := by have := (mem_omegaLe_iff.mp hp).2; omega
    rw [frsInv_of_sum_eq e d hN]
    exact hd p hp
  | succ k ih =>
    intro p hp hk
    have hp_ge1 := (mem_omegaLe_iff.mp hp).1
    have hlt : p.1 + p.2 < N := by omega
    have hp1 : (p.1 + 1, p.2) ∈ omegaLe N := mem_omegaLe_iff.mpr ⟨by omega, by omega⟩
    have hp2 : (p.1, p.2 + 1) ∈ omegaLe N := mem_omegaLe_iff.mpr ⟨by omega, by omega⟩
    have her_pos : 0 < er e (p.1 + 1, p.2) := by
      rw [er_def]; simp [hp1, show 2 ≤ p.1 + 1 + p.2 by omega, he]
    have hes_pos : 0 < es e (p.1, p.2 + 1) := by
      rw [es_def]; simp [hp2, show 2 ≤ p.1 + (p.2 + 1) by omega, he]
    rw [frsInv_of_sum_lt e d hlt]
    exact add_pos (mul_pos her_pos (ih _ hp1 (by omega))) (mul_pos hes_pos (ih _ hp2 (by omega)))

lemma frsWeight_pos {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f)
    {d : ℕ × ℕ → ℝ} (hd : ∀ p ∈ omegaLe N, 0 < d p) {p : ℕ × ℕ} (hp : p ∈ omegaLe N) :
    0 < frsWeight e d p :=
  inv_pos.mpr (frsInv_pos he hd p hp)

/-- When $e_{r,s} + \dot{e}_{r,s} = 1$ on $2 \le r + s \le N$, `frsWeight e d` solves the discrete
divergence equation of `treeEstimates` on $1 < r + s < N$. -/
theorem frsWeight_div_eq_zero {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f)
    (hsum : ∀ p ∈ omegaLe N, 2 ≤ p.1 + p.2 → er e p + es e p = 1)
    {d : ℕ × ℕ → ℝ} {p : ℕ × ℕ} (hp : p ∈ omegaLe N) (h2 : 1 < p.1 + p.2)
    (hlt : p.1 + p.2 < N) :
    delr (fun q ↦ eer e (q.1 + 1, q.2) / frsWeight e d (q.1 + 1, q.2)) p +
      dels (fun q ↦ ees e (q.1, q.2 + 1) / frsWeight e d (q.1, q.2 + 1)) p = 0 := by
  rw [div_eer_ees_eq_zero_iff he hp h2]
  have hp1 : (p.1 + 1, p.2) ∈ omegaLe N := mem_omegaLe_iff.mpr ⟨by omega, by omega⟩
  have hp2 : (p.1, p.2 + 1) ∈ omegaLe N := mem_omegaLe_iff.mpr ⟨by omega, by omega⟩
  have hs1 := hsum _ hp1 (by omega)
  have hs2 := hsum _ hp2 (by omega)
  have heer1 : eer e (p.1 + 1, p.2) = er e (p.1 + 1, p.2) := by simp [eer_def, hs1]
  have hees2 : ees e (p.1, p.2 + 1) = es e (p.1, p.2 + 1) := by simp [ees_def, hs2]
  simp only [frsWeight_def, div_inv_eq_mul, one_mul, heer1, hees2]
  exact frsInv_of_sum_lt e d hlt

private lemma pathVertexSum_level_fn {N : ℕ} (T : SpanningTree N) (F : ℕ → ℝ)
    {p : ℕ × ℕ} (hp : p ∈ omegaLe N) :
    pathVertexSum (fun q ↦ F (q.1 + q.2)) p T = ∑ m ∈ Finset.Icc 2 (p.1 + p.2), F m := by
  suffices ∀ k : ℕ, ∀ q : ℕ × ℕ, q.1 + q.2 = k → q ∈ omegaLe N →
      pathVertexSum (fun u ↦ F (u.1 + u.2)) q T = ∑ m ∈ Finset.Icc 2 (q.1 + q.2), F m by
    exact this (p.1 + p.2) p rfl hp
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro q hqk hq
    by_cases hq2 : 2 ≤ q.1 + q.2
    · let eq := T.inEdge hq hq2
      have hs : eq.1.1 + eq.1.2 + 1 = q.1 + q.2 := by
        have := eq.snd_sum; rw [T.inEdge_snd hq hq2] at this; omega
      have hu : Finset.Icc 2 (q.1 + q.2) = insert (q.1 + q.2) (Finset.Icc 2 (eq.1.1 + eq.1.2)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [pathVertexSum_def, treePath_of_two_le T hq hq2,
        Finset.sum_insert (inEdge_notMem_treePath_fst T hq hq2), T.inEdge_snd hq hq2]
      change F (q.1 + q.2) + pathVertexSum (fun u ↦ F (u.1 + u.2)) eq.1 T =
        ∑ m ∈ Finset.Icc 2 (q.1 + q.2), F m
      rw [ih (eq.1.1 + eq.1.2) (by omega) eq.1 rfl eq.fst_mem, hu,
        Finset.sum_insert (by simp; omega)]
    · have hIcc : Finset.Icc 2 (q.1 + q.2) = ∅ := by simp; omega
      rw [pathVertexSum_def, treePath_of_not_two_le T (fun h ↦ hq2 h.2), hIcc]; simp

/-- Default low-level horizontal edge weight $e^{\mathrm{low}}_{0,s} = 0$,
$e^{\mathrm{low}}_{r,0} = 1$, and $e^{\mathrm{low}}_{r,s} = 1 / 2$ for $r, s \ge 1$. -/
@[expose]
noncomputable def defaultLowEr (p : ℕ × ℕ) : ℝ :=
  if p.1 = 0 then 0 else if p.2 = 0 then 1 else 1 / 2

lemma defaultLowEr_def (p : ℕ × ℕ) :
    defaultLowEr p = if p.1 = 0 then 0 else if p.2 = 0 then 1 else 1 / 2 := rfl

lemma defaultLowEr_bdry (m : ℕ) (hm2 : 2 ≤ m) :
    defaultLowEr (0, m) = 0 ∧ defaultLowEr (m, 0) = 1 := by
  have hm0 : m ≠ 0 := by omega
  simp [defaultLowEr, hm0]

lemma defaultLowEr_interior {p : ℕ × ℕ} (hr : 1 ≤ p.1) (hs : 1 ≤ p.2) :
    0 < defaultLowEr p ∧ defaultLowEr p < 1 := by
  have hr0 : p.1 ≠ 0 := by omega
  have hs0 : p.2 ≠ 0 := by omega
  simp only [defaultLowEr, hr0, hs0, ↓reduceIte]; norm_num

/-- Patched edge weighting on $G_N$ equal to `erLow` / $1 - \text{erLow}$ for $r + s \le L$ and to
`canonicalEdgeEr Q z w` / $1 - \text{canonicalEdgeEr } Q\,z\,w$ for $r + s > L$. -/
@[expose]
noncomputable def concavityTreeEdgeWeight (Q : ℕ × ℕ → ℝ) (L : ℕ) (erLow : ℕ × ℕ → ℝ)
    (z w : ℝ) (N : ℕ) (ed : TreeEdge N) : ℝ :=
  let erVal := if ed.2.1 + ed.2.2 ≤ L then erLow ed.2 else canonicalEdgeEr Q z w ed.2
  if ed.2 = (ed.1.1 + 1, ed.1.2) then erVal else 1 - erVal

lemma concavityTreeEdgeWeight_def (Q : ℕ × ℕ → ℝ) (L : ℕ) (erLow : ℕ × ℕ → ℝ)
    (z w : ℝ) (N : ℕ) (ed : TreeEdge N) :
    concavityTreeEdgeWeight Q L erLow z w N ed =
      let erVal := if ed.2.1 + ed.2.2 ≤ L then erLow ed.2 else canonicalEdgeEr Q z w ed.2
      if ed.2 = (ed.1.1 + 1, ed.1.2) then erVal else 1 - erVal := rfl

/-- Explicit constant $C(Q, L, e^{\mathrm{low}}) > 0$ in `MNEstimates`, depending on $Q$ and
$e^{\mathrm{low}}$ strictly on cluster sizes $r + s \le L$. -/
@[expose]
noncomputable def mnEstimatesConst (Q : ℕ × ℕ → ℝ) (L : ℕ) (erLow : ℕ × ℕ → ℝ) : ℝ :=
  let aLow : (ℕ × ℕ) → ℝ := fun p ↦ erLow (p.1 + 1, p.2) * (Q (p.1 + 1, p.2) / Q p)
  let bLow : (ℕ × ℕ) → ℝ := fun p ↦ (1 - erLow (p.1, p.2 + 1)) * (Q (p.1, p.2 + 1) / Q p)
  let qR : (ℕ × ℕ) → ℝ := fun p ↦ Q (p.1 + 1, p.2) / Q p
  let qS : (ℕ × ℕ) → ℝ := fun p ↦ Q (p.1, p.2 + 1) / Q p
  let Medge : ℕ → ℝ := fun n ↦ (omegaEq (n - 1)).sup' (omegaEq_nonempty _)
    (fun p ↦ max (aLow p) (bLow p))
  let muedge : ℕ → ℝ := fun n ↦ (omegaEq (n - 1)).inf' (omegaEq_nonempty _)
    (fun p ↦ min (aLow p) (bLow p))
  let MQ : ℕ → ℝ := fun n ↦ (omegaEq (n - 1)).sup' (omegaEq_nonempty _) (fun p ↦ max (qR p) (qS p))
  let muQ : ℕ → ℝ := fun n ↦ (omegaEq (n - 1)).inf' (omegaEq_nonempty _) (fun p ↦ min (qR p) (qS p))
  (∏ n ∈ Finset.Icc 2 L, max 1 (max (2 * Medge n / muQ n) (MQ n / muedge n))) ^ 2

lemma mnEstimatesConst_def (Q : ℕ × ℕ → ℝ) (L : ℕ) (erLow : ℕ × ℕ → ℝ) :
    mnEstimatesConst Q L erLow =
      let aLow : (ℕ × ℕ) → ℝ := fun p ↦ erLow (p.1 + 1, p.2) * (Q (p.1 + 1, p.2) / Q p)
      let bLow : (ℕ × ℕ) → ℝ := fun p ↦ (1 - erLow (p.1, p.2 + 1)) * (Q (p.1, p.2 + 1) / Q p)
      let qR : (ℕ × ℕ) → ℝ := fun p ↦ Q (p.1 + 1, p.2) / Q p
      let qS : (ℕ × ℕ) → ℝ := fun p ↦ Q (p.1, p.2 + 1) / Q p
      let Medge : ℕ → ℝ := fun n ↦ (omegaEq (n - 1)).sup' (omegaEq_nonempty _)
        (fun p ↦ max (aLow p) (bLow p))
      let muedge : ℕ → ℝ := fun n ↦ (omegaEq (n - 1)).inf' (omegaEq_nonempty _)
        (fun p ↦ min (aLow p) (bLow p))
      let MQ : ℕ → ℝ := fun n ↦ (omegaEq (n - 1)).sup' (omegaEq_nonempty _)
        (fun p ↦ max (qR p) (qS p))
      let muQ : ℕ → ℝ := fun n ↦ (omegaEq (n - 1)).inf' (omegaEq_nonempty _)
        (fun p ↦ min (qR p) (qS p))
      (∏ n ∈ Finset.Icc 2 L, max 1 (max (2 * Medge n / muQ n) (MQ n / muedge n))) ^ 2 := rfl

/-- `mnEstimatesConst Q L erLow` depends on `Q` only through `omegaLe L`. -/
theorem mnEstimatesConst_congr {Q₁ Q₂ : ℕ × ℕ → ℝ} {L : ℕ} (erLow : ℕ × ℕ → ℝ)
    (hEq : ∀ p ∈ omegaLe L, Q₁ p = Q₂ p) :
    mnEstimatesConst Q₁ L erLow = mnEstimatesConst Q₂ L erLow := by
  simp only [mnEstimatesConst_def]
  congr 1
  refine Finset.prod_congr rfl fun n hn ↦ ?_
  have hn_b := Finset.mem_Icc.mp hn
  have hmem : ∀ p ∈ omegaEq (n - 1),
      p ∈ omegaLe L ∧ (p.1 + 1, p.2) ∈ omegaLe L ∧ (p.1, p.2 + 1) ∈ omegaLe L := by
    intro p hp
    have hp_s := mem_omegaEq_iff.mp hp
    exact ⟨mem_omegaLe_iff.mpr ⟨by omega, by omega⟩,
      mem_omegaLe_iff.mpr ⟨by omega, by omega⟩,
      mem_omegaLe_iff.mpr ⟨by omega, by omega⟩⟩
  have h1 : (omegaEq (n - 1)).sup' (omegaEq_nonempty _)
      (fun p ↦ max (erLow (p.1 + 1, p.2) * (Q₁ (p.1 + 1, p.2) / Q₁ p))
        ((1 - erLow (p.1, p.2 + 1)) * (Q₁ (p.1, p.2 + 1) / Q₁ p))) =
    (omegaEq (n - 1)).sup' (omegaEq_nonempty _)
      (fun p ↦ max (erLow (p.1 + 1, p.2) * (Q₂ (p.1 + 1, p.2) / Q₂ p))
        ((1 - erLow (p.1, p.2 + 1)) * (Q₂ (p.1, p.2 + 1) / Q₂ p))) :=
    Finset.sup'_congr (omegaEq_nonempty _) rfl fun p hp ↦ by
      obtain ⟨h0, hR, hS⟩ := hmem p hp; rw [hEq _ h0, hEq _ hR, hEq _ hS]
  have h2 : (omegaEq (n - 1)).inf' (omegaEq_nonempty _)
      (fun p ↦ min (erLow (p.1 + 1, p.2) * (Q₁ (p.1 + 1, p.2) / Q₁ p))
        ((1 - erLow (p.1, p.2 + 1)) * (Q₁ (p.1, p.2 + 1) / Q₁ p))) =
    (omegaEq (n - 1)).inf' (omegaEq_nonempty _)
      (fun p ↦ min (erLow (p.1 + 1, p.2) * (Q₂ (p.1 + 1, p.2) / Q₂ p))
        ((1 - erLow (p.1, p.2 + 1)) * (Q₂ (p.1, p.2 + 1) / Q₂ p))) :=
    Finset.inf'_congr (omegaEq_nonempty _) rfl fun p hp ↦ by
      obtain ⟨h0, hR, hS⟩ := hmem p hp; rw [hEq _ h0, hEq _ hR, hEq _ hS]
  have h3 : (omegaEq (n - 1)).sup' (omegaEq_nonempty _)
      (fun p ↦ max (Q₁ (p.1 + 1, p.2) / Q₁ p) (Q₁ (p.1, p.2 + 1) / Q₁ p)) =
    (omegaEq (n - 1)).sup' (omegaEq_nonempty _)
      (fun p ↦ max (Q₂ (p.1 + 1, p.2) / Q₂ p) (Q₂ (p.1, p.2 + 1) / Q₂ p)) :=
    Finset.sup'_congr (omegaEq_nonempty _) rfl fun p hp ↦ by
      obtain ⟨h0, hR, hS⟩ := hmem p hp; rw [hEq _ h0, hEq _ hR, hEq _ hS]
  have h4 : (omegaEq (n - 1)).inf' (omegaEq_nonempty _)
      (fun p ↦ min (Q₁ (p.1 + 1, p.2) / Q₁ p) (Q₁ (p.1, p.2 + 1) / Q₁ p)) =
    (omegaEq (n - 1)).inf' (omegaEq_nonempty _)
      (fun p ↦ min (Q₂ (p.1 + 1, p.2) / Q₂ p) (Q₂ (p.1, p.2 + 1) / Q₂ p)) :=
    Finset.inf'_congr (omegaEq_nonempty _) rfl fun p hp ↦ by
      obtain ⟨h0, hR, hS⟩ := hmem p hp; rw [hEq _ h0, hEq _ hR, hEq _ hS]
  rw [h1, h2, h3, h4]

/-- Explicit-constant form of `MNEstimates` with constant `mnEstimatesConst Q L erLow`. -/
theorem MNEstimates_with_const {Q : ℕ × ℕ → ℝ} {L : ℕ} {erLow : ℕ × ℕ → ℝ}
    (hL : 1 ≤ L) (hQ : ∀ p ∈ Omega, 0 < Q p)
    (hConc : ∀ n ≥ L, IsLogConcaveLevel Q n)
    (herLow_bdry : ∀ m, 2 ≤ m → m ≤ L → erLow (0, m) = 0 ∧ erLow (m, 0) = 1)
    (herLow_int : ∀ p, 1 ≤ p.1 → 1 ≤ p.2 → p.1 + p.2 ≤ L → 0 < erLow p ∧ erLow p < 1) :
    0 < mnEstimatesConst Q L erLow ∧ ∀ (N : ℕ) {z w : ℝ}, 0 < z → 0 < w →
      let e := concavityTreeEdgeWeight Q L erLow z w N
      let d := equil Q z w
      let f := frsWeight e d
      (∀ ed : TreeEdge N, 0 < e ed) ∧
      (∀ p ∈ omegaLe N, 2 ≤ p.1 + p.2 → er e p + es e p = 1) ∧
      (∀ p ∈ omegaLe N,
        treeExpect e (subtreeVertexSum d p) ≤
          mnEstimatesConst Q L erLow * d p * ∑ m ∈ Finset.Icc (p.1 + p.2) N,
            ∏ n ∈ Finset.Icc (p.1 + p.2 + 1) m, levelSumRatio Q z w n) ∧
      (∀ p ∈ omegaLe N,
        f p * d p * treeExpect e (pathVertexSum (fun q ↦ 1 / (f q * d q)) p) ≤
          mnEstimatesConst Q L erLow * ∑ m ∈ Finset.Icc 2 (p.1 + p.2),
            ∏ n ∈ Finset.Icc (m + 1) (p.1 + p.2), levelSumRatio Q z w n) := by
  have hQ_pos' : ∀ p : ℕ × ℕ, 1 ≤ p.1 + p.2 → 0 < Q p :=
    fun p hp ↦ hQ p (mem_Omega_iff.mpr hp)
  have hne_om : ∀ m : ℕ, (omegaEq m).Nonempty := omegaEq_nonempty
  let aLow : (ℕ × ℕ) → ℝ := fun p ↦ erLow (p.1 + 1, p.2) * (Q (p.1 + 1, p.2) / Q p)
  let bLow : (ℕ × ℕ) → ℝ := fun p ↦ (1 - erLow (p.1, p.2 + 1)) * (Q (p.1, p.2 + 1) / Q p)
  let qR : (ℕ × ℕ) → ℝ := fun p ↦ Q (p.1 + 1, p.2) / Q p
  let qS : (ℕ × ℕ) → ℝ := fun p ↦ Q (p.1, p.2 + 1) / Q p
  let Medge : ℕ → ℝ := fun n ↦ (omegaEq (n - 1)).sup' (hne_om _) (fun p ↦ max (aLow p) (bLow p))
  let muedge : ℕ → ℝ := fun n ↦ (omegaEq (n - 1)).inf' (hne_om _) (fun p ↦ min (aLow p) (bLow p))
  let MQ : ℕ → ℝ := fun n ↦ (omegaEq (n - 1)).sup' (hne_om _) (fun p ↦ max (qR p) (qS p))
  let muQ : ℕ → ℝ := fun n ↦ (omegaEq (n - 1)).inf' (hne_om _) (fun p ↦ min (qR p) (qS p))
  let γ : ℕ → ℝ := fun n ↦ max 1 (max (2 * Medge n / muQ n) (MQ n / muedge n))
  let C₀ : ℝ := ∏ n ∈ Finset.Icc 2 L, γ n
  have hprod_ge1 : ∀ (S : Finset ℕ) (g : ℕ → ℝ), (∀ n ∈ S, 1 ≤ g n) → 1 ≤ ∏ n ∈ S, g n := by
    intro S g hg
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      rw [Finset.prod_cons]
      have ha : 1 ≤ g a := hg a (Finset.mem_cons_self a s)
      have hs : 1 ≤ ∏ n ∈ s, g n := ih fun n hn ↦ hg n (Finset.mem_cons_of_mem hn)
      nlinarith
  have hprod_sub_le : ∀ (S₁ S₂ : Finset ℕ) (g : ℕ → ℝ), S₁ ⊆ S₂ →
      (∀ n ∈ S₂, 1 ≤ g n) → ∏ n ∈ S₁, g n ≤ ∏ n ∈ S₂, g n := by
    intro S₁ S₂ g hsub hg
    classical
    have hunion : S₂ = S₁ ∪ (S₂ \ S₁) := (Finset.union_sdiff_of_subset hsub).symm
    rw [hunion, Finset.prod_union Finset.disjoint_sdiff]
    have h1 : 1 ≤ ∏ n ∈ S₂ \ S₁, g n :=
      hprod_ge1 _ _ fun n hn ↦ hg n (Finset.sdiff_subset hn)
    have h0 : 0 ≤ ∏ n ∈ S₁, g n :=
      Finset.prod_nonneg fun n hn ↦ zero_le_one.trans (hg n (hsub hn))
    nlinarith
  have hγ_ge1 : ∀ n, 1 ≤ γ n := fun n ↦ le_max_left _ _
  have hC₀_ge1 : 1 ≤ C₀ := hprod_ge1 _ _ fun n _ ↦ hγ_ge1 n
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀_ge1
  have haLow_pos : ∀ {n : ℕ}, 2 ≤ n → n ≤ L → ∀ p ∈ omegaEq (n - 1), 0 < aLow p := by
    intro n hn2 hnL p hp
    have hrs : p.1 + p.2 = n - 1 := mem_omegaEq_iff.mp hp
    have hQr : 0 < Q (p.1 + 1, p.2) / Q p :=
      div_pos (hQ_pos' _ (by omega)) (hQ_pos' _ (by omega))
    have her_p : 0 < erLow (p.1 + 1, p.2) := by
      by_cases hs0 : p.2 = 0
      · have heq : (p.1 + 1, p.2) = (n, 0) := Prod.ext (by omega) hs0
        rw [heq, (herLow_bdry n hn2 hnL).2]; exact zero_lt_one
      · exact (herLow_int (p.1 + 1, p.2) (by omega) (by omega) (by omega)).1
    exact mul_pos her_p hQr
  have hbLow_pos : ∀ {n : ℕ}, 2 ≤ n → n ≤ L → ∀ p ∈ omegaEq (n - 1), 0 < bLow p := by
    intro n hn2 hnL p hp
    have hrs : p.1 + p.2 = n - 1 := mem_omegaEq_iff.mp hp
    have hQs : 0 < Q (p.1, p.2 + 1) / Q p :=
      div_pos (hQ_pos' _ (by omega)) (hQ_pos' _ (by omega))
    have hes_p : 0 < 1 - erLow (p.1, p.2 + 1) := by
      by_cases hr0 : p.1 = 0
      · have heq : (p.1, p.2 + 1) = (0, n) := Prod.ext hr0 (by omega)
        rw [heq, (herLow_bdry n hn2 hnL).1]; norm_num
      · linarith [(herLow_int (p.1, p.2 + 1) (by omega) (by omega) (by omega)).2]
    exact mul_pos hes_p hQs
  have hmuedge_pos : ∀ {n : ℕ}, 2 ≤ n → n ≤ L → 0 < muedge n := fun {n} hn2 hnL ↦ by
    rw [Finset.lt_inf'_iff]
    exact fun p hp ↦ lt_min (haLow_pos hn2 hnL p hp) (hbLow_pos hn2 hnL p hp)
  have hmuQ_pos : ∀ {n : ℕ}, 2 ≤ n → 0 < muQ n := fun {n} hn2 ↦ by
    rw [Finset.lt_inf'_iff]
    intro p hp
    have hrs : p.1 + p.2 = n - 1 := mem_omegaEq_iff.mp hp
    exact lt_min (div_pos (hQ_pos' _ (by omega)) (hQ_pos' _ (by omega)))
      (div_pos (hQ_pos' _ (by omega)) (hQ_pos' _ (by omega)))
  change 0 < C₀ ^ 2 ∧ _
  refine ⟨sq_pos_of_pos hC₀_pos, ?_⟩
  intro N z w hz hw
  let e := concavityTreeEdgeWeight Q L erLow z w N
  let d := equil Q z w
  let f := frsWeight e d
  have hd_pos : ∀ p : ℕ × ℕ, 1 ≤ p.1 + p.2 → 0 < d p :=
    fun p hp ↦ equil_pos hQ hz hw (mem_Omega_iff.mpr hp)
  have hd_pos_om : ∀ p ∈ omegaLe N, 0 < d p :=
    fun p hp ↦ hd_pos p (mem_omegaLe_iff.mp hp).1
  have hm_pos : ∀ n ≥ 2, 0 < levelSumRatio Q z w n := fun n hn2 ↦ by
    rw [levelSumRatio_def]
    exact div_pos
      (Finset.sum_pos (fun p hp ↦ hd_pos p (by have := mem_omegaEq_iff.mp hp; omega)) (hne_om n))
      (Finset.sum_pos (fun p hp ↦ hd_pos p (by have := mem_omegaEq_iff.mp hp; omega))
        (hne_om (n - 1)))
  have he_pos : ∀ ed : TreeEdge N, 0 < e ed := by
    intro ed
    have hsnd_sum := ed.snd_sum
    have hfst_ge1 := (mem_omegaLe_iff.mp ed.fst_mem).1
    have h2 : 2 ≤ ed.2.1 + ed.2.2 := ed.two_le_snd_sum
    dsimp only [e]
    rw [concavityTreeEdgeWeight_def]
    dsimp only
    rcases ed.snd_eq with hsnd | hsnd
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsnd h]
      by_cases hleL : ed.2.1 + ed.2.2 ≤ L
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hleL h]
        by_cases hs0 : ed.1.2 = 0
        · have heq : ed.2 = (ed.2.1 + ed.2.2, 0) := by simp [hsnd, hs0]
          rw [heq, (herLow_bdry _ h2 hleL).2]; exact zero_lt_one
        · exact (herLow_int ed.2 (by simp [hsnd]) (by simp [hsnd]; omega) hleL).1
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hleL, hsnd]
        have hnL : L ≤ ed.1.1 + ed.1.2 := by omega
        exact ((existsUnique_edge_weights_of_isLogConcaveLevel hQ hz hw
          (hL.trans hnL) (hConc _ hnL)).1.2.2 ed.1 (mem_omegaEq_iff.mpr rfl)).1
    · have hne_h : ed.2 ≠ (ed.1.1 + 1, ed.1.2) := by simp [hsnd, Prod.ext_iff]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_h]
      by_cases hleL : ed.2.1 + ed.2.2 ≤ L
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hleL h]
        by_cases hr0 : ed.1.1 = 0
        · have heq : ed.2 = (0, ed.2.1 + ed.2.2) := by simp [hsnd, hr0]
          rw [heq, (herLow_bdry _ h2 hleL).1]; norm_num
        · linarith [(herLow_int ed.2 (by simp [hsnd]; omega) (by simp [hsnd]) hleL).2]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hleL, hsnd]
        have hnL : L ≤ ed.1.1 + ed.1.2 := by omega
        exact ((existsUnique_edge_weights_of_isLogConcaveLevel hQ hz hw
          (hL.trans hnL) (hConc _ hnL)).1.2.2 ed.1 (mem_omegaEq_iff.mpr rfl)).2.1
  have her_val : ∀ p ∈ omegaLe N, 2 ≤ p.1 + p.2 →
      er e p = (if p.1 + p.2 ≤ L then erLow p else canonicalEdgeEr Q z w p) ∧
        es e p = 1 - (if p.1 + p.2 ≤ L then erLow p else canonicalEdgeEr Q z w p) := by
    intro p hp h2
    let erV := if p.1 + p.2 ≤ L then erLow p else canonicalEdgeEr Q z w p
    constructor
    · by_cases hr : 1 ≤ p.1
      · have hfh : e (inHorizEdge p hp h2 hr) = erV := by
          dsimp only [e]; rw [concavityTreeEdgeWeight_def]
          dsimp only
          have hfst : (inHorizEdge p hp h2 hr).2 =
              ((inHorizEdge p hp h2 hr).1.1 + 1, (inHorizEdge p hp h2 hr).1.2) :=
            Prod.ext (by simp [inHorizEdge_def]; omega) rfl
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hfst h]
          rfl
        simp only [er_def, hp, h2, hr, ↓reduceDIte, hfh, erV]
      · have hp0 : p.1 = 0 := by omega
        have hp_eq : p = (0, p.1 + p.2) := Prod.ext hp0 (by omega)
        rw [hp_eq, er_zero_fst]
        dsimp [erV]; rw [hp_eq]; simp only [Nat.zero_add]
        split_ifs with hleL
        · exact ((herLow_bdry _ h2 hleL).1).symm
        · simp
    · by_cases hs : 1 ≤ p.2
      · have hfv : e (inVertEdge p hp h2 hs) = 1 - erV := by
          dsimp only [e]; rw [concavityTreeEdgeWeight_def]
          dsimp only
          have hne_h : (inVertEdge p hp h2 hs).2 ≠
              ((inVertEdge p hp h2 hs).1.1 + 1, (inVertEdge p hp h2 hs).1.2) := by
            intro h; have := congrArg Prod.fst h; simp [inVertEdge_def] at this
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_h]
          rfl
        simp only [es_def, hp, h2, hs, ↓reduceDIte, hfv, erV]
      · have hp0 : p.2 = 0 := by omega
        have hp_eq : p = (p.1 + p.2, 0) := Prod.ext (by omega) hp0
        rw [hp_eq, es_zero_snd]
        dsimp [erV]; rw [hp_eq]; simp only [Nat.add_zero]
        split_ifs with hleL
        · rw [(herLow_bdry _ h2 hleL).2, sub_self]
        · rw [canonicalEdgeEr_zero_snd hQ hz hw h2, sub_self]
  have her_sum : ∀ p ∈ omegaLe N, 2 ≤ p.1 + p.2 → er e p + es e p = 1 := by
    intro p hp h2
    obtain ⟨h1, h2'⟩ := her_val p hp h2
    rw [h1, h2']; ring
  let uStep : ℕ → ℝ := fun n ↦ (if n ≤ L then γ n else 1) * levelSumRatio Q z w n
  let lStep : ℕ → ℝ := fun n ↦ (if n ≤ L then (γ n)⁻¹ else 1) * levelSumRatio Q z w n
  have hstep_bounds : ∀ {n : ℕ}, 2 ≤ n → n ≤ N → ∀ p ∈ omegaEq (n - 1),
      lStep n ≤ er e (p.1 + 1, p.2) * (d (p.1 + 1, p.2) / d p) +
          es e (p.1, p.2 + 1) * (d (p.1, p.2 + 1) / d p) ∧
        er e (p.1 + 1, p.2) * (d (p.1 + 1, p.2) / d p) +
          es e (p.1, p.2 + 1) * (d (p.1, p.2 + 1) / d p) ≤ uStep n := by
    intro n hn2 hnN p hp
    have hrs : p.1 + p.2 = n - 1 := mem_omegaEq_iff.mp hp
    have hp1_om : (p.1 + 1, p.2) ∈ omegaLe N := mem_omegaLe_iff.mpr ⟨by omega, by omega⟩
    have hp2_om : (p.1, p.2 + 1) ∈ omegaLe N := mem_omegaLe_iff.mpr ⟨by omega, by omega⟩
    have her_p1 := (her_val _ hp1_om (by omega)).1
    have hes_p2 := (her_val _ hp2_om (by omega)).2
    rw [show (p.1 + 1) + p.2 = n by omega] at her_p1
    rw [show p.1 + (p.2 + 1) = n by omega] at hes_p2
    by_cases hnL : n ≤ L
    · simp only [uStep, lStep, hnL, ↓reduceIte] at her_p1 hes_p2 ⊢
      have hd_r : d (p.1 + 1, p.2) / d p = z * qR p := by
        simp only [d, qR, equil_apply, pow_succ]
        have hz_ne : z ^ p.1 * w ^ p.2 ≠ 0 := by positivity
        have hQ_ne : Q p ≠ 0 := (hQ_pos' p (by omega)).ne'
        field_simp [hz_ne, hQ_ne]
      have hd_s : d (p.1, p.2 + 1) / d p = w * qS p := by
        simp only [d, qS, equil_apply, pow_succ]
        have hz_ne : z ^ p.1 * w ^ p.2 ≠ 0 := by positivity
        have hQ_ne : Q p ≠ 0 := (hQ_pos' p (by omega)).ne'
        field_simp [hz_ne, hQ_ne]
      rw [her_p1, hes_p2, hd_r, hd_s]
      have hval_eq : erLow (p.1 + 1, p.2) * (z * qR p) +
          (1 - erLow (p.1, p.2 + 1)) * (w * qS p) = z * aLow p + w * bLow p := by
        dsimp [aLow, bLow]; ring
      rw [hval_eq]
      have hval_hi : z * aLow p + w * bLow p ≤ (z + w) * Medge n := by
        have hle : max (aLow p) (bLow p) ≤ Medge n :=
          Finset.le_sup' (f := fun u ↦ max (aLow u) (bLow u)) hp
        have ha : aLow p ≤ Medge n := (le_max_left _ _).trans hle
        have hb : bLow p ≤ Medge n := (le_max_right _ _).trans hle
        nlinarith
      have hval_lo : (z + w) * muedge n ≤ z * aLow p + w * bLow p := by
        have hge : muedge n ≤ min (aLow p) (bLow p) :=
          Finset.inf'_le (f := fun u ↦ min (aLow u) (bLow u)) hp
        have ha : muedge n ≤ aLow p := hge.trans (min_le_left _ _)
        have hb : muedge n ≤ bLow p := hge.trans (min_le_right _ _)
        nlinarith
      have hSn1_pos : 0 < ∑ q ∈ omegaEq (n - 1), d q :=
        Finset.sum_pos (fun q hq ↦ hd_pos q (by have := mem_omegaEq_iff.mp hq; omega))
          (hne_om (n - 1))
      have hsum_step : ∑ q ∈ omegaEq (n - 1), (d (q.1 + 1, q.2) + d (q.1, q.2 + 1)) =
          (∑ k ∈ Finset.Icc 1 n, d (k, n - k)) + ∑ k ∈ Finset.Icc 0 (n - 1), d (k, n - k) := by
        rw [Finset.sum_add_distrib, sum_omegaEq_eq_Icc, sum_omegaEq_eq_Icc]
        congr 1
        · refine Finset.sum_bij (fun k _ ↦ k + 1)
            (fun k hk ↦ by
              have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun _ _ _ _ h ↦ by omega)
            (fun j hj ↦ ⟨j - 1, by
              have := Finset.mem_Icc.mp hj
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              by have := Finset.mem_Icc.mp hj; omega⟩)
            fun k hk ↦ by
              have := Finset.mem_Icc.mp hk
              rw [show n - 1 - k = n - (k + 1) by omega]
        · refine Finset.sum_congr rfl fun k hk ↦ by
            have := Finset.mem_Icc.mp hk
            rw [show n - 1 - k + 1 = n - k by omega]
      have hm_hi : levelSumRatio Q z w n ≤ (z + w) * MQ n := by
        rw [levelSumRatio_def, div_le_iff₀ hSn1_pos]
        have h1 : ∑ q ∈ omegaEq n, d q ≤
            ∑ q ∈ omegaEq (n - 1), (d (q.1 + 1, q.2) + d (q.1, q.2 + 1)) := by
          rw [hsum_step, sum_omegaEq_eq_Icc]
          have hu : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hu2 : Finset.Icc 0 (n - 1) = insert 0 (Finset.Icc 1 (n - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hu, Finset.sum_insert (by simp), hu2, Finset.sum_insert (by simp), Nat.sub_zero]
          have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 (n - 1), d (k, n - k) :=
            Finset.sum_nonneg fun k _ ↦ (hd_pos _ (by omega)).le
          linarith
        have h2 : ∑ q ∈ omegaEq (n - 1), (d (q.1 + 1, q.2) + d (q.1, q.2 + 1)) ≤
            (z + w) * MQ n * ∑ q ∈ omegaEq (n - 1), d q := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hqr_s : q.1 + q.2 = n - 1 := mem_omegaEq_iff.mp hq
          have hle : max (qR q) (qS q) ≤ MQ n :=
            Finset.le_sup' (f := fun u ↦ max (qR u) (qS u)) hq
          have hR_le : qR q ≤ MQ n := (le_max_left _ _).trans hle
          have hS_le : qS q ≤ MQ n := (le_max_right _ _).trans hle
          have hdq_pos := hd_pos q (by omega)
          have hdr : d (q.1 + 1, q.2) = z * qR q * d q := by
            simp only [d, qR, equil_apply, pow_succ]
            field_simp [(hQ_pos' q (by omega)).ne']
          have hds : d (q.1, q.2 + 1) = w * qS q * d q := by
            simp only [d, qS, equil_apply, pow_succ]
            field_simp [(hQ_pos' q (by omega)).ne']
          have hzr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_le hz.le) hdq_pos.le
          have hws := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_le hw.le) hdq_pos.le
          rw [hdr, hds]; linarith
        exact h1.trans h2
      have hm_lo : ((z + w) / 2) * muQ n ≤ levelSumRatio Q z w n := by
        rw [levelSumRatio_def, le_div_iff₀ hSn1_pos]
        have h1 : (z + w) * muQ n * ∑ q ∈ omegaEq (n - 1), d q ≤
            ∑ q ∈ omegaEq (n - 1), (d (q.1 + 1, q.2) + d (q.1, q.2 + 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hqr_s : q.1 + q.2 = n - 1 := mem_omegaEq_iff.mp hq
          have hge : muQ n ≤ min (qR q) (qS q) :=
            Finset.inf'_le (f := fun u ↦ min (qR u) (qS u)) hq
          have hR_ge : muQ n ≤ qR q := hge.trans (min_le_left _ _)
          have hS_ge : muQ n ≤ qS q := hge.trans (min_le_right _ _)
          have hdq_pos := hd_pos q (by omega)
          have hdr : d (q.1 + 1, q.2) = z * qR q * d q := by
            simp only [d, qR, equil_apply, pow_succ]
            field_simp [(hQ_pos' q (by omega)).ne']
          have hds : d (q.1, q.2 + 1) = w * qS q * d q := by
            simp only [d, qS, equil_apply, pow_succ]
            field_simp [(hQ_pos' q (by omega)).ne']
          have hzr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_ge hz.le) hdq_pos.le
          have hws := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_ge hw.le) hdq_pos.le
          rw [hdr, hds]; linarith
        have h2 : ∑ q ∈ omegaEq (n - 1), (d (q.1 + 1, q.2) + d (q.1, q.2 + 1)) ≤
            2 * ∑ q ∈ omegaEq n, d q := by
          rw [hsum_step, sum_omegaEq_eq_Icc]
          have hs1 : ∑ k ∈ Finset.Icc 1 n, d (k, n - k) ≤ ∑ k ∈ Finset.Icc 0 n, d (k, n - k) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun x hx ↦ by
                have := Finset.mem_Icc.mp hx; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              fun k _ _ ↦ (hd_pos _ (by omega)).le
          have hs2 :
              ∑ k ∈ Finset.Icc 0 (n - 1), d (k, n - k) ≤ ∑ k ∈ Finset.Icc 0 n, d (k, n - k) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun x hx ↦ by
                have := Finset.mem_Icc.mp hx; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              fun k _ _ ↦ (hd_pos _ (by omega)).le
          linarith
        linarith
      have hγ_pos : 0 < γ n := zero_lt_one.trans_le (hγ_ge1 n)
      have hmu_e_pos := hmuedge_pos hn2 hnL
      have hmu_q_pos := hmuQ_pos hn2
      constructor
      · have hγ_ge : MQ n / muedge n ≤ γ n := (le_max_right _ _).trans (le_max_right _ _)
        have hle1 : levelSumRatio Q z w n ≤ γ n * ((z + w) * muedge n) := by
          have hm1 : MQ n ≤ γ n * muedge n := (div_le_iff₀ hmu_e_pos).mp hγ_ge
          nlinarith
        exact ((inv_mul_le_iff₀ hγ_pos).mpr hle1).trans hval_lo
      · have hγ_ge : 2 * Medge n / muQ n ≤ γ n := (le_max_left _ _).trans (le_max_right _ _)
        have hm1 : 2 * Medge n ≤ γ n * muQ n := (div_le_iff₀ hmu_q_pos).mp hγ_ge
        have hle1 : (z + w) * Medge n ≤ γ n * (((z + w) / 2) * muQ n) := by nlinarith
        exact hval_hi.trans (hle1.trans (mul_le_mul_of_nonneg_left hm_lo hγ_pos.le))
    · simp only [uStep, lStep, hnL, ↓reduceIte, one_mul] at her_p1 hes_p2 ⊢
      have hn1_geL : L ≤ n - 1 := by omega
      have hid := ((existsUnique_edge_weights_of_isLogConcaveLevel hQ hz hw
        (hL.trans hn1_geL) (hConc (n - 1) hn1_geL)).1.2.2 p hp).2.2
      rw [show n - 1 + 1 = n by omega] at hid
      rw [her_p1, hes_p2]
      exact ⟨hid.ge, hid.le⟩
  have hprod_uStep_le : ∀ a b : ℕ, 2 ≤ a →
      ∏ n ∈ Finset.Icc a b, uStep n ≤ C₀ * ∏ n ∈ Finset.Icc a b, levelSumRatio Q z w n := by
    intro a b ha2
    rw [Finset.prod_mul_distrib]
    have hprod_nn : 0 ≤ ∏ n ∈ Finset.Icc a b, levelSumRatio Q z w n :=
      Finset.prod_nonneg fun n hn ↦ (hm_pos n ((Finset.mem_Icc.mp hn).1.trans' ha2)).le
    refine mul_le_mul_of_nonneg_right ?_ hprod_nn
    calc
      (∏ n ∈ Finset.Icc a b, if n ≤ L then γ n else 1)
          = ∏ n ∈ (Finset.Icc a b).filter (· ≤ L), γ n := (Finset.prod_filter _ _).symm
      _ ≤ ∏ n ∈ Finset.Icc 2 L, γ n :=
            hprod_sub_le _ _ _
              (fun n hn ↦ by
                rcases Finset.mem_filter.mp hn with ⟨hab, hle⟩
                exact Finset.mem_Icc.mpr ⟨ha2.trans (Finset.mem_Icc.mp hab).1, hle⟩)
              fun n _ ↦ hγ_ge1 n
  have hprod_lStep_ge : ∀ a b : ℕ, 2 ≤ a →
      C₀⁻¹ * ∏ n ∈ Finset.Icc a b, levelSumRatio Q z w n ≤ ∏ n ∈ Finset.Icc a b, lStep n := by
    intro a b ha2
    rw [Finset.prod_mul_distrib]
    have hprod_nn : 0 ≤ ∏ n ∈ Finset.Icc a b, levelSumRatio Q z w n :=
      Finset.prod_nonneg fun n hn ↦ (hm_pos n ((Finset.mem_Icc.mp hn).1.trans' ha2)).le
    refine mul_le_mul_of_nonneg_right ?_ hprod_nn
    have hinv_le : (∏ n ∈ (Finset.Icc a b).filter (· ≤ L), γ n) ≤ C₀ :=
      hprod_sub_le _ _ _
        (fun n hn ↦ by
          rcases Finset.mem_filter.mp hn with ⟨hab, hle⟩
          exact Finset.mem_Icc.mpr ⟨ha2.trans (Finset.mem_Icc.mp hab).1, hle⟩)
        fun n _ ↦ hγ_ge1 n
    have hsub_pos : 0 < ∏ n ∈ (Finset.Icc a b).filter (· ≤ L), γ n :=
      Finset.prod_pos fun n _ ↦ zero_lt_one.trans_le (hγ_ge1 n)
    calc
      C₀⁻¹ ≤ (∏ n ∈ (Finset.Icc a b).filter (· ≤ L), γ n)⁻¹ :=
        inv_anti₀ hsub_pos hinv_le
      _ = ∏ n ∈ (Finset.Icc a b).filter (· ≤ L), (γ n)⁻¹ := (Finset.prod_inv_distrib _).symm
      _ = ∏ n ∈ Finset.Icc a b, if n ≤ L then (γ n)⁻¹ else 1 := by
            rw [Finset.prod_filter]
  have huStep_nn : ∀ n ≥ 2, 0 ≤ uStep n := fun n hn2 ↦
    mul_nonneg (by split_ifs <;> [exact (zero_lt_one.trans_le (hγ_ge1 n)).le; norm_num])
      (hm_pos n hn2).le
  have hlStep_pos : ∀ n ≥ 2, 0 < lStep n := fun n hn2 ↦
    mul_pos
      (by split_ifs <;> [exact inv_pos.mpr (zero_lt_one.trans_le (hγ_ge1 n)); exact zero_lt_one])
      (hm_pos n hn2)
  have hIcc_cons : ∀ a b : ℕ, a ≤ b → Finset.Icc a b = insert a (Finset.Icc (a + 1) b) :=
    fun a b hab ↦ by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hfrs_bounds : ∀ p ∈ omegaLe N,
      (∏ n ∈ Finset.Icc (p.1 + p.2 + 1) N, lStep n) ≤ frsInv e d p / d p ∧
        frsInv e d p / d p ≤ ∏ n ∈ Finset.Icc (p.1 + p.2 + 1) N, uStep n := by
    suffices ∀ k : ℕ, ∀ p ∈ omegaLe N, N - (p.1 + p.2) = k →
        (∏ n ∈ Finset.Icc (p.1 + p.2 + 1) N, lStep n) ≤ frsInv e d p / d p ∧
          frsInv e d p / d p ≤ ∏ n ∈ Finset.Icc (p.1 + p.2 + 1) N, uStep n by
      exact fun p hp ↦ this (N - (p.1 + p.2)) p hp rfl
    intro k
    induction k with
    | zero =>
      intro p hp hk
      have hN_eq : p.1 + p.2 = N := by have := (mem_omegaLe_iff.mp hp).2; omega
      have hIcc0 : Finset.Icc (p.1 + p.2 + 1) N = ∅ := by simp; omega
      rw [frsInv_of_sum_eq e d hN_eq, div_self (hd_pos_om p hp).ne', hIcc0]; simp
    | succ k ih =>
      intro p hp hk
      have hp_ge1 := (mem_omegaLe_iff.mp hp).1
      have hlt : p.1 + p.2 < N := by omega
      let n := p.1 + p.2 + 1
      have hp1 : (p.1 + 1, p.2) ∈ omegaLe N := mem_omegaLe_iff.mpr ⟨by omega, by omega⟩
      have hp2 : (p.1, p.2 + 1) ∈ omegaLe N := mem_omegaLe_iff.mpr ⟨by omega, by omega⟩
      obtain ⟨ihl1, ihu1⟩ := ih _ hp1 (by omega)
      obtain ⟨ihl2, ihu2⟩ := ih _ hp2 (by omega)
      rw [show (p.1 + 1) + p.2 + 1 = n + 1 by omega] at ihl1 ihu1
      rw [show p.1 + (p.2 + 1) + 1 = n + 1 by omega] at ihl2 ihu2
      obtain ⟨hstep_lo, hstep_hi⟩ := hstep_bounds (n := n) (by omega) (by omega) p
        (mem_omegaEq_iff.mpr (by omega))
      have hrew : frsInv e d p / d p =
          er e (p.1 + 1, p.2) * (d (p.1 + 1, p.2) / d p) *
              (frsInv e d (p.1 + 1, p.2) / d (p.1 + 1, p.2)) +
            es e (p.1, p.2 + 1) * (d (p.1, p.2 + 1) / d p) *
              (frsInv e d (p.1, p.2 + 1) / d (p.1, p.2 + 1)) := by
        rw [frsInv_of_sum_lt e d hlt]
        field_simp [(hd_pos_om p hp).ne', (hd_pos_om _ hp1).ne', (hd_pos_om _ hp2).ne']
      have her_nn : 0 ≤ er e (p.1 + 1, p.2) * (d (p.1 + 1, p.2) / d p) :=
        mul_nonneg (er_nonneg he_pos _) (div_nonneg (hd_pos_om _ hp1).le (hd_pos_om _ hp).le)
      have hes_nn : 0 ≤ es e (p.1, p.2 + 1) * (d (p.1, p.2 + 1) / d p) :=
        mul_nonneg (es_nonneg he_pos _) (div_nonneg (hd_pos_om _ hp2).le (hd_pos_om _ hp).le)
      have hprod_l_nn : 0 ≤ ∏ m ∈ Finset.Icc (n + 1) N, lStep m :=
        Finset.prod_nonneg fun m hm ↦ (hlStep_pos m (by have := (Finset.mem_Icc.mp hm).1; omega)).le
      have hprod_u_nn : 0 ≤ ∏ m ∈ Finset.Icc (n + 1) N, uStep m :=
        Finset.prod_nonneg fun m hm ↦ huStep_nn m (by have := (Finset.mem_Icc.mp hm).1; omega)
      have hIcc_n : Finset.Icc n N = insert n (Finset.Icc (n + 1) N) := hIcc_cons n N (by omega)
      rw [hrew]
      constructor
      · calc
          ∏ m ∈ Finset.Icc n N, lStep m
              = lStep n * ∏ m ∈ Finset.Icc (n + 1) N, lStep m := by
                rw [hIcc_n, Finset.prod_insert (by simp)]
          _ ≤ (er e (p.1 + 1, p.2) * (d (p.1 + 1, p.2) / d p) +
                es e (p.1, p.2 + 1) * (d (p.1, p.2 + 1) / d p)) *
              ∏ m ∈ Finset.Icc (n + 1) N, lStep m :=
                mul_le_mul_of_nonneg_right hstep_lo hprod_l_nn
          _ = er e (p.1 + 1, p.2) * (d (p.1 + 1, p.2) / d p) *
                (∏ m ∈ Finset.Icc (n + 1) N, lStep m) +
              es e (p.1, p.2 + 1) * (d (p.1, p.2 + 1) / d p) *
                (∏ m ∈ Finset.Icc (n + 1) N, lStep m) := by ring
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ihl1 her_nn)
                (mul_le_mul_of_nonneg_left ihl2 hes_nn)
      · calc
          _ ≤ er e (p.1 + 1, p.2) * (d (p.1 + 1, p.2) / d p) *
                (∏ m ∈ Finset.Icc (n + 1) N, uStep m) +
              es e (p.1, p.2 + 1) * (d (p.1, p.2 + 1) / d p) *
                (∏ m ∈ Finset.Icc (n + 1) N, uStep m) :=
                add_le_add (mul_le_mul_of_nonneg_left ihu1 her_nn)
                  (mul_le_mul_of_nonneg_left ihu2 hes_nn)
          _ = (er e (p.1 + 1, p.2) * (d (p.1 + 1, p.2) / d p) +
                es e (p.1, p.2 + 1) * (d (p.1, p.2 + 1) / d p)) *
              ∏ m ∈ Finset.Icc (n + 1) N, uStep m := by ring
          _ ≤ uStep n * ∏ m ∈ Finset.Icc (n + 1) N, uStep m :=
                mul_le_mul_of_nonneg_right hstep_hi hprod_u_nn
          _ = ∏ m ∈ Finset.Icc n N, uStep m := by
                rw [hIcc_n, Finset.prod_insert (by simp)]
  have hsub_uStep : ∀ p ∈ omegaLe N,
      treeExpect e (subtreeVertexSum d p) ≤
        d p * ∑ m ∈ Finset.Icc (p.1 + p.2) N, ∏ n ∈ Finset.Icc (p.1 + p.2 + 1) m, uStep n := by
    suffices ∀ k : ℕ, ∀ p ∈ omegaLe N, N - (p.1 + p.2) = k →
        treeExpect e (subtreeVertexSum d p) ≤
          d p * ∑ m ∈ Finset.Icc (p.1 + p.2) N, ∏ n ∈ Finset.Icc (p.1 + p.2 + 1) m, uStep n by
      exact fun p hp ↦ this (N - (p.1 + p.2)) p hp rfl
    intro k
    induction k with
    | zero =>
      intro p hp hk
      have hN_eq : p.1 + p.2 = N := by have := (mem_omegaLe_iff.mp hp).2; omega
      have hsub : subtreeVertexSum (N := N) d p = fun _ ↦ d p :=
        funext fun T ↦ by
          rw [subtreeVertexSum_def, treeSubtree_of_sum_eq T hp hN_eq, Finset.sum_singleton]
      have hIcc0 : Finset.Icc (N + 1) N = ∅ := by simp
      rw [hsub, treeExpect_const he_pos, hN_eq, Finset.Icc_self, Finset.sum_singleton, hIcc0]
      simp
    | succ k ih =>
      intro p hp hk
      have hp_ge1 := (mem_omegaLe_iff.mp hp).1
      have hlt : p.1 + p.2 < N := by omega
      let s0 := p.1 + p.2
      have hp1 : (p.1 + 1, p.2) ∈ omegaLe N := mem_omegaLe_iff.mpr ⟨by omega, by omega⟩
      have hp2 : (p.1, p.2 + 1) ∈ omegaLe N := mem_omegaLe_iff.mpr ⟨by omega, by omega⟩
      have ih1 := ih _ hp1 (by omega)
      have ih2 := ih _ hp2 (by omega)
      rw [show (p.1 + 1) + p.2 = s0 + 1 by omega] at ih1
      rw [show p.1 + (p.2 + 1) = s0 + 1 by omega] at ih2
      have hstep := subtreeVertexSum_expect_step he_pos d hp
      have heer1 : eer e (p.1 + 1, p.2) = er e (p.1 + 1, p.2) := by
        simp [eer_def, her_sum _ hp1 (by omega)]
      have hees2 : ees e (p.1, p.2 + 1) = es e (p.1, p.2 + 1) := by
        simp [ees_def, her_sum _ hp2 (by omega)]
      rw [heer1, hees2] at hstep
      have hE_eq : treeExpect e (subtreeVertexSum d p) = d p +
          er e (p.1 + 1, p.2) * treeExpect e (subtreeVertexSum d (p.1 + 1, p.2)) +
          es e (p.1, p.2 + 1) * treeExpect e (subtreeVertexSum d (p.1, p.2 + 1)) := by linarith
      obtain ⟨_, hstep_hi⟩ := hstep_bounds (n := s0 + 1) (by omega) (by omega) p
        (mem_omegaEq_iff.mpr (by omega))
      let S_tail := ∑ m ∈ Finset.Icc (s0 + 1) N, ∏ n ∈ Finset.Icc (s0 + 2) m, uStep n
      have hS_tail_nn : 0 ≤ S_tail := Finset.sum_nonneg fun m _ ↦
        Finset.prod_nonneg fun n hn ↦ huStep_nn n (by have := (Finset.mem_Icc.mp hn).1; omega)
      have h1 := mul_le_mul_of_nonneg_left ih1 (er_nonneg he_pos (p.1 + 1, p.2))
      have h2 := mul_le_mul_of_nonneg_left ih2 (es_nonneg he_pos (p.1, p.2 + 1))
      have hcomb_dp : er e (p.1 + 1, p.2) * (d (p.1 + 1, p.2) * S_tail) +
          es e (p.1, p.2 + 1) * (d (p.1, p.2 + 1) * S_tail) =
          d p * ((er e (p.1 + 1, p.2) * (d (p.1 + 1, p.2) / d p) +
            es e (p.1, p.2 + 1) * (d (p.1, p.2 + 1) / d p)) * S_tail) := by
        field_simp [(hd_pos_om p hp).ne']
      have htail_step : uStep (s0 + 1) * S_tail =
          ∑ m ∈ Finset.Icc (s0 + 1) N, ∏ n ∈ Finset.Icc (s0 + 1) m, uStep n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_b := Finset.mem_Icc.mp hm
        rw [hIcc_cons (s0 + 1) m hm_b.1, Finset.prod_insert (by simp)]
      have hfull_sum : 1 + ∑ m ∈ Finset.Icc (s0 + 1) N, ∏ n ∈ Finset.Icc (s0 + 1) m, uStep n =
          ∑ m ∈ Finset.Icc s0 N, ∏ n ∈ Finset.Icc (s0 + 1) m, uStep n := by
        rw [hIcc_cons s0 N (by omega), Finset.sum_insert (by simp),
          show Finset.Icc (s0 + 1) s0 = ∅ by simp, Finset.prod_empty]
      calc
        treeExpect e (subtreeVertexSum d p)
            ≤ d p + (er e (p.1 + 1, p.2) * (d (p.1 + 1, p.2) * S_tail) +
                es e (p.1, p.2 + 1) * (d (p.1, p.2 + 1) * S_tail)) := by linarith
        _ = d p + d p * ((er e (p.1 + 1, p.2) * (d (p.1 + 1, p.2) / d p) +
              es e (p.1, p.2 + 1) * (d (p.1, p.2 + 1) / d p)) * S_tail) := by rw [hcomb_dp]
        _ ≤ d p + d p * (uStep (s0 + 1) * S_tail) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hstep_hi hS_tail_nn) (hd_pos_om p hp).le)
        _ = d p * (1 + ∑ m ∈ Finset.Icc (s0 + 1) N, ∏ n ∈ Finset.Icc (s0 + 1) m, uStep n) := by
              rw [htail_step]; ring
        _ = d p * ∑ m ∈ Finset.Icc s0 N, ∏ n ∈ Finset.Icc (s0 + 1) m, uStep n := by
              rw [hfull_sum]
  refine ⟨he_pos, her_sum, ?_, ?_⟩
  · intro p hp
    have hp_ge1 := (mem_omegaLe_iff.mp hp).1
    have hC0_le_sq : C₀ ≤ C₀ ^ 2 := by nlinarith
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.Icc (p.1 + p.2) N,
        ∏ n ∈ Finset.Icc (p.1 + p.2 + 1) m, levelSumRatio Q z w n :=
      Finset.sum_nonneg fun m _ ↦ Finset.prod_nonneg fun n hn ↦
        (hm_pos n (by have := (Finset.mem_Icc.mp hn).1; omega)).le
    calc
      treeExpect e (subtreeVertexSum d p)
          ≤ d p * ∑ m ∈ Finset.Icc (p.1 + p.2) N, ∏ n ∈ Finset.Icc (p.1 + p.2 + 1) m, uStep n :=
            hsub_uStep p hp
      _ ≤ d p * (C₀ * ∑ m ∈ Finset.Icc (p.1 + p.2) N,
            ∏ n ∈ Finset.Icc (p.1 + p.2 + 1) m, levelSumRatio Q z w n) := by
            refine mul_le_mul_of_nonneg_left ?_ (hd_pos_om p hp).le
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun m _ ↦ hprod_uStep_le (p.1 + p.2 + 1) m (by omega)
      _ = C₀ * d p * ∑ m ∈ Finset.Icc (p.1 + p.2) N,
            ∏ n ∈ Finset.Icc (p.1 + p.2 + 1) m, levelSumRatio Q z w n := by ring
      _ ≤ C₀ ^ 2 * d p * ∑ m ∈ Finset.Icc (p.1 + p.2) N,
            ∏ n ∈ Finset.Icc (p.1 + p.2 + 1) m, levelSumRatio Q z w n :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC0_le_sq (hd_pos_om p hp).le) hsum_nn
  · intro p hp
    rcases mem_omegaLe_iff.mp hp with ⟨hp_ge1, hp_leN⟩
    have hinv_eq : ∀ q, 1 / (f q * d q) = frsInv e d q / d q := fun q ↦ by
      simp [f, frsWeight_def, div_eq_mul_inv, mul_comm]
    have hpath_pt : ∀ T : SpanningTree N,
        pathVertexSum (fun q ↦ 1 / (f q * d q)) p T ≤
          C₀ * ∑ m ∈ Finset.Icc 2 (p.1 + p.2),
            ∏ n ∈ Finset.Icc (m + 1) N, levelSumRatio Q z w n := by
      intro T
      calc
        pathVertexSum (fun q ↦ 1 / (f q * d q)) p T
            ≤ pathVertexSum (fun q ↦ C₀ *
                ∏ n ∈ Finset.Icc (q.1 + q.2 + 1) N, levelSumRatio Q z w n) p T := by
              rw [pathVertexSum_def, pathVertexSum_def]
              refine Finset.sum_le_sum fun ed _ ↦ ?_
              rw [hinv_eq]
              exact (hfrs_bounds ed.2 ed.snd_mem).2.trans
                (hprod_uStep_le (ed.2.1 + ed.2.2 + 1) N (by have := ed.two_le_snd_sum; omega))
        _ = ∑ m ∈ Finset.Icc 2 (p.1 + p.2),
              C₀ * ∏ n ∈ Finset.Icc (m + 1) N, levelSumRatio Q z w n :=
              pathVertexSum_level_fn T
                (fun m ↦ C₀ * ∏ n ∈ Finset.Icc (m + 1) N, levelSumRatio Q z w n) hp
        _ = C₀ * ∑ m ∈ Finset.Icc 2 (p.1 + p.2),
              ∏ n ∈ Finset.Icc (m + 1) N, levelSumRatio Q z w n := (Finset.mul_sum _ _ _).symm
    have hexp_path : treeExpect e (pathVertexSum (fun q ↦ 1 / (f q * d q)) p) ≤
        C₀ * ∑ m ∈ Finset.Icc 2 (p.1 + p.2),
          ∏ n ∈ Finset.Icc (m + 1) N, levelSumRatio Q z w n :=
      (treeExpect_mono he_pos hpath_pt).trans_eq (treeExpect_const he_pos _)
    let P_tail := ∏ n ∈ Finset.Icc (p.1 + p.2 + 1) N, levelSumRatio Q z w n
    have hP_tail_pos : 0 < P_tail :=
      Finset.prod_pos fun n hn ↦ hm_pos n (by have := (Finset.mem_Icc.mp hn).1; omega)
    have hf_d_pos : 0 < f p * d p := mul_pos (frsWeight_pos he_pos hd_pos_om hp) (hd_pos_om p hp)
    have hfd_hi : f p * d p ≤ C₀ / P_tail := by
      have hlo : C₀⁻¹ * P_tail ≤ 1 / (f p * d p) := by
        rw [hinv_eq]
        exact (hprod_lStep_ge (p.1 + p.2 + 1) N (by omega)).trans (hfrs_bounds p hp).1
      have hlo_pos : 0 < C₀⁻¹ * P_tail := by positivity
      have hinv := one_div_le_one_div_of_le hlo_pos hlo
      have h1 : 1 / (1 / (f p * d p)) = f p * d p := one_div_one_div _
      have h2 : 1 / (C₀⁻¹ * P_tail) = C₀ / P_tail := by field_simp [hC₀_pos.ne', hP_tail_pos.ne']
      rwa [h1, h2] at hinv
    have hexp_nn : 0 ≤ treeExpect e (pathVertexSum (fun q ↦ 1 / (f q * d q)) p) :=
      Finset.sum_nonneg fun T _ ↦ mul_nonneg (treeProb_pos he_pos T).le
        (Finset.sum_nonneg fun ed _ ↦ one_div_nonneg.mpr
          (mul_pos (frsWeight_pos he_pos hd_pos_om ed.snd_mem) (hd_pos_om ed.2 ed.snd_mem)).le)
    have hsplit_prod : ∀ m ∈ Finset.Icc 2 (p.1 + p.2),
        ∏ n ∈ Finset.Icc (m + 1) N, levelSumRatio Q z w n =
          (∏ n ∈ Finset.Icc (m + 1) (p.1 + p.2), levelSumRatio Q z w n) * P_tail := by
      intro m hm
      have hm_b := Finset.mem_Icc.mp hm
      have hu : Finset.Icc (m + 1) N =
          Finset.Icc (m + 1) (p.1 + p.2) ∪ Finset.Icc (p.1 + p.2 + 1) N := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc (m + 1) (p.1 + p.2)) (Finset.Icc (p.1 + p.2 + 1) N) := by
        rw [Finset.disjoint_left]; simp only [Finset.mem_Icc]; omega
      rw [hu, Finset.prod_union hdisj]
    calc
      f p * d p * treeExpect e (pathVertexSum (fun q ↦ 1 / (f q * d q)) p)
          ≤ (C₀ / P_tail) * (C₀ * ∑ m ∈ Finset.Icc 2 (p.1 + p.2),
              ∏ n ∈ Finset.Icc (m + 1) N, levelSumRatio Q z w n) :=
            mul_le_mul hfd_hi hexp_path hexp_nn (by positivity)
      _ = (C₀ / P_tail) * (C₀ * ((∑ m ∈ Finset.Icc 2 (p.1 + p.2),
              ∏ n ∈ Finset.Icc (m + 1) (p.1 + p.2), levelSumRatio Q z w n) * P_tail)) := by
            rw [Finset.sum_mul, Finset.sum_congr rfl hsplit_prod]
      _ = C₀ ^ 2 * ∑ m ∈ Finset.Icc 2 (p.1 + p.2),
            ∏ n ∈ Finset.Icc (m + 1) (p.1 + p.2), levelSumRatio Q z w n := by
            field_simp [hP_tail_pos.ne']

/-- Uniform bounds on $\mathbb{E}[T_{r,s} \bar{c}^{z,w}]$ and
$f_{r,s} \bar{c}^{z,w}_{r,s} \mathbb{E}[P^{r,s}(1 / (f \bar{c}^{z,w}))]$ in terms of products of
$m_n = \text{levelSumRatio } Q\,z\,w\,n$, with constant $C > 0$ depending only on $(Q, L,
\text{erLow})$ on $r + s \le L$ and independent of $N \ge 2$ and $z, w > 0$. -/
theorem MNEstimates {Q : ℕ × ℕ → ℝ} {L : ℕ} {erLow : ℕ × ℕ → ℝ}
    (hL : 1 ≤ L) (hQ : ∀ p ∈ Omega, 0 < Q p)
    (hConc : ∀ n ≥ L, IsLogConcaveLevel Q n)
    (herLow_bdry : ∀ m, 2 ≤ m → m ≤ L → erLow (0, m) = 0 ∧ erLow (m, 0) = 1)
    (herLow_int : ∀ p, 1 ≤ p.1 → 1 ≤ p.2 → p.1 + p.2 ≤ L → 0 < erLow p ∧ erLow p < 1) :
    ∃ C > 0, ∀ (N : ℕ) {z w : ℝ}, 0 < z → 0 < w →
      let e := concavityTreeEdgeWeight Q L erLow z w N
      let d := equil Q z w
      let f := frsWeight e d
      (∀ ed : TreeEdge N, 0 < e ed) ∧
      (∀ p ∈ omegaLe N, 2 ≤ p.1 + p.2 → er e p + es e p = 1) ∧
      (∀ p ∈ omegaLe N,
        treeExpect e (subtreeVertexSum d p) ≤
          C * d p * ∑ m ∈ Finset.Icc (p.1 + p.2) N,
            ∏ n ∈ Finset.Icc (p.1 + p.2 + 1) m, levelSumRatio Q z w n) ∧
      (∀ p ∈ omegaLe N,
        f p * d p * treeExpect e (pathVertexSum (fun q ↦ 1 / (f q * d q)) p) ≤
          C * ∑ m ∈ Finset.Icc 2 (p.1 + p.2),
            ∏ n ∈ Finset.Icc (m + 1) (p.1 + p.2), levelSumRatio Q z w n) := by
  obtain ⟨hpos, hmain⟩ := MNEstimates_with_const hL hQ hConc herLow_bdry herLow_int
  exact ⟨mnEstimatesConst Q L erLow, hpos, hmain⟩

end Papers.arxiv_2609_29891

