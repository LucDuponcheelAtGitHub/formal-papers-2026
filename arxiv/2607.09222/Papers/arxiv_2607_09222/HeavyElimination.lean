module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Eisenbrand, Samuel Fiorini, Lars
   Rohwedder, and Jiaye Wei, "Polyhedral extended formulations that approximate the Gomory
   closure for packing problems", arXiv:2607.09222 (v1), https://arxiv.org/abs/2607.09222.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09222.DerivationDAG

/-!
# Heavy-Node Elimination and Loss Control for Chvátal–Gomory Derivation DAGs

This module formalizes heavy-node elimination (`1 / ε ≤ δ v`) on `DerivationDAG` and proves the
rank-wise loss-control estimates:

- `DerivationDAG.IsHeavy` and `DerivationDAG.reducedDAG`, obtained by bypassing all heavy internal
  nodes in decreasing order of rank while preserving node `δ` labels (`DerivationDAG.δ_reducedDAG`)
  and keeping every surviving node non-heavy (`DerivationDAG.not_isHeavy_reducedDAG`).
- Loss-control estimates `DerivationDAG.fracC_reducedDAG_of_rank_le_one`,
  `DerivationDAG.pow_smul_fracC_le_reducedDAG`, and
  `DerivationDAG.pow_smul_c_root_le_fracC_reducedDAG_root`.

## Main declarations

- `Papers.«arxiv-2607.09222».DerivationDAG.IsHeavy`
- `Papers.«arxiv-2607.09222».DerivationDAG.reducedDAG`
- `Papers.«arxiv-2607.09222».DerivationDAG.not_isHeavy_reducedDAG`
- `Papers.«arxiv-2607.09222».DerivationDAG.δ_reducedDAG`
- `Papers.«arxiv-2607.09222».DerivationDAG.fracC_reducedDAG_of_rank_le_one`
- `Papers.«arxiv-2607.09222».DerivationDAG.pow_smul_fracC_le_reducedDAG`
- `Papers.«arxiv-2607.09222».DerivationDAG.pow_smul_c_root_le_fracC_reducedDAG_root`

## Source correspondence

Formalizes heavy-node elimination and Lemma 10 from
`main/sampling_distributions.tex` (lines 89–242,
Section 3.3) of `arXiv:2607.09222v1`.
-/

public section

namespace Papers.arxiv_2607_09222

open scoped Matrix Pointwise

/-! ### Heavy-node elimination and loss control -/

section HeavyElimination

namespace DerivationDAG

variable {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ} {t : ℕ}

/-- A node `v : D.V` is **heavy** (with respect to `ε > 0`) if `1 / ε ≤ (D.δ v : ℝ)`. -/
@[expose] def IsHeavy (D : DerivationDAG A t) (ε : ℝ) (v : D.V) : Prop :=
  1 / ε ≤ (D.δ v : ℝ)

lemma isHeavy_def (D : DerivationDAG A t) (ε : ℝ) (v : D.V) :
    D.IsHeavy ε v = (1 / ε ≤ (D.δ v : ℝ)) := rfl

@[simp]
lemma isHeavy_iff (D : DerivationDAG A t) {ε : ℝ} {v : D.V} :
    D.IsHeavy ε v ↔ 1 / ε ≤ (D.δ v : ℝ) := by rfl

/-- Sinks of a derivation DAG are never heavy when the root is non-heavy. -/
lemma not_isHeavy_sink (D : DerivationDAG A t) {ε : ℝ}
    (hroot : (D.δ D.root : ℝ) < 1 / ε) (i : m) : ¬ D.IsHeavy ε (D.sink i) := by
  rw [isHeavy_iff, D.δ_sink, Int.cast_one, not_le]
  have hroot1 : (1 : ℝ) ≤ (D.δ D.root : ℝ) := by exact_mod_cast D.δ_pos D.root
  linarith

private lemma rank_pos_of_isHeavy (D : DerivationDAG A t) {ε : ℝ}
    (hroot : (D.δ D.root : ℝ) < 1 / ε) {v : D.V} (hv : D.IsHeavy ε v) : 0 < D.rank v := by
  by_contra h0
  rw [not_lt, Nat.le_zero] at h0
  obtain ⟨i, rfl⟩ := (D.rank_eq_zero_iff v).mp h0
  exact D.not_isHeavy_sink hroot i hv

private lemma one_sub_eps_pos (D : DerivationDAG A t) {ε : ℝ} (hε : 0 < ε)
    (hroot : (D.δ D.root : ℝ) < 1 / ε) : 0 < 1 - ε := by
  have hroot1 : (1 : ℝ) ≤ (D.δ D.root : ℝ) := by exact_mod_cast D.δ_pos D.root
  have hlt1 : (1 : ℝ) < 1 / ε := lt_of_le_of_lt hroot1 hroot
  have hε1 : ε < 1 := by
    have hmul := mul_lt_mul_of_pos_left hlt1 hε
    rwa [mul_one, mul_one_div_cancel hε.ne'] at hmul
  linarith

private noncomputable def wtFracC (D : DerivationDAG A t) (wt : D.V → D.V → ℝ) :
    D.V → (n → ℝ) :=
  WellFounded.fix (InvImage.wf D.rank Nat.lt_wfRel.wf) fun v rec ↦
    if h0 : D.rank v = 0 then
      A (Classical.choose ((D.rank_eq_zero_iff v).mp h0))
    else
      ∑ w : D.V, if hw : D.rank w < D.rank v then wt v w • rec w hw else 0

private lemma wtFracC_sink (D : DerivationDAG A t) (wt : D.V → D.V → ℝ) (i : m) :
    D.wtFracC wt (D.sink i) = A i := by
  have h0 : D.rank (D.sink i) = 0 := (D.rank_eq_zero_iff (D.sink i)).mpr ⟨i, rfl⟩
  rw [wtFracC, WellFounded.fix_eq, dite_eq_left h0]
  congr 1
  exact D.sink.injective (Classical.choose_spec ((D.rank_eq_zero_iff (D.sink i)).mp h0))

private lemma wtFracC_of_rank_pos (D : DerivationDAG A t) {wt : D.V → D.V → ℝ}
    (hwt0 : ∀ u w, 0 ≤ wt u w) (hrank : ∀ {u w}, 0 < wt u w → D.rank w < D.rank u)
    {v : D.V} (hv : 0 < D.rank v) :
    D.wtFracC wt v = ∑ w : D.V, wt v w • D.wtFracC wt w := by
  rw [wtFracC, WellFounded.fix_eq, dite_eq_right hv.ne']
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : D.rank w < D.rank v
  · exact dite_eq_left hw
  · rw [dite_eq_right hw]
    have h0 : wt v w = 0 := by
      by_contra hne
      exact hw (hrank (lt_of_le_of_ne (hwt0 v w) (Ne.symm hne)))
    rw [h0, zero_smul]

private lemma wtFracC_eq_fracC (D : DerivationDAG A t) (v : D.V) :
    D.wtFracC D.wt v = D.fracC v := by
  suffices h : ∀ r : ℕ, ∀ u : D.V, D.rank u = r → D.wtFracC D.wt u = D.fracC u from
    h (D.rank v) v rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro u hu
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · obtain ⟨i, rfl⟩ := (D.rank_eq_zero_iff u).mp hu
      rw [D.wtFracC_sink, D.fracC_sink]
    · have hu_pos : 0 < D.rank u := hu ▸ hr_pos
      rw [D.wtFracC_of_rank_pos D.wt_nonneg D.rank_lt_of_wt_pos hu_pos,
        D.fracC_of_rank_pos hu_pos]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hwt : 0 < D.wt u w
      · rw [ih (D.rank w) (hu ▸ D.rank_lt_of_wt_pos hwt) w rfl]
      · have h0 : D.wt u w = 0 := le_antisymm (not_lt.mp hwt) (D.wt_nonneg u w)
        simp [h0]

private lemma wtFracC_nonneg (D : DerivationDAG A t) (hA : ∀ i j, 0 ≤ A i j)
    {wt : D.V → D.V → ℝ} (hwt0 : ∀ u w, 0 ≤ wt u w)
    (hrank : ∀ {u w}, 0 < wt u w → D.rank w < D.rank u) (v : D.V) :
    0 ≤ D.wtFracC wt v := by
  suffices h : ∀ r : ℕ, ∀ u : D.V, D.rank u = r → 0 ≤ D.wtFracC wt u from h (D.rank v) v rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro u hu
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · obtain ⟨i, rfl⟩ := (D.rank_eq_zero_iff u).mp hu
      rw [D.wtFracC_sink]
      exact fun j ↦ hA i j
    · have hu_pos : 0 < D.rank u := hu ▸ hr_pos
      rw [D.wtFracC_of_rank_pos hwt0 hrank hu_pos]
      intro j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_nonneg fun w _ ↦ ?_
      by_cases hwt : 0 < wt u w
      · exact mul_nonneg hwt.le (ih (D.rank w) (hu ▸ hrank hwt) w rfl j)
      · have h0 : wt u w = 0 := le_antisymm (not_lt.mp hwt) (hwt0 u w)
        simp [h0]

private structure ElimState (D : DerivationDAG A t) (ε : ℝ) (k : ℕ) where
  wt : D.V → D.V → ℝ
  wt_nonneg : ∀ u w, 0 ≤ wt u w
  rank_lt_of_wt_pos : ∀ {u w}, 0 < wt u w → D.rank w < D.rank u
  elim_of_gt : ∀ v, k < D.rank v → D.IsHeavy ε v → (∀ u, wt u v = 0) ∧ (∀ w, wt v w = 0)
  δ_step_of_active : ∀ {v}, 0 < D.rank v → (¬ D.IsHeavy ε v ∨ D.rank v ≤ k) →
    D.δ v = ⌊∑ w : D.V, wt v w * (D.δ w : ℝ)⌋
  loss_le_one : ∀ v, D.rank v ≤ 1 → ¬ D.IsHeavy ε v → D.wtFracC wt v = D.fracC v
  loss_gt_one : ∀ v, 1 < D.rank v → ¬ D.IsHeavy ε v →
    (1 - ε) ^ (D.rank v - 1 - min k (D.rank v - 1)) • D.fracC v ≤ D.wtFracC wt v

private def initElimState (D : DerivationDAG A t) (ε : ℝ) : ElimState D ε t where
  wt := D.wt
  wt_nonneg := D.wt_nonneg
  rank_lt_of_wt_pos := D.rank_lt_of_wt_pos
  elim_of_gt v hgt _ := False.elim (not_lt_of_ge (D.rank_le v) hgt)
  δ_step_of_active hv _ := D.δ_step hv
  loss_le_one v _ _ := D.wtFracC_eq_fracC v
  loss_gt_one v hv _ := by
    have hmin : min t (D.rank v - 1) = D.rank v - 1 := by
      have := D.rank_le v; omega
    rw [hmin, Nat.sub_self, pow_zero, one_smul, D.wtFracC_eq_fracC v]

private noncomputable def elimRankLevel (D : DerivationDAG A t) (hA : ∀ i j, 0 ≤ A i j)
    {ε : ℝ} (hε : 0 < ε) (hroot : (D.δ D.root : ℝ) < 1 / ε)
    {k : ℕ} (hk : 1 ≤ k) (S : ElimState D ε k) : ElimState D ε (k - 1) := by
  classical
  let Hk : Finset D.V := Finset.univ.filter fun v : D.V ↦ D.rank v = k ∧ D.IsHeavy ε v
  have hHk_mem (v : D.V) : v ∈ Hk ↔ D.rank v = k ∧ D.IsHeavy ε v := by
    simp [Hk]
  have hHk_pos {v : D.V} (hv : v ∈ Hk) : 0 < D.rank v := by
    have := (hHk_mem v).mp hv; omega
  have hHk_step {v : D.V} (hv : v ∈ Hk) :
      D.δ v = ⌊∑ w : D.V, S.wt v w * (D.δ w : ℝ)⌋ := by
    have hvr := (hHk_mem v).mp hv
    exact S.δ_step_of_active (by omega) (Or.inr (by omega))
  let sumδ : D.V → ℝ := fun v ↦ ∑ w : D.V, S.wt v w * (D.δ w : ℝ)
  let α : D.V → ℝ := fun v ↦ (D.δ v : ℝ) / sumδ v
  have h1e_pos : 0 < 1 / ε := div_pos one_pos hε
  have hsumδ_pos {v : D.V} (hv : v ∈ Hk) : 0 < sumδ v := by
    have hge : 1 / ε ≤ (D.δ v : ℝ) := ((hHk_mem v).mp hv).2
    have hfl : (D.δ v : ℝ) ≤ sumδ v := by
      dsimp only [sumδ]; rw [hHk_step hv]; exact Int.floor_le _
    exact lt_of_lt_of_le h1e_pos (hge.trans hfl)
  have hα_nonneg {v : D.V} (hv : v ∈ Hk) : 0 ≤ α v := by
    have hge : 1 / ε ≤ (D.δ v : ℝ) := ((hHk_mem v).mp hv).2
    exact div_nonneg (h1e_pos.trans_le hge).le (hsumδ_pos hv).le
  have h1_sub_le_α {v : D.V} (hv : v ∈ Hk) : 1 - ε ≤ α v := by
    have hge : 1 / ε ≤ (D.δ v : ℝ) := ((hHk_mem v).mp hv).2
    have hlt_add : sumδ v < (D.δ v : ℝ) + 1 := by
      dsimp only [sumδ]; rw [hHk_step hv]; exact Int.lt_floor_add_one _
    have h1_le_εδ : 1 ≤ ε * (D.δ v : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hge hε.le
      rwa [mul_one_div_cancel hε.ne'] at hmul
    have hsum_le : sumδ v ≤ (1 + ε) * (D.δ v : ℝ) := by linarith
    have h1e_pos' : 0 < 1 + ε := by linarith
    have hdiv_le : 1 / (1 + ε) ≤ α v := by
      dsimp only [α]
      rw [div_le_div_iff₀ h1e_pos' (hsumδ_pos hv)]
      nlinarith
    have hsub_le_div : 1 - ε ≤ 1 / (1 + ε) := by
      rw [le_div_iff₀ h1e_pos']
      nlinarith [sq_nonneg ε]
    exact hsub_le_div.trans hdiv_le
  let wt' : D.V → D.V → ℝ := fun u w ↦
    if u ∈ Hk ∨ w ∈ Hk then 0 else S.wt u w + ∑ v ∈ Hk, α v * S.wt u v * S.wt v w
  have hwt'0 : ∀ u w, 0 ≤ wt' u w := fun u w ↦ by
    dsimp only [wt']; split_ifs
    · exact le_rfl
    · exact add_nonneg (S.wt_nonneg u w) (Finset.sum_nonneg fun v hv ↦
        mul_nonneg (mul_nonneg (hα_nonneg hv) (S.wt_nonneg u v)) (S.wt_nonneg v w))
  have hrank' : ∀ {u w}, 0 < wt' u w → D.rank w < D.rank u := by
    intro u w hpos
    dsimp only [wt'] at hpos
    split_ifs at hpos with hor
    · exact False.elim (lt_irrefl 0 hpos)
    · rcases lt_or_eq_of_le (S.wt_nonneg u w) with h1 | h1
      · exact S.rank_lt_of_wt_pos h1
      · rw [← h1, zero_add] at hpos
        have hex : ∃ v ∈ Hk, 0 < α v * S.wt u v * S.wt v w := by
          by_contra hle; push Not at hle
          exact not_lt_of_ge (Finset.sum_nonpos fun v hv ↦ hle v hv) hpos
        obtain ⟨v, _, hvpos⟩ := hex
        have h1pos : 0 < S.wt u v := by
          by_contra hle
          have h0 : S.wt u v = 0 := le_antisymm (not_lt.mp hle) (S.wt_nonneg u v)
          simp [h0] at hvpos
        have h2pos : 0 < S.wt v w := by
          by_contra hle
          have h0 : S.wt v w = 0 := le_antisymm (not_lt.mp hle) (S.wt_nonneg v w)
          simp [h0] at hvpos
        exact (S.rank_lt_of_wt_pos h2pos).trans (S.rank_lt_of_wt_pos h1pos)
  have hwt_Hk_Hk {v z : D.V} (hv : v ∈ Hk) (hz : z ∈ Hk) : S.wt v z = 0 := by
    by_contra hne
    have hlt := S.rank_lt_of_wt_pos (lt_of_le_of_ne (S.wt_nonneg v z) (Ne.symm hne))
    have hvr := ((hHk_mem v).mp hv).1
    have hzr := ((hHk_mem z).mp hz).1
    omega
  have hδ_eq : ∀ u, u ∉ Hk →
      ∑ w : D.V, wt' u w * (D.δ w : ℝ) = ∑ w : D.V, S.wt u w * (D.δ w : ℝ) := by
    intro u huHk
    have hsplit : ∑ w : D.V, wt' u w * (D.δ w : ℝ) =
        ∑ w ∈ Finset.univ \ Hk,
          (S.wt u w + ∑ v ∈ Hk, α v * S.wt u v * S.wt v w) * (D.δ w : ℝ) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ Hk)]
      have hzero : ∑ w ∈ Hk, wt' u w * (D.δ w : ℝ) = 0 :=
        Finset.sum_eq_zero fun w hw ↦ by simp [wt', Or.inr hw]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hwHk : w ∉ Hk := (Finset.mem_sdiff.mp hw).2
      simp [wt', huHk, hwHk]
    rw [hsplit]
    have hdistrib :
        (∑ w ∈ Finset.univ \ Hk,
          (S.wt u w + ∑ v ∈ Hk, α v * S.wt u v * S.wt v w) * (D.δ w : ℝ)) =
          (∑ w ∈ Finset.univ \ Hk, S.wt u w * (D.δ w : ℝ)) +
            ∑ v ∈ Hk, α v * S.wt u v * ∑ w ∈ Finset.univ \ Hk, S.wt v w * (D.δ w : ℝ) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ by ring
    rw [hdistrib]
    have hsumv {v : D.V} (hv : v ∈ Hk) :
        ∑ w ∈ Finset.univ \ Hk, S.wt v w * (D.δ w : ℝ) = sumδ v := by
      have hadd := Finset.sum_sdiff (Finset.subset_univ Hk)
        (f := fun w ↦ S.wt v w * (D.δ w : ℝ))
      have hzero : ∑ w ∈ Hk, S.wt v w * (D.δ w : ℝ) = 0 :=
        Finset.sum_eq_zero fun w hw ↦ by simp [hwt_Hk_Hk hv hw]
      rw [hzero, add_zero] at hadd
      exact hadd
    have hα_term :
        (∑ v ∈ Hk, α v * S.wt u v * ∑ w ∈ Finset.univ \ Hk, S.wt v w * (D.δ w : ℝ)) =
          ∑ v ∈ Hk, S.wt u v * (D.δ v : ℝ) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [hsumv hv]
      dsimp only [α]
      have hpos := hsumδ_pos hv
      field_simp [hpos.ne']
    rw [hα_term]
    exact Finset.sum_sdiff (Finset.subset_univ Hk)
  have hwt_le_k_eq : ∀ u, u ∉ Hk → D.rank u ≤ k → ∀ w, wt' u w = S.wt u w := by
    intro u huHk huk w
    have huv0 : ∀ v ∈ Hk, S.wt u v = 0 := by
      intro v hv
      by_contra hne
      have hlt := S.rank_lt_of_wt_pos (lt_of_le_of_ne (S.wt_nonneg u v) (Ne.symm hne))
      have hvr := ((hHk_mem v).mp hv).1
      omega
    dsimp only [wt']; split_ifs with hor
    · rcases hor with hu | hw
      · exact False.elim (huHk hu)
      · exact (huv0 w hw).symm
    · have hsum0 : ∑ v ∈ Hk, α v * S.wt u v * S.wt v w = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by simp [huv0 v hv]
      rw [hsum0, add_zero]
  have hfracC_le_k : ∀ u, u ∉ Hk → D.rank u ≤ k → D.wtFracC wt' u = D.wtFracC S.wt u := by
    suffices h : ∀ r : ℕ, ∀ u : D.V, D.rank u = r → u ∉ Hk → D.rank u ≤ k →
        D.wtFracC wt' u = D.wtFracC S.wt u from fun u hu hk' ↦ h (D.rank u) u rfl hu hk'
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro u hu huHk huk
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · obtain ⟨i, rfl⟩ := (D.rank_eq_zero_iff u).mp hu
        rw [D.wtFracC_sink, D.wtFracC_sink]
      · have hu_pos : 0 < D.rank u := hu ▸ hr_pos
        rw [D.wtFracC_of_rank_pos hwt'0 hrank' hu_pos,
          D.wtFracC_of_rank_pos S.wt_nonneg S.rank_lt_of_wt_pos hu_pos]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [hwt_le_k_eq u huHk huk w]
        by_cases hwt : 0 < S.wt u w
        · have hwrank : D.rank w < D.rank u := S.rank_lt_of_wt_pos hwt
          have hwHk : w ∉ Hk := fun hm ↦ by
            have := ((hHk_mem w).mp hm).1; omega
          rw [ih (D.rank w) (hu ▸ hwrank) w rfl hwHk (by omega)]
        · have h0 : S.wt u w = 0 := le_antisymm (not_lt.mp hwt) (S.wt_nonneg u w)
          simp [h0]
  have hfracC_gt_k : ∀ u, k < D.rank u → (1 - ε) • D.wtFracC S.wt u ≤ D.wtFracC wt' u := by
    have h1e_sub_pos : 0 < 1 - ε := D.one_sub_eps_pos hε hroot
    suffices h : ∀ r : ℕ, ∀ u : D.V, D.rank u = r → k < D.rank u →
        (1 - ε) • D.wtFracC S.wt u ≤ D.wtFracC wt' u from fun u hu ↦ h (D.rank u) u rfl hu
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro u hu huk
      have hu_pos : 0 < D.rank u := by omega
      have huHk : u ∉ Hk := fun hm ↦ by have := ((hHk_mem u).mp hm).1; omega
      rw [D.wtFracC_of_rank_pos hwt'0 hrank' hu_pos,
        D.wtFracC_of_rank_pos S.wt_nonneg S.rank_lt_of_wt_pos hu_pos]
      have hv_sum {v : D.V} (hv : v ∈ Hk) :
          ∑ w ∈ Finset.univ \ Hk, S.wt v w • D.wtFracC wt' w = D.wtFracC S.wt v := by
        rw [D.wtFracC_of_rank_pos S.wt_nonneg S.rank_lt_of_wt_pos (hHk_pos hv)]
        have hadd := Finset.sum_sdiff (Finset.subset_univ Hk)
          (f := fun w ↦ S.wt v w • D.wtFracC S.wt w)
        have hzero : ∑ w ∈ Hk, S.wt v w • D.wtFracC S.wt w = 0 :=
          Finset.sum_eq_zero fun w hw ↦ by simp [hwt_Hk_Hk hv hw]
        rw [hzero, add_zero] at hadd
        rw [← hadd]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hwHk : w ∉ Hk := (Finset.mem_sdiff.mp hw).2
        by_cases hwt : 0 < S.wt v w
        · have hwrank : D.rank w ≤ k := by
            have := S.rank_lt_of_wt_pos hwt
            have := ((hHk_mem v).mp hv).1
            omega
          rw [hfracC_le_k w hwHk hwrank]
        · have h0 : S.wt v w = 0 := le_antisymm (not_lt.mp hwt) (S.wt_nonneg v w)
          simp [h0]
      intro j
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      have hsplit' :
          (∑ w : D.V, wt' u w * D.wtFracC wt' w j) =
            (∑ w ∈ Finset.univ \ Hk, S.wt u w * D.wtFracC wt' w j) +
              ∑ v ∈ Hk, α v * S.wt u v * D.wtFracC S.wt v j := by
        rw [← Finset.sum_sdiff (Finset.subset_univ Hk)]
        have hzero : ∑ w ∈ Hk, wt' u w * D.wtFracC wt' w j = 0 :=
          Finset.sum_eq_zero fun w hw ↦ by simp [wt', Or.inr hw]
        rw [hzero, add_zero]
        have heq :
            (∑ w ∈ Finset.univ \ Hk, wt' u w * D.wtFracC wt' w j) =
              ∑ w ∈ Finset.univ \ Hk,
                (S.wt u w + ∑ v ∈ Hk, α v * S.wt u v * S.wt v w) * D.wtFracC wt' w j := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hwHk : w ∉ Hk := (Finset.mem_sdiff.mp hw).2
          simp [wt', huHk, hwHk]
        rw [heq]
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvj := congrFun (hv_sum hv) j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hvj
        rw [← hvj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ by ring
      rw [hsplit']
      have hterm1 :
          (1 - ε) * (∑ w ∈ Finset.univ \ Hk, S.wt u w * D.wtFracC S.wt w j) ≤
            ∑ w ∈ Finset.univ \ Hk, S.wt u w * D.wtFracC wt' w j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun w hw ↦ ?_
        have hwHk : w ∉ Hk := (Finset.mem_sdiff.mp hw).2
        by_cases hwt : 0 < S.wt u w
        · have hwrank : D.rank w < D.rank u := S.rank_lt_of_wt_pos hwt
          by_cases hwk : k < D.rank w
          · have hih := ih (D.rank w) (hu ▸ hwrank) w rfl hwk j
            simp only [Pi.smul_apply, smul_eq_mul] at hih
            calc
              (1 - ε) * (S.wt u w * D.wtFracC S.wt w j) =
                  S.wt u w * ((1 - ε) * D.wtFracC S.wt w j) := by ring
              _ ≤ S.wt u w * D.wtFracC wt' w j := mul_le_mul_of_nonneg_left hih hwt.le
          · rw [hfracC_le_k w hwHk (not_lt.mp hwk)]
            have hnonneg : 0 ≤ S.wt u w * D.wtFracC S.wt w j :=
              mul_nonneg hwt.le (D.wtFracC_nonneg hA S.wt_nonneg S.rank_lt_of_wt_pos w j)
            have hle1 : 1 - ε ≤ 1 := by linarith
            calc
              (1 - ε) * (S.wt u w * D.wtFracC S.wt w j) ≤
                  1 * (S.wt u w * D.wtFracC S.wt w j) :=
                mul_le_mul_of_nonneg_right hle1 hnonneg
              _ = S.wt u w * D.wtFracC S.wt w j := one_mul _
        · have h0 : S.wt u w = 0 := le_antisymm (not_lt.mp hwt) (S.wt_nonneg u w)
          simp [h0]
      have hterm2 :
          (1 - ε) * (∑ v ∈ Hk, S.wt u v * D.wtFracC S.wt v j) ≤
            ∑ v ∈ Hk, α v * S.wt u v * D.wtFracC S.wt v j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hnonneg : 0 ≤ S.wt u v * D.wtFracC S.wt v j :=
          mul_nonneg (S.wt_nonneg u v)
            (D.wtFracC_nonneg hA S.wt_nonneg S.rank_lt_of_wt_pos v j)
        calc
          (1 - ε) * (S.wt u v * D.wtFracC S.wt v j) ≤
              α v * (S.wt u v * D.wtFracC S.wt v j) :=
            mul_le_mul_of_nonneg_right (h1_sub_le_α hv) hnonneg
          _ = α v * S.wt u v * D.wtFracC S.wt v j := by ring
      have hsplit_orig := Finset.sum_sdiff (Finset.subset_univ Hk)
        (f := fun w ↦ S.wt u w * D.wtFracC S.wt w j)
      rw [← hsplit_orig, mul_add]
      exact add_le_add hterm1 hterm2
  refine
    { wt := wt'
      wt_nonneg := hwt'0
      rank_lt_of_wt_pos := hrank'
      elim_of_gt := fun v hgt hhv ↦ ?_
      δ_step_of_active := fun {v} hv hact ↦ ?_
      loss_le_one := fun v hv1 hnot ↦ ?_
      loss_gt_one := fun v hv1 hnot ↦ ?_ }
  · by_cases hvHk : v ∈ Hk
    · exact ⟨fun u ↦ by simp [wt', Or.inr hvHk], fun w ↦ by simp [wt', Or.inl hvHk]⟩
    · have hne : D.rank v ≠ k := fun heq ↦ hvHk ((hHk_mem v).mpr ⟨heq, hhv⟩)
      have hgt_k : k < D.rank v := by omega
      obtain ⟨hin, hout⟩ := S.elim_of_gt v hgt_k hhv
      refine ⟨fun u ↦ ?_, fun w ↦ ?_⟩
      · dsimp only [wt']; split_ifs
        · rfl
        · simp [hin u, hin]
      · dsimp only [wt']; split_ifs
        · rfl
        · simp [hout w, hout]
  · have hvHk : v ∉ Hk := fun hm ↦ by
      rcases (hHk_mem v).mp hm with ⟨hrk, hhv⟩
      rcases hact with hnot | hle
      · exact hnot hhv
      · omega
    have hact_k : ¬ D.IsHeavy ε v ∨ D.rank v ≤ k := by
      rcases hact with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by omega)
    rw [hδ_eq v hvHk]
    exact S.δ_step_of_active hv hact_k
  · have hvHk : v ∉ Hk := fun hm ↦ hnot ((hHk_mem v).mp hm).2
    rw [hfracC_le_k v hvHk (hv1.trans hk)]
    exact S.loss_le_one v hv1 hnot
  · by_cases hgt_k : k < D.rank v
    · have hexp : D.rank v - 1 - min (k - 1) (D.rank v - 1) =
          (D.rank v - 1 - min k (D.rank v - 1)) + 1 := by omega
      have hih := S.loss_gt_one v hv1 hnot
      have hstep := hfracC_gt_k v hgt_k
      intro j
      have h1 := hih j
      have h2 := hstep j
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
      rw [hexp, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left h1 (D.one_sub_eps_pos hε hroot).le).trans h2
    · have hvHk : v ∉ Hk := fun hm ↦ hnot ((hHk_mem v).mp hm).2
      have hexp : min (k - 1) (D.rank v - 1) = min k (D.rank v - 1) := by omega
      rw [hfracC_le_k v hvHk (not_lt.mp hgt_k), hexp]
      exact S.loss_gt_one v hv1 hnot

private noncomputable def elimAllHeavy (D : DerivationDAG A t) (hA : ∀ i j, 0 ≤ A i j)
    {ε : ℝ} (hε : 0 < ε) (hroot : (D.δ D.root : ℝ) < 1 / ε) :
    ∀ k : ℕ, k ≤ t → ElimState D ε (t - k)
  | 0, _ => by
    rw [Nat.sub_zero]
    exact D.initElimState ε
  | k + 1, hk => by
    have hk_le : k ≤ t := Nat.le_of_succ_le hk
    have hpos : 1 ≤ t - k := by omega
    have hsub : t - (k + 1) = t - k - 1 := by omega
    rw [hsub]
    exact D.elimRankLevel hA hε hroot hpos (D.elimAllHeavy hA hε hroot k hk_le)

private noncomputable def elimStateZero (D : DerivationDAG A t) (hA : ∀ i j, 0 ≤ A i j)
    {ε : ℝ} (hε : 0 < ε) (hroot : (D.δ D.root : ℝ) < 1 / ε) : ElimState D ε 0 := by
  have h := D.elimAllHeavy hA hε hroot t le_rfl
  rwa [Nat.sub_self] at h

private noncomputable def buildReducedC (D : DerivationDAG A t) {ε : ℝ}
    [DecidablePred (D.IsHeavy ε)]
    (wt : {v : D.V // ¬ D.IsHeavy ε v} → {v : D.V // ¬ D.IsHeavy ε v} → ℝ) :
    {v : D.V // ¬ D.IsHeavy ε v} → (n → ℤ) :=
  WellFounded.fix (InvImage.wf (fun v : {v : D.V // ¬ D.IsHeavy ε v} ↦ D.rank v.1)
      Nat.lt_wfRel.wf) fun v rec ↦
    if D.rank v.1 = 0 then
      0
    else
      fun j ↦ ⌊∑ w : {v : D.V // ¬ D.IsHeavy ε v},
        if hw : D.rank w.1 < D.rank v.1 then
          wt v w * (if h0 : D.rank w.1 = 0 then
            A (Classical.choose ((D.rank_eq_zero_iff w.1).mp h0)) j
          else (rec w hw j : ℝ))
        else 0⌋

private lemma buildReducedC_nonneg (D : DerivationDAG A t) (hA : ∀ i j, 0 ≤ A i j) {ε : ℝ}
    [DecidablePred (D.IsHeavy ε)]
    {wt : {v : D.V // ¬ D.IsHeavy ε v} → {v : D.V // ¬ D.IsHeavy ε v} → ℝ}
    (hwt0 : ∀ u w, 0 ≤ wt u w) (v : {v : D.V // ¬ D.IsHeavy ε v}) :
    0 ≤ D.buildReducedC wt v := by
  classical
  suffices h : ∀ r : ℕ, ∀ u : {v : D.V // ¬ D.IsHeavy ε v},
      D.rank u.1 = r → 0 ≤ D.buildReducedC wt u from h (D.rank v.1) v rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro u hu
    rw [buildReducedC, WellFounded.fix_eq]
    by_cases h0 : D.rank u.1 = 0
    · rw [ite_eq_left h0]
    · rw [ite_eq_right h0]
      intro j
      refine Int.floor_nonneg.mpr (Finset.sum_nonneg fun w _ ↦ ?_)
      by_cases hw : D.rank w.1 < D.rank u.1
      · rw [dite_eq_left hw]
        refine mul_nonneg (hwt0 u w) ?_
        by_cases hw0 : D.rank w.1 = 0
        · rw [dite_eq_left hw0]
          exact hA _ j
        · rw [dite_eq_right hw0]
          exact_mod_cast ih (D.rank w.1) (hu ▸ hw) w rfl j
      · rw [dite_eq_right hw]

private lemma buildReducedC_step (D : DerivationDAG A t) {ε : ℝ} [DecidablePred (D.IsHeavy ε)]
    {wt : {v : D.V // ¬ D.IsHeavy ε v} → {v : D.V // ¬ D.IsHeavy ε v} → ℝ}
    (hwt0 : ∀ u w, 0 ≤ wt u w)
    (hrank : ∀ {u w}, 0 < wt u w → D.rank w.1 < D.rank u.1)
    {v : {v : D.V // ¬ D.IsHeavy ε v}} (hv : 0 < D.rank v.1) (j : n) :
    (D.buildReducedC wt v j : ℝ) ≤ ∑ w : {v : D.V // ¬ D.IsHeavy ε v}, wt v w *
      (if h0 : D.rank w.1 = 0 then A (Classical.choose ((D.rank_eq_zero_iff w.1).mp h0)) j
        else (D.buildReducedC wt w j : ℝ)) := by
  classical
  rw [buildReducedC, WellFounded.fix_eq, ite_eq_right hv.ne']
  refine (Int.floor_le _).trans_eq (Finset.sum_congr rfl fun w _ ↦ ?_)
  by_cases hw : D.rank w.1 < D.rank v.1
  · rw [dite_eq_left hw]
  · rw [dite_eq_right hw]
    have h0 : wt v w = 0 := by
      by_contra hne
      exact hw (hrank (lt_of_le_of_ne (hwt0 v w) (Ne.symm hne)))
    simp [h0]

/-- Non-heavy arc weights `reducedWt u w` after eliminating all heavy nodes of `D`. -/
noncomputable def reducedWt (D : DerivationDAG A t) (hA : ∀ i j, 0 ≤ A i j)
    {ε : ℝ} (hε : 0 < ε) (hroot : (D.δ D.root : ℝ) < 1 / ε) :
    {v : D.V // ¬ D.IsHeavy ε v} → {v : D.V // ¬ D.IsHeavy ε v} → ℝ :=
  fun u w ↦ (D.elimStateZero hA hε hroot).wt u.1 w.1

/-- Integer normal vectors `reducedC v` derived in the reduced DAG after eliminating heavy nodes. -/
noncomputable def reducedC (D : DerivationDAG A t) (hA : ∀ i j, 0 ≤ A i j)
    {ε : ℝ} [DecidablePred (D.IsHeavy ε)] (hε : 0 < ε) (hroot : (D.δ D.root : ℝ) < 1 / ε) :
    {v : D.V // ¬ D.IsHeavy ε v} → (n → ℤ) :=
  D.buildReducedC (D.reducedWt hA hε hroot)

/-- Arc weights `reducedWt u w` after heavy-node elimination are nonnegative. -/
lemma reducedWt_nonneg (D : DerivationDAG A t) (hA : ∀ i j, 0 ≤ A i j)
    {ε : ℝ} (hε : 0 < ε) (hroot : (D.δ D.root : ℝ) < 1 / ε)
    (u w : {v : D.V // ¬ D.IsHeavy ε v}) : 0 ≤ D.reducedWt hA hε hroot u w :=
  (D.elimStateZero hA hε hroot).wt_nonneg u.1 w.1

/-- Positive-weight arcs in `reducedWt` strictly decrease vertex rank. -/
lemma rank_lt_of_reducedWt_pos (D : DerivationDAG A t) (hA : ∀ i j, 0 ≤ A i j)
    {ε : ℝ} (hε : 0 < ε) (hroot : (D.δ D.root : ℝ) < 1 / ε)
    {u w : {v : D.V // ¬ D.IsHeavy ε v}} (h : 0 < D.reducedWt hA hε hroot u w) :
    D.rank w.1 < D.rank u.1 :=
  (D.elimStateZero hA hε hroot).rank_lt_of_wt_pos h

/-- Rank-`0` surviving vertices correspond bijectively to original sinks. -/
lemma reduced_rank_eq_zero_iff (D : DerivationDAG A t) {ε : ℝ}
    (hroot : (D.δ D.root : ℝ) < 1 / ε) (v : {v : D.V // ¬ D.IsHeavy ε v}) :
    D.rank v.1 = 0 ↔ v ∈ Set.range
      (⟨fun i ↦ ⟨D.sink i, D.not_isHeavy_sink hroot i⟩,
        fun _ _ h ↦ D.sink.injective (congrArg Subtype.val h)⟩ :
          m ↪ {v : D.V // ¬ D.IsHeavy ε v}) := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := (D.rank_eq_zero_iff v.1).mp h0
    exact ⟨i, Subtype.ext hi⟩
  · rintro ⟨i, rfl⟩
    exact (D.rank_eq_zero_iff (D.sink i)).mpr ⟨i, rfl⟩

/-- Integer normal vectors `reducedC v` are coordinatewise nonnegative. -/
lemma reducedC_nonneg (D : DerivationDAG A t) (hA : ∀ i j, 0 ≤ A i j)
    {ε : ℝ} [DecidablePred (D.IsHeavy ε)] (hε : 0 < ε) (hroot : (D.δ D.root : ℝ) < 1 / ε)
    (v : {v : D.V // ¬ D.IsHeavy ε v}) : 0 ≤ D.reducedC hA hε hroot v :=
  D.buildReducedC_nonneg hA (D.reducedWt_nonneg hA hε hroot) v

/-- Each non-sink vertex satisfies the CG rounding step under `reducedWt` and `reducedC`. -/
lemma reducedC_step (D : DerivationDAG A t) (hA : ∀ i j, 0 ≤ A i j)
    {ε : ℝ} [DecidablePred (D.IsHeavy ε)] (hε : 0 < ε) (hroot : (D.δ D.root : ℝ) < 1 / ε)
    {v : {v : D.V // ¬ D.IsHeavy ε v}} (hv : 0 < D.rank v.1) (j : n) :
    (D.reducedC hA hε hroot v j : ℝ) ≤
      ∑ w : {v : D.V // ¬ D.IsHeavy ε v}, D.reducedWt hA hε hroot v w *
        (if h0 : D.rank w.1 = 0 then
          A (Classical.choose ((D.reduced_rank_eq_zero_iff hroot w).mp h0)) j
        else (D.reducedC hA hε hroot w j : ℝ)) := by
  classical
  refine (D.buildReducedC_step (D.reducedWt_nonneg hA hε hroot)
    (D.rank_lt_of_reducedWt_pos hA hε hroot) hv j).trans_eq (Finset.sum_congr rfl fun w _ ↦ ?_)
  by_cases h0 : D.rank w.1 = 0
  · rw [dite_eq_left h0, dite_eq_left h0]
    congr 2
    refine D.sink.injective ?_
    have h1 := Classical.choose_spec ((D.rank_eq_zero_iff w.1).mp h0)
    have h2 : D.sink (Classical.choose ((D.reduced_rank_eq_zero_iff hroot w).mp h0)) = w.1 :=
      congrArg Subtype.val (Classical.choose_spec ((D.reduced_rank_eq_zero_iff hroot w).mp h0))
    exact h1.trans h2.symm
  · rw [dite_eq_right h0, dite_eq_right h0]
    rfl

/-- Each non-sink surviving vertex preserves its exact integer right-hand side `D.δ v.1`. -/
lemma reducedDelta_step (D : DerivationDAG A t) (hA : ∀ i j, 0 ≤ A i j)
    {ε : ℝ} [DecidablePred (D.IsHeavy ε)] (hε : 0 < ε) (hroot : (D.δ D.root : ℝ) < 1 / ε)
    {v : {v : D.V // ¬ D.IsHeavy ε v}} (hv : 0 < D.rank v.1) :
    D.δ v.1 = ⌊∑ w : {v : D.V // ¬ D.IsHeavy ε v},
      D.reducedWt hA hε hroot v w * (D.δ w.1 : ℝ)⌋ := by
  classical
  let S0 := D.elimStateZero hA hε hroot
  have hact := S0.δ_step_of_active hv (Or.inl v.2)
  rw [hact]
  congr 1
  let H : Finset D.V := Finset.univ.filter (D.IsHeavy ε)
  have hsum_sdiff := Finset.sum_sdiff (Finset.subset_univ H)
    (f := fun w : D.V ↦ S0.wt v.1 w * (D.δ w : ℝ))
  have hzero : ∑ w ∈ H, S0.wt v.1 w * (D.δ w : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hwhv : D.IsHeavy ε w := (Finset.mem_filter.mp hw).2
    have hwpos : 0 < D.rank w := D.rank_pos_of_isHeavy hroot hwhv
    rw [(S0.elim_of_gt w hwpos hwhv).1 v.1, zero_mul]
  rw [hzero, add_zero] at hsum_sdiff
  rw [← hsum_sdiff]
  symm
  refine Finset.sum_bij (fun (w : {v : D.V // ¬ D.IsHeavy ε v}) _ ↦ w.1)
    (fun w _ ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [H, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
    exact w.2
  · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, H] at hw
    exact ⟨⟨w, hw⟩, Finset.mem_univ _, rfl⟩

/-- The reduced derivation DAG obtained by eliminating all heavy nodes (`1 / ε ≤ δ v`) in
decreasing order of rank `k = t, t - 1, ..., 1`. -/
@[expose] noncomputable def reducedDAG (D : DerivationDAG A t) (hA : ∀ i j, 0 ≤ A i j)
    {ε : ℝ} (hε : 0 < ε) (hroot : (D.δ D.root : ℝ) < 1 / ε) : DerivationDAG A t := by
  classical
  exact
    { V := {v : D.V // ¬ D.IsHeavy ε v}
      wt := D.reducedWt hA hε hroot
      rank v := D.rank v.1
      sink := ⟨fun i ↦ ⟨D.sink i, D.not_isHeavy_sink hroot i⟩,
        fun _ _ h ↦ D.sink.injective (congrArg Subtype.val h)⟩
      root := ⟨D.root, not_le.mpr hroot⟩
      c := D.reducedC hA hε hroot
      δ v := D.δ v.1
      wt_nonneg := D.reducedWt_nonneg hA hε hroot
      rank_lt_of_wt_pos := D.rank_lt_of_reducedWt_pos hA hε hroot
      rank_le v := D.rank_le v.1
      rank_eq_zero_iff := D.reduced_rank_eq_zero_iff hroot
      rank_root := D.rank_root
      c_nonneg := D.reducedC_nonneg hA hε hroot
      δ_pos v := D.δ_pos v.1
      δ_sink i := D.δ_sink i
      c_step := D.reducedC_step hA hε hroot
      δ_step := D.reducedDelta_step hA hε hroot }

/-- Every node `v` in `D.reducedDAG hA hε hroot` is non-heavy (`(δ' v : ℝ) < 1 / ε`). -/
theorem not_isHeavy_reducedDAG (D : DerivationDAG A t) (hA : ∀ i j, 0 ≤ A i j)
    {ε : ℝ} (hε : 0 < ε) (hroot : (D.δ D.root : ℝ) < 1 / ε)
    (v : (D.reducedDAG hA hε hroot).V) :
    ¬ (D.reducedDAG hA hε hroot).IsHeavy ε v :=
  (v.2 : ¬ (D.reducedDAG hA hε hroot).IsHeavy ε v)

/-- Eliminating heavy nodes leaves `δ v` unchanged on every surviving vertex `v`. -/
@[simp]
theorem δ_reducedDAG (D : DerivationDAG A t) (hA : ∀ i j, 0 ≤ A i j)
    {ε : ℝ} (hε : 0 < ε) (hroot : (D.δ D.root : ℝ) < 1 / ε)
    (v : (D.reducedDAG hA hε hroot).V) :
    (D.reducedDAG hA hε hroot).δ v = D.δ v.1 := rfl

private lemma fracC_reducedDAG_eq_wtFracC (D : DerivationDAG A t) (hA : ∀ i j, 0 ≤ A i j)
    {ε : ℝ} (hε : 0 < ε) (hroot : (D.δ D.root : ℝ) < 1 / ε)
    (v : (D.reducedDAG hA hε hroot).V) :
    (D.reducedDAG hA hε hroot).fracC v = D.wtFracC (D.elimStateZero hA hε hroot).wt v.1 := by
  classical
  let S0 := D.elimStateZero hA hε hroot
  let D' := D.reducedDAG hA hε hroot
  suffices h : ∀ r : ℕ, ∀ u : D'.V, D.rank u.1 = r → D'.fracC u = D.wtFracC S0.wt u.1 from
    h (D.rank v.1) v rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro u hu
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · obtain ⟨i, hi⟩ := (D.rank_eq_zero_iff u.1).mp hu
      have hui : u = D'.sink i := Subtype.ext hi.symm
      rw [hui, D'.fracC_sink]
      change A i = D.wtFracC S0.wt (D.sink i)
      rw [D.wtFracC_sink]
    · have hu_pos : 0 < D.rank u.1 := hu ▸ hr_pos
      rw [D'.fracC_of_rank_pos hu_pos,
        D.wtFracC_of_rank_pos S0.wt_nonneg S0.rank_lt_of_wt_pos hu_pos]
      let H : Finset D.V := Finset.univ.filter fun w : D.V ↦ D.IsHeavy ε w
      have hsum_sdiff := Finset.sum_sdiff (Finset.subset_univ H)
        (f := fun w : D.V ↦ S0.wt u.1 w • D.wtFracC S0.wt w)
      have hzero : ∑ w ∈ H, S0.wt u.1 w • D.wtFracC S0.wt w = 0 := by
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        have hwhv : D.IsHeavy ε w := (Finset.mem_filter.mp hw).2
        have hwpos : 0 < D.rank w := D.rank_pos_of_isHeavy hroot hwhv
        rw [(S0.elim_of_gt w hwpos hwhv).1 u.1, zero_smul]
      rw [hzero, add_zero] at hsum_sdiff
      rw [← hsum_sdiff]
      refine Finset.sum_bij (fun (w : D'.V) _ ↦ w.1) (fun w _ ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_) (fun w _ ↦ ?_)
      · simp only [H, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
        exact w.2
      · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, H] at hw
        exact ⟨⟨w, hw⟩, Finset.mem_univ _, rfl⟩
      · by_cases hwt : 0 < S0.wt u.1 w.1
        · rw [ih (D.rank w.1) (hu ▸ S0.rank_lt_of_wt_pos hwt) w rfl]
          rfl
        · have h0 : S0.wt u.1 w.1 = 0 := le_antisymm (not_lt.mp hwt) (S0.wt_nonneg u.1 w.1)
          change D'.wt u w • D'.fracC w = S0.wt u.1 w.1 • D.wtFracC S0.wt w.1
          have h0' : D'.wt u w = 0 := h0
          simp [h0, h0']

/-- **Heavy-node elimination loss control (rank `≤ 1` case).** For every surviving node `v` with
`D.rank v.1 ≤ 1`, heavy-node elimination preserves `fracC` identically. -/
theorem fracC_reducedDAG_of_rank_le_one (D : DerivationDAG A t) (hA : ∀ i j, 0 ≤ A i j)
    {ε : ℝ} (hε : 0 < ε) (hroot : (D.δ D.root : ℝ) < 1 / ε)
    (v : (D.reducedDAG hA hε hroot).V) (hv : D.rank v.1 ≤ 1) :
    (D.reducedDAG hA hε hroot).fracC v = D.fracC v.1 := by
  rw [D.fracC_reducedDAG_eq_wtFracC hA hε hroot v]
  exact (D.elimStateZero hA hε hroot).loss_le_one v.1 hv v.2

/-- **Heavy-node elimination loss control (rank `> 1` case).** For every surviving node `v` with
`1 < D.rank v.1`, heavy-node elimination retains at least a `(1 - ε) ^ (rank v - 1)` fraction of
`D.fracC v.1`. -/
theorem pow_smul_fracC_le_reducedDAG (D : DerivationDAG A t) (hA : ∀ i j, 0 ≤ A i j)
    {ε : ℝ} (hε : 0 < ε) (hroot : (D.δ D.root : ℝ) < 1 / ε)
    (v : (D.reducedDAG hA hε hroot).V) (hv : 1 < D.rank v.1) :
    (1 - ε) ^ (D.rank v.1 - 1) • D.fracC v.1 ≤ (D.reducedDAG hA hε hroot).fracC v := by
  rw [D.fracC_reducedDAG_eq_wtFracC hA hε hroot v]
  have hloss := (D.elimStateZero hA hε hroot).loss_gt_one v.1 hv v.2
  simpa using hloss

/-- **Root loss-control estimate (`1 ≤ t`).** At the root of `D.reducedDAG hA hε hroot`,
`(1 - ε) ^ (t - 1) • (fun j ↦ (D.c D.root j : ℝ)) ≤ reducedDAG.fracC reducedDAG.root`. -/
theorem pow_smul_c_root_le_fracC_reducedDAG_root (D : DerivationDAG A t) (hA : ∀ i j, 0 ≤ A i j)
    {ε : ℝ} (hε : 0 < ε) (hroot : (D.δ D.root : ℝ) < 1 / ε) (ht : 1 ≤ t) :
    (1 - ε) ^ (t - 1) • (fun j ↦ (D.c D.root j : ℝ)) ≤
      (D.reducedDAG hA hε hroot).fracC (D.reducedDAG hA hε hroot).root := by
  have h1e_pos : 0 < 1 - ε := D.one_sub_eps_pos hε hroot
  have hc_le : (fun j ↦ (D.c D.root j : ℝ)) ≤ D.fracC D.root :=
    D.c_le_fracC (D.rank_root.symm ▸ ht)
  have hpow_le : (1 - ε) ^ (t - 1) • (fun j ↦ (D.c D.root j : ℝ)) ≤
      (1 - ε) ^ (t - 1) • D.fracC D.root := fun j ↦
    mul_le_mul_of_nonneg_left (hc_le j) (pow_nonneg h1e_pos.le (t - 1))
  refine hpow_le.trans ?_
  rcases eq_or_lt_of_le ht with rfl | ht_gt
  · simp only [Nat.sub_self, pow_zero, one_smul]
    have hrank_le : D.rank ((D.reducedDAG hA hε hroot).root).1 ≤ 1 := by
      change D.rank D.root ≤ 1
      rw [D.rank_root]
    exact le_of_eq (D.fracC_reducedDAG_of_rank_le_one hA hε hroot
      (D.reducedDAG hA hε hroot).root hrank_le).symm
  · have hrank_gt : 1 < D.rank ((D.reducedDAG hA hε hroot).root).1 := by
      change 1 < D.rank D.root
      rw [D.rank_root]
      exact ht_gt
    have hbound := D.pow_smul_fracC_le_reducedDAG hA hε hroot
      (D.reducedDAG hA hε hroot).root hrank_gt
    change (1 - ε) ^ (D.rank D.root - 1) • D.fracC D.root ≤
      (D.reducedDAG hA hε hroot).fracC (D.reducedDAG hA hε hroot).root at hbound
    rwa [D.rank_root] at hbound

end DerivationDAG

end HeavyElimination

end Papers.arxiv_2607_09222

