module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Zheng, Yaoran Yang, Yutong Zhang, Haode
   Yan, Maosheng Xiong, "Counterexamples to Charpin's Conjecture on BCH codes", arXiv:2607.28741
   (v3), https://arxiv.org/abs/2607.28741v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28741.MainDeltaCosets
public import Papers.arxiv_2607_28741.PuncturedGRM

import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Papers.arxiv_2607_28741.AxWeightMod
import Papers.arxiv_2607_28741.KasamiLin
import TauCeti.InformationTheory.Coding.MinimumDistance.Operations

/-!
# Proof of Theorem 1 (Steps 2–4), Disproof of Charpin's Conjecture, and Section V Remarks

This module completes the formalization of Section I (Theorem 1 `\label{mainth}`, Eq. 1
`\label{1:gapb}`, and the disproof of Charpin's conjecture), Section IV Steps 2–4 (Eqs. 14–18,
including the exact binary minimum distance `\label{maineq3}`), and Section V
of Run Zheng, Yaoran Yang, Yutong Zhang, Haode Yan, and Maosheng Xiong, *Counterexamples to
Charpin's Conjecture on BCH codes* (`arXiv:2607.28741v3`):

1. **Embedding in $\mathrm{PGRM}_q(3, m)$ (Section IV, Step 2)**:
   * `pgrmDefiningSet_subset_bchDefiningSet`, `bchCode_le_pgrmCyclicCode`,
     `bchCode_le_map_puncturedGRMCode`, and `mem_puncturedGRMCode_of_mem_bchCode`
     (Eq. 14 `\label{contain}`): $\mathcal{C}_{(q,m,\delta)} \subseteq \mathrm{PGRM}_q(3, m)$ both
     as cyclic codes and directly into canonical `puncturedGRMCode F 3 m` along `pgrmCoordEquiv`.
2. **Minimum distance lower bound (Section IV, Step 3)**:
   * `mainDelta_add_pow_le_hammingNorm` and `mainDelta_add_pow_le_hammingMinDist`
     (Theorem 1 `\label{mainth}`, Eq. 1 `\label{1:gapb}`):
     $d(\mathcal{C}_{(q,m,\delta)}) \ge \delta + q^s$.
3. **Exact binary minimum distance (Section IV, Step 4) and full Theorem 1**:
   * `hammingMinDist_bchCode_mainDelta_add_pow_of_card_eq_two` and
     `hammingMinDist_bchCode_mainDelta_of_card_eq_two` (Eq. 18 `\label{maineq3}`):
     for $q = 2$, $d(\mathcal{C}_{(2,m,\delta)}) = \delta + 2^s$.
   * `main_theorem` (Theorem 1 `\label{mainth}`): full 3-part statement combining
     $d_B(\mathcal{C}_{(q,m,\delta)}) = \delta$, $d(\mathcal{C}_{(q,m,\delta)}) \ge \delta + q^s$,
     and equality $d(\mathcal{C}_{(2,m,\delta)}) = \delta + 2^s$ when $q = 2$.
4. **Disproof of Charpin's conjecture and Section V subfamily bound**:
   * `pow_le_hammingMinDist_sub_boseDistance`, `pow_subfamily_le_hammingMinDist_sub_boseDistance`:
     $d - d_B \ge q^s \ge q^{\lfloor m/4 \rfloor}$ and, for $s = t - 1$,
     $d - d_B \ge q^{\lfloor (m-1)/3 \rfloor - 1}$.
   * `not_charpinConjecture`: for every finite field $F$, `¬ CharpinConjecture F`.

## Main declarations

* `Papers.arxiv_2607_28741.bchCode_le_pgrmCyclicCode`,
  `Papers.arxiv_2607_28741.bchCode_le_map_puncturedGRMCode`
* `Papers.arxiv_2607_28741.mainDelta_add_pow_le_hammingMinDist`
* `Papers.arxiv_2607_28741.hammingMinDist_bchCode_mainDelta_of_card_eq_two`
* `Papers.arxiv_2607_28741.main_theorem`
* `Papers.arxiv_2607_28741.pow_subfamily_le_hammingMinDist_sub_boseDistance`
* `Papers.arxiv_2607_28741.not_charpinConjecture`

## Source correspondence

* Section I (Theorem 1 `\label{mainth}`, Equation (1) `\label{1:gapb}`), Section IV Steps 2–4
  (Equations (14)–(18)), and Section V
  of `arXiv:2607.28741v3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_28741

open Finset TauCeti

private lemma two_le_pow {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) : 2 ≤ q ^ m := by
  calc 2 ≤ q ^ 1 := by simp [hq]
  _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm

/-! ### 1. Embedding $\mathcal{C}_{(q,m,\delta)} \subseteq \mathrm{PGRM}_q(3, m)$ (Step 2) -/

/-- Defining set inclusion $T(\mathrm{PGRM}_q(3, m)) \subseteq T(\mathcal{C}_{(q,m,\delta)})$
in Section IV Step 2. -/
theorem pgrmDefiningSet_subset_bchDefiningSet {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m s : ℕ} (hm : 13 ≤ m) (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) :
    definingSet (Fintype.card F ^ m - 1) β (pgrmGenPoly F m β 3) ⊆
      definingSet (Fintype.card F ^ m - 1) β
        (bchGenPoly F β (mainDelta (Fintype.card F) m s)) := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hm1 : 1 ≤ m := by omega
  rw [definingSet_pgrmGenPoly hm1 hβ 3,
    definingSet_bchGenPoly hm1 hβ (le_of_lt (mainDelta_lt_pow_sub_one hq hm hus hst))]
  intro a ha
  rw [mem_pgrmDefiningSetSpec] at ha
  have hcl_lt : cosetLeader q m a < mainDelta q m s :=
    cosetLeader_lt_mainDelta_of_qWeight_lt hq hm hus hst ha.1.2 ha.2
  have hcl_pos : 0 < cosetLeader q m a := pos_cosetLeader_of_pos hq hm1 ha.1.1 ha.1.2
  refine Finset.mem_biUnion.mpr ⟨cosetLeader q m a, Finset.mem_Ico.mpr ⟨hcl_pos, hcl_lt⟩, ?_⟩
  rw [cyclotomicCosetNat_eq_of_mem hq hm1 (cosetLeader_mem hm1)]
  exact self_mem_cyclotomicCosetNat hm1 ha.1.2

/-- **Equation (14) (`\label{contain}`, Section IV Step 2)** on cyclic codes:
$\mathcal{C}_{(q,m,\delta)} \subseteq \mathrm{PGRM}_q(3, m)$. -/
theorem bchCode_le_pgrmCyclicCode {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m s : ℕ} (hm : 13 ≤ m) (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) :
    bchCode F m β (mainDelta (Fintype.card F) m s) ≤ pgrmCyclicCode F m β 3 := by
  have hm1 : 1 ≤ m := by omega
  have hpow : 2 ≤ Fintype.card F ^ m := two_le_pow Fintype.one_lt_card hm1
  have : NeZero (Fintype.card F ^ m - 1) := ⟨by omega⟩
  rw [bchCode_def, pgrmCyclicCode_def]
  exact (cyclicCodeOfGenPoly_le_iff_definingSet_subset hβ
    (bchGenPoly_dvd_X_pow_sub_one hβ _) (pgrmGenPoly_dvd_X_pow_sub_one hβ 3)).mpr
    (pgrmDefiningSet_subset_bchDefiningSet hm hus hst hβ)

/-- **Equation (14) (`\label{contain}`, Section IV Step 2)** into canonical `puncturedGRMCode`:
Under the coordinate bijection $\iota = \mathrm{pgrmCoordEquiv}\ F\ hm_1\ h\beta$,
$\mathcal{C}_{(q,m,\delta)}$ embeds as a subcode of the punctured generalized Reed–Muller code
`puncturedGRMCode F 3 m`. -/
theorem bchCode_le_map_puncturedGRMCode {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m s : ℕ} (hm : 13 ≤ m) (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) :
    bchCode F m β (mainDelta (Fintype.card F) m s) ≤
      (puncturedGRMCode F 3 m).map
        (LinearEquiv.funCongrLeft F F
          (pgrmCoordEquiv F (Nat.le_trans (by decide : 1 ≤ 13) hm) hβ)).toLinearMap := by
  rw [map_puncturedGRMCode_eq_pgrmCyclicCode]
  exact bchCode_le_pgrmCyclicCode hm hus hst hβ

/-- Codeword-level embedding of `bchCode` into canonical `puncturedGRMCode F 3 m` along
`pgrmCoordEquiv` (Equation (14) `\label{contain}`). -/
theorem mem_puncturedGRMCode_of_mem_bchCode {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m s : ℕ} (hm : 13 ≤ m) (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1))
    {c : Fin (Fintype.card F ^ m - 1) → F}
    (hc : c ∈ bchCode F m β (mainDelta (Fintype.card F) m s)) :
    (fun x ↦ c ((pgrmCoordEquiv F (Nat.le_trans (by decide : 1 ≤ 13) hm) hβ).symm x)) ∈
      puncturedGRMCode F 3 m :=
  (mem_pgrmCyclicCode_iff_mem_puncturedGRMCode
    (Nat.le_trans (by decide : 1 ≤ 13) hm) hβ 3 c).mp
    (bchCode_le_pgrmCyclicCode hm hus hst hβ hc)

/-! ### 2. Minimum Distance Lower Bound $d(\mathcal{C}_{(q,m,\delta)}) \ge \delta + q^s$ (Step 3) -/

private lemma mainDelta_add_eq_mul_pow {q m s : ℕ} (hq : 2 ≤ q) (hm : 13 ≤ m)
    (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) :
    ∃ k : ℕ, 1 ≤ k ∧ mainDelta q m s + q ^ s + 1 = k * q ^ ((m - 1) / 3) := by
  set u := m / 4; set t := (m - 1) / 3
  have ht_le : t ≤ m - 1 - u := by omega
  have hu_le : m - 1 - u ≤ m - 1 := by omega
  have hm1_le : m - 1 ≤ m := by omega
  have hpow_s_le : q ^ s < q ^ t := Nat.pow_lt_pow_right (by omega) hst
  have hpow_t_le : q ^ t ≤ q ^ (m - 1 - u) := Nat.pow_le_pow_right (by omega) ht_le
  have hpow_u_lt : 2 * q ^ (m - 1 - u) ≤ q ^ (m - 1) := by
    have h2 : q ^ ((m - 1 - u) + 1) ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ'] at h2; exact (Nat.mul_le_mul_right _ hq).trans h2
  have hpow_m1_lt : 2 * q ^ (m - 1) ≤ q ^ m := by
    rw [show m = (m - 1) + 1 by omega, pow_succ']; exact Nat.mul_le_mul_right _ hq
  have hsum_eq : mainDelta q m s + q ^ s + 1 = q ^ m - q ^ (m - 1) - q ^ (m - 1 - u) := by
    rw [mainDelta_def]
    change q ^ m - q ^ (m - 1) - q ^ (m - 1 - u) - q ^ s - 1 + q ^ s + 1 =
      q ^ m - q ^ (m - 1) - q ^ (m - 1 - u); omega
  have hdvd : q ^ t ∣ mainDelta q m s + q ^ s + 1 := by
    rw [hsum_eq]
    exact Nat.dvd_sub
      (Nat.dvd_sub (Nat.pow_dvd_pow q (ht_le.trans (hu_le.trans hm1_le)))
        (Nat.pow_dvd_pow q (ht_le.trans hu_le)))
      (Nat.pow_dvd_pow q ht_le)
  rcases hdvd with ⟨k, hk⟩
  refine ⟨k, ?_, hk.symm ▸ mul_comm (q ^ t) k⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [mul_zero] at hk; have : 0 < q ^ s := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)); omega
  · omega

/-- **Section IV, Step 3**: Every nonzero codeword $\mathbf{c} \in \mathcal{C}_{(q,m,\delta)}$
has Hamming weight $\mathrm{wt}(\mathbf{c}) \ge \delta + q^s$. -/
theorem mainDelta_add_pow_le_hammingNorm {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] {m s : ℕ} (hm : 13 ≤ m) (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3)
    {β : E} (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1))
    {c : Fin (Fintype.card F ^ m - 1) → F}
    (hc : c ∈ bchCode F m β (mainDelta (Fintype.card F) m s)) (hc0 : c ≠ 0) :
    mainDelta (Fintype.card F) m s + Fintype.card F ^ s ≤ hammingNorm c := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hm1 : 1 ≤ m := by omega
  have hδ_le_w : mainDelta (Fintype.card F) m s ≤ hammingNorm c :=
    le_hammingNorm_of_mem_bchCode hm1 hβ (le_trans (by decide) (two_le_mainDelta hq hm hus hst))
      hc hc0
  have hc_pgrm : c ∈ pgrmCyclicCode F m β 3 := bchCode_le_pgrmCyclicCode hm hus hst hβ hc
  have hq1 : 1 ≤ Fintype.card F - 1 := by omega
  have h3_lt : 3 < m * (Fintype.card F - 1) := by nlinarith
  have hmod := hammingNorm_mod_eq_zero_or_sub_one_of_mem_pgrmCyclicCode (by decide) h3_lt hβ hc_pgrm
  by_contra hlt
  have hw_lt : hammingNorm c < mainDelta (Fintype.card F) m s + Fintype.card F ^ s :=
    Nat.lt_of_not_ge hlt
  obtain ⟨k, hk1, hmul⟩ := mainDelta_add_eq_mul_pow hq hm hus hst
  have hpow_s_pos : 2 ≤ Fintype.card F ^ s := two_le_pow hq (by omega)
  have hpow_s_lt : 2 * Fintype.card F ^ s ≤ Fintype.card F ^ ((m - 1) / 3) := by
    have h1 : Fintype.card F ^ (s + 1) ≤ Fintype.card F ^ ((m - 1) / 3) :=
      Nat.pow_le_pow_right (by omega) hst
    rw [pow_succ'] at h1; exact (Nat.mul_le_mul_right _ hq).trans h1
  let r := (Fintype.card F ^ ((m - 1) / 3) - 1 - Fintype.card F ^ s) +
    (hammingNorm c - mainDelta (Fintype.card F) m s)
  have hr_pos : 0 < r := by
    change 0 < (Fintype.card F ^ ((m - 1) / 3) - 1 - Fintype.card F ^ s) +
      (hammingNorm c - mainDelta (Fintype.card F) m s); omega
  have hr_lt : r < Fintype.card F ^ ((m - 1) / 3) - 1 := by
    change (Fintype.card F ^ ((m - 1) / 3) - 1 - Fintype.card F ^ s) +
      (hammingNorm c - mainDelta (Fintype.card F) m s) < Fintype.card F ^ ((m - 1) / 3) - 1; omega
  have hw_eq : hammingNorm c = r + Fintype.card F ^ ((m - 1) / 3) * (k - 1) := by
    have hkt : k * Fintype.card F ^ ((m - 1) / 3) =
        Fintype.card F ^ ((m - 1) / 3) * (k - 1) + Fintype.card F ^ ((m - 1) / 3) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1]
      ring
    change hammingNorm c = (Fintype.card F ^ ((m - 1) / 3) - 1 - Fintype.card F ^ s) +
      (hammingNorm c - mainDelta (Fintype.card F) m s) +
      Fintype.card F ^ ((m - 1) / 3) * (k - 1); omega
  have hmod_eq : hammingNorm c % (Fintype.card F ^ ((m - 1) / 3)) = r := by
    rw [hw_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rcases hmod with h0 | h1 <;> omega

/-- **Theorem 1, Part 2 (`\label{mainth}`, Eq. 1 `\label{1:gapb}`)**:
$d(\mathcal{C}_{(q,m,\delta)}) \ge \delta + q^s$. -/
theorem mainDelta_add_pow_le_hammingMinDist {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] {m s : ℕ} (hm : 13 ≤ m) (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3)
    {β : E} (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) :
    mainDelta (Fintype.card F) m s + Fintype.card F ^ s ≤
      (bchCode F m β (mainDelta (Fintype.card F) m s) :
        Set (Fin (Fintype.card F ^ m - 1) → F)).hammingMinDist := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hne : bchCode F m β (mainDelta (Fintype.card F) m s) ≠ ⊥ :=
    bchCode_ne_bot (by omega) hβ (le_of_lt (mainDelta_lt_pow_sub_one hq hm hus hst))
  obtain ⟨x, hxC, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine (Set.le_hammingMinDist_iff
    ⟨0, (bchCode F m β (mainDelta (Fintype.card F) m s)).zero_mem, x, hxC, hx0.symm⟩).mpr
    fun a ha b hb hab ↦ ?_
  have hsub_mem : -a + b ∈ bchCode F m β (mainDelta (Fintype.card F) m s) :=
    (bchCode F m β (mainDelta (Fintype.card F) m s)).add_mem
      ((bchCode F m β (mainDelta (Fintype.card F) m s)).neg_mem ha) hb
  rw [hammingDist_eq_hammingNorm]
  exact mainDelta_add_pow_le_hammingNorm hm hus hst hβ hsub_mem (fun h ↦ hab (neg_add_eq_zero.mp h))

/-! ### 3. Step 4 ($q = 2$ Equality `\label{maineq3}`), Full Theorem 1, and Charpin Disproof -/

private lemma mainDelta_two_add_pow_eq {m s : ℕ} (hm : 13 ≤ m) (hus : m / 4 ≤ s)
    (hst : s < (m - 1) / 3) :
    mainDelta 2 m s + 2 ^ s = 2 ^ (m - 1 - 0) - 2 ^ (m - 1 - 0 - m / 4) - 1 := by
  set u := m / 4
  have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have h2u : 2 * 2 ^ (m - 1 - u) ≤ 2 ^ (m - 1) := by
    have h1 : 2 ^ ((m - 1 - u) + 1) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rwa [pow_succ'] at h1
  have h2s : 2 * 2 ^ s ≤ 2 ^ (m - 1 - u) := by
    have h1 : 2 ^ (s + 1) ≤ 2 ^ (m - 1 - u) := Nat.pow_le_pow_right (by decide) (by omega)
    rwa [pow_succ'] at h1
  have hs2 : 2 ≤ 2 ^ s := two_le_pow le_rfl (by omega)
  rw [mainDelta_def, Nat.sub_zero]
  change 2 ^ m - 2 ^ (m - 1) - 2 ^ (m - 1 - u) - 2 ^ s - 1 + 2 ^ s =
    2 ^ (m - 1) - 2 ^ (m - 1 - u) - 1
  omega

/-- **Section IV, Step 4 (Kasami–Lin specialization)**:
For $q = 2$, $d(\mathcal{C}_{(2, m, \delta + 2^s)}) = \delta + 2^s$. -/
theorem hammingMinDist_bchCode_mainDelta_add_pow_of_card_eq_two {F E : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Field E] [Algebra F E] (hq : Fintype.card F = 2) {m s : ℕ}
    (hm : 13 ≤ m) (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) :
    (bchCode F m β (mainDelta (Fintype.card F) m s + Fintype.card F ^ s) :
      Set (Fin (Fintype.card F ^ m - 1) → F)).hammingMinDist =
      mainDelta (Fintype.card F) m s + Fintype.card F ^ s := by
  have hd : mainDelta (Fintype.card F) m s + Fintype.card F ^ s =
      2 ^ (m - 1 - 0) - 2 ^ (m - 1 - 0 - m / 4) - 1 := by
    rw [hq]; exact mainDelta_two_add_pow_eq hm hus hst
  rw [hd]
  exact hammingMinDist_bchCode_kasamiLin hq (i := m / 4) (j := 0)
    (by omega) (by omega) (by omega) hβ

/-- **Section IV, Step 4**:
When $q = |F| = 2$, the minimum distance lower bound of Theorem 1 is attained with equality:
$$d(\mathcal{C}_{(2, m, \delta)}) = \delta + 2^s.$$ -/
theorem hammingMinDist_bchCode_mainDelta_of_card_eq_two {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Algebra F E] (hq : Fintype.card F = 2) {m s : ℕ}
    (hm : 13 ≤ m) (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) :
    (bchCode F m β (mainDelta (Fintype.card F) m s) :
      Set (Fin (Fintype.card F ^ m - 1) → F)).hammingMinDist =
      mainDelta (Fintype.card F) m s + Fintype.card F ^ s := by
  refine le_antisymm ?_ (mainDelta_add_pow_le_hammingMinDist hm hus hst hβ)
  set δ := mainDelta (Fintype.card F) m s
  set d' := δ + Fintype.card F ^ s
  have hd'_eq : (bchCode F m β d' : Set (Fin (Fintype.card F ^ m - 1) → F)).hammingMinDist = d' :=
    hammingMinDist_bchCode_mainDelta_add_pow_of_card_eq_two hq hm hus hst hβ
  have hd'_pos : 0 < d' := by
    have : 2 ≤ δ := two_le_mainDelta (hq ▸ le_rfl) hm hus hst
    omega
  have hnontriv : (bchCode F m β d' : Set (Fin (Fintype.card F ^ m - 1) → F)).Nontrivial :=
    Set.hammingMinDist_pos_iff.mp (hd'_eq.symm ▸ hd'_pos)
  have hsub : (bchCode F m β d' : Set (Fin (Fintype.card F ^ m - 1) → F)) ⊆
      (bchCode F m β δ : Set (Fin (Fintype.card F ^ m - 1) → F)) :=
    SetLike.coe_subset_coe.mpr (bchCode_antitone m β (Nat.le_add_right δ _))
  exact (Set.hammingMinDist_le_of_subset hnontriv hsub).trans_eq hd'_eq

/-- **Theorem 1 (`\label{mainth}`, Eq. 1 `\label{1:gapb}` and Eq. 18 `\label{maineq3}`)**:
Let $F$ be a finite field of order $q = |F|$, let $m \ge 13$, set $u = \lfloor m / 4 \rfloor$ and
$t = \lfloor (m - 1) / 3 \rfloor$, let $u \le s < t$, and let
$\delta = q^m - q^{m-1} - q^{m-1-u} - q^s - 1$. Then for any primitive $(q^m - 1)$-st root of
unity $\beta \in E$:
1. $d_B(\mathcal{C}_{(q,m,\delta)}) = \delta$,
2. $d(\mathcal{C}_{(q,m,\delta)}) \ge \delta + q^s$, and
3. when $q = 2$, $d(\mathcal{C}_{(2,m,\delta)}) = \delta + 2^s$. -/
theorem main_theorem {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E] [Algebra F E]
    {m s : ℕ} (hm : 13 ≤ m) (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) :
    boseDistance F m β (mainDelta (Fintype.card F) m s) = mainDelta (Fintype.card F) m s ∧
      mainDelta (Fintype.card F) m s + Fintype.card F ^ s ≤
        (bchCode F m β (mainDelta (Fintype.card F) m s) :
          Set (Fin (Fintype.card F ^ m - 1) → F)).hammingMinDist ∧
      (Fintype.card F = 2 →
        (bchCode F m β (mainDelta (Fintype.card F) m s) :
          Set (Fin (Fintype.card F ^ m - 1) → F)).hammingMinDist =
          mainDelta (Fintype.card F) m s + Fintype.card F ^ s) :=
  ⟨boseDistance_mainDelta hm hus hst hβ,
    mainDelta_add_pow_le_hammingMinDist hm hus hst hβ,
    fun hq ↦ hammingMinDist_bchCode_mainDelta_of_card_eq_two hq hm hus hst hβ⟩

/-- Unbounded gap consequence of **Theorem 1**:
$$d(\mathcal{C}_{(q,m,\delta)}) - d_B(\mathcal{C}_{(q,m,\delta)}) \ge q^s \ge
q^{\lfloor m/4 \rfloor}.$$ -/
theorem pow_le_hammingMinDist_sub_boseDistance {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] {m s : ℕ} (hm : 13 ≤ m) (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3)
    {β : E} (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) :
    Fintype.card F ^ s ≤
      (bchCode F m β (mainDelta (Fintype.card F) m s) :
        Set (Fin (Fintype.card F ^ m - 1) → F)).hammingMinDist -
        boseDistance F m β (mainDelta (Fintype.card F) m s) := by
  rw [boseDistance_mainDelta hm hus hst hβ]
  have h := mainDelta_add_pow_le_hammingMinDist hm hus hst hβ; omega

/-- Displayed consequence of **Theorem 1**:
$$d(\mathcal{C}_{(q,m,\delta)}) - d_B(\mathcal{C}_{(q,m,\delta)}) \ge q^{\lfloor m/4 \rfloor}.$$ -/
theorem pow_div_four_le_hammingMinDist_sub_boseDistance {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Algebra F E] {m s : ℕ} (hm : 13 ≤ m) (hus : m / 4 ≤ s)
    (hst : s < (m - 1) / 3) {β : E} (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) :
    Fintype.card F ^ (m / 4) ≤
      (bchCode F m β (mainDelta (Fintype.card F) m s) :
        Set (Fin (Fintype.card F ^ m - 1) → F)).hammingMinDist -
        boseDistance F m β (mainDelta (Fintype.card F) m s) :=
  (Nat.pow_le_pow_right (Nat.le_of_lt Fintype.one_lt_card) hus).trans
    (pow_le_hammingMinDist_sub_boseDistance hm hus hst hβ)

/-- **Section V** subfamily gap bound for
$s = \lfloor (m - 1) / 3 \rfloor - 1$:
$$d(\mathcal{C}_{(q,m,\delta)}) - d_B(\mathcal{C}_{(q,m,\delta)}) \ge
q^{\lfloor (m - 1) / 3 \rfloor - 1}.$$ -/
theorem pow_subfamily_le_hammingMinDist_sub_boseDistance {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Algebra F E] {m : ℕ} (hm : 13 ≤ m) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) :
    Fintype.card F ^ ((m - 1) / 3 - 1) ≤
      (bchCode F m β (mainDelta (Fintype.card F) m ((m - 1) / 3 - 1)) :
        Set (Fin (Fintype.card F ^ m - 1) → F)).hammingMinDist -
        boseDistance F m β (mainDelta (Fintype.card F) m ((m - 1) / 3 - 1)) :=
  pow_le_hammingMinDist_sub_boseDistance hm (by omega) (by omega) hβ

/-- **Section V** $\Theta(n^{1/3})$ cube bounds for the subfamily lower
bound $B = q^{\lfloor (m - 1) / 3 \rfloor - 1}$ with code length $n = q^m - 1$:
$$q^4 B^3 \le n + 1 \le q^6 B^3.$$ -/
theorem subfamily_bound_cube_bounds {q m : ℕ} (hq : 2 ≤ q) (hm : 13 ≤ m) :
    let n := q ^ m - 1
    let B := q ^ ((m - 1) / 3 - 1)
    q ^ 4 * B ^ 3 ≤ n + 1 ∧ n + 1 ≤ q ^ 6 * B ^ 3 := by
  dsimp only
  let t := (m - 1) / 3
  have h1 : 3 * (t - 1) + 4 ≤ m := by dsimp [t]; omega
  have h2 : m ≤ 3 * (t - 1) + 6 := by dsimp [t]; omega
  have hpow1 : q ^ (3 * (t - 1) + 4) ≤ q ^ m := Nat.pow_le_pow_right (by omega) h1
  have hpow2 : q ^ m ≤ q ^ (3 * (t - 1) + 6) := Nat.pow_le_pow_right (by omega) h2
  have heq1 : q ^ 4 * (q ^ (t - 1)) ^ 3 = q ^ (3 * (t - 1) + 4) := by
    rw [← pow_mul, mul_comm (t - 1) 3, add_comm (3 * (t - 1)) 4, pow_add]
  have heq2 : q ^ 6 * (q ^ (t - 1)) ^ 3 = q ^ (3 * (t - 1) + 6) := by
    rw [← pow_mul, mul_comm (t - 1) 3, add_comm (3 * (t - 1)) 6, pow_add]
  have hqm_pos : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
  rw [heq1, heq2, Nat.sub_add_cancel hqm_pos]
  exact ⟨hpow1, hpow2⟩

/-- Existence of a field extension $E$ of $F$ containing a primitive $(q^m - 1)$-st root of
unity $\beta \in E$. -/
theorem exists_isPrimitiveRoot_pow_sub_one.{u} (F : Type u) [Field F] [Fintype F] {m : ℕ}
    (hm : 1 ≤ m) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra F E) (β : E),
      IsPrimitiveRoot β (Fintype.card F ^ m - 1) := by
  set q := Fintype.card F; set n := q ^ m - 1
  have hpow : 2 ≤ q ^ m := two_le_pow Fintype.one_lt_card hm
  have hn_pos : 0 < n := by omega
  let f : Polynomial F := Polynomial.cyclotomic n F
  have hdeg : f.natDegree ≠ 0 := by
    dsimp [f]; rw [Polynomial.natDegree_cyclotomic]; exact Nat.ne_of_gt (Nat.totient_pos.mpr hn_pos)
  let p : Polynomial F := f.factor
  have : Fact (Irreducible p) := Polynomial.fact_irreducible_factor f
  let E : Type u := AdjoinRoot p; let β : E := AdjoinRoot.root p
  obtain ⟨g, hg⟩ := Polynomial.factor_dvd_of_natDegree_ne_zero hdeg
  have hβ_root : Polynomial.IsRoot (Polynomial.cyclotomic n E) β := by
    rw [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic n (algebraMap F E), Polynomial.eval_map]
    change Polynomial.eval₂ (AdjoinRoot.of p) β f = 0
    rw [hg, Polynomial.eval₂_mul, AdjoinRoot.eval₂_root, zero_mul]
  have hcast_n : (n : E) ≠ 0 := by
    have hq_zero : (q : F) = 0 := Nat.cast_card_eq_zero F
    have hn_F : (n : F) = -1 := by
      dsimp [n]
      rw [Nat.cast_sub (by omega), Nat.cast_pow, hq_zero, zero_pow (by omega), zero_sub,
        Nat.cast_one]
    intro hn_E
    have h1 : algebraMap F E (n : F) = 0 := by simpa using hn_E
    rw [hn_F, map_neg, map_one, neg_eq_zero] at h1; exact one_ne_zero h1
  have : NeZero (n : E) := ⟨hcast_n⟩
  exact ⟨E, inferInstance, inferInstance, β,
    (Polynomial.isRoot_cyclotomic_iff (n := n) (R := E)).mp hβ_root⟩

/-- Existence of a degree-$m$ finite field extension $E / F$ of cardinality $q^m$ containing a
primitive $(q^m - 1)$-st root of unity $\beta \in E$. -/
theorem exists_field_card_pow_isPrimitiveRoot.{u} (F : Type u) [Field F] [Fintype F] {m : ℕ}
    (hm : 1 ≤ m) :
    ∃ (E : Type u) (_ : Field E) (_ : Fintype E) (_ : Algebra F E) (β : E),
      Fintype.card E = Fintype.card F ^ m ∧ IsPrimitiveRoot β (Fintype.card F ^ m - 1) := by
  classical
  obtain ⟨E₀, hFE₀, hAE₀, β₀, hβ₀⟩ := exists_isPrimitiveRoot_pow_sub_one F hm
  let _ : Field E₀ := hFE₀; let _ : Algebra F E₀ := hAE₀
  have hpow : 2 ≤ Fintype.card F ^ m := two_le_pow Fintype.one_lt_card hm
  have : NeZero (Fintype.card F ^ m - 1) := ⟨by omega⟩
  let K : Type u := IntermediateField.adjoin F ({β₀} : Set E₀)
  have hint : IsIntegral F β₀ := by simpa using isIntegral_pow_of_isPrimitiveRoot (F := F) hβ₀ 1
  have : FiniteDimensional F K := IntermediateField.adjoin.finiteDimensional hint
  let β : K := ⟨β₀, IntermediateField.mem_adjoin_simple_self F β₀⟩
  have hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1) :=
    ⟨by ext; exact hβ₀.pow_eq_one, fun l hl ↦ hβ₀.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  have hfinK : Module.finrank F K = m := by
    rw [IntermediateField.adjoin.finrank hint,
      natDegree_minpoly_of_isPrimitiveRoot_pow_sub_one hm hβ₀]
  let _ : Fintype K := Module.fintypeOfFintype (Module.finBasis F K)
  have hcardK : Fintype.card K = Fintype.card F ^ m := by
    rw [Module.card_eq_pow_finrank (K := F) (V := K), hfinK]
  exact ⟨K, inferInstance, inferInstance, inferInstance, β, hcardK, hβ⟩

/-- **Arbitrarily large gap** (Section I): for every finite field $F$ and every integer bound $B$,
there exist $m \ge 2$, a finite field extension $E / F$ of order $|F|^m$, a primitive
$(|F|^m - 1)$-st root of unity $\beta \in E$, and a designed distance $2 \le \delta \le |F|^m - 1$
such that $d(\mathcal{C}_{(|F|, m, \delta)}) - d_B(\mathcal{C}_{(|F|, m, \delta)}) \ge B$. -/
theorem exists_bchCode_gap_ge.{u} (F : Type u) [Field F] [Fintype F] [DecidableEq F] (B : ℕ) :
    ∃ (m : ℕ) (_ : 2 ≤ m) (E : Type u) (_ : Field E) (_ : Fintype E) (_ : Algebra F E)
      (β : E) (_ : Fintype.card E = Fintype.card F ^ m)
      (_ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) (δ : ℕ)
      (_ : 2 ≤ δ) (_ : δ ≤ Fintype.card F ^ m - 1),
      B ≤ (bchCode F m β δ : Set (Fin (Fintype.card F ^ m - 1) → F)).hammingMinDist -
        boseDistance F m β δ := by
  set m := max 13 (4 * B)
  have hm : 13 ≤ m := le_max_left _ _
  have hm2 : 2 ≤ m := by omega
  obtain ⟨E, hFE, hFinE, hAE, β, hcardE, hβ⟩ :=
    exists_field_card_pow_isPrimitiveRoot F (m := m) (by omega)
  let _ : Field E := hFE; let _ : Fintype E := hFinE; let _ : Algebra F E := hAE
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  set s := m / 4
  have hus : m / 4 ≤ s := le_rfl
  have hst : s < (m - 1) / 3 := by omega
  set δ := mainDelta (Fintype.card F) m s
  have hge := pow_div_four_le_hammingMinDist_sub_boseDistance hm hus hst hβ
  have hB_le_s : B ≤ m / 4 := by
    have : 4 * B ≤ m := le_max_right _ _
    omega
  have hs_le_pow : m / 4 ≤ Fintype.card F ^ (m / 4) :=
    le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left hq _)
  exact ⟨m, hm2, E, hFE, hFinE, hAE, β, hcardE, hβ, δ, two_le_mainDelta hq hm hus hst,
    le_of_lt (mainDelta_lt_pow_sub_one hq hm hus hst), hB_le_s.trans (hs_le_pow.trans hge)⟩

/-- **Disproof of Charpin's Conjecture** (Section I, Theorem 1 `\label{mainth}`):
For every finite field $F$, Charpin's conjecture is false (`¬ CharpinConjecture F`). -/
theorem not_charpinConjecture.{u} (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    ¬ CharpinConjecture F := by
  intro hconj
  obtain ⟨E, hFieldE, hFinE, hAlgFE, β, hcardE, hβ⟩ :=
    exists_field_card_pow_isPrimitiveRoot F (m := 13) (by decide)
  let _ : Field E := hFieldE; let _ : Fintype E := hFinE; let _ : Algebra F E := hAlgFE
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hm : 13 ≤ 13 := le_rfl
  have hus : 13 / 4 ≤ 3 := by decide
  have hst : 3 < (13 - 1) / 3 := by decide
  have hle4 := (charpinConjecture_iff F).mp hconj 13 (by decide) E β hcardE hβ
    (mainDelta (Fintype.card F) 13 3)
    (two_le_mainDelta hq hm hus hst) (le_of_lt (mainDelta_lt_pow_sub_one hq hm hus hst))
  have hge := pow_le_hammingMinDist_sub_boseDistance hm hus hst hβ
  have h8 : 8 ≤ Fintype.card F ^ 3 :=
    (show 8 = 2 ^ 3 by decide) ▸ Nat.pow_le_pow_left hq 3
  omega

end Papers.arxiv_2607_28741
