module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adcock, Simone Brugiapaglia, Xuemeng
   Wang, "Into the danger zone: stable extrapolation in high-dimensional function and operator
   learning", arXiv:2609.36709, https://arxiv.org/abs/2609.36709. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36709.Stechkin
public import Papers.arxiv_2609_36709.SummabilityTools

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Abstract Exponentially-Weighted Anchored Summability (`arXiv:2609.36709`)

Formalizes Lemma `lem:abstract-summability-2` from
`arXiv_supplement_renamed.tex` (`§A.2`):

- `exists_anchored_majorant_of_cauchy_bound`: constructs a single nonnegative, anchored
  (`IsAnchoredSeq`), $\ell^p(\mathcal{F})$-summable majorant $\tilde{B}$ depending only on
  $(p, \varepsilon, c, \gamma, \xi, \bm{r}, \bm{b})$ (independent of the sequence $d$) that
  dominates every sequence $d$ obeying Cauchy-type admissible-$\bm{\rho}$ bounds.
- `abstract_summability_anchored` (`lem:abstract-summability-2`): deduces $d \in
  \ell^p_{\mathsf{A}}(\mathcal{F})$ with uniform bound $\|d\|_{p,\mathsf{A}} \le C$.

## Source correspondence

Corresponds to `arXiv_supplement_renamed.tex` (`§A.2`, Lemma
`lem:abstract-summability-2`).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2609_36709

/-! ### 1. Monotonicity and Anchoredness Helpers for Tail Majorants -/

section AnchoredMajorantHelpers

private lemma antitone_splitTail_of_add_single {d : ℕ}
    {g : {n : ℕ →₀ ℕ // ∀ j ∈ n.support, d ≤ j} → ℝ}
    (hstep : ∀ (m : {n : ℕ →₀ ℕ // ∀ j ∈ n.support, d ≤ j}) (i : ℕ) (hi : d ≤ i),
      g ⟨m.1 + Finsupp.single i 1, fun j hj ↦ by
        rcases Finset.mem_union.mp (Finsupp.support_add hj) with hj1 | hj2
        · exact m.2 j hj1
        · have hij : j = i := Finset.mem_singleton.mp (Finsupp.support_single_subset hj2)
          exact hij ▸ hi⟩ ≤ g m)
    {m n : {n : ℕ →₀ ℕ // ∀ j ∈ n.support, d ≤ j}} (hmn : m.1 ≤ n.1) :
    g n ≤ g m := by
  have hind : ∀ (k : ℕ) (m n : {n : ℕ →₀ ℕ // ∀ j ∈ n.support, d ≤ j}),
      m.1 ≤ n.1 → (∑ j ∈ (n.1 - m.1).support, (n.1 - m.1) j) = k → g n ≤ g m := by
    intro k
    induction k with
    | zero =>
        intro m n hmn hk0
        have hdiff0 : n.1 - m.1 = 0 := by
          ext j
          by_contra hj
          have hmem : j ∈ (n.1 - m.1).support := Finsupp.mem_support_iff.mpr hj
          have hle : (n.1 - m.1) j ≤ ∑ i ∈ (n.1 - m.1).support, (n.1 - m.1) i :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
          have hjpos := Nat.pos_of_ne_zero hj
          omega
        have heq : m.1 = n.1 := le_antisymm hmn (tsub_eq_zero_iff_le.mp hdiff0)
        exact le_of_eq (congrArg g (Subtype.ext heq.symm))
    | succ k ih =>
        intro m n hmn hk_succ
        have hdiff_ne : n.1 - m.1 ≠ 0 := by
          intro h0
          rw [h0, Finsupp.support_zero, Finset.sum_empty] at hk_succ
          omega
        obtain ⟨i, hi_supp⟩ := Finsupp.support_nonempty_iff.mpr hdiff_ne
        have hi_lt : m.1 i < n.1 i := by
          have := Finsupp.mem_support_iff.mp hi_supp
          rw [Finsupp.tsub_apply] at this
          omega
        have hi_n : i ∈ n.1.support := Finsupp.mem_support_iff.mpr (by omega)
        have hdi : d ≤ i := n.2 i hi_n
        let m' : {n : ℕ →₀ ℕ // ∀ j ∈ n.support, d ≤ j} :=
          ⟨m.1 + Finsupp.single i 1, fun j hj ↦ by
            rcases Finset.mem_union.mp (Finsupp.support_add hj) with hj1 | hj2
            · exact m.2 j hj1
            · have hij : j = i := Finset.mem_singleton.mp (Finsupp.support_single_subset hj2)
              exact hij ▸ hdi⟩
        have hm'_le : m'.1 ≤ n.1 := fun j ↦ by
          dsimp only [m']
          rw [Finsupp.add_apply, Finsupp.single_apply]
          split_ifs with hij
          · subst hij; omega
          · simpa using hmn j
        have hdiff_eq : n.1 - m'.1 + Finsupp.single i 1 = n.1 - m.1 := by
          ext j
          dsimp only [m']
          rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.add_apply,
            Finsupp.single_apply]
          split_ifs with hij
          · subst hij; omega
          · omega
        have hsum_m' : (∑ j ∈ (n.1 - m'.1).support, (n.1 - m'.1) j) + 1 =
            ∑ j ∈ (n.1 - m.1).support, (n.1 - m.1) j := by
          let dsum : ℕ →₀ ℕ := n.1 - m'.1 + Finsupp.single i 1
          have h1 : ∑ j ∈ dsum.support, dsum j =
              (∑ j ∈ (n.1 - m'.1).support, (n.1 - m'.1) j) + 1 := by
            have hsub : (n.1 - m'.1).support ⊆ insert i (n.1 - m'.1).support :=
              Finset.subset_insert _ _
            have heq_supp : dsum.support = insert i (n.1 - m'.1).support := by
              ext j
              simp only [dsum, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
                Finset.mem_insert]
              split_ifs with hij <;> omega
            rw [heq_supp]
            have hsum_left : (∑ j ∈ insert i (n.1 - m'.1).support, dsum j) =
                (∑ j ∈ insert i (n.1 - m'.1).support, (n.1 - m'.1) j) +
                  ∑ j ∈ insert i (n.1 - m'.1).support, (Finsupp.single i (1 : ℕ)) j := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ Finsupp.add_apply (n.1 - m'.1) _ j
            rw [hsum_left]
            have hs1 : ∑ j ∈ insert i (n.1 - m'.1).support, (n.1 - m'.1) j =
                ∑ j ∈ (n.1 - m'.1).support, (n.1 - m'.1) j := by
              refine (Finset.sum_subset hsub fun j _ hj ↦ ?_).symm
              exact Finsupp.notMem_support_iff.mp hj
            have hs2 : ∑ j ∈ insert i (n.1 - m'.1).support, (Finsupp.single i (1 : ℕ)) j = 1 := by
              rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
                (fun h ↦ False.elim (h (Finset.mem_insert_self _ _)))]
              exact Finsupp.single_eq_same
            rw [hs1, hs2]
          have hdsum_eq : dsum = n.1 - m.1 := hdiff_eq
          rw [← h1, hdsum_eq]
        have hk' : (∑ j ∈ (n.1 - m'.1).support, (n.1 - m'.1) j) = k := by omega
        exact (ih m' n hm'_le hk').trans (hstep m i hdi)
  exact hind (∑ j ∈ (n.1 - m.1).support, (n.1 - m.1) j) m n hmn rfl

private lemma antitone_splitHead_of_le {d : ℕ} {qE DE : ℝ} (hDE : 0 ≤ DE)
    (hq0 : 0 ≤ qE) (hq1 : qE ≤ 1)
    {m n : {n : ℕ →₀ ℕ // n.support ⊆ Finset.range d}} (hmn : m.1 ≤ n.1) :
    DE ^ d * qE ^ (∑ j ∈ Finset.range d, n.1 j) ≤
      DE ^ d * qE ^ (∑ j ∈ Finset.range d, m.1 j) := by
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hDE d)
  exact pow_le_pow_of_le_one hq0 hq1 (Finset.sum_le_sum fun j _ ↦ hmn j)

private lemma tail_factor_step_other {c_tilde γ_tilde β u : ℝ} (hc : 0 ≤ c_tilde)
    (hβ : 0 < β) (hu : 0 ≤ u) (K : ℕ) (hK : 0 < K) (m : ℕ) :
    (c_tilde * (m : ℝ) + 1) ^ γ_tilde * (β + u / ((K : ℝ) + 1)) ^ (-(m : ℤ)) ≤
      (1 + (K : ℝ)⁻¹) ^ m *
        ((c_tilde * (m : ℝ) + 1) ^ γ_tilde * (β + u / (K : ℝ)) ^ (-(m : ℤ))) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hbK_pos : 0 < β + u / (K : ℝ) := by positivity
  have hbK1_pos : 0 < β + u / ((K : ℝ) + 1) := by positivity
  have hinv_le : (β + u / ((K : ℝ) + 1))⁻¹ ≤ (1 + (K : ℝ)⁻¹) * (β + u / (K : ℝ))⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hbK1_pos]
    have heq : (1 + (K : ℝ)⁻¹) * (β + u / (K : ℝ))⁻¹ * (β + u / ((K : ℝ) + 1)) =
        (((K : ℝ) + 1) * β + u) / ((K : ℝ) * β + u) := by
      field_simp [hK_pos.ne', hbK_pos.ne']
    rw [heq, one_le_div (by positivity)]
    linarith
  have hpow_le : (β + u / ((K : ℝ) + 1)) ^ (-(m : ℤ)) ≤
      (1 + (K : ℝ)⁻¹) ^ m * (β + u / (K : ℝ)) ^ (-(m : ℤ)) := by
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, ← inv_pow, ← mul_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hbK1_pos.le) hinv_le m
  calc (c_tilde * (m : ℝ) + 1) ^ γ_tilde * (β + u / ((K : ℝ) + 1)) ^ (-(m : ℤ))
    _ ≤ (c_tilde * (m : ℝ) + 1) ^ γ_tilde *
          ((1 + (K : ℝ)⁻¹) ^ m * (β + u / (K : ℝ)) ^ (-(m : ℤ))) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = (1 + (K : ℝ)⁻¹) ^ m *
          ((c_tilde * (m : ℝ) + 1) ^ γ_tilde * (β + u / (K : ℝ)) ^ (-(m : ℤ))) := by ring

private lemma one_add_inv_pow_le_exp_of_le (K M : ℕ) (hK : 0 < K) (hMK : M ≤ K) :
    (1 + (K : ℝ)⁻¹) ^ M ≤ Real.exp 1 := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have h1K : 1 ≤ 1 + (K : ℝ)⁻¹ := by linarith [inv_nonneg.mpr hK_pos.le]
  calc (1 + (K : ℝ)⁻¹) ^ M
    _ ≤ (1 + (K : ℝ)⁻¹) ^ K := pow_le_pow_right₀ h1K hMK
    _ ≤ (Real.exp (K : ℝ)⁻¹) ^ K :=
        pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (K : ℝ)⁻¹) K
    _ = Real.exp ((K : ℝ) * (K : ℝ)⁻¹) := (Real.exp_nat_mul (K : ℝ)⁻¹ K).symm
    _ = Real.exp 1 := by rw [mul_inv_cancel₀ hK_pos.ne']

private noncomputable def bfFac (c_tilde γ_tilde β w : ℝ) (t : ℕ → ℝ) (j K m : ℕ) : ℝ :=
  (c_tilde * (m : ℝ) + 1) ^ γ_tilde *
    (β + w * (m : ℝ) / (2 * t j * (K : ℝ))) ^ (-(m : ℤ))

private lemma bfFac_zero (c_tilde γ_tilde β w : ℝ) (t : ℕ → ℝ) (j K : ℕ) :
    bfFac c_tilde γ_tilde β w t j K 0 = 1 := by
  simp [bfFac]

private lemma bfFac_nonneg {c_tilde γ_tilde β w : ℝ} (hc : 0 ≤ c_tilde) (hβ : 0 < β)
    (hw : 0 ≤ w) {t : ℕ → ℝ} (ht : ∀ j, 0 ≤ t j) (j K m : ℕ) :
    0 ≤ bfFac c_tilde γ_tilde β w t j K m := by
  dsimp only [bfFac]
  have h1 : 0 ≤ c_tilde * (m : ℝ) + 1 := by positivity
  have h2 : 0 ≤ β + w * (m : ℝ) / (2 * t j * (K : ℝ)) :=
    add_nonneg hβ.le (div_nonneg (mul_nonneg hw (Nat.cast_nonneg _))
      (mul_nonneg (mul_nonneg zero_le_two (ht j)) (Nat.cast_nonneg _)))
  exact mul_nonneg (Real.rpow_nonneg h1 _) (zpow_nonneg h2 _)

private noncomputable def bfFun (c_tilde γ_tilde β w : ℝ) (t : ℕ → ℝ) (d : ℕ)
    (n : {n : ℕ →₀ ℕ // ∀ j ∈ n.support, d ≤ j}) : ℝ :=
  if _ : ∃ j ∈ n.1.support, t j = 0 then 0 else
  ∏ j ∈ n.1.support, bfFac c_tilde γ_tilde β w t j (∑ i ∈ n.1.support, n.1 i) (n.1 j)

private lemma bfFun_nonneg {c_tilde γ_tilde β w : ℝ} (hc : 0 ≤ c_tilde) (hβ : 0 < β)
    (hw : 0 ≤ w) {t : ℕ → ℝ} (ht : ∀ j, 0 ≤ t j) (d : ℕ)
    (n : {n : ℕ →₀ ℕ // ∀ j ∈ n.support, d ≤ j}) :
    0 ≤ bfFun c_tilde γ_tilde β w t d n := by
  dsimp only [bfFun]
  split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg fun j _ ↦ bfFac_nonneg hc hβ hw ht _ _ _

private lemma bfFun_antitone {c_tilde γ_tilde β w : ℝ} (hc : 0 < c_tilde) (hγ : 0 ≤ γ_tilde)
    (hβ : 0 < β) (hw : 0 < w) {t : ℕ → ℝ} (ht : ∀ j, 0 ≤ t j)
    (hβ_two : 2 ^ γ_tilde * Real.exp 1 ≤ β)
    (hβ_c1 : (c_tilde + 1) ^ γ_tilde * Real.exp 1 ≤ β) (d : ℕ)
    {m n : {n : ℕ →₀ ℕ // ∀ j ∈ n.support, d ≤ j}} (hmn : m.1 ≤ n.1) :
    bfFun c_tilde γ_tilde β w t d n ≤ bfFun c_tilde γ_tilde β w t d m := by
  refine antitone_splitTail_of_add_single (g := bfFun c_tilde γ_tilde β w t d) (fun mF i hi ↦ ?_)
    hmn
  let mF' : {n : ℕ →₀ ℕ // ∀ j ∈ n.support, d ≤ j} :=
    ⟨mF.1 + Finsupp.single i 1, fun j hj ↦ by
      rcases Finset.mem_union.mp (Finsupp.support_add hj) with hj1 | hj2
      · exact mF.2 j hj1
      · exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hj2)) ▸ hi⟩
  by_cases hm_zero : ∃ j ∈ mF.1.support, t j = 0
  · have hm'_zero : ∃ j ∈ mF'.1.support, t j = 0 := by
      obtain ⟨j, hj, htj⟩ := hm_zero
      refine ⟨j, Finsupp.mem_support_iff.mpr ?_, htj⟩
      have hj_pos : 0 < mF.1 j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      change mF.1 j + Finsupp.single i 1 j ≠ 0
      omega
    have hm_eq0 : bfFun c_tilde γ_tilde β w t d mF = 0 := dite_eq_left hm_zero
    have hm'_eq0 : bfFun c_tilde γ_tilde β w t d mF' = 0 := dite_eq_left hm'_zero
    rw [hm'_eq0, hm_eq0]
  · by_cases hm'_zero : ∃ j ∈ mF'.1.support, t j = 0
    · rw [show bfFun c_tilde γ_tilde β w t d mF' = 0 from dite_eq_left hm'_zero]
      exact bfFun_nonneg hc.le hβ hw.le ht d mF
    · have hm_eq : bfFun c_tilde γ_tilde β w t d mF =
          ∏ j ∈ mF.1.support,
            bfFac c_tilde γ_tilde β w t j (∑ l ∈ mF.1.support, mF.1 l) (mF.1 j) :=
        dite_eq_right hm_zero
      have hm'_eq : bfFun c_tilde γ_tilde β w t d mF' =
          ∏ j ∈ mF'.1.support,
            bfFac c_tilde γ_tilde β w t j (∑ l ∈ mF'.1.support, mF'.1 l) (mF'.1 j) :=
        dite_eq_right hm'_zero
      rw [hm'_eq, hm_eq]
      let K : ℕ := ∑ l ∈ mF.1.support, mF.1 l
      have hK'_eq : (∑ l ∈ mF'.1.support, mF'.1 l) = K + 1 := by
        dsimp only [mF', K]
        have hadd_supp : (mF.1 + Finsupp.single i 1).support = insert i mF.1.support := by
          ext j
          simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
            Finset.mem_insert]
          split_ifs with hij <;> omega
        rw [hadd_supp]
        let ssum : ℕ →₀ ℕ := mF.1 + Finsupp.single i 1
        have hs1 : (∑ l ∈ insert i mF.1.support, ssum l) =
            (∑ l ∈ insert i mF.1.support, mF.1 l) +
              ∑ l ∈ insert i mF.1.support, (Finsupp.single i (1 : ℕ)) l := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l _ ↦ Finsupp.add_apply mF.1 _ l
        change (∑ l ∈ insert i mF.1.support, ssum l) = (∑ l ∈ mF.1.support, mF.1 l) + 1
        rw [hs1]
        have ha1 : ∑ l ∈ insert i mF.1.support, mF.1 l = ∑ l ∈ mF.1.support, mF.1 l :=
          (Finset.sum_subset (Finset.subset_insert _ _) fun l _ hl ↦
            Finsupp.notMem_support_iff.mp hl).symm
        have ha2 : ∑ l ∈ insert i mF.1.support, (Finsupp.single i (1 : ℕ)) l = 1 := by
          rw [Finset.sum_eq_single i (fun l _ hl ↦ by simp [hl])
            (fun h ↦ False.elim (h (Finset.mem_insert_self _ _)))]
          exact Finsupp.single_eq_same
        rw [ha1, ha2]
      rcases eq_or_ne K 0 with hK0 | hKne
      · have hm0 : mF.1 = 0 := by
          ext j
          by_contra hj
          have hmem : j ∈ mF.1.support := Finsupp.mem_support_iff.mpr hj
          have hle := Finset.single_le_sum (f := mF.1) (fun _ _ ↦ Nat.zero_le _) hmem
          have := Nat.pos_of_ne_zero hj
          omega
        have hm'_single : mF'.1 = Finsupp.single i 1 := by simp [mF', hm0]
        rw [hK'_eq, hK0, hm'_single, hm0, Finsupp.support_zero, Finset.prod_empty,
          Finsupp.support_single _ one_ne_zero, Finset.prod_singleton,
          Finsupp.single_eq_same]
        dsimp only [bfFac]
        have hti_nn : 0 ≤ t i := ht i
        have hbase_le : β ≤ β + w * (1 : ℝ) / (2 * t i * ((0 : ℕ) + 1 : ℝ)) := by
          have hextra : 0 ≤ w * (1 : ℝ) / (2 * t i * ((0 : ℕ) + 1 : ℝ)) :=
            div_nonneg (mul_nonneg hw.le zero_le_one)
              (mul_nonneg (mul_nonneg zero_le_two hti_nn) (by norm_num))
          linarith
        have hinv : (β + w * (1 : ℝ) / (2 * t i * ((0 : ℕ) + 1 : ℝ))) ^ (-(1 : ℤ)) ≤ β⁻¹ := by
          simpa using inv_anti₀ hβ hbase_le
        calc (c_tilde * ((1 : ℕ) : ℝ) + 1) ^ γ_tilde *
              (β + w * ((1 : ℕ) : ℝ) / (2 * t i * ((0 + 1 : ℕ) : ℝ))) ^ (-((1 : ℕ) : ℤ))
          _ ≤ (c_tilde + 1) ^ γ_tilde * β⁻¹ := by
              simpa using mul_le_mul_of_nonneg_left hinv (by positivity)
          _ ≤ (c_tilde + 1) ^ γ_tilde * ((c_tilde + 1) ^ γ_tilde * Real.exp 1)⁻¹ := by
              gcongr
          _ = (Real.exp 1)⁻¹ := by
              have hc1_pos : 0 < (c_tilde + 1) ^ γ_tilde := by positivity
              field_simp [hc1_pos.ne']
          _ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.exp_one_gt_two])
      · have hK_pos : 0 < K := Nat.pos_of_ne_zero hKne
        let S : Finset ℕ := insert i mF.1.support
        have hsupp_eq : mF'.1.support = S := by
          ext j
          simp only [mF', S, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
            Finset.mem_insert]
          split_ifs with hij <;> omega
        have hprod_m : ∏ j ∈ mF.1.support, bfFac c_tilde γ_tilde β w t j K (mF.1 j) =
            ∏ j ∈ S, bfFac c_tilde γ_tilde β w t j K (mF.1 j) :=
          Finset.prod_subset (Finset.subset_insert _ _) fun j _ hj ↦ by
            rw [Finsupp.notMem_support_iff.mp hj, bfFac_zero]
        rw [hK'_eq, hsupp_eq, hprod_m,
          ← Finset.mul_prod_erase S _ (Finset.mem_insert_self i _),
          ← Finset.mul_prod_erase S _ (Finset.mem_insert_self i _)]
        have hother : ∏ j ∈ S.erase i, bfFac c_tilde γ_tilde β w t j (K + 1) (mF'.1 j) ≤
            (1 + (K : ℝ)⁻¹) ^ (∑ j ∈ S.erase i, mF.1 j) *
              ∏ j ∈ S.erase i, bfFac c_tilde γ_tilde β w t j K (mF.1 j) := by
          have hterm_other : ∀ j ∈ S.erase i,
              bfFac c_tilde γ_tilde β w t j (K + 1) (mF'.1 j) ≤
                (1 + (K : ℝ)⁻¹) ^ (mF.1 j) * bfFac c_tilde γ_tilde β w t j K (mF.1 j) :=
            fun j hj ↦ by
            have hne : j ≠ i := Finset.ne_of_mem_erase hj
            have hmj : mF'.1 j = mF.1 j := by
              simp [mF', Finsupp.single_eq_of_ne hne]
            rw [hmj]
            dsimp only [bfFac]
            have hu_nn : 0 ≤ w * (mF.1 j : ℝ) / (2 * t j) :=
              div_nonneg (mul_nonneg hw.le (Nat.cast_nonneg _))
                (mul_nonneg zero_le_two (ht j))
            have hdiv1 : w * (mF.1 j : ℝ) / (2 * t j * ((K + 1 : ℕ) : ℝ)) =
                (w * (mF.1 j : ℝ) / (2 * t j)) / ((K : ℝ) + 1) := by
              push_cast; rw [div_div]
            have hdiv0 : w * (mF.1 j : ℝ) / (2 * t j * (K : ℝ)) =
                (w * (mF.1 j : ℝ) / (2 * t j)) / (K : ℝ) := by
              rw [div_div]
            rw [hdiv1, hdiv0]
            exact tail_factor_step_other hc.le hβ hu_nn K hK_pos (mF.1 j)
          calc ∏ j ∈ S.erase i, bfFac c_tilde γ_tilde β w t j (K + 1) (mF'.1 j)
            _ ≤ ∏ j ∈ S.erase i,
                  ((1 + (K : ℝ)⁻¹) ^ (mF.1 j) * bfFac c_tilde γ_tilde β w t j K (mF.1 j)) :=
                Finset.prod_le_prod₀ (fun j _ ↦ bfFac_nonneg hc.le hβ hw.le ht _ _ _) hterm_other
            _ = (∏ j ∈ S.erase i, (1 + (K : ℝ)⁻¹) ^ (mF.1 j)) *
                  ∏ j ∈ S.erase i, bfFac c_tilde γ_tilde β w t j K (mF.1 j) :=
                Finset.prod_mul_distrib
            _ = (1 + (K : ℝ)⁻¹) ^ (∑ j ∈ S.erase i, mF.1 j) *
                  ∏ j ∈ S.erase i, bfFac c_tilde γ_tilde β w t j K (mF.1 j) := by
                rw [Finset.prod_pow_eq_pow_sum]
        have hexp_le : (1 + (K : ℝ)⁻¹) ^ (∑ j ∈ S.erase i, mF.1 j) ≤ Real.exp 1 := by
          refine one_add_inv_pow_le_exp_of_le K _ hK_pos ?_
          have hsub_sum : ∑ j ∈ S.erase i, mF.1 j ≤ ∑ j ∈ S, mF.1 j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
              Nat.zero_le _
          have hS_sum : ∑ j ∈ S, mF.1 j = K :=
            (Finset.sum_subset (Finset.subset_insert _ _) fun j _ hj ↦
              Finsupp.notMem_support_iff.mp hj).symm
          exact hsub_sum.trans_eq hS_sum
        have hother_exp : ∏ j ∈ S.erase i, bfFac c_tilde γ_tilde β w t j (K + 1) (mF'.1 j) ≤
            Real.exp 1 * ∏ j ∈ S.erase i, bfFac c_tilde γ_tilde β w t j K (mF.1 j) := by
          calc ∏ j ∈ S.erase i, bfFac c_tilde γ_tilde β w t j (K + 1) (mF'.1 j)
            _ ≤ (1 + (K : ℝ)⁻¹) ^ (∑ j ∈ S.erase i, mF.1 j) *
                  ∏ j ∈ S.erase i, bfFac c_tilde γ_tilde β w t j K (mF.1 j) := hother
            _ ≤ Real.exp 1 * ∏ j ∈ S.erase i, bfFac c_tilde γ_tilde β w t j K (mF.1 j) :=
                mul_le_mul_of_nonneg_right hexp_le
                  (Finset.prod_nonneg fun j _ ↦ bfFac_nonneg hc.le hβ hw.le ht _ _ _)
        have hi_step : bfFac c_tilde γ_tilde β w t i (K + 1) (mF'.1 i) * Real.exp 1 ≤
            bfFac c_tilde γ_tilde β w t i K (mF.1 i) := by
          have hmi' : mF'.1 i = mF.1 i + 1 := by simp [mF']
          rw [hmi']
          by_cases hmi0 : mF.1 i = 0
          · rw [hmi0, zero_add, bfFac_zero]
            dsimp only [bfFac]
            have hti_nn : 0 ≤ t i := ht i
            have hbase_le : β ≤
                β + w * ((1 : ℕ) : ℝ) / (2 * t i * ((K + 1 : ℕ) : ℝ)) := by
              have hextra : 0 ≤ w * ((1 : ℕ) : ℝ) / (2 * t i * ((K + 1 : ℕ) : ℝ)) :=
                div_nonneg (mul_nonneg hw.le (Nat.cast_nonneg _))
                  (mul_nonneg (mul_nonneg zero_le_two hti_nn) (Nat.cast_nonneg _))
              linarith
            have hinv : (β + w * ((1 : ℕ) : ℝ) /
                (2 * t i * ((K + 1 : ℕ) : ℝ))) ^ (-((1 : ℕ) : ℤ)) ≤ β⁻¹ := by
              simpa using inv_anti₀ hβ hbase_le
            calc (c_tilde * ((1 : ℕ) : ℝ) + 1) ^ γ_tilde *
                  (β + w * ((1 : ℕ) : ℝ) /
                    (2 * t i * ((K + 1 : ℕ) : ℝ))) ^ (-((1 : ℕ) : ℤ)) * Real.exp 1
              _ ≤ ((c_tilde + 1) ^ γ_tilde * β⁻¹) * Real.exp 1 := by
                  exact mul_le_mul_of_nonneg_right
                    (by simpa using mul_le_mul_of_nonneg_left hinv (by positivity))
                    (Real.exp_pos 1).le
              _ = ((c_tilde + 1) ^ γ_tilde * Real.exp 1) / β := by ring
              _ ≤ β / β := div_le_div_of_nonneg_right hβ_c1 hβ.le
              _ = 1 := div_self hβ.ne'
          · have hmi_pos : 1 ≤ mF.1 i := Nat.pos_of_ne_zero hmi0
            have hmi_supp : i ∈ mF.1.support := Finsupp.mem_support_iff.mpr hmi0
            have hti_pos : 0 < t i := by
              by_contra hle0
              exact hm_zero ⟨i, hmi_supp, le_antisymm (not_lt.mp hle0) (ht i)⟩
            have hmi_le_K : mF.1 i ≤ K :=
              Finset.single_le_sum (f := mF.1) (fun _ _ ↦ Nat.zero_le _) hmi_supp
            have hratio_le : (mF.1 i : ℝ) / (K : ℝ) ≤
                ((mF.1 i : ℝ) + 1) / ((K : ℝ) + 1) := by
              have hK_real : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
              rw [div_le_div_iff₀ hK_real (by positivity)]
              have hmi_real : (mF.1 i : ℝ) ≤ K := by exact_mod_cast hmi_le_K
              nlinarith
            have hcoeff_nn : 0 ≤ w / (2 * t i) := by positivity
            have hbase_mono :
                β + w * (mF.1 i : ℝ) / (2 * t i * (K : ℝ)) ≤
                  β + w * ((mF.1 i + 1 : ℕ) : ℝ) / (2 * t i * ((K + 1 : ℕ) : ℝ)) := by
              have h1 : w * (mF.1 i : ℝ) / (2 * t i * (K : ℝ)) =
                  (w / (2 * t i)) * ((mF.1 i : ℝ) / (K : ℝ)) := by ring
              have h2 : w * ((mF.1 i + 1 : ℕ) : ℝ) / (2 * t i * ((K + 1 : ℕ) : ℝ)) =
                  (w / (2 * t i)) * (((mF.1 i : ℝ) + 1) / ((K : ℝ) + 1)) := by
                push_cast; field_simp [hti_pos.ne']
              rw [h1, h2]
              linarith [mul_le_mul_of_nonneg_left hratio_le hcoeff_nn]
            have hb0_pos : 0 < β + w * (mF.1 i : ℝ) / (2 * t i * (K : ℝ)) := by positivity
            have hb1_pos :
                0 < β + w * ((mF.1 i + 1 : ℕ) : ℝ) / (2 * t i * ((K + 1 : ℕ) : ℝ)) := by
              positivity
            have hpow_part1 :
                (β + w * ((mF.1 i + 1 : ℕ) : ℝ) /
                  (2 * t i * ((K + 1 : ℕ) : ℝ))) ^ (-(mF.1 i : ℤ)) ≤
                  (β + w * (mF.1 i : ℝ) / (2 * t i * (K : ℝ))) ^ (-(mF.1 i : ℤ)) := by
              rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, ← inv_pow]
              exact pow_le_pow_left₀ (inv_nonneg.mpr hb1_pos.le) (inv_anti₀ hb0_pos hbase_mono) _
            have hpow_part2 :
                (β + w * ((mF.1 i + 1 : ℕ) : ℝ) / (2 * t i * ((K + 1 : ℕ) : ℝ)))⁻¹ ≤ β⁻¹ := by
              refine inv_anti₀ hβ ?_
              have hextra :
                  0 ≤ w * ((mF.1 i + 1 : ℕ) : ℝ) / (2 * t i * ((K + 1 : ℕ) : ℝ)) := by
                positivity
              linarith
            have hzpow_comb :
                (β + w * ((mF.1 i + 1 : ℕ) : ℝ) /
                  (2 * t i * ((K + 1 : ℕ) : ℝ))) ^ (-((mF.1 i + 1 : ℕ) : ℤ)) ≤
                  β⁻¹ * (β + w * (mF.1 i : ℝ) / (2 * t i * (K : ℝ))) ^ (-(mF.1 i : ℤ)) := by
              rw [show (-((mF.1 i + 1 : ℕ) : ℤ)) = -(mF.1 i : ℤ) + (-1) by push_cast; ring,
                zpow_add₀ hb1_pos.ne', zpow_neg_one, mul_comm β⁻¹ _]
              exact mul_le_mul hpow_part1 hpow_part2 (inv_nonneg.mpr hb1_pos.le)
                (zpow_nonneg hb0_pos.le _)
            have hpoly_ratio :
                (c_tilde * ((mF.1 i + 1 : ℕ) : ℝ) + 1) ^ γ_tilde ≤
                  2 ^ γ_tilde * (c_tilde * (mF.1 i : ℝ) + 1) ^ γ_tilde := by
              have hlin : c_tilde * ((mF.1 i + 1 : ℕ) : ℝ) + 1 ≤
                  2 * (c_tilde * (mF.1 i : ℝ) + 1) := by
                have hmi1 : (1 : ℝ) ≤ mF.1 i := by exact_mod_cast hmi_pos
                push_cast
                nlinarith [hc]
              calc (c_tilde * ((mF.1 i + 1 : ℕ) : ℝ) + 1) ^ γ_tilde
                _ ≤ (2 * (c_tilde * (mF.1 i : ℝ) + 1)) ^ γ_tilde :=
                    Real.rpow_le_rpow (by positivity) hlin hγ
                _ = 2 ^ γ_tilde * (c_tilde * (mF.1 i : ℝ) + 1) ^ γ_tilde :=
                    Real.mul_rpow zero_le_two (by positivity)
            dsimp only [bfFac]
            calc (c_tilde * ((mF.1 i + 1 : ℕ) : ℝ) + 1) ^ γ_tilde *
                  (β + w * ((mF.1 i + 1 : ℕ) : ℝ) /
                    (2 * t i * ((K + 1 : ℕ) : ℝ))) ^ (-((mF.1 i + 1 : ℕ) : ℤ)) * Real.exp 1
              _ ≤ (2 ^ γ_tilde * (c_tilde * (mF.1 i : ℝ) + 1) ^ γ_tilde) *
                    (β⁻¹ * (β + w * (mF.1 i : ℝ) / (2 * t i * (K : ℝ))) ^ (-(mF.1 i : ℤ))) *
                    Real.exp 1 :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul hpoly_ratio hzpow_comb (zpow_nonneg hb1_pos.le _) (by positivity))
                    (Real.exp_pos 1).le
              _ = ((2 ^ γ_tilde * Real.exp 1) / β) *
                    ((c_tilde * (mF.1 i : ℝ) + 1) ^ γ_tilde *
                      (β + w * (mF.1 i : ℝ) / (2 * t i * (K : ℝ))) ^ (-(mF.1 i : ℤ))) := by
                  ring
              _ ≤ (β / β) *
                    ((c_tilde * (mF.1 i : ℝ) + 1) ^ γ_tilde *
                      (β + w * (mF.1 i : ℝ) / (2 * t i * (K : ℝ))) ^ (-(mF.1 i : ℤ))) := by
                  gcongr
              _ = (c_tilde * (mF.1 i : ℝ) + 1) ^ γ_tilde *
                    (β + w * (mF.1 i : ℝ) / (2 * t i * (K : ℝ))) ^ (-(mF.1 i : ℤ)) := by
                  rw [div_self hβ.ne', one_mul]
        have hi_nn : 0 ≤ bfFac c_tilde γ_tilde β w t i (K + 1) (mF'.1 i) :=
          bfFac_nonneg hc.le hβ hw.le ht _ _ _
        have hprod_other_nn :
            0 ≤ ∏ j ∈ S.erase i, bfFac c_tilde γ_tilde β w t j K (mF.1 j) :=
          Finset.prod_nonneg fun j _ ↦ bfFac_nonneg hc.le hβ hw.le ht _ _ _
        calc bfFac c_tilde γ_tilde β w t i (K + 1) (mF'.1 i) *
              ∏ j ∈ S.erase i, bfFac c_tilde γ_tilde β w t j (K + 1) (mF'.1 j)
          _ ≤ bfFac c_tilde γ_tilde β w t i (K + 1) (mF'.1 i) *
                (Real.exp 1 * ∏ j ∈ S.erase i, bfFac c_tilde γ_tilde β w t j K (mF.1 j)) :=
              mul_le_mul_of_nonneg_left hother_exp hi_nn
          _ = (bfFac c_tilde γ_tilde β w t i (K + 1) (mF'.1 i) * Real.exp 1) *
                ∏ j ∈ S.erase i, bfFac c_tilde γ_tilde β w t j K (mF.1 j) := by ring
          _ ≤ bfFac c_tilde γ_tilde β w t i K (mF.1 i) *
                ∏ j ∈ S.erase i, bfFac c_tilde γ_tilde β w t j K (mF.1 j) :=
              mul_le_mul_of_nonneg_right hi_step hprod_other_nn

end AnchoredMajorantHelpers

/-! ### 2. Abstract Anchored Summability Lemma (`lem:abstract-summability-2`) -/

section AbstractSummabilityAnchored

/-- Uniform anchored $\ell^p$-summable majorant for sequences obeying Cauchy-type
admissible-$\bm{\rho}$ bounds (`arXiv_supplement_renamed.tex` Lemma `lem:abstract-summability-2`).
The majorant `B` depends only on `(p, ε, c, γ, ξ, r, b)`, satisfies `IsAnchoredSeq B`, and has
`Summable (fun n ↦ B n ^ p)`. -/
theorem exists_anchored_majorant_of_cauchy_bound
    {p ε c γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε) (hc : 0 < c) (hγ : 0 < γ)
    {ξ : ℝ → ℝ} (hξ_nn : ∀ t, 1 < t → 0 ≤ ξ t)
    (hξ_cont : ContinuousOn ξ (Set.Ioi 1))
    (hξ_bdd : ∃ R M : ℝ, 1 < R ∧ ∀ t ≥ R, ξ t ≤ M)
    {r b : ℕ → ℝ} (hr : ∀ j, 1 ≤ r j) (hb : ∀ j, 0 ≤ b j)
    (hbr_mon : InMonotoneLp p (fun j ↦ b j * r j))
    (hbr_l1_sum : Summable (fun j ↦ b j * (r j - 1)))
    (hbr_l1_lt : (∑' j : ℕ, b j * (r j - 1)) < ε) :
    ∃ B : (ℕ →₀ ℕ) → ℝ,
      (∀ n, 0 ≤ B n) ∧
      IsAnchoredSeq B ∧
      Summable (fun n : ℕ →₀ ℕ ↦ B n ^ p) ∧
      ∀ (d : (ℕ →₀ ℕ) → ℝ),
        |d 0| ≤ c →
        (∀ (n : ℕ →₀ ℕ) (ρ : ℕ → ℝ), n ≠ 0 → IsAdmissibleRho b ε ρ →
          (∀ k ∈ n.support, 1 < ρ k) →
          |d n| ≤ ∏ k ∈ n.support,
            ξ (ρ k) * (ρ k) ^ (-(n k : ℤ)) * (r k) ^ (n k) * (c * (n k : ℝ) + 1) ^ γ) →
        ∀ n : ℕ →₀ ℕ, |d n| ≤ B n := by
  obtain ⟨hbdd, ht_lp⟩ := inMonotoneLp_iff.mp hbr_mon
  let t : ℕ → ℝ := monotoneMajorant (fun j ↦ b j * r j)
  have ht_nn : ∀ j, 0 ≤ t j := fun j ↦ (abs_nonneg _).trans (abs_le_monotoneMajorant hbdd j)
  have ht_ant : Antitone t := monotoneMajorant_antitone hbdd
  have hbr_le_t : ∀ j, b j * r j ≤ t j := fun j ↦
    (le_abs_self _).trans (abs_le_monotoneMajorant hbdd j)
  have hbr_lp : InLpSeq p (fun j ↦ b j * r j) :=
    ht_lp.of_nonneg_of_le (fun j ↦ Real.rpow_nonneg (abs_nonneg _) p) fun j ↦
      Real.rpow_le_rpow (abs_nonneg _) (abs_le_monotoneMajorant hbdd j) hp0.le
  have hbr_sum : Summable (fun j ↦ b j * r j) :=
    summable_of_inLpSeq hp0 hp1 (fun j ↦ mul_nonneg (hb j) (by linarith [hr j])) hbr_lp
  have ht_sum : Summable t := summable_of_inLpSeq hp0 hp1 ht_nn
    (inLpSeq_iff.mpr (by simpa only [Real.norm_eq_abs, abs_of_nonneg (ht_nn _)] using
      (by simpa [abs_of_nonneg (ht_nn _)] using ht_lp :
        Summable fun j ↦ |t j| ^ p)))
  have hb_sum : Summable b :=
    hbr_sum.of_nonneg_of_le hb fun j ↦ le_mul_of_one_le_right (hb j) (hr j)
  by_cases hB1_zero : (∑' j : ℕ, b j) = 0
  · have hb_all_zero : ∀ j : ℕ, b j = 0 := fun j ↦ by
      have hle : b j ≤ 0 := hB1_zero ▸ hb_sum.le_tsum j fun k _ ↦ hb k
      exact le_antisymm hle (hb j)
    let B : (ℕ →₀ ℕ) → ℝ := fun n ↦ if n = 0 then c else 0
    refine ⟨B, fun n ↦ by dsimp only [B]; split_ifs <;> linarith, ?_, ?_, ?_⟩
    · refine ⟨fun m n hmn ↦ ?_, fun i j _ ↦ ?_⟩
      · dsimp only [B]
        by_cases hn0 : n = 0
        · subst hn0
          have hm0 : m = 0 := le_bot_iff.mp hmn
          simp [hm0]
        · split_ifs with hm0 <;> simp_all [hc.le]
      · have hi0 : (Finsupp.single i 1 : ℕ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
        have hj0 : (Finsupp.single j 1 : ℕ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
        simp [B, hi0, hj0]
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      simp only [Finset.mem_singleton] at hn
      simp [B, hn, Real.zero_rpow hp0.ne']
    · intro d hd0 hd_bd n
      rcases eq_or_ne n 0 with rfl | hn0
      · simpa [B] using hd0
      · obtain ⟨k₀, hk₀⟩ := Finsupp.support_nonempty_iff.mpr hn0
        have hdn0 : d n = 0 :=
          eq_zero_of_exists_b_eq_zero hε hc hγ hξ_nn hξ_cont hξ_bdd hr hb hd_bd hn0 hk₀
            (hb_all_zero k₀)
        simp [B, hn0, hdn0]
  · set B1 : ℝ := ∑' j : ℕ, b j
    have hB1_nn : 0 ≤ B1 := tsum_nonneg hb
    have hB1_pos : 0 < B1 := lt_of_le_of_ne hB1_nn (Ne.symm hB1_zero)
    set T : ℝ := ∑' j : ℕ, b j * (r j - 1)
    have hT_nn : 0 ≤ T := tsum_nonneg fun j ↦ mul_nonneg (hb j) (sub_nonneg.mpr (hr j))
    let s : ℝ := (Real.sqrt (T / ε) + 1) / 2
    have hTε_lt : T / ε < 1 := (div_lt_one hε).mpr hbr_l1_lt
    have hsqrt_lt : Real.sqrt (T / ε) < 1 :=
      (Real.sqrt_lt' one_pos).mpr (by simpa using hTε_lt)
    have hs_pos : 0 < s := by
      have : 0 ≤ Real.sqrt (T / ε) := Real.sqrt_nonneg _
      dsimp only [s]; linarith
    have hs_lt : s < 1 := by dsimp only [s]; linarith
    have h1ms_pos : 0 < 1 - s := sub_pos.mpr hs_lt
    have hTs2 : T ≤ s ^ 2 * ε := by
      have hsqrt_le_s : Real.sqrt (T / ε) ≤ s := by dsimp only [s]; linarith
      have hsq : T / ε ≤ s ^ 2 := by
        calc T / ε = (Real.sqrt (T / ε)) ^ 2 := (Real.sq_sqrt (div_nonneg hT_nn hε.le)).symm
          _ ≤ s ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le_s 2
      exact (div_le_iff₀ hε).mp hsq
    let κ : ℝ := 1 + (1 - s) * s * ε / (2 * B1)
    have hκ_gt : 1 < κ := by
      have : 0 < (1 - s) * s * ε / (2 * B1) := by positivity
      dsimp only [κ]; linarith
    let a : ℕ → ℝ := fun j ↦
      1 + max (((1 + s) / (2 * s)) * (r j - 1)) ((1 - s) * s * ε / (2 * B1))
    have hκ_le_a : ∀ j, κ ≤ a j := fun j ↦ by
      dsimp only [κ, a]
      linarith [le_max_right (((1 + s) / (2 * s)) * (r j - 1)) ((1 - s) * s * ε / (2 * B1))]
    have hr_lt_a : ∀ j, r j < a j := fun j ↦ by
      by_cases hr1 : r j = 1
      · rw [hr1]; exact hκ_gt.trans_le (hκ_le_a j)
      · have hr_gt1 : 1 < r j := lt_of_le_of_ne (hr j) (Ne.symm hr1)
        have hcoef : 1 < (1 + s) / (2 * s) := by rw [one_lt_div (by linarith)]; linarith
        have h1 : r j < 1 + ((1 + s) / (2 * s)) * (r j - 1) := by nlinarith [sub_pos.mpr hr_gt1]
        have h2 : 1 + ((1 + s) / (2 * s)) * (r j - 1) ≤ a j := by
          dsimp only [a]; linarith [le_max_left (((1 + s) / (2 * s)) * (r j - 1))
            ((1 - s) * s * ε / (2 * B1))]
        exact h1.trans_le h2
    have ha_sum_le :
        Summable (fun j ↦ (a j - 1) * b j) ∧ (∑' j : ℕ, (a j - 1) * b j) ≤ s * ε := by
      have hterm_nn : ∀ j, 0 ≤ (a j - 1) * b j := fun j ↦
        mul_nonneg (by linarith [hκ_gt.trans_le (hκ_le_a j)]) (hb j)
      have hterm_le : ∀ j, (a j - 1) * b j ≤
          ((1 + s) / (2 * s)) * (b j * (r j - 1)) + ((1 - s) * s * ε / (2 * B1)) * b j := by
        intro j
        have hmax_le : a j - 1 ≤
            ((1 + s) / (2 * s)) * (r j - 1) + (1 - s) * s * ε / (2 * B1) := by
          have hx1 : 0 ≤ ((1 + s) / (2 * s)) * (r j - 1) :=
            mul_nonneg (by positivity) (sub_nonneg.mpr (hr j))
          have hx2 : 0 ≤ (1 - s) * s * ε / (2 * B1) := by positivity
          dsimp only [a]
          linarith [max_le_add_of_nonneg hx1 hx2]
        nlinarith [hb j]
      have hrhs_sum : Summable (fun j ↦
          ((1 + s) / (2 * s)) * (b j * (r j - 1)) + ((1 - s) * s * ε / (2 * B1)) * b j) :=
        (hbr_l1_sum.mul_left _).add (hb_sum.mul_left _)
      have ha_summ : Summable (fun j ↦ (a j - 1) * b j) :=
        hrhs_sum.of_nonneg_of_le hterm_nn hterm_le
      refine ⟨ha_summ, ?_⟩
      calc ∑' j : ℕ, (a j - 1) * b j
        _ ≤ ∑' j : ℕ, (((1 + s) / (2 * s)) * (b j * (r j - 1)) +
              ((1 - s) * s * ε / (2 * B1)) * b j) :=
            ha_summ.tsum_le_tsum hterm_le hrhs_sum
        _ = ((1 + s) / (2 * s)) * T + ((1 - s) * s * ε / (2 * B1)) * B1 := by
            rw [(hbr_l1_sum.mul_left _).tsum_add (hb_sum.mul_left _), tsum_mul_left, tsum_mul_left]
        _ ≤ ((1 + s) / (2 * s)) * (s ^ 2 * ε) + ((1 - s) * s * ε / (2 * B1)) * B1 := by gcongr
        _ = s * ε := by field_simp [hs_pos.ne', hB1_pos.ne']; ring
    obtain ⟨Cξ, hCξ_nn, hCξ⟩ := exists_bound_on_Ici_of_continuousOn hξ_cont hξ_bdd hκ_gt
    let c_tilde : ℝ := max Cξ c
    let γ_tilde : ℝ := γ + 1
    have hct_pos : 0 < c_tilde := lt_of_lt_of_le hc (le_max_right _ _)
    obtain ⟨A_tilde, hA_ge1, hpoly_two⟩ :=
      exists_poly_le_two_pow c_tilde γ_tilde hct_pos.le (by linarith)
    let β : ℝ := max (2 ^ γ_tilde * Real.exp 1) ((c_tilde + 1) ^ γ_tilde * Real.exp 1)
    have hβ_two : 2 ^ γ_tilde * Real.exp 1 ≤ β := le_max_left _ _
    have hβ_c1 : (c_tilde + 1) ^ γ_tilde * Real.exp 1 ≤ β := le_max_right _ _
    have hexp_gt2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ_two
    let z : ℕ → ℝ := fun j ↦
      ((2 * A_tilde * Real.exp 1 * (2 * t j)) / ((1 - s) * ε)) ^ p
    have hz_nn : ∀ j, 0 ≤ z j := fun j ↦
      Real.rpow_nonneg (div_nonneg (mul_nonneg (by positivity) (mul_nonneg zero_le_two (ht_nn j)))
        (mul_nonneg h1ms_pos.le hε.le)) p
    have hz_sum : Summable z := by
      let K_const : ℝ := ((4 * A_tilde * Real.exp 1) / ((1 - s) * ε)) ^ p
      have heq : z = fun j ↦ K_const * (t j) ^ p := by
        ext j
        dsimp only [z, K_const]
        rw [show (2 * A_tilde * Real.exp 1 * (2 * t j)) / ((1 - s) * ε) =
            ((4 * A_tilde * Real.exp 1) / ((1 - s) * ε)) * t j by ring,
          Real.mul_rpow (div_nonneg (by positivity) (mul_nonneg h1ms_pos.le hε.le)) (ht_nn j)]
      rw [heq]
      have ht_p : Summable (fun j ↦ (t j) ^ p) := by
        simpa only [t] using ht_lp
      exact ht_p.mul_left K_const
    obtain ⟨d₁, hd₁_pos, hd₁_tail⟩ :=
      exists_tail_tsum_le hz_nn hz_sum (by norm_num : (0 : ℝ) < 1 / 2)
    have hbr_nn : ∀ j, 0 ≤ b j * r j := fun j ↦ mul_nonneg (hb j) (by linarith [hr j])
    obtain ⟨d₂, hd₂_pos, hd₂_tail⟩ := exists_tail_tsum_le hbr_nn hbr_sum
      (div_pos (mul_pos h1ms_pos hε) (mul_pos two_pos hβ_pos))
    let d : ℕ := max d₁ d₂
    have hd_pos : 1 ≤ d := hd₁_pos.trans (le_max_left _ _)
    have hd_z_tail : (∑' j : ℕ, if d ≤ j then z j else 0) ≤ 1 / 2 := by
      have hz_tail_d : Summable (fun j ↦ if d ≤ j then z j else 0) :=
        hz_sum.of_nonneg_of_le (fun j ↦ by split_ifs <;> [exact hz_nn j; exact le_rfl])
          fun j ↦ by split_ifs <;> [exact le_rfl; exact hz_nn j]
      have hz_tail_d₁ : Summable (fun j ↦ if d₁ ≤ j then z j else 0) :=
        hz_sum.of_nonneg_of_le (fun j ↦ by split_ifs <;> [exact hz_nn j; exact le_rfl])
          fun j ↦ by split_ifs <;> [exact le_rfl; exact hz_nn j]
      have hle : ∀ j, (if d ≤ j then z j else 0) ≤ (if d₁ ≤ j then z j else 0) := fun j ↦ by
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exfalso; exact h2 ((le_max_left d₁ d₂).trans h1)
        · exact hz_nn j
        · exact le_rfl
      exact (hz_tail_d.tsum_le_tsum hle hz_tail_d₁).trans hd₁_tail
    have hd_br_tail :
        (∑' j : ℕ, if d ≤ j then b j * r j else 0) ≤ (1 - s) * ε / (2 * β) := by
      have hbr_tail_d : Summable (fun j ↦ if d ≤ j then b j * r j else 0) :=
        hbr_sum.of_nonneg_of_le (fun j ↦ by split_ifs <;> [exact hbr_nn j; exact le_rfl])
          fun j ↦ by split_ifs <;> [exact le_rfl; exact hbr_nn j]
      have hbr_tail_d₂ : Summable (fun j ↦ if d₂ ≤ j then b j * r j else 0) :=
        hbr_sum.of_nonneg_of_le (fun j ↦ by split_ifs <;> [exact hbr_nn j; exact le_rfl])
          fun j ↦ by split_ifs <;> [exact le_rfl; exact hbr_nn j]
      have hle : ∀ j, (if d ≤ j then b j * r j else 0) ≤
          (if d₂ ≤ j then b j * r j else 0) := fun j ↦ by
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exfalso; exact h2 ((le_max_right d₁ d₂).trans h1)
        · exact hbr_nn j
        · exact le_rfl
      exact (hbr_tail_d.tsum_le_tsum hle hbr_tail_d₂).trans hd₂_tail
    have hd_ne : (Finset.range d).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    let κE : ℝ := (Finset.range d).inf' hd_ne (fun j ↦ a j / r j)
    have hκE_gt : 1 < κE := by
      dsimp only [κE]
      rw [Finset.lt_inf'_iff]
      intro j _
      rw [one_lt_div (zero_lt_one.trans_le (hr j))]
      exact hr_lt_a j
    have hκE_le : ∀ j < d, r j / a j ≤ κE⁻¹ := fun j hj ↦ by
      have hle : κE ≤ a j / r j := Finset.inf'_le (fun i ↦ a i / r i) (Finset.mem_range.mpr hj)
      have ha_pos : 0 < a j := zero_lt_one.trans (hκ_gt.trans_le (hκ_le_a j))
      have hr_pos : 0 < r j := zero_lt_one.trans_le (hr j)
      simpa [inv_div] using inv_anti₀ (zero_lt_one.trans hκE_gt) hle
    obtain ⟨DE, hDE_ge1, hpoly_E⟩ :=
      exists_geom_poly_bound hct_pos.le (γ := γ_tilde) (by linarith) hκE_gt
    let qE : ℝ := (1 + κE) / (2 * κE)
    have hqE_pos : 0 < qE := by dsimp only [qE]; positivity
    have hqE_half : 1 / 2 < qE := by
      dsimp only [qE]
      rw [div_lt_div_iff₀ two_pos (by linarith)]
      linarith
    have hqE_lt1 : qE < 1 := by
      dsimp only [qE]
      rw [div_lt_one (by linarith)]
      linarith
    let B_E : {n : ℕ →₀ ℕ // n.support ⊆ Finset.range d} → ℝ := fun n ↦
      DE ^ d * qE ^ (∑ j ∈ Finset.range d, n.1 j)
    let facF : ℕ → ℕ → ℕ → ℝ := bfFac c_tilde γ_tilde β ((1 - s) * ε) t
    have hfacF_zero : ∀ j K, facF j K 0 = 1 := bfFac_zero c_tilde γ_tilde β ((1 - s) * ε) t
    let B_F : {n : ℕ →₀ ℕ // ∀ j ∈ n.support, d ≤ j} → ℝ :=
      bfFun c_tilde γ_tilde β ((1 - s) * ε) t d
    let B : (ℕ →₀ ℕ) → ℝ := fun n ↦
      max 1 c *
        (B_E ⟨splitHead d n, splitHead_support_subset d n⟩ *
          B_F ⟨splitTail d n, splitTail_support_subset d n⟩)
    have hBE_nn : ∀ n, 0 ≤ B_E n := fun n ↦
      mul_nonneg (pow_nonneg (zero_le_one.trans hDE_ge1) d) (pow_nonneg hqE_pos.le _)
    have hBF_nn : ∀ n, 0 ≤ B_F n :=
      bfFun_nonneg hct_pos.le hβ_pos (mul_pos h1ms_pos hε).le ht_nn d
    have hBE_sum : Summable (fun n ↦ B_E n ^ p) := by
      let facE : ℕ → ℕ → ℝ := fun _ m ↦ (qE ^ p) ^ m
      have hfac_eq : (fun n ↦ B_E n ^ p) =
          fun n ↦ (DE ^ d) ^ p * ∏ j ∈ Finset.range d, facE j (n.1 j) := by
        ext n
        dsimp only [B_E, facE]
        rw [Real.mul_rpow (pow_nonneg (zero_le_one.trans hDE_ge1) d) (pow_nonneg hqE_pos.le _)]
        congr 1
        rw [← Real.rpow_natCast qE (∑ j ∈ Finset.range d, n.1 j),
          ← Real.rpow_mul hqE_pos.le, mul_comm _ p, Real.rpow_mul hqE_pos.le,
          Real.rpow_natCast, Finset.prod_pow_eq_pow_sum]
      rw [hfac_eq]
      have hqp_lt1 : qE ^ p < 1 := Real.rpow_lt_one hqE_pos.le hqE_lt1 hp0
      have hqp_nn : 0 ≤ qE ^ p := Real.rpow_nonneg hqE_pos.le p
      exact (tsum_headSubtype_prod_eq (f := facE) (fun _ m ↦ pow_nonneg hqp_nn m) fun _ _ ↦
        summable_geometric_of_lt_one hqp_nn hqp_lt1).1.mul_left _
    have hBF_sum : Summable (fun n ↦ B_F n ^ p) := by
      obtain ⟨htail_sum, _⟩ := summable_multinomial_tail hz_nn hz_sum hd_z_tail
      refine htail_sum.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (hBF_nn n) p) fun n ↦ ?_
      dsimp only [B_F, bfFun]
      split_ifs with h0
      · rw [Real.zero_rpow hp0.ne']
        exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hz_nn j) _)
      · push Not at h0
        have hle_prod :
            ∏ j ∈ n.1.support, facF j (∑ i ∈ n.1.support, n.1 i) (n.1 j) ≤
              ∏ j ∈ n.1.support, (c_tilde * (n.1 j : ℝ) + 1) ^ γ_tilde *
                ((2 * t j) * (∑ i ∈ n.1.support, (n.1 i : ℝ)) /
                  ((1 - s) * ε * (n.1 j : ℝ))) ^ (n.1 j) := by
          refine Finset.prod_le_prod₀ (fun j _ ↦
            bfFac_nonneg hct_pos.le hβ_pos (mul_pos h1ms_pos hε).le ht_nn _ _ _) fun j hj ↦ ?_
          have htj_pos : 0 < t j := lt_of_le_of_ne (ht_nn j) (Ne.symm (h0 j hj))
          have hnj_pos : 0 < n.1 j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
          have hK_pos : 0 < ∑ i ∈ n.1.support, n.1 i :=
            Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨j, hj, hnj_pos⟩
          have hK_real : ((∑ i ∈ n.1.support, n.1 i : ℕ) : ℝ) =
              ∑ i ∈ n.1.support, (n.1 i : ℝ) := by norm_cast
          have hfrac_pos :
              0 < (1 - s) * ε * (n.1 j : ℝ) / (2 * t j * (∑ i ∈ n.1.support, (n.1 i : ℝ))) := by
            positivity
          have hinv_le : (β + (1 - s) * ε * (n.1 j : ℝ) /
              (2 * t j * ((∑ i ∈ n.1.support, n.1 i : ℕ) : ℝ)))⁻¹ ≤
              (2 * t j) * (∑ i ∈ n.1.support, (n.1 i : ℝ)) / ((1 - s) * ε * (n.1 j : ℝ)) := by
            rw [hK_real]
            have hlow : (1 - s) * ε * (n.1 j : ℝ) /
                (2 * t j * (∑ i ∈ n.1.support, (n.1 i : ℝ))) ≤
                β + (1 - s) * ε * (n.1 j : ℝ) /
                  (2 * t j * (∑ i ∈ n.1.support, (n.1 i : ℝ))) := by linarith
            simpa [inv_div] using inv_anti₀ hfrac_pos hlow
          have hden_pos : 0 < β + (1 - s) * ε * (n.1 j : ℝ) /
              (2 * t j * ((∑ i ∈ n.1.support, n.1 i : ℕ) : ℝ)) := by
            rw [hK_real]; positivity
          have hzpow_le : (β + (1 - s) * ε * (n.1 j : ℝ) /
              (2 * t j * ((∑ i ∈ n.1.support, n.1 i : ℕ) : ℝ))) ^ (-(n.1 j : ℤ)) ≤
              ((2 * t j) * (∑ i ∈ n.1.support, (n.1 i : ℝ)) /
                ((1 - s) * ε * (n.1 j : ℝ))) ^ (n.1 j) := by
            rw [zpow_neg, zpow_natCast, ← inv_pow]
            exact pow_le_pow_left₀ (inv_nonneg.mpr hden_pos.le) hinv_le _
          dsimp only [facF, bfFac]
          exact mul_le_mul_of_nonneg_left hzpow_le (by positivity)
        have hfac_nn : 0 ≤ ∏ j ∈ n.1.support, facF j (∑ i ∈ n.1.support, n.1 i) (n.1 j) :=
          Finset.prod_nonneg fun j _ ↦
            bfFac_nonneg hct_pos.le hβ_pos (mul_pos h1ms_pos hε).le ht_nn _ _ _
        have hrpow_le := Real.rpow_le_rpow hfac_nn hle_prod hp0.le
        have htail_rpow := multinomial_tail_rpow_le hp0 hp1 hs_lt hε hA_ge1 hCξ_nn hc hγ
          (t := fun j ↦ 2 * t j)
          (fun j ↦ mul_nonneg zero_le_two (ht_nn j)) hpoly_two n.1
        have hz_eq : (fun j ↦ (((2 * A_tilde * Real.exp 1 * (2 * t j)) /
            ((1 - s) * ε)) ^ p)) = z := rfl
        exact hrpow_le.trans (by simpa only [c_tilde, γ_tilde, facF, bfFac, hz_eq] using htail_rpow)
    have hBF_ant : ∀ m n : {n : ℕ →₀ ℕ // ∀ j ∈ n.support, d ≤ j}, m.1 ≤ n.1 →
        B_F n ≤ B_F m := fun _ _ hmn ↦
      bfFun_antitone hct_pos (by linarith) hβ_pos (mul_pos h1ms_pos hε) ht_nn hβ_two hβ_c1 d hmn
    have hmc_nn : 0 ≤ max 1 c := by positivity
    have hB_anch : IsAnchoredSeq B := by
      refine ⟨fun m n hmn ↦ ?_, fun i j hij ↦ ?_⟩
      · have hE : B_E ⟨splitHead d n, splitHead_support_subset d n⟩ ≤
            B_E ⟨splitHead d m, splitHead_support_subset d m⟩ :=
          antitone_splitHead_of_le (zero_le_one.trans hDE_ge1) hqE_pos.le hqE_lt1.le fun j ↦ by
            rw [splitHead_apply, splitHead_apply]
            split_ifs
            · exact hmn j
            · exact le_rfl
        have hF : B_F ⟨splitTail d n, splitTail_support_subset d n⟩ ≤
            B_F ⟨splitTail d m, splitTail_support_subset d m⟩ :=
          hBF_ant _ _ fun j ↦ by
            rw [splitTail_apply, splitTail_apply]
            split_ifs
            · exact hmn j
            · exact le_rfl
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hE hF (hBF_nn _) (hBE_nn _)) hmc_nn
      · have hsingle_E : ∀ k : ℕ, k < d →
            B_E ⟨splitHead d (Finsupp.single k 1), splitHead_support_subset d _⟩ = DE ^ d * qE ∧
              B_F ⟨splitTail d (Finsupp.single k 1), splitTail_support_subset d _⟩ = 1 := by
          intro k hk
          refine ⟨?_, ?_⟩
          · dsimp only [B_E]
            have hsum_eq : ∑ l ∈ Finset.range d, splitHead d (Finsupp.single k 1) l = 1 := by
              rw [Finset.sum_eq_single k (fun l _ hl ↦ by
                  rw [splitHead_apply]
                  split_ifs
                  · exact Finsupp.single_eq_of_ne hl
                  · rfl)
                (fun h ↦ False.elim (h (Finset.mem_range.mpr hk)))]
              rw [splitHead_apply, ite_eq_left hk, Finsupp.single_eq_same]
            rw [hsum_eq, pow_one]
          · have htail0 : splitTail d (Finsupp.single k 1) = 0 := by
              ext l
              rw [splitTail_apply, Finsupp.coe_zero, Pi.zero_apply]
              split_ifs with hdl
              · exact Finsupp.single_eq_of_ne (by omega)
              · rfl
            simp [B_F, bfFun, htail0]
        have hsingle_F : ∀ k : ℕ, d ≤ k →
            B_E ⟨splitHead d (Finsupp.single k 1), splitHead_support_subset d _⟩ = DE ^ d ∧
              B_F ⟨splitTail d (Finsupp.single k 1), splitTail_support_subset d _⟩ =
                if t k = 0 then 0 else
                  (c_tilde + 1) ^ γ_tilde * (β + (1 - s) * ε / (2 * t k))⁻¹ := by
          intro k hk
          refine ⟨?_, ?_⟩
          · dsimp only [B_E]
            have hsum_eq : ∑ l ∈ Finset.range d, splitHead d (Finsupp.single k 1) l = 0 :=
              Finset.sum_eq_zero fun l hl ↦ by
                rw [splitHead_apply, ite_eq_left (Finset.mem_range.mp hl)]
                exact Finsupp.single_eq_of_ne (by have := Finset.mem_range.mp hl; omega)
            rw [hsum_eq, pow_zero, mul_one]
          · have htail_eq : splitTail d (Finsupp.single k 1) = Finsupp.single k 1 := by
              ext l
              rw [splitTail_apply]
              split_ifs with hdl
              · rfl
              · exact (Finsupp.single_eq_of_ne (by omega)).symm
            have hsub_eq : (⟨splitTail d (Finsupp.single k 1), splitTail_support_subset d _⟩ :
                {n : ℕ →₀ ℕ // ∀ j ∈ n.support, d ≤ j}) =
                ⟨Finsupp.single k 1, fun j hj ↦
                  (Finset.mem_singleton.mp (Finsupp.support_single_subset hj)) ▸ hk⟩ :=
              Subtype.ext htail_eq
            rw [hsub_eq]
            dsimp only [B_F, bfFun]
            by_cases htk : t k = 0
            · have hex : ∃ l ∈ (Finsupp.single k (1 : ℕ)).support, t l = 0 :=
                ⟨k, by simp, htk⟩
              rw [dite_eq_left hex, ite_eq_left htk]
            · have hnex : ¬ ∃ l ∈ (Finsupp.single k (1 : ℕ)).support, t l = 0 := by
                rintro ⟨l, hl, htl⟩
                have hlk : l = k := Finset.mem_singleton.mp
                  (Finsupp.support_single_subset hl)
                exact htk (hlk ▸ htl)
              rw [dite_eq_right hnex, ite_eq_right htk]
              rw [Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
                Finset.prod_singleton, Finsupp.single_eq_same]
              dsimp only [bfFac]
              simp only [Nat.cast_one, mul_one, zpow_neg_one]
        dsimp only [B]
        refine mul_le_mul_of_nonneg_left ?_ hmc_nn
        by_cases hjd : j < d
        · have hid : i < d := hij.trans_lt hjd
          rw [(hsingle_E j hjd).1, (hsingle_E j hjd).2, (hsingle_E i hid).1, (hsingle_E i hid).2]
        · rw [not_lt] at hjd
          rw [(hsingle_F j hjd).1, (hsingle_F j hjd).2]
          by_cases hid : i < d
          · rw [(hsingle_E i hid).1, (hsingle_E i hid).2, mul_one]
            by_cases htj : t j = 0
            · simp [htj, mul_nonneg (pow_nonneg (zero_le_one.trans hDE_ge1) d) hqE_pos.le]
            · rw [ite_eq_right htj]
              have hbase_le : β ≤ β + (1 - s) * ε / (2 * t j) := by
                have hextra : 0 ≤ (1 - s) * ε / (2 * t j) :=
                  div_nonneg (mul_nonneg h1ms_pos.le hε.le) (mul_nonneg zero_le_two (ht_nn j))
                linarith
              have hinv : (β + (1 - s) * ε / (2 * t j))⁻¹ ≤ β⁻¹ := inv_anti₀ hβ_pos hbase_le
              calc DE ^ d * ((c_tilde + 1) ^ γ_tilde * (β + (1 - s) * ε / (2 * t j))⁻¹)
                _ ≤ DE ^ d * ((c_tilde + 1) ^ γ_tilde * β⁻¹) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by positivity))
                      (pow_nonneg (zero_le_one.trans hDE_ge1) d)
                _ ≤ DE ^ d * ((c_tilde + 1) ^ γ_tilde *
                      ((c_tilde + 1) ^ γ_tilde * Real.exp 1)⁻¹) := by
                    gcongr
                _ = DE ^ d * (Real.exp 1)⁻¹ := by
                    have hc1_pos : 0 < (c_tilde + 1) ^ γ_tilde := by positivity
                    congr 1; field_simp [hc1_pos.ne']
                _ ≤ DE ^ d * (1 / 2 : ℝ) := by
                    have hexp_inv : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
                      simpa [one_div] using inv_anti₀ two_pos hexp_gt2.le
                    exact mul_le_mul_of_nonneg_left hexp_inv
                      (pow_nonneg (zero_le_one.trans hDE_ge1) d)
                _ ≤ DE ^ d * qE :=
                    mul_le_mul_of_nonneg_left hqE_half.le (pow_nonneg (zero_le_one.trans hDE_ge1) d)
          · rw [not_lt] at hid
            rw [(hsingle_F i hid).1, (hsingle_F i hid).2]
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans hDE_ge1) d)
            by_cases htj : t j = 0
            · rw [ite_eq_left htj]
              split_ifs
              · exact le_rfl
              · exact mul_nonneg (by positivity) (inv_nonneg.mpr (add_nonneg hβ_pos.le
                  (div_nonneg (mul_nonneg h1ms_pos.le hε.le)
                    (mul_nonneg zero_le_two (ht_nn i)))))
            · have hti : t i ≠ 0 := by
                intro hti0
                exact htj (le_antisymm (hti0 ▸ ht_ant hij) (ht_nn j))
              rw [ite_eq_right htj, ite_eq_right hti]
              have hti_pos : 0 < t i := lt_of_le_of_ne (ht_nn i) (Ne.symm hti)
              have htj_pos : 0 < t j := lt_of_le_of_ne (ht_nn j) (Ne.symm htj)
              have hden : β + (1 - s) * ε / (2 * t i) ≤ β + (1 - s) * ε / (2 * t j) := by
                have hdiv : (1 - s) * ε / (2 * t i) ≤ (1 - s) * ε / (2 * t j) :=
                  div_le_div_of_nonneg_left (mul_nonneg h1ms_pos.le hε.le)
                    (mul_pos two_pos htj_pos) (mul_le_mul_of_nonneg_left (ht_ant hij) zero_le_two)
                linarith
              have hden_pos : 0 < β + (1 - s) * ε / (2 * t i) :=
                add_pos hβ_pos (div_pos (mul_pos h1ms_pos hε) (mul_pos two_pos hti_pos))
              exact mul_le_mul_of_nonneg_left (inv_anti₀ hden_pos hden) (by positivity)
    refine ⟨B, fun n ↦ mul_nonneg hmc_nn (mul_nonneg (hBE_nn _) (hBF_nn _)), hB_anch, ?_, ?_⟩
    · have hB_pow : (fun n : ℕ →₀ ℕ ↦ B n ^ p) = fun n ↦
          (max 1 c) ^ p *
            (B_E ⟨splitHead d n, splitHead_support_subset d n⟩ ^ p *
              B_F ⟨splitTail d n, splitTail_support_subset d n⟩ ^ p) := by
        ext n
        dsimp only [B]
        rw [Real.mul_rpow hmc_nn (mul_nonneg (hBE_nn _) (hBF_nn _)),
          Real.mul_rpow (hBE_nn _) (hBF_nn _)]
      rw [hB_pow]
      exact (summable_split_mul (fun n ↦ Real.rpow_nonneg (hBE_nn n) p)
        (fun n ↦ Real.rpow_nonneg (hBF_nn n) p) hBE_sum hBF_sum).1.mul_left _
    · intro seq hd0 hd_bd n
      have hB_nn : ∀ m, 0 ≤ B m := fun m ↦ mul_nonneg hmc_nn (mul_nonneg (hBE_nn _) (hBF_nn _))
      rcases eq_or_ne n 0 with rfl | hn0
      · have hB0 : B 0 = max 1 c * DE ^ d := by
          have h0E : splitHead d 0 = 0 := by ext i; simp [splitHead_apply]
          have h0F : splitTail d 0 = 0 := by ext i; simp [splitTail_apply]
          have h0E' : (⟨splitHead d 0, splitHead_support_subset d 0⟩ :
              {n : ℕ →₀ ℕ // n.support ⊆ Finset.range d}) = ⟨0, by simp⟩ := Subtype.ext h0E
          have h0F' : (⟨splitTail d 0, splitTail_support_subset d 0⟩ :
              {n : ℕ →₀ ℕ // ∀ j ∈ n.support, d ≤ j}) = ⟨0, by simp⟩ := Subtype.ext h0F
          dsimp only [B]
          rw [h0E', h0F']
          simp [B_E, B_F, bfFun]
        rw [hB0]
        calc |seq 0| ≤ c := hd0
          _ ≤ max 1 c := le_max_right _ _
          _ ≤ max 1 c * DE ^ d :=
              le_mul_of_one_le_right hmc_nn (one_le_pow₀ hDE_ge1)
      · by_cases hb_zero : ∃ k₀ ∈ n.support, b k₀ = 0
        · obtain ⟨k₀, hk₀, hbk₀⟩ := hb_zero
          have h0 := eq_zero_of_exists_b_eq_zero hε hc hγ hξ_nn hξ_cont hξ_bdd hr hb hd_bd hn0
            hk₀ hbk₀
          simpa [h0] using hB_nn n
        · push Not at hb_zero
          have hb_pos : ∀ k ∈ n.support, 0 < b k := fun k hk ↦
            lt_of_le_of_ne (hb k) (Ne.symm (hb_zero k hk))
          let nF : ℕ →₀ ℕ := splitTail d n
          let K : ℕ := nF.support.sum nF
          let ω_tilde : ℕ → ℝ := fun j ↦
            if j ∈ n.support then
              if j < d then a j
              else a j + β * r j + (1 - s) * ε * (n j : ℝ) / (2 * b j * (K : ℝ))
            else 1
          let ρ_tilde : ℕ → ℝ := fun j ↦ zeta (ω_tilde j)
          have hω_ge1 : ∀ j, 1 ≤ ω_tilde j := fun j ↦ by
            dsimp only [ω_tilde]
            split_ifs
            · exact (hκ_gt.trans_le (hκ_le_a j)).le
            · have hbr_nn' : 0 ≤ β * r j := mul_nonneg hβ_pos.le (zero_le_one.trans (hr j))
              have hextra : 0 ≤ (1 - s) * ε * (n j : ℝ) / (2 * b j * (K : ℝ)) :=
                div_nonneg (mul_nonneg (mul_nonneg h1ms_pos.le hε.le) (Nat.cast_nonneg _))
                  (mul_nonneg (mul_nonneg zero_le_two (hb j)) (Nat.cast_nonneg _))
              linarith [hκ_gt.trans_le (hκ_le_a j)]
            · exact le_rfl
          have hρ_ge1 : ∀ j, 1 ≤ ρ_tilde j := fun j ↦ one_le_zeta (hω_ge1 j)
          have hρ_gt : ∀ k ∈ n.support, 1 < ρ_tilde k := fun k hk ↦ by
            refine one_lt_zeta ?_
            dsimp only [ω_tilde]
            rw [ite_eq_left hk]
            split_ifs
            · exact hκ_gt.trans_le (hκ_le_a k)
            · have hbr_nn' : 0 ≤ β * r k := mul_nonneg hβ_pos.le (zero_le_one.trans (hr k))
              have hextra : 0 ≤ (1 - s) * ε * (n k : ℝ) / (2 * b k * (K : ℝ)) :=
                div_nonneg (mul_nonneg (mul_nonneg h1ms_pos.le hε.le) (Nat.cast_nonneg _))
                  (mul_nonneg (mul_nonneg zero_le_two (hb k)) (Nat.cast_nonneg _))
              linarith [hκ_gt.trans_le (hκ_le_a k)]
          have hterm_adm : ∀ j : ℕ, ((ρ_tilde j + (ρ_tilde j)⁻¹) / 2 - 1) * b j =
              if j ∈ n.support then
                if j < d then (a j - 1) * b j
                else (a j - 1) * b j + β * (b j * r j) +
                  (1 - s) * ε * (nF j : ℝ) / (2 * (K : ℝ))
              else 0 := fun j ↦ by
            dsimp only [ρ_tilde]
            rw [joukowskyReal_zeta (hω_ge1 j)]
            dsimp only [ω_tilde]
            split_ifs with hj hjd
            · rfl
            · have hbj : 0 < b j := hb_pos j hj
              have hj_nF : j ∈ nF.support := by
                rw [Finsupp.mem_support_iff] at hj ⊢
                simpa [nF, splitTail_apply, not_lt.mp hjd] using hj
              have hK_pos : 0 < K :=
                Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
                  ⟨j, hj_nF, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj_nF)⟩
              have hnF_eq : nF j = n j := by
                dsimp only [nF]
                rw [splitTail_apply, ite_eq_left (not_lt.mp hjd)]
              have hK_real : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
              rw [hnF_eq]
              field_simp [hbj.ne', hK_real]
              ring
            · ring
          have hρ_adm : IsAdmissibleRho b ε ρ_tilde := by
            rw [isAdmissibleRho_iff]
            refine ⟨hρ_ge1, ?_, ?_⟩
            · refine summable_of_ne_finset_zero (s := n.support) fun j hj ↦ ?_
              rw [hterm_adm, ite_eq_right hj]
            · rw [tsum_eq_sum (s := n.support) fun j hj ↦ by rw [hterm_adm, ite_eq_right hj]]
              have hsum_split : (∑ j ∈ n.support, ((ρ_tilde j + (ρ_tilde j)⁻¹) / 2 - 1) * b j) =
                  (∑ j ∈ n.support, (a j - 1) * b j) +
                    (∑ j ∈ n.support, if j < d then (0 : ℝ) else β * (b j * r j)) +
                    ∑ j ∈ n.support,
                      (if j < d then (0 : ℝ) else (1 - s) * ε * (nF j : ℝ) / (2 * (K : ℝ))) := by
                rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                rw [hterm_adm, ite_eq_left hj]
                split_ifs <;> ring
              have hpart1 : (∑ j ∈ n.support, (a j - 1) * b j) ≤ s * ε := by
                calc ∑ j ∈ n.support, (a j - 1) * b j
                  _ ≤ ∑' j : ℕ, (a j - 1) * b j :=
                      ha_sum_le.1.sum_le_tsum _ fun j _ ↦
                        mul_nonneg (by linarith [hκ_gt.trans_le (hκ_le_a j)]) (hb j)
                  _ ≤ s * ε := ha_sum_le.2
              have hpart2 :
                  (∑ j ∈ n.support, if j < d then (0 : ℝ) else β * (b j * r j)) ≤
                    (1 - s) * ε / 2 := by
                have hle_tail : ∀ j ∈ n.support,
                    (if j < d then (0 : ℝ) else β * (b j * r j)) ≤
                      β * (if d ≤ j then b j * r j else 0) := fun j _ ↦ by
                  by_cases hjd : j < d
                  · simp [hjd, not_le.mpr hjd]
                  · simp [hjd, not_lt.mp hjd]
                have htail_d_sum : Summable (fun j : ℕ ↦ if d ≤ j then b j * r j else 0) :=
                  hbr_sum.of_nonneg_of_le
                    (fun j ↦ by split_ifs <;> [exact hbr_nn j; exact le_rfl])
                    fun j ↦ by split_ifs <;> [exact le_rfl; exact hbr_nn j]
                calc (∑ j ∈ n.support, if j < d then (0 : ℝ) else β * (b j * r j))
                  _ ≤ ∑ j ∈ n.support, β * (if d ≤ j then b j * r j else 0) :=
                      Finset.sum_le_sum hle_tail
                  _ = β * ∑ j ∈ n.support, (if d ≤ j then b j * r j else 0) := by
                      rw [Finset.mul_sum]
                  _ ≤ β * ∑' j : ℕ, (if d ≤ j then b j * r j else 0) :=
                      mul_le_mul_of_nonneg_left
                        (htail_d_sum.sum_le_tsum _ fun j _ ↦ by
                          split_ifs <;> [exact hbr_nn j; exact le_rfl]) hβ_pos.le
                  _ ≤ β * ((1 - s) * ε / (2 * β)) :=
                      mul_le_mul_of_nonneg_left hd_br_tail hβ_pos.le
                  _ = (1 - s) * ε / 2 := by field_simp [hβ_pos.ne']
              have hpart3 :
                  (∑ j ∈ n.support,
                      if j < d then (0 : ℝ) else (1 - s) * ε * (nF j : ℝ) / (2 * (K : ℝ))) ≤
                    (1 - s) * ε / 2 := by
                have hfilt : (∑ j ∈ n.support,
                      if j < d then (0 : ℝ) else (1 - s) * ε * (nF j : ℝ) / (2 * (K : ℝ))) =
                    ∑ j ∈ nF.support, (1 - s) * ε * (nF j : ℝ) / (2 * (K : ℝ)) := by
                  have hsub : nF.support = n.support.filter (d ≤ ·) :=
                    splitTail_support_eq_filter d n
                  rw [hsub, Finset.sum_filter]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  split_ifs with h1 h2 <;> first | omega | rfl
                rw [hfilt]
                rcases eq_or_ne K 0 with hK0 | hKne
                · have hsub0 :
                      ∀ j ∈ nF.support, (1 - s) * ε * (nF j : ℝ) / (2 * (K : ℝ)) = 0 := by
                    intro j _; simp [hK0]
                  rw [Finset.sum_eq_zero hsub0]
                  positivity
                · have hK_real : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hKne
                  have hfac_sum :
                      (∑ j ∈ nF.support, (1 - s) * ε * (nF j : ℝ) / (2 * (K : ℝ))) =
                        ((1 - s) * ε / (2 * (K : ℝ))) * ∑ j ∈ nF.support, (nF j : ℝ) := by
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun j _ ↦ by ring
                  rw [hfac_sum]
                  have hsumK : (∑ j ∈ nF.support, (nF j : ℝ)) = (K : ℝ) := by exact_mod_cast rfl
                  rw [hsumK]
                  field_simp [hK_real]
                  exact le_rfl
              rw [hsum_split]
              linarith
          have hd_raw := hd_bd n ρ_tilde hn0 hρ_adm hρ_gt
          have hξ_step : ∀ k ∈ n.support,
              ξ (ρ_tilde k) * (ρ_tilde k) ^ (-(n k : ℤ)) * (r k) ^ (n k) * (c * (n k : ℝ) + 1) ^ γ ≤
                (ρ_tilde k) ^ (-(n k : ℤ)) * (r k) ^ (n k) *
                  (c_tilde * (n k : ℝ) + 1) ^ γ_tilde := by
            intro k hk
            have hk_ge_κ : κ ≤ ρ_tilde k := by
              have hωk : κ ≤ ω_tilde k := by
                dsimp only [ω_tilde]
                rw [ite_eq_left hk]
                split_ifs
                · exact hκ_le_a k
                · have hbr_nn' : 0 ≤ β * r k := mul_nonneg hβ_pos.le (zero_le_one.trans (hr k))
                  have hextra : 0 ≤ (1 - s) * ε * (n k : ℝ) / (2 * b k * (K : ℝ)) :=
                    div_nonneg (mul_nonneg (mul_nonneg h1ms_pos.le hε.le) (Nat.cast_nonneg _))
                      (mul_nonneg (mul_nonneg zero_le_two (hb k)) (Nat.cast_nonneg _))
                  linarith [hκ_le_a k]
              exact hωk.trans (self_le_zeta (ω_tilde k))
            have hξ_le : ξ (ρ_tilde k) ≤ c_tilde * (n k : ℝ) + 1 := by
              have hnk1 : (1 : ℝ) ≤ (n k : ℝ) := by
                exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
              calc ξ (ρ_tilde k) ≤ Cξ := hCξ _ hk_ge_κ
                _ ≤ c_tilde := le_max_left _ _
                _ ≤ c_tilde * (n k : ℝ) := le_mul_of_one_le_right hct_pos.le hnk1
                _ ≤ c_tilde * (n k : ℝ) + 1 := by linarith
            have hc_le : c * (n k : ℝ) + 1 ≤ c_tilde * (n k : ℝ) + 1 := by
              have : c ≤ c_tilde := le_max_right _ _
              gcongr
            have hc_pow_le : (c * (n k : ℝ) + 1) ^ γ ≤ (c_tilde * (n k : ℝ) + 1) ^ γ :=
              Real.rpow_le_rpow (by positivity) hc_le hγ.le
            have hcomb : ξ (ρ_tilde k) * (c * (n k : ℝ) + 1) ^ γ ≤
                (c_tilde * (n k : ℝ) + 1) ^ γ_tilde := by
              have h1 : ξ (ρ_tilde k) * (c * (n k : ℝ) + 1) ^ γ ≤
                  (c_tilde * (n k : ℝ) + 1) ^ (1 : ℝ) * (c_tilde * (n k : ℝ) + 1) ^ γ := by
                rw [Real.rpow_one]
                exact mul_le_mul hξ_le hc_pow_le (by positivity) (by positivity)
              have hgt0 : 0 < c_tilde * (n k : ℝ) + 1 := by positivity
              calc ξ (ρ_tilde k) * (c * (n k : ℝ) + 1) ^ γ
                _ ≤ (c_tilde * (n k : ℝ) + 1) ^ (1 : ℝ) * (c_tilde * (n k : ℝ) + 1) ^ γ := h1
                _ = (c_tilde * (n k : ℝ) + 1) ^ (1 + γ) := (Real.rpow_add hgt0 1 γ).symm
                _ = (c_tilde * (n k : ℝ) + 1) ^ γ_tilde := by dsimp only [γ_tilde]; ring_nf
            have hmid_nn : 0 ≤ (ρ_tilde k) ^ (-(n k : ℤ)) * (r k) ^ (n k) :=
              mul_nonneg (zpow_nonneg (zero_le_one.trans (hρ_ge1 k)) _)
                (pow_nonneg (zero_le_one.trans (hr k)) _)
            calc ξ (ρ_tilde k) * (ρ_tilde k) ^ (-(n k : ℤ)) * (r k) ^ (n k) *
                    (c * (n k : ℝ) + 1) ^ γ
              _ = ((ρ_tilde k) ^ (-(n k : ℤ)) * (r k) ^ (n k)) *
                    (ξ (ρ_tilde k) * (c * (n k : ℝ) + 1) ^ γ) := by ring
              _ ≤ ((ρ_tilde k) ^ (-(n k : ℤ)) * (r k) ^ (n k)) *
                    (c_tilde * (n k : ℝ) + 1) ^ γ_tilde :=
                  mul_le_mul_of_nonneg_left hcomb hmid_nn
              _ = (ρ_tilde k) ^ (-(n k : ℤ)) * (r k) ^ (n k) *
                    (c_tilde * (n k : ℝ) + 1) ^ γ_tilde := by ring
          have hd_step : |seq n| ≤ ∏ k ∈ n.support,
              (ρ_tilde k) ^ (-(n k : ℤ)) * (r k) ^ (n k) * (c_tilde * (n k : ℝ) + 1) ^ γ_tilde := by
            refine hd_raw.trans (Finset.prod_le_prod₀ (fun k hk ↦ ?_) hξ_step)
            exact mul_nonneg (mul_nonneg (mul_nonneg (hξ_nn _ (hρ_gt k hk))
              (zpow_nonneg (zero_le_one.trans (hρ_ge1 k)) _))
              (pow_nonneg (zero_le_one.trans (hr k)) _)) (by positivity)
          rw [prod_support_eq_splitHead_mul_splitTail d n (fun j m ↦
            (ρ_tilde j) ^ (-(m : ℤ)) * (r j) ^ m * (c_tilde * (m : ℝ) + 1) ^ γ_tilde)] at hd_step
          have hhead_bd :
              (∏ j ∈ (splitHead d n).support,
                (ρ_tilde j) ^ (-(splitHead d n j : ℤ)) * (r j) ^ (splitHead d n j) *
                  (c_tilde * (splitHead d n j : ℝ) + 1) ^ γ_tilde) ≤
                B_E ⟨splitHead d n, splitHead_support_subset d n⟩ := by
            have hsub : (splitHead d n).support ⊆ Finset.range d := splitHead_support_subset d n
            have hprod_expand :
                (∏ j ∈ (splitHead d n).support,
                  (ρ_tilde j) ^ (-(splitHead d n j : ℤ)) * (r j) ^ (splitHead d n j) *
                    (c_tilde * (splitHead d n j : ℝ) + 1) ^ γ_tilde) =
                  ∏ j ∈ Finset.range d,
                    (ρ_tilde j) ^ (-(splitHead d n j : ℤ)) * (r j) ^ (splitHead d n j) *
                      (c_tilde * (splitHead d n j : ℝ) + 1) ^ γ_tilde := by
              refine Finset.prod_subset hsub fun j _ hj ↦ ?_
              have h0 : splitHead d n j = 0 := Finsupp.notMem_support_iff.mp hj
              simp [h0]
            have hB_E_prod : B_E ⟨splitHead d n, splitHead_support_subset d n⟩ =
                ∏ j ∈ Finset.range d, DE * qE ^ (splitHead d n j) := by
              dsimp only [B_E]
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
                Finset.prod_pow_eq_pow_sum]
            rw [hprod_expand, hB_E_prod]
            refine Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (mul_nonneg
              (zpow_nonneg (zero_le_one.trans (hρ_ge1 j)) _)
              (pow_nonneg (zero_le_one.trans (hr j)) _)) (by positivity)) fun j hj ↦ ?_
            have hjd : j < d := Finset.mem_range.mp hj
            by_cases hjs : j ∈ n.support
            · have ha_le_ρ : a j ≤ ρ_tilde j := by
                have hωj : a j = ω_tilde j := by
                  dsimp only [ω_tilde]; rw [ite_eq_left hjs, ite_eq_left hjd]
                exact hωj.le.trans (self_le_zeta (ω_tilde j))
              have ha_pos : 0 < a j := zero_lt_one.trans (hκ_gt.trans_le (hκ_le_a j))
              have hinv_le : (ρ_tilde j)⁻¹ ≤ (a j)⁻¹ := inv_anti₀ ha_pos ha_le_ρ
              have hzpow_le : (ρ_tilde j) ^ (-(splitHead d n j : ℤ)) ≤
                  (a j)⁻¹ ^ (splitHead d n j) := by
                rw [zpow_neg, zpow_natCast, ← inv_pow]
                exact pow_le_pow_left₀ (inv_nonneg.mpr (zero_le_one.trans (hρ_ge1 j))) hinv_le _
              have hr_κE : (r j / a j) ^ (splitHead d n j) ≤ κE⁻¹ ^ (splitHead d n j) :=
                pow_le_pow_left₀
                  (div_nonneg (zero_le_one.trans (hr j)) ha_pos.le) (hκE_le j hjd) _
              calc (ρ_tilde j) ^ (-(splitHead d n j : ℤ)) * (r j) ^ (splitHead d n j) *
                    (c_tilde * (splitHead d n j : ℝ) + 1) ^ γ_tilde
                _ ≤ (a j)⁻¹ ^ (splitHead d n j) * (r j) ^ (splitHead d n j) *
                      (c_tilde * (splitHead d n j : ℝ) + 1) ^ γ_tilde :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hzpow_le
                        (pow_nonneg (zero_le_one.trans (hr j)) _))
                      (by positivity)
                _ = (r j / a j) ^ (splitHead d n j) *
                      (c_tilde * (splitHead d n j : ℝ) + 1) ^ γ_tilde := by
                    rw [div_eq_mul_inv, mul_pow]; ring
                _ ≤ κE⁻¹ ^ (splitHead d n j) * (DE * ((1 + κE) / 2) ^ (splitHead d n j)) :=
                    mul_le_mul hr_κE (hpoly_E (splitHead d n j)) (by positivity) (by positivity)
                _ = DE * qE ^ (splitHead d n j) := by
                    dsimp only [qE]
                    have hκ0 : κE ≠ 0 := by linarith
                    simp only [inv_pow, div_pow, mul_pow]
                    field_simp [hκ0]
            · have hj0 : splitHead d n j = 0 := by
                rw [splitHead_apply, ite_eq_left hjd]
                exact Finsupp.notMem_support_iff.mp hjs
              simp [hj0, hDE_ge1]
          have htail_bd :
              (∏ j ∈ (splitTail d n).support,
                (ρ_tilde j) ^ (-(splitTail d n j : ℤ)) * (r j) ^ (splitTail d n j) *
                  (c_tilde * (splitTail d n j : ℝ) + 1) ^ γ_tilde) ≤
                B_F ⟨splitTail d n, splitTail_support_subset d n⟩ := by
            have hno0 : ¬ ∃ j ∈ nF.support, t j = 0 := by
              rintro ⟨j, hj, htj⟩
              have hj_n : j ∈ n.support := by
                have := splitTail_support_eq_filter d n ▸ hj
                exact (Finset.mem_filter.mp this).1
              have hbr_pos : 0 < b j * r j :=
                mul_pos (hb_pos j hj_n) (zero_lt_one.trans_le (hr j))
              have := hbr_le_t j
              linarith
            have hBF_eq : B_F ⟨splitTail d n, splitTail_support_subset d n⟩ =
                ∏ j ∈ nF.support, facF j K (nF j) := by
              dsimp only [B_F, bfFun]
              exact dite_eq_right hno0
            change (∏ j ∈ nF.support,
              (ρ_tilde j) ^ (-(nF j : ℤ)) * (r j) ^ (nF j) *
                (c_tilde * (nF j : ℝ) + 1) ^ γ_tilde) ≤
              B_F ⟨splitTail d n, splitTail_support_subset d n⟩
            rw [hBF_eq]
            refine Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (mul_nonneg
              (zpow_nonneg (zero_le_one.trans (hρ_ge1 j)) _)
              (pow_nonneg (zero_le_one.trans (hr j)) _)) (by positivity)) fun j hj ↦ ?_
            have hj_filt := splitTail_support_eq_filter d n ▸ hj
            obtain ⟨hj_n, hdj⟩ := Finset.mem_filter.mp hj_filt
            have hnF_eq : nF j = n j := by
              dsimp only [nF]; rw [splitTail_apply, ite_eq_left hdj]
            have hbj : 0 < b j := hb_pos j hj_n
            have hrj : 0 < r j := zero_lt_one.trans_le (hr j)
            have hK_pos : 0 < K :=
              Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
                ⟨j, hj, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)⟩
            have hbase_den : β * r j + (1 - s) * ε * (nF j : ℝ) / (2 * b j * (K : ℝ)) ≤
                ρ_tilde j := by
              have hωj : ω_tilde j = a j + β * r j +
                  (1 - s) * ε * (n j : ℝ) / (2 * b j * (K : ℝ)) := by
                dsimp only [ω_tilde]
                rw [ite_eq_left hj_n, ite_eq_right (not_lt.mpr hdj)]
              have ha_nn : 0 ≤ a j := by linarith [hκ_gt.trans_le (hκ_le_a j)]
              calc β * r j + (1 - s) * ε * (nF j : ℝ) / (2 * b j * (K : ℝ))
                _ = β * r j + (1 - s) * ε * (n j : ℝ) / (2 * b j * (K : ℝ)) := by rw [hnF_eq]
                _ ≤ ω_tilde j := by rw [hωj]; linarith
                _ ≤ ρ_tilde j := self_le_zeta _
            have hlow_eq :
                r j * (β + (1 - s) * ε * (nF j : ℝ) / (2 * t j * (K : ℝ))) ≤
                  β * r j + (1 - s) * ε * (nF j : ℝ) / (2 * b j * (K : ℝ)) := by
              have hbr_le' : b j * r j ≤ t j := hbr_le_t j
              have hsub_le : (1 - s) * ε * (nF j : ℝ) / (2 * t j * (K : ℝ)) * r j ≤
                  (1 - s) * ε * (nF j : ℝ) / (2 * b j * (K : ℝ)) := by
                have htj_pos : 0 < t j := lt_of_lt_of_le (mul_pos hbj hrj) hbr_le'
                have h1 : (1 - s) * ε * (nF j : ℝ) / (2 * t j * (K : ℝ)) * r j =
                    ((1 - s) * ε * (nF j : ℝ) / (2 * (K : ℝ))) * (r j / t j) := by ring
                have h2 : (1 - s) * ε * (nF j : ℝ) / (2 * b j * (K : ℝ)) =
                    ((1 - s) * ε * (nF j : ℝ) / (2 * (K : ℝ))) * (b j)⁻¹ := by ring
                rw [h1, h2]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [div_le_iff₀ htj_pos]
                calc r j = (r j * b j) * (b j)⁻¹ := by field_simp [hbj.ne']
                  _ = (b j)⁻¹ * (b j * r j) := by ring
                  _ ≤ (b j)⁻¹ * t j := mul_le_mul_of_nonneg_left hbr_le' (inv_nonneg.mpr hbj.le)
              calc r j * (β + (1 - s) * ε * (nF j : ℝ) / (2 * t j * (K : ℝ)))
                _ = β * r j + (1 - s) * ε * (nF j : ℝ) / (2 * t j * (K : ℝ)) * r j := by ring
                _ ≤ β * r j + (1 - s) * ε * (nF j : ℝ) / (2 * b j * (K : ℝ)) := by linarith
            have hden_pos :
                0 < β + (1 - s) * ε * (nF j : ℝ) / (2 * t j * (K : ℝ)) := by
              have hex : 0 ≤ (1 - s) * ε * (nF j : ℝ) / (2 * t j * (K : ℝ)) :=
                div_nonneg (mul_nonneg (mul_nonneg h1ms_pos.le hε.le) (Nat.cast_nonneg _))
                  (mul_nonneg (mul_nonneg zero_le_two (ht_nn j)) (Nat.cast_nonneg _))
              linarith
            have hratio_le : (ρ_tilde j)⁻¹ * r j ≤
                (β + (1 - s) * ε * (nF j : ℝ) / (2 * t j * (K : ℝ)))⁻¹ := by
              have hρj_pos : 0 < ρ_tilde j := zero_lt_one.trans_le (hρ_ge1 j)
              calc (ρ_tilde j)⁻¹ * r j = r j / ρ_tilde j := by ring
                _ ≤ r j / (r j * (β + (1 - s) * ε * (nF j : ℝ) / (2 * t j * (K : ℝ)))) :=
                    div_le_div_of_nonneg_left hrj.le (mul_pos hrj hden_pos)
                      (hlow_eq.trans hbase_den)
                _ = (β + (1 - s) * ε * (nF j : ℝ) / (2 * t j * (K : ℝ)))⁻¹ := by
                    field_simp [hrj.ne', hden_pos.ne']
            have hzpow_le : (ρ_tilde j) ^ (-(nF j : ℤ)) * (r j) ^ (nF j) ≤
                (β + (1 - s) * ε * (nF j : ℝ) / (2 * t j * (K : ℝ))) ^ (-(nF j : ℤ)) := by
              rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, ← inv_pow, ← mul_pow]
              exact pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans (hρ_ge1 j)))
                hrj.le) hratio_le _
            dsimp only [facF, bfFac]
            rw [mul_comm ((c_tilde * (nF j : ℝ) + 1) ^ γ_tilde) _]
            exact mul_le_mul_of_nonneg_right hzpow_le (by positivity)
          have htail_nn : 0 ≤ ∏ j ∈ (splitTail d n).support,
              (ρ_tilde j) ^ (-(splitTail d n j : ℤ)) * (r j) ^ (splitTail d n j) *
                (c_tilde * (splitTail d n j : ℝ) + 1) ^ γ_tilde :=
            Finset.prod_nonneg fun j _ ↦ mul_nonneg (mul_nonneg
              (zpow_nonneg (zero_le_one.trans (hρ_ge1 j)) _)
              (pow_nonneg (zero_le_one.trans (hr j)) _)) (by positivity)
          have hprod_le :
              (∏ j ∈ (splitHead d n).support,
                (ρ_tilde j) ^ (-(splitHead d n j : ℤ)) * (r j) ^ (splitHead d n j) *
                  (c_tilde * (splitHead d n j : ℝ) + 1) ^ γ_tilde) *
                (∏ j ∈ (splitTail d n).support,
                  (ρ_tilde j) ^ (-(splitTail d n j : ℤ)) * (r j) ^ (splitTail d n j) *
                    (c_tilde * (splitTail d n j : ℝ) + 1) ^ γ_tilde) ≤
                B n := by
            calc _ ≤ B_E ⟨splitHead d n, splitHead_support_subset d n⟩ *
                    B_F ⟨splitTail d n, splitTail_support_subset d n⟩ :=
                  mul_le_mul hhead_bd htail_bd htail_nn (hBE_nn _)
              _ ≤ max 1 c * (B_E ⟨splitHead d n, splitHead_support_subset d n⟩ *
                    B_F ⟨splitTail d n, splitTail_support_subset d n⟩) :=
                  le_mul_of_one_le_left (mul_nonneg (hBE_nn _) (hBF_nn _)) (le_max_left _ _)
          exact hd_step.trans hprod_le

/-- **Abstract anchored $\ell^p$ summability lemma** (`arXiv_supplement_renamed.tex` Lemma
`lem:abstract-summability-2`): under `0 < p < 1`, `ε > 0`, `r ≥ 1`, `b ≥ 0`,
`b ⊙ r ∈ ℓ^p_M(ℕ)`, and `‖b ⊙ (r - 1)‖_1 < ε`, there exists a constant `C ≥ 0` depending only
on `(p, ε, c, γ, ξ, r, b)` such that every sequence `d` satisfying the admissible-$\bm{\rho}$
Cauchy-type bounds belongs to `InAnchoredLp p d` with `anchoredLpNorm p d ≤ C`. -/
theorem abstract_summability_anchored
    {p ε c γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε) (hc : 0 < c) (hγ : 0 < γ)
    {ξ : ℝ → ℝ} (hξ_nn : ∀ t, 1 < t → 0 ≤ ξ t)
    (hξ_cont : ContinuousOn ξ (Set.Ioi 1))
    (hξ_bdd : ∃ R M : ℝ, 1 < R ∧ ∀ t ≥ R, ξ t ≤ M)
    {r b : ℕ → ℝ} (hr : ∀ j, 1 ≤ r j) (hb : ∀ j, 0 ≤ b j)
    (hbr_mon : InMonotoneLp p (fun j ↦ b j * r j))
    (hbr_l1_sum : Summable (fun j ↦ b j * (r j - 1)))
    (hbr_l1_lt : (∑' j : ℕ, b j * (r j - 1)) < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (d : (ℕ →₀ ℕ) → ℝ),
        |d 0| ≤ c →
        (∀ (n : ℕ →₀ ℕ) (ρ : ℕ → ℝ), n ≠ 0 → IsAdmissibleRho b ε ρ →
          (∀ k ∈ n.support, 1 < ρ k) →
          |d n| ≤ ∏ k ∈ n.support,
            ξ (ρ k) * (ρ k) ^ (-(n k : ℤ)) * (r k) ^ (n k) * (c * (n k : ℝ) + 1) ^ γ) →
        InAnchoredLp p d ∧ anchoredLpNorm p d ≤ C := by
  obtain ⟨B, hB_nn, hB_anch, hB_sum, hB_bd⟩ := exists_anchored_majorant_of_cauchy_bound
    hp0 hp1 hε hc hγ hξ_nn hξ_cont hξ_bdd hr hb hbr_mon hbr_l1_sum hbr_l1_lt
  refine ⟨(∑' n : ℕ →₀ ℕ, B n ^ p) ^ (1 / p),
    Real.rpow_nonneg (tsum_nonneg fun n ↦ Real.rpow_nonneg (hB_nn n) p) _,
    fun d hd0 hd_bd ↦ ?_⟩
  exact inAnchoredLp_of_isAnchoredSeq hp0 hB_nn hB_anch hB_sum fun n ↦ hB_bd d hd0 hd_bd n

end AbstractSummabilityAnchored

end Papers.arxiv_2609_36709
