module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wai-Keong Mok, Tobias Haug, Wen Wei Ho,
   John Preskill, "Nature is stingy: Universality of Scrooge ensembles in quantum many-body
   systems", arXiv:2601.00266 (v3), https://arxiv.org/abs/2601.00266, DOI:
   https://doi.org/10.1103/tb52-jxmx. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00266.CondOffDiagBlocks
public import Papers.arxiv_2601_00266.Defs
public import Papers.arxiv_2601_00266.UnnormScroogeMean
public import Papers.arxiv_2601_00266.UnnormScroogeOutcomes

import Mathlib.Analysis.InnerProductSpace.Trace
import PaperLib.InformationTheory.UnitaryDesign.HaarSphereMoment
import Papers.arxiv_2601_00266.ScroogeMomentProperties
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Cross-Replica Variance of the Unnormalized Projected Moment

Formalization of `arXiv:2601.00266v3` (`main_v8.tex`, App. D lines 1670–1718): the Hilbert–Schmidt
variance bound for the unnormalized proxy projected `k`-th moment `unnormalizedProjectedMoment`
relative to `unnormScroogeProxyMean` under `unnormScroogeGen σ`, decomposing the second moment over
`(2k)`-replica permutations into block-diagonal pairs canceling the squared mean and cross-replica
permutations controlled by off-diagonal conditional blocks `condOffDiagBlock`.

## Main declarations
* `integral_hsNorm_unnormalizedProjectedMoment_sub_proxyMean_sq_le`: sharp Hilbert–Schmidt
  variance bound in terms of `∑_{z,z'} ‖σ_{A|z z'}‖₁²` (`App. D Eq. (1712)`).
* `integral_hsNorm_unnormalizedProjectedMoment_sub_proxyMean_sq_le_hsNorm`: simplified variance
  bound `≤ ((2k)! - (k!)²) D_A ‖σ‖₂²` (`App. D Eqs. (1712)–(1718)`).

## Source correspondence
`main_v8.tex` (`arXiv:2601.00266v3`): App. D, lines 1670–1718
(`Eqs. (1672), (1712)`).

## Formalization Notes
* Restores the factor `D_B` inside the full theorem downstream via the sharp sum over `z, z' : dB`.
-/

public section
noncomputable section

open MeasureTheory Metric TauCeti.Probability
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

namespace Papers.arxiv_2601_00266

section CrossReplicaVariance
variable {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

private def sumCongrEmb (k : ℕ) :
    Equiv.Perm (Fin k) × Equiv.Perm (Fin k) ↪ Equiv.Perm (Fin k ⊕ Fin k) where
  toFun p := Equiv.Perm.sumCongr p.1 p.2
  inj' p₁ p₂ h := Prod.ext
    (Equiv.ext fun r ↦ Sum.inl_injective (β := Fin k)
      (by simpa using Equiv.congr_fun h (Sum.inl r)))
    (Equiv.ext fun r ↦ Sum.inr_injective (α := Fin k)
      (by simpa using Equiv.congr_fun h (Sum.inr r)))

private lemma sq_factorial_mul_symSubspaceDim_le (D k : ℕ) :
    (k.factorial * Matrix.symSubspaceDim D k) ^ 2 ≤
      (2 * k).factorial * Matrix.symSubspaceDim D (2 * k) := by
  rw [Matrix.factorial_mul_symSubspaceDim, Matrix.factorial_mul_symSubspaceDim, two_mul,
    Finset.prod_range_add, sq]
  refine Nat.mul_le_mul_left _ ?_
  gcongr with j _; omega

private lemma prod_bool_filter {k : ℕ} (p : Fin k → Bool) (u v : ℝ) :
    (∏ r : Fin k, bif p r then u else v) =
      u ^ ((Finset.univ : Finset (Fin k)).filter fun r ↦ p r = true).card *
        v ^ ((Finset.univ : Finset (Fin k)).filter fun r ↦ ¬ p r = true).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin k ↦ p r = true)]
  congr 1
  · rw [Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2, Bool.cond_true],
      Finset.prod_const]
  · rw [Finset.prod_congr rfl fun r hr ↦ by
      rw [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hr).2, Bool.cond_false], Finset.prod_const]

private lemma sum_swap_Q_perm {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) :
    (∑ x : α, ∑ y : β, ∑ z : γ, f x y z) = ∑ z : γ, ∑ x : α, ∑ y : β, f x y z := by
  calc (∑ x : α, ∑ y : β, ∑ z : γ, f x y z)
      = ∑ x : α, ∑ z : γ, ∑ y : β, f x y z :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ z : γ, ∑ x : α, ∑ y : β, f x y z := Finset.sum_comm

omit [Fintype dB] [DecidableEq dB] in
private lemma crossReplica_trace_term_le [Finite dB] {σ : Matrix (dA × dB) (dA × dB) ℂ}
    (hσ : σ.PosSemidef) {z z' : dB} {k : ℕ} (hk : 1 ≤ k)
    {π : Equiv.Perm (Fin k ⊕ Fin k)} (hπ : π ∉ Finset.univ.map (sumCongrEmb k)) :
    ((σ.partialTraceLeft z z).re ^ (1 - (k : ℤ)) *
      (σ.partialTraceLeft z' z').re ^ (1 - (k : ℤ))) *
      ‖∑ K : Fin k ⊕ Fin k → dA, ∏ u : Fin k ⊕ Fin k,
        condOffDiagBlock σ (Sum.elim (fun _ ↦ z) (fun _ ↦ z') (π u))
          (Sum.elim (fun _ ↦ z) (fun _ ↦ z') u)
          (K (π u)) (K (Equiv.sumComm (Fin k) (Fin k) u))‖ ≤
      traceNorm (condOffDiagBlock σ z z') ^ 2 := by
  classical
  let _ := Fintype.ofFinite dB
  let α := Fin k ⊕ Fin k
  let τ : Equiv.Perm α := Equiv.sumComm (Fin k) (Fin k)
  let zV : α → dB := Sum.elim (fun _ ↦ z) (fun _ ↦ z')
  have hτ_symm : τ.symm = τ := Equiv.sumComm_symm (Fin k) (Fin k)
  have hτ_inv (u : α) : τ (τ u) = u := by cases u <;> rfl
  have hreind : ∑ K : α → dA, ∏ u : α,
      condOffDiagBlock σ (zV (π u)) (zV u) (K (π u)) (K (τ u)) =
      ∑ K : α → dA, ∏ u : α, condOffDiagBlock σ (zV (π u)) (zV u) (K ((τ * π) u)) (K u) :=
    (Equiv.sum_comp (Equiv.arrowCongr τ (Equiv.refl dA)) _).symm.trans <|
      Finset.sum_congr rfl fun K _ ↦ Finset.prod_congr rfl fun u _ ↦ by
        simp [Equiv.arrowCongr, Equiv.Perm.mul_apply, hτ_symm, hτ_inv]
  have hperm := norm_sum_prod_perm_le (2 * k) (by simp [α, Fintype.card_sum, two_mul]) (τ * π)
    (fun u ↦ condOffDiagBlock σ (zV (π u)) (zV u))
  rw [hreind]
  let S_LL := (Finset.univ : Finset (Fin k)).filter fun r ↦ (π (Sum.inl r)).isLeft = true
  let S_RL := (Finset.univ : Finset (Fin k)).filter fun r ↦ ¬ (π (Sum.inl r)).isLeft = true
  let S_LR := (Finset.univ : Finset (Fin k)).filter fun r ↦ (π (Sum.inr r)).isLeft = true
  let S_RR := (Finset.univ : Finset (Fin k)).filter fun r ↦ ¬ (π (Sum.inr r)).isLeft = true
  set a := S_LL.card; set b := S_RL.card
  have hab : a + b = k := by
    simpa [a, b, S_LL, S_RL, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ)
        fun r : Fin k ↦ (π (Sum.inl r)).isLeft = true
  have hac : a + S_LR.card = k := by
    let L_pre := (Finset.univ : Finset α).filter fun u ↦ (π u).isLeft = true
    let L_img := (Finset.univ : Finset α).filter fun v ↦ v.isLeft = true
    have hmap : L_pre.map π.toEmbedding = L_img := by
      ext v; simp only [L_pre, L_img, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply]
      exact ⟨fun ⟨u, hu, huv⟩ ↦ huv ▸ hu, fun hv ↦ ⟨π⁻¹ v, by simpa using hv, by simp⟩⟩
    have hcard_eq : L_pre.card = L_img.card := by rw [← hmap, Finset.card_map]
    have hcard_img : L_img.card = k := by
      rw [show L_img = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ by
          ext v; cases v <;> simp [L_img],
        Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hcard_pre : L_pre.card = a + S_LR.card := by
      rw [show L_pre = S_LL.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          S_LR.map ⟨Sum.inr, Sum.inr_injective⟩ by ext u; cases u <;> simp [L_pre, S_LL, S_LR],
        Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx hy ↦ by
          rcases Finset.mem_map.mp hx with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp hy with ⟨_, _, h⟩; cases h), Finset.card_map, Finset.card_map]
    omega
  have hc_eq : S_LR.card = b := by omega
  have hd_eq : S_RR.card = a := by
    have hcd : S_LR.card + S_RR.card = k := by
      simpa [S_LR, S_RR, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ)
          fun r : Fin k ↦ (π (Sum.inr r)).isLeft = true
    omega
  have hb_pos : 1 ≤ b := by
    by_contra! hb0
    have hb_zero : b = 0 := Nat.lt_one_iff.mp hb0
    have hRL0 : S_RL = ∅ := Finset.card_eq_zero.mp hb_zero
    have hLR0 : S_LR = ∅ := Finset.card_eq_zero.mp (hc_eq.trans hb_zero)
    have h1 (r : Fin k) : ∃ s : Fin k, π (Sum.inl r) = Sum.inl s := by
      have hr : r ∉ S_RL := by simp [hRL0]
      simp only [S_RL, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hr
      rcases h : π (Sum.inl r) with s | s; · exact ⟨s, rfl⟩
      rw [h] at hr; simp at hr
    have h2 (r : Fin k) : ∃ s : Fin k, π (Sum.inr r) = Sum.inr s := by
      have hr : r ∉ S_LR := by simp [hLR0]
      simp only [S_LR, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rcases h : π (Sum.inr r) with s | s; · rw [h] at hr; simp at hr
      exact ⟨s, rfl⟩
    let g₁ : Fin k → Fin k := fun r ↦ Classical.choose (h1 r)
    let g₂ : Fin k → Fin k := fun r ↦ Classical.choose (h2 r)
    have hg₁ (r) : π (Sum.inl r) = Sum.inl (g₁ r) := Classical.choose_spec (h1 r)
    have hg₂ (r) : π (Sum.inr r) = Sum.inr (g₂ r) := Classical.choose_spec (h2 r)
    let π₁ : Equiv.Perm (Fin k) := Equiv.ofBijective g₁ <| Finite.injective_iff_bijective.mp
      fun r₁ r₂ h ↦ Sum.inl_injective <| π.injective <| by rw [hg₁, hg₁, h]
    let π₂ : Equiv.Perm (Fin k) := Equiv.ofBijective g₂ <| Finite.injective_iff_bijective.mp
      fun r₁ r₂ h ↦ Sum.inr_injective <| π.injective <| by rw [hg₂, hg₂, h]
    refine hπ (Finset.mem_map.mpr ⟨(π₁, π₂), Finset.mem_univ _, ?_⟩)
    ext x; cases x with
    | inl r => exact (hg₁ r).symm
    | inr r => exact (hg₂ r).symm
  let qz := (σ.partialTraceLeft z z).re; let qz' := (σ.partialTraceLeft z' z').re
  let tzz' := traceNorm (condOffDiagBlock σ z z')
  have hqz_nn : 0 ≤ qz := (partialTraceLeft_diag_nonneg hσ z).1
  have hqz'_nn : 0 ≤ qz' := (partialTraceLeft_diag_nonneg hσ z').1
  have htn_zz : traceNorm (condOffDiagBlock σ z z) = qz := by
    rw [condOffDiagBlock_self, traceNorm_of_posSemidef (posSemidef_condMixedBlock hσ z),
      trace_condMixedBlock]
  have htn_z'z' : traceNorm (condOffDiagBlock σ z' z') = qz' := by
    rw [condOffDiagBlock_self, traceNorm_of_posSemidef (posSemidef_condMixedBlock hσ z'),
      trace_condMixedBlock]
  have htn_z'z : traceNorm (condOffDiagBlock σ z' z) = tzz' := by
    rw [← conjTranspose_condOffDiagBlock hσ.isHermitian z z', traceNorm_conjTranspose]
  have hzV (v : α) : zV v = bif v.isLeft then z else z' := by cases v <;> rfl
  have hprod_eq : ∏ u : α, traceNorm (condOffDiagBlock σ (zV (π u)) (zV u)) =
      qz ^ a * qz' ^ a * tzz' ^ (2 * b) := by
    rw [Fintype.prod_sum_type]; simp only [zV, Sum.elim_inl, Sum.elim_inr]
    have hl : (∏ r : Fin k, traceNorm (condOffDiagBlock σ
        (Sum.elim (fun _ ↦ z) (fun _ ↦ z') (π (Sum.inl r))) z)) = qz ^ a * tzz' ^ b := by
      have hcongr : (∏ r : Fin k, traceNorm (condOffDiagBlock σ (zV (π (Sum.inl r))) z)) =
          ∏ r : Fin k, bif (π (Sum.inl r)).isLeft then qz else tzz' :=
        Finset.prod_congr rfl fun r _ ↦ by
          rw [hzV]; cases h : (π (Sum.inl r)).isLeft
          · simp only [Bool.cond_false]; exact htn_z'z
          · simp only [Bool.cond_true]; exact htn_zz
      simpa only [zV, prod_bool_filter, S_LL, S_RL, a, b] using hcongr
    have hr : (∏ r : Fin k, traceNorm (condOffDiagBlock σ
        (Sum.elim (fun _ ↦ z) (fun _ ↦ z') (π (Sum.inr r))) z')) = tzz' ^ b * qz' ^ a := by
      have hcongr : (∏ r : Fin k, traceNorm (condOffDiagBlock σ (zV (π (Sum.inr r))) z')) =
          ∏ r : Fin k, bif (π (Sum.inr r)).isLeft then tzz' else qz' :=
        Finset.prod_congr rfl fun r _ ↦ by
          rw [hzV]; cases h : (π (Sum.inr r)).isLeft
          · simp only [Bool.cond_false]; exact htn_z'z'
          · simp only [Bool.cond_true]; rfl
      simpa only [zV, prod_bool_filter, S_LR, S_RR, hc_eq, hd_eq] using hcongr
    rw [hl, hr]; ring
  have hzero_case (ht0 : tzz' = 0) :
      (qz ^ (1 - (k : ℤ)) * qz' ^ (1 - (k : ℤ))) *
        ‖∑ K : α → dA, ∏ u : α,
          condOffDiagBlock σ (zV (π u)) (zV u) (K ((τ * π) u)) (K u)‖ ≤
        tzz' ^ 2 := by
    have hnorm0 : ‖∑ K : α → dA, ∏ u : α,
        condOffDiagBlock σ (zV (π u)) (zV u) (K ((τ * π) u)) (K u)‖ ≤ 0 := by
      refine hperm.trans_eq ?_
      rw [hprod_eq, ht0, zero_pow (by omega), mul_zero]
    have hle0 : (qz ^ (1 - (k : ℤ)) * qz' ^ (1 - (k : ℤ))) *
        ‖∑ K : α → dA, ∏ u : α,
          condOffDiagBlock σ (zV (π u)) (zV u) (K ((τ * π) u)) (K u)‖ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (zpow_nonneg hqz_nn _) (zpow_nonneg hqz'_nn _)) hnorm0
    exact hle0.trans (sq_nonneg _)
  rcases hqz_nn.eq_or_lt with hq0 | hz
  · refine hzero_case (sq_eq_zero_iff.mp (le_antisymm
      ((traceNorm_condOffDiagBlock_sq_le hσ z z').trans_eq
        (by dsimp only [qz] at hq0; rw [← hq0, zero_mul]))
      (sq_nonneg _)))
  rcases hqz'_nn.eq_or_lt with hq'0 | hz'
  · refine hzero_case (sq_eq_zero_iff.mp (le_antisymm
      ((traceNorm_condOffDiagBlock_sq_le hσ z z').trans_eq
        (by dsimp only [qz'] at hq'0; rw [← hq'0, mul_zero]))
      (sq_nonneg _)))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, b = m + 1 := ⟨b - 1, by omega⟩
  have ham : a + m = k - 1 := by omega
  have hprod_le : qz ^ a * qz' ^ a * tzz' ^ (2 * b) ≤
      tzz' ^ 2 * qz ^ (k - 1) * qz' ^ (k - 1) := by
    rw [hm]
    have hpow_m : (tzz' ^ 2) ^ m ≤ (qz * qz') ^ m :=
      pow_le_pow_left₀ (sq_nonneg _) (traceNorm_condOffDiagBlock_sq_le hσ z z') m
    calc qz ^ a * qz' ^ a * tzz' ^ (2 * (m + 1))
        = (qz ^ a * qz' ^ a * tzz' ^ 2) * (tzz' ^ 2) ^ m := by
          rw [show 2 * (m + 1) = 2 + 2 * m by ring, pow_add, pow_mul]; ring
      _ ≤ (qz ^ a * qz' ^ a * tzz' ^ 2) * (qz * qz') ^ m :=
          mul_le_mul_of_nonneg_left hpow_m
            (mul_nonneg (mul_nonneg (pow_nonneg hz.le a) (pow_nonneg hz'.le a)) (sq_nonneg _))
      _ = qz ^ a * qz ^ m * (qz' ^ a * qz' ^ m) * tzz' ^ 2 := by rw [mul_pow]; ring
      _ = tzz' ^ 2 * qz ^ (k - 1) * qz' ^ (k - 1) := by
          rw [← pow_add qz, ← pow_add qz', ham]; ring
  have hcancel (r : ℝ) (hr : 0 < r) : r ^ (1 - (k : ℤ)) * r ^ (k - 1) = 1 := by
    rw [← zpow_natCast r (k - 1), ← zpow_add₀ hr.ne',
      show (1 - (k : ℤ)) + ((k - 1 : ℕ) : ℤ) = 0 by omega, zpow_zero]
  refine (mul_le_mul_of_nonneg_left ((hperm.trans_eq hprod_eq).trans hprod_le)
    (mul_nonneg (zpow_nonneg hz.le _) (zpow_nonneg hz'.le _))).trans_eq ?_
  calc (qz ^ (1 - (k : ℤ)) * qz' ^ (1 - (k : ℤ))) * (tzz' ^ 2 * qz ^ (k - 1) * qz' ^ (k - 1))
      = (qz ^ (1 - (k : ℤ)) * qz ^ (k - 1)) * (qz' ^ (1 - (k : ℤ)) * qz' ^ (k - 1)) *
          tzz' ^ 2 := by ring
    _ = tzz' ^ 2 := by rw [hcancel qz hz, hcancel qz' hz', one_mul, one_mul]

private lemma integral_pair_condBlockProjector_unnormScrooge
    [Nonempty dA] [Nonempty dB] {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.PosSemidef)
    (k : ℕ) (z z' : dB) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        (tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z) *
          tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z')).trace
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) =
      ((Fintype.card (dA × dB) : ℂ) ^ (2 * k) *
        (((2 * k).factorial * Matrix.symSubspaceDim (Fintype.card (dA × dB)) (2 * k) : ℂ)⁻¹)) *
        ∑ π : Equiv.Perm (Fin k ⊕ Fin k),
          ∑ K : Fin k ⊕ Fin k → dA, ∏ u : Fin k ⊕ Fin k,
            condOffDiagBlock σ (Sum.elim (fun _ ↦ z) (fun _ ↦ z') (π u))
              (Sum.elim (fun _ ↦ z) (fun _ ↦ z') u)
              (K (π u)) (K (Equiv.sumComm (Fin k) (Fin k) u)) := by
  set μS := uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))
  let D := Fintype.card (dA × dB)
  let α := Fin k ⊕ Fin k
  let τ : Equiv.Perm α := Equiv.sumComm (Fin k) (Fin k)
  let zV : α → dB := Sum.elim (fun _ ↦ z) (fun _ ↦ z')
  let eα : α ≃ Fin (2 * k) := finSumFinEquiv.trans (finCongr (two_mul k).symm)
  let R (w : dB) := condPullbackRaw σ w
  have hhaar_α (P Q : α → dA × dB) :
      ∫ φ, (∏ u : α, φ.val (P u) * star (φ.val (Q u))) ∂μS =
        (((2 * k).factorial * Matrix.symSubspaceDim D (2 * k) : ℂ)⁻¹) *
          ∑ σp : Equiv.Perm α, if (fun u ↦ P (σp u)) = Q then 1 else 0 := by
    have h1 := congrFun (congrFun
      (Matrix.integral_uniformSphereMeasure_tensorPower_pureState (d := dA × dB) (2 * k))
      (P ∘ eα.symm)) (Q ∘ eα.symm)
    rw [Matrix.of_apply, Matrix.haarStateMoment_apply] at h1
    have hprod_e (φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1) :
        (∏ u : α, φ.val (P u) * star (φ.val (Q u))) =
          ∏ r : Fin (2 * k), φ.val ((P ∘ eα.symm) r) * star (φ.val ((Q ∘ eα.symm) r)) :=
      (Equiv.prod_comp eα.symm _).symm
    simp_rw [hprod_e]
    rw [h1, mul_inv, mul_comm ((Matrix.symSubspaceDim D (2 * k) : ℂ)⁻¹), mul_assoc]
    have hsum_eq : (∑ π : Equiv.Perm (Fin (2 * k)),
          if (fun r ↦ (P ∘ eα.symm) (π r)) = Q ∘ eα.symm then (1 : ℂ) else 0) *
        ((Matrix.symSubspaceDim D (2 * k) : ℂ)⁻¹) =
        ((Matrix.symSubspaceDim D (2 * k) : ℂ)⁻¹) *
          ∑ σp : Equiv.Perm α, if (fun u ↦ P (σp u)) = Q then 1 else 0 := by
      rw [mul_comm]; congr 1
      refine (Equiv.sum_comp (Equiv.permCongr eα) _).symm.trans
        (Finset.sum_congr rfl fun σp _ ↦ ?_)
      have hiff : ((fun r ↦ P (σp (eα.symm r))) = Q ∘ eα.symm) ↔ ((fun u ↦ P (σp u)) = Q) :=
        ⟨fun h ↦ funext fun x ↦ by simpa using congrFun h (eα x),
         fun h ↦ funext fun r ↦ congrFun h (eα.symm r)⟩
      simp only [Function.comp_def, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      exact if_congr hiff rfl rfl
    rw [← mul_assoc, mul_assoc ((2 * k).factorial : ℂ)⁻¹, hsum_eq, ← mul_assoc]
  have hpt (φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1) :
      (tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z) *
          tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z')).trace =
        (D : ℂ) ^ (2 * k) * ∑ K : α → dA, ∑ P : α → dA × dB, ∑ Q : α → dA × dB,
          (∏ u : α, R (zV u) (K u) (P u) * star (R (zV (τ u)) (K u) (Q u))) *
            (∏ u : α, φ.val (P u) * star (φ.val (Q u))) := by
    have hsqrt : (Real.sqrt D : ℂ) * star (Real.sqrt D : ℂ) = (D : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    have hcoord (w : dB) (iA : dA) : unnormScroogeGen σ φ.val.ofLp (iA, w) =
        (Real.sqrt D : ℂ) * ∑ p : dA × dB, R w iA p * φ.val p := by
      simp only [unnormScroogeGen_apply, scroogeDistortVec_apply, Matrix.mulVec, dotProduct, R,
        condPullbackRaw_apply]; rfl
    change (∑ I : Fin k → dA, ∑ J : Fin k → dA,
      (tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z)) I J *
        (tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z')) J I) = _
    have hsum_K : (∑ I : Fin k → dA, ∑ J : Fin k → dA,
        (tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z)) I J *
          (tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z')) J I) =
        ∑ K : α → dA,
          (tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z))
            (K ∘ Sum.inl) (K ∘ Sum.inr) *
          (tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z'))
            (K ∘ Sum.inr) (K ∘ Sum.inl) := by
      rw [← Fintype.sum_prod_type',
        ← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin k) (Fin k) dA)]; rfl
    rw [hsum_K, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    have hlhs : (tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z))
          (K ∘ Sum.inl) (K ∘ Sum.inr) *
        (tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z'))
          (K ∘ Sum.inr) (K ∘ Sum.inl) =
        (D : ℂ) ^ (2 * k) * ∏ u : α,
          (∑ p, R (zV u) (K u) p * φ.val p) *
            (∑ q, star (R (zV (τ u)) (K u) q) * star (φ.val q)) := by
      have hτ_inl (r : Fin k) : τ (Sum.inl r) = Sum.inr r := rfl
      have hτ_inr (r : Fin k) : τ (Sum.inr r) = Sum.inl r := rfl
      rw [Fintype.prod_sum_type, two_mul, pow_add, mul_mul_mul_comm]
      simp only [tensorPower_apply, condBlockProjector_apply, Function.comp_apply, zV,
        hτ_inl, hτ_inr, Sum.elim_inl, Sum.elim_inr, hcoord, star_mul', star_sum,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hsk : (Real.sqrt D : ℂ) ^ k * star (Real.sqrt D : ℂ) ^ k = (D : ℂ) ^ k := by
        rw [← mul_pow, hsqrt]
      rw [show (Real.sqrt D : ℂ) ^ k * (∏ r : Fin k, ∑ p, R z (K (Sum.inl r)) p * φ.val p) *
          (star (Real.sqrt D : ℂ) ^ k *
            ∏ r : Fin k, ∑ q, star (R z (K (Sum.inr r)) q) * star (φ.val q)) =
          (D : ℂ) ^ k * ((∏ r : Fin k, ∑ p, R z (K (Sum.inl r)) p * φ.val p) *
            (∏ r : Fin k, ∑ q, star (R z (K (Sum.inr r)) q) * star (φ.val q))) by
        rw [← hsk]; ring,
        show (Real.sqrt D : ℂ) ^ k * (∏ r : Fin k, ∑ p, R z' (K (Sum.inr r)) p * φ.val p) *
          (star (Real.sqrt D : ℂ) ^ k *
            ∏ r : Fin k, ∑ q, star (R z' (K (Sum.inl r)) q) * star (φ.val q)) =
          (D : ℂ) ^ k * ((∏ r : Fin k, ∑ p, R z' (K (Sum.inr r)) p * φ.val p) *
            (∏ r : Fin k, ∑ q, star (R z' (K (Sum.inl r)) q) * star (φ.val q))) by
        rw [← hsk]; ring]
      ring
    rw [hlhs]
    change (D : ℂ) ^ (2 * k) * ∏ u : α,
      (∑ p, R (zV u) (K u) p * φ.val p) *
        (∑ q, star (R (zV (τ u)) (K u) q) * star (φ.val q)) = _
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
    simp only [Finset.prod_mul_distrib]; ring
  have hcont_PQ (P Q : α → dA × dB) :
      Continuous (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
        ∏ u : α, φ.val (P u) * star (φ.val (Q u))) :=
    continuous_finsetProd _ fun u _ ↦
      ((EuclideanSpace.proj (P u)).continuous.comp continuous_subtype_val).mul
        (continuous_star.comp ((EuclideanSpace.proj (Q u)).continuous.comp
          continuous_subtype_val))
  have hint_K (K : α → dA) : Integrable (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
      ∑ P : α → dA × dB, ∑ Q : α → dA × dB,
        (∏ u : α, R (zV u) (K u) (P u) * star (R (zV (τ u)) (K u) (Q u))) *
          (∏ u : α, φ.val (P u) * star (φ.val (Q u)))) μS :=
    integrable_finsetSum _ fun P _ ↦ integrable_finsetSum _ fun Q _ ↦
      (integrable_of_continuous_sphere (hcont_PQ P Q)).const_mul _
  have hK_eval (K : α → dA) :
      (∫ φ, ∑ P : α → dA × dB, ∑ Q : α → dA × dB,
          (∏ u : α, R (zV u) (K u) (P u) * star (R (zV (τ u)) (K u) (Q u))) *
            (∏ u : α, φ.val (P u) * star (φ.val (Q u))) ∂μS) =
        (((2 * k).factorial * Matrix.symSubspaceDim D (2 * k) : ℂ)⁻¹) *
          ∑ π : Equiv.Perm α,
            ∏ u : α, condOffDiagBlock σ (zV (π u)) (zV u) (K (π u)) (K (τ u)) := by
    rw [integral_finsetSum _ fun P _ ↦ integrable_finsetSum _ fun Q _ ↦
      (integrable_of_continuous_sphere (hcont_PQ P Q)).const_mul _]
    have hQ_int (P : α → dA × dB) :
        ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
          ∑ Q : α → dA × dB,
            (∏ u : α, R (zV u) (K u) (P u) * star (R (zV (τ u)) (K u) (Q u))) *
              (∏ u : α, φ.val (P u) * star (φ.val (Q u))) ∂μS =
        (((2 * k).factorial * Matrix.symSubspaceDim D (2 * k) : ℂ)⁻¹) *
          ∑ Q : α → dA × dB,
            (∏ u : α, R (zV u) (K u) (P u) * star (R (zV (τ u)) (K u) (Q u))) *
              ∑ σp : Equiv.Perm α, if (fun u ↦ P (σp u)) = Q then 1 else 0 := by
      rw [integral_finsetSum _ fun Q _ ↦
        (integrable_of_continuous_sphere (hcont_PQ P Q)).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      rw [integral_const_mul, hhaar_α P Q]
      calc (∏ u, R (zV u) (K u) (P u) * star (R (zV (τ u)) (K u) (Q u))) *
            ((((2 * k).factorial * Matrix.symSubspaceDim D (2 * k) : ℂ)⁻¹) *
              ∑ σp : Equiv.Perm α, if (fun u ↦ P (σp u)) = Q then 1 else 0)
          = (((2 * k).factorial * Matrix.symSubspaceDim D (2 * k) : ℂ)⁻¹) *
              ((∏ u, R (zV u) (K u) (P u) * star (R (zV (τ u)) (K u) (Q u))) *
                ∑ σp : Equiv.Perm α, if (fun u ↦ P (σp u)) = Q then 1 else 0) := by ring
        _ = _ := rfl
    rw [Finset.sum_congr rfl fun P _ ↦ hQ_int P,
      ← Finset.mul_sum (s := (Finset.univ : Finset (α → dA × dB)))]; congr 1
    simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [sum_swap_Q_perm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine (Equiv.sum_comp (Equiv.mulRight τ) _).symm.trans (Finset.sum_congr rfl fun π _ ↦ ?_)
    have h1 (P : α → dA × dB) :
        (∏ u : α, R (zV u) (K u) (P u) * star (R (zV (τ u)) (K u) (P ((π * τ) u)))) =
        ∏ u : α, R (zV ((π * τ) u)) (K ((π * τ) u)) (P ((π * τ) u)) *
          star (R (zV (τ u)) (K u) (P ((π * τ) u))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        ← Equiv.prod_comp (π * τ) (fun u ↦ R (zV u) (K u) (P u))]
    simp_rw [Equiv.coe_mulRight, h1]
    rw [← Equiv.sum_comp (Equiv.arrowCongr (π * τ) (Equiv.refl (dA × dB)))]
    have har (x : α → dA × dB) (u : α) :
        (Equiv.arrowCongr (π * τ) (Equiv.refl (dA × dB)) x) ((π * τ) u) = x u := by
      simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq,
        Equiv.symm_apply_apply]
    have hsum_prod : (∑ i : α → dA × dB, ∏ u : α, R (zV ((π * τ) u)) (K ((π * τ) u)) (i u) *
        star (R (zV (τ u)) (K u) (i u))) =
        ∏ u : α, ∑ p : dA × dB,
          R (zV ((π * τ) u)) (K ((π * τ) u)) p * star (R (zV (τ u)) (K u) p) := by
      simpa only using (Fintype.prod_sum (fun u (p : dA × dB) ↦
        R (zV ((π * τ) u)) (K ((π * τ) u)) p * star (R (zV (τ u)) (K u) p))).symm
    rw [Finset.sum_congr rfl (fun i _ ↦ Finset.prod_congr rfl fun u _ ↦ by rw [har]),
      hsum_prod, ← Equiv.prod_comp τ]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hτv : τ (τ v) = v := by cases v <;> rfl
    have hπτ : (π * τ) (τ v) = π v := by simp [Equiv.Perm.mul_apply, hτv]
    rw [hτv, hπτ, ← condPullbackRaw_mul_conjTranspose_offDiag hσ]
    simp [Matrix.mul_apply, R]
  have htot_eq : ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
      (tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z) *
        tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z')).trace ∂μS =
      (D : ℂ) ^ (2 * k) * ∑ K : α → dA,
        ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
          ∑ P : α → dA × dB, ∑ Q : α → dA × dB,
            (∏ u : α, R (zV u) (K u) (P u) * star (R (zV (τ u)) (K u) (Q u))) *
              (∏ u : α, φ.val (P u) * star (φ.val (Q u))) ∂μS := by
    calc _ = ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
          (D : ℂ) ^ (2 * k) * ∑ K : α → dA, ∑ P : α → dA × dB, ∑ Q : α → dA × dB,
            (∏ u : α, R (zV u) (K u) (P u) * star (R (zV (τ u)) (K u) (Q u))) *
              (∏ u : α, φ.val (P u) * star (φ.val (Q u))) ∂μS :=
          integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ = (D : ℂ) ^ (2 * k) * _ := integral_const_mul _ _
      _ = _ := by rw [integral_finsetSum _ fun K _ ↦ hint_K K]
  rw [htot_eq]
  simp_rw [hK_eval, ← Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset (α → dA)))]
  ring

/-- Exact Hilbert–Schmidt variance bound for `unnormalizedProjectedMoment` under
`unnormScroogeGen σ` (`arXiv:2601.00266v3`, App. D Eq. (1712)). -/
theorem integral_hsNorm_unnormalizedProjectedMoment_sub_proxyMean_sq_le
    [Nonempty dA] [Nonempty dB] {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.PosSemidef)
    (k : ℕ) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        hsNorm (unnormalizedProjectedMoment (fun z ↦ (σ.partialTraceLeft z z).re)
          (unnormScroogeGen σ φ.val.ofLp) k - unnormScroogeProxyMean σ k) ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) ≤
      (((Fintype.card (dA × dB) : ℝ) ^ (2 * k)) /
        ((2 * k).factorial * Matrix.symSubspaceDim (Fintype.card (dA × dB)) (2 * k) : ℝ)) *
        (((2 * k).factorial - k.factorial ^ 2 : ℕ) : ℝ) *
        ∑ z : dB, ∑ z' : dB, traceNorm (condOffDiagBlock σ z z') ^ 2 := by
  set μS := uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))
  let q : dB → ℝ := fun z ↦ (σ.partialTraceLeft z z).re
  let Y (φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1) :=
    unnormalizedProjectedMoment q (unnormScroogeGen σ φ.val.ofLp) k
  let M := unnormScroogeProxyMean σ k
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rcases isEmpty_or_nonempty (sphere (0 : EuclideanSpace ℂ (dA × dB)) 1) with hemp | hne
    · rw [MeasureTheory.integral_of_isEmpty]; positivity
    · obtain ⟨φ₀⟩ := hne
      have hY_const (φ) : Y φ = Y φ₀ := by ext I J; simp [Y, tensorPower_apply]
      have hM_eq : M = Y φ₀ := by
        ext I J
        dsimp only [M]; rw [unnormScroogeProxyMean_apply]
        simp_rw [show ∀ φ, unnormalizedProjectedMoment (fun z ↦ (σ.partialTraceLeft z z).re)
          (unnormScroogeGen σ φ.val.ofLp) 0 I J = Y φ₀ I J from
          fun φ ↦ congrFun (congrFun (hY_const φ) I) J,
          integral_const, probReal_univ, one_smul]
      have h0 : (∫ φ, hsNorm (Y φ - M) ^ 2 ∂μS) = 0 := by
        simp_rw [hY_const, hM_eq, sub_self, hsNorm_zero, zero_pow two_ne_zero, integral_zero]
      rw [h0]; positivity
  · have hk : 1 ≤ k := hkpos
    have hvar : ∫ φ, hsNorm (Y φ - M) ^ 2 ∂μS =
        (∫ φ, (Y φ * Y φ).trace.re ∂μS) - (M * M).trace.re := by
      have hpt (φ) : hsNorm (Y φ - M) ^ 2 =
          (Y φ * Y φ).trace.re - 2 * (Y φ * M).trace.re + (M * M).trace.re := by
        have hh := (isHermitian_unnormalizedProjectedMoment q
          (unnormScroogeGen σ φ.val.ofLp) k).sub (isHermitian_unnormScroogeProxyMean σ k)
        rw [hsNorm_sq_of_isHermitian hh]
        have htr : ((Y φ - M) * (Y φ - M)).trace =
            (Y φ * Y φ).trace - (2 : ℝ) • (Y φ * M).trace + (M * M).trace := by
          simp only [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_mul_comm M (Y φ), two_smul]
          abel
        rw [htr, Complex.add_re, Complex.sub_re, Complex.real_smul, Complex.re_ofReal_mul]
      have hint_YY : Integrable (fun φ ↦ (Y φ * Y φ).trace.re) μS := by
        refine integrable_of_continuous_sphere <| Complex.continuous_re.comp ?_
        change Continuous fun φ ↦ ∑ I, ∑ J, Y φ I J * Y φ J I
        exact continuous_finsetSum _ fun I _ ↦ continuous_finsetSum _ fun J _ ↦
          (continuous_unnormalizedProjectedMoment_entry q σ k I J).mul
            (continuous_unnormalizedProjectedMoment_entry q σ k J I)
      have hint_YM : Integrable (fun φ ↦ (Y φ * M).trace.re) μS := by
        refine integrable_of_continuous_sphere <| Complex.continuous_re.comp ?_
        change Continuous fun φ ↦ ∑ I, ∑ J, Y φ I J * M J I
        exact continuous_finsetSum _ fun I _ ↦ continuous_finsetSum _ fun J _ ↦
          (continuous_unnormalizedProjectedMoment_entry q σ k I J).mul continuous_const
      simp_rw [hpt]
      rw [integral_quad_expand hint_YY hint_YM _, integral_re_trace_unnormalizedProjectedMoment_mul]
      ring
    let D := Fintype.card (dA × dB)
    let α := Fin k ⊕ Fin k
    let τ : Equiv.Perm α := Equiv.sumComm (Fin k) (Fin k)
    let zV (z z' : dB) : α → dB := Sum.elim (fun _ ↦ z) (fun _ ↦ z')
    let T (z z' : dB) (π : Equiv.Perm α) : ℂ :=
      ∑ K : α → dA, ∏ u : α, condOffDiagBlock σ (zV z z' (π u)) (zV z z' u) (K (π u)) (K (τ u))
    let eα : α ≃ Fin (2 * k) := finSumFinEquiv.trans (finCongr (two_mul k).symm)
    let N : Matrix (Fin k → dA) (Fin k → dA) ℂ :=
      ∑ z : dB, ((q z : ℂ) ^ (1 - (k : ℤ))) •
        (Matrix.symSubspaceProj dA k * tensorPower k (condMixedBlock σ z))
    have hN_herm : N.IsHermitian := by
      rw [Matrix.IsHermitian]
      simp only [N, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_symSubspaceProj,
        (isHermitian_tensorPower k (isHermitian_condMixedBlock hσ.isHermitian _)).eq,
        ← Complex.ofReal_zpow, Complex.star_def, Complex.conj_ofReal]
      exact Finset.sum_congr rfl fun z _ ↦ by
        rw [tensorPower_def, ← Matrix.commute_symSubspaceProj_piKronecker]
    have hNN_nn : 0 ≤ (N * N).trace.re := by
      rw [← hsNorm_sq_of_isHermitian hN_herm]; exact sq_nonneg _
    have hMM_eq : (M * M).trace.re =
        ((D : ℝ) ^ (2 * k) / (Matrix.symSubspaceDim D k : ℝ) ^ 2) * (N * N).trace.re := by
      have hMN : M = ((((D : ℝ) ^ k / (Matrix.symSubspaceDim D k : ℝ) : ℝ) : ℂ)) • N := by
        rw [show M = unnormScroogeProxyMean σ k from rfl,
          unnormScroogeProxyMean_eq_symSubspaceProj hσ k]
        congr 1; simp [D, Complex.ofReal_pow, Complex.ofReal_natCast, div_eq_mul_inv]
      rw [hMN, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
        ← Complex.ofReal_mul, Complex.re_ofReal_mul]
      congr 1; ring
    let S_diag : Finset (Equiv.Perm α) := Finset.univ.map (sumCongrEmb k)
    let S_cross : Finset (Equiv.Perm α) := Finset.univ \ S_diag
    have hdiag_sum (z z' : dB) :
        ∑ π ∈ S_diag, T z z' π = ((k.factorial : ℂ) ^ 2) *
          ((Matrix.symSubspaceProj dA k * tensorPower k (condMixedBlock σ z)) *
            (Matrix.symSubspaceProj dA k * tensorPower k (condMixedBlock σ z'))).trace := by
      rw [Finset.sum_map, Fintype.sum_prod_type]
      have hterm (π₁ π₂ : Equiv.Perm (Fin k)) :
          T z z' (sumCongrEmb k (π₁, π₂)) =
            ((Matrix.replicaPerm (d := dA) π₁ * tensorPower k (condMixedBlock σ z)) *
              (Matrix.replicaPerm (d := dA) π₂ * tensorPower k (condMixedBlock σ z'))).trace := by
        dsimp only [T]
        change (∑ K : α → dA, ∏ u : α,
            condOffDiagBlock σ (zV z z' (sumCongrEmb k (π₁, π₂) u)) (zV z z' u)
              (K (sumCongrEmb k (π₁, π₂) u)) (K (τ u))) =
            ∑ I : Fin k → dA, ∑ J : Fin k → dA,
              (Matrix.replicaPerm (d := dA) π₁ * tensorPower k (condMixedBlock σ z)) I J *
                (Matrix.replicaPerm (d := dA) π₂ * tensorPower k (condMixedBlock σ z')) J I
        rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin k) (Fin k) dA).symm,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
        rw [Fintype.prod_sum_type, tensorPower_def, tensorPower_def,
          Matrix.replicaPerm_mul_piKronecker_apply, Matrix.replicaPerm_mul_piKronecker_apply]
        congr 1 <;> refine Finset.prod_congr rfl fun r _ ↦ ?_
        · have hτl : τ (Sum.inl r) = Sum.inr r := rfl
          simp [zV, hτl, show sumCongrEmb k (π₁, π₂) = Equiv.Perm.sumCongr π₁ π₂ from rfl,
            Equiv.sumArrowEquivProdArrow]
        · have hτr : τ (Sum.inr r) = Sum.inl r := rfl
          simp [zV, hτr, show sumCongrEmb k (π₁, π₂) = Equiv.Perm.sumCongr π₁ π₂ from rfl,
            Equiv.sumArrowEquivProdArrow]
      simp_rw [hterm]
      simp only [Matrix.symSubspaceProj_def, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul,
        Finset.mul_sum, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hfactor : ∀ π₁ π₂ : Equiv.Perm (Fin k),
          (k.factorial : ℂ)⁻¹ * ((k.factorial : ℂ)⁻¹ *
            ((Matrix.replicaPerm (d := dA) π₁ * tensorPower k (condMixedBlock σ z)) *
              (Matrix.replicaPerm (d := dA) π₂ * tensorPower k (condMixedBlock σ z'))).trace) =
            ((k.factorial : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹) *
              ((Matrix.replicaPerm (d := dA) π₁ * tensorPower k (condMixedBlock σ z)) *
                (Matrix.replicaPerm (d := dA) π₂ * tensorPower k (condMixedBlock σ z'))).trace :=
        fun _ _ ↦ by ring
      simp_rw [hfactor, ← Finset.mul_sum]
      rw [← mul_assoc, ← sq, ← mul_pow, mul_inv_cancel₀ hk_ne, one_pow, one_mul, Finset.sum_comm]
    have hYY_eq : ∫ φ, (Y φ * Y φ).trace.re ∂μS =
        (((D : ℝ) ^ (2 * k) * (k.factorial : ℝ) ^ 2) /
          ((2 * k).factorial * Matrix.symSubspaceDim D (2 * k) : ℝ)) * (N * N).trace.re +
        (((D : ℝ) ^ (2 * k)) /
          ((2 * k).factorial * Matrix.symSubspaceDim D (2 * k) : ℝ)) *
          ∑ z : dB, ∑ z' : dB, (q z ^ (1 - (k : ℤ)) * q z' ^ (1 - (k : ℤ))) *
            ∑ π ∈ S_cross, (T z z' π).re := by
      have hYY_pt (φ) : (Y φ * Y φ).trace = ∑ z : dB, ∑ z' : dB,
          ((q z : ℂ) ^ (1 - (k : ℤ)) * (q z' : ℂ) ^ (1 - (k : ℤ))) *
            (tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z) *
              tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z')).trace := by
        simp only [Y, unnormalizedProjectedMoment_def, Finset.sum_mul, Finset.mul_sum,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_sum, Matrix.trace_smul,
          smul_eq_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun z' _ ↦
          by ring_nf
      have hint_zz' (z z' : dB) : Integrable (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
          ((q z : ℂ) ^ (1 - (k : ℤ)) * (q z' : ℂ) ^ (1 - (k : ℤ))) *
            (tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z) *
              tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z')).trace) μS := by
        refine (integrable_of_continuous_sphere ?_).const_mul _
        have htr : (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
            (tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z) *
              tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z')).trace) =
            fun φ ↦ ∑ I : Fin k → dA, ∑ J : Fin k → dA,
              (∏ r : Fin k, unnormScroogeGen σ φ.val.ofLp (I r, z) *
                star (unnormScroogeGen σ φ.val.ofLp (J r, z))) *
              (∏ r : Fin k, unnormScroogeGen σ φ.val.ofLp (J r, z') *
                star (unnormScroogeGen σ φ.val.ofLp (I r, z'))) := by
          funext φ
          change (∑ I, ∑ J,
            (tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z)) I J *
            (tensorPower k (condBlockProjector (unnormScroogeGen σ φ.val.ofLp) z')) J I) = _
          simp only [tensorPower_apply, condBlockProjector_apply]
        rw [htr]
        exact continuous_finsetSum _ fun I _ ↦ continuous_finsetSum _ fun J _ ↦
          (continuous_finsetProd _ fun r _ ↦ (continuous_unnormScroogeGen_coord σ (I r, z)).mul
            (continuous_star.comp (continuous_unnormScroogeGen_coord σ (J r, z)))).mul
          (continuous_finsetProd _ fun r _ ↦ (continuous_unnormScroogeGen_coord σ (J r, z')).mul
            (continuous_star.comp (continuous_unnormScroogeGen_coord σ (I r, z'))))
      have hint_tot : Integrable (fun φ ↦ (Y φ * Y φ).trace) μS := by
        rw [funext hYY_pt]
        exact integrable_finsetSum _ fun z _ ↦ integrable_finsetSum _ fun z' _ ↦ hint_zz' z z'
      have hre_comm : (∫ φ, (Y φ * Y φ).trace.re ∂μS) = (∫ φ, (Y φ * Y φ).trace ∂μS).re := by
        simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint_tot
      rw [hre_comm, funext hYY_pt, integral_finsetSum _ fun z _ ↦
        integrable_finsetSum _ fun z' _ ↦ hint_zz' z z']
      simp_rw [integral_finsetSum _ fun z' _ ↦ hint_zz' _ z', integral_const_mul]
      dsimp only [μS]
      simp_rw [integral_pair_condBlockProjector_unnormScrooge hσ k]
      have hsplit (z z' : dB) : ∑ π : Equiv.Perm α, T z z' π =
          (∑ π ∈ S_diag, T z z' π) + ∑ π ∈ S_cross, T z z' π := by
        rw [← Finset.sum_sdiff (Finset.subset_univ S_diag), add_comm]
      change (∑ x : dB, ∑ x_1 : dB, ((q x : ℂ) ^ (1 - (k : ℤ)) * (q x_1 : ℂ) ^ (1 - (k : ℤ))) *
        (((D : ℂ) ^ (2 * k) * (((2 * k).factorial * Matrix.symSubspaceDim D (2 * k) : ℂ)⁻¹)) *
          ∑ π : Equiv.Perm α, T x x_1 π)).re = _
      simp_rw [hsplit, hdiag_sum, mul_add, Finset.sum_add_distrib]
      have hNN_sum : (N * N).trace = ∑ z : dB, ∑ z' : dB,
          ((q z : ℂ) ^ (1 - (k : ℤ)) * (q z' : ℂ) ^ (1 - (k : ℤ))) *
            ((Matrix.symSubspaceProj dA k * tensorPower k (condMixedBlock σ z)) *
              (Matrix.symSubspaceProj dA k * tensorPower k (condMixedBlock σ z'))).trace := by
        simp only [N, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun z' _ ↦
          by ring_nf
      rw [Complex.add_re]; congr 1
      · have heq1 : (∑ x : dB, ∑ x_1 : dB, ((q x : ℂ) ^ (1 - (k : ℤ)) *
            (q x_1 : ℂ) ^ (1 - (k : ℤ))) * (((D : ℂ) ^ (2 * k) *
              (((2 * k).factorial * Matrix.symSubspaceDim D (2 * k) : ℂ)⁻¹)) *
            ((k.factorial : ℂ) ^ 2 *
              ((Matrix.symSubspaceProj dA k * tensorPower k (condMixedBlock σ x)) *
                (Matrix.symSubspaceProj dA k * tensorPower k (condMixedBlock σ x_1))).trace))) =
            ((((D : ℝ) ^ (2 * k) * (k.factorial : ℝ) ^ 2 /
              ((2 * k).factorial * Matrix.symSubspaceDim D (2 * k) : ℝ) : ℝ) : ℂ)) *
              (N * N).trace := by
          rw [hNN_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z' _ ↦ ?_
          push_cast; ring
        rw [heq1, Complex.re_ofReal_mul]
      · simp only [Complex.re_sum]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z' _ ↦ ?_
        have hc1 : ((q z : ℂ) ^ (1 - (k : ℤ)) * (q z' : ℂ) ^ (1 - (k : ℤ))) *
            (((D : ℂ) ^ (2 * k) * (((2 * k).factorial * Matrix.symSubspaceDim D (2 * k) : ℂ)⁻¹)) *
              ∑ π ∈ S_cross, T z z' π) =
            ((((D : ℝ) ^ (2 * k) /
              ((2 * k).factorial * Matrix.symSubspaceDim D (2 * k) : ℝ)) *
              (q z ^ (1 - (k : ℤ)) * q z' ^ (1 - (k : ℤ))) : ℝ) : ℂ) *
              ∑ π ∈ S_cross, T z z' π := by
          simp only [← Complex.ofReal_zpow]; push_cast; ring
        rw [hc1, Complex.re_ofReal_mul, Complex.re_sum]; ring
    have hdiag_nonpos :
        (((D : ℝ) ^ (2 * k) * (k.factorial : ℝ) ^ 2) /
          ((2 * k).factorial * Matrix.symSubspaceDim D (2 * k) : ℝ)) * (N * N).trace.re -
          (M * M).trace.re ≤ 0 := by
      rw [hMM_eq, ← sub_mul]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ hNN_nn
      have hden1 : (0 : ℝ) < ((2 * k).factorial * Matrix.symSubspaceDim D (2 * k) : ℝ) :=
        mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
          (Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos _))
      have hden2 : (0 : ℝ) < (Matrix.symSubspaceDim D k : ℝ) ^ 2 :=
        pow_pos (Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos k)) 2
      have hle_nat : ((k.factorial : ℝ) * (Matrix.symSubspaceDim D k : ℝ)) ^ 2 ≤
          ((2 * k).factorial * Matrix.symSubspaceDim D (2 * k) : ℝ) := by
        exact_mod_cast sq_factorial_mul_symSubspaceDim_le D k
      rw [sub_nonpos, div_le_div_iff₀ hden1 hden2]
      calc (D : ℝ) ^ (2 * k) * (k.factorial : ℝ) ^ 2 * (Matrix.symSubspaceDim D k : ℝ) ^ 2
          = (D : ℝ) ^ (2 * k) * ((k.factorial : ℝ) * (Matrix.symSubspaceDim D k : ℝ)) ^ 2 := by
            ring
        _ ≤ (D : ℝ) ^ (2 * k) * ((2 * k).factorial * Matrix.symSubspaceDim D (2 * k) : ℝ) :=
            mul_le_mul_of_nonneg_left hle_nat (by positivity)
    have hcross_card : S_cross.card = (2 * k).factorial - k.factorial ^ 2 := by
      have hcard_α : Fintype.card (Equiv.Perm α) = (2 * k).factorial := by
        rw [Fintype.card_congr (Equiv.permCongr eα), Fintype.card_perm, Fintype.card_fin]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard_α,
        Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
        sq]
    have hcross_le (z z' : dB) :
        (q z ^ (1 - (k : ℤ)) * q z' ^ (1 - (k : ℤ))) * ∑ π ∈ S_cross, (T z z' π).re ≤
          (((2 * k).factorial - k.factorial ^ 2 : ℕ) : ℝ) *
            traceNorm (condOffDiagBlock σ z z') ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ π ∈ S_cross, (q z ^ (1 - (k : ℤ)) * q z' ^ (1 - (k : ℤ))) * (T z z' π).re
          ≤ ∑ _π ∈ S_cross, traceNorm (condOffDiagBlock σ z z') ^ 2 :=
            Finset.sum_le_sum fun π hπ ↦
              (mul_le_mul_of_nonneg_left (Complex.re_le_norm _)
                (mul_nonneg (zpow_nonneg (partialTraceLeft_diag_nonneg hσ z).1 _)
                  (zpow_nonneg (partialTraceLeft_diag_nonneg hσ z').1 _))).trans
              (crossReplica_trace_term_le hσ hk (Finset.mem_sdiff.mp hπ).2)
        _ = _ := by rw [Finset.sum_const, hcross_card, nsmul_eq_mul]
    rw [hvar, hYY_eq]
    calc (((D : ℝ) ^ (2 * k) * (k.factorial : ℝ) ^ 2) /
            ((2 * k).factorial * Matrix.symSubspaceDim D (2 * k) : ℝ)) * (N * N).trace.re +
          (((D : ℝ) ^ (2 * k)) /
            ((2 * k).factorial * Matrix.symSubspaceDim D (2 * k) : ℝ)) *
            ∑ z : dB, ∑ z' : dB, (q z ^ (1 - (k : ℤ)) * q z' ^ (1 - (k : ℤ))) *
              ∑ π ∈ S_cross, (T z z' π).re - (M * M).trace.re
        ≤ 0 + (((D : ℝ) ^ (2 * k)) /
            ((2 * k).factorial * Matrix.symSubspaceDim D (2 * k) : ℝ)) *
            ∑ z : dB, ∑ z' : dB, (((2 * k).factorial - k.factorial ^ 2 : ℕ) : ℝ) *
              traceNorm (condOffDiagBlock σ z z') ^ 2 := by
          have hsum_le : ∑ z : dB, ∑ z' : dB, (q z ^ (1 - (k : ℤ)) * q z' ^ (1 - (k : ℤ))) *
                ∑ π ∈ S_cross, (T z z' π).re ≤
              ∑ z : dB, ∑ z' : dB, (((2 * k).factorial - k.factorial ^ 2 : ℕ) : ℝ) *
                traceNorm (condOffDiagBlock σ z z') ^ 2 :=
            Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun z' _ ↦ hcross_le z z'
          linarith [mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ ((D : ℝ) ^ (2 * k)) /
            ((2 * k).factorial * Matrix.symSubspaceDim D (2 * k) : ℝ) by positivity)]
      _ = _ := by simp_rw [← Finset.mul_sum]; ring

/-- Simplified Hilbert–Schmidt variance bound `≤ ((2k)! - (k!)²) D_A ‖σ‖₂²`
(`arXiv:2601.00266v3`, App. D Eqs. (1712)–(1718)). -/
theorem integral_hsNorm_unnormalizedProjectedMoment_sub_proxyMean_sq_le_hsNorm
    [Nonempty dA] [Nonempty dB] {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.PosSemidef)
    (k : ℕ) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        hsNorm (unnormalizedProjectedMoment (fun z ↦ (σ.partialTraceLeft z z).re)
          (unnormScroogeGen σ φ.val.ofLp) k - unnormScroogeProxyMean σ k) ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) ≤
      (((2 * k).factorial - k.factorial ^ 2 : ℕ) : ℝ) * (Fintype.card dA : ℝ) * hsNorm σ ^ 2 := by
  have h1 := integral_hsNorm_unnormalizedProjectedMoment_sub_proxyMean_sq_le hσ k
  have hfrac : ((Fintype.card (dA × dB) : ℝ) ^ (2 * k)) /
      ((2 * k).factorial * Matrix.symSubspaceDim (Fintype.card (dA × dB)) (2 * k) : ℝ) ≤ 1 := by
    rw [div_le_one (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos _)))]
    exact_mod_cast Matrix.pow_le_factorial_mul_symSubspaceDim (Fintype.card (dA × dB)) (2 * k)
  refine h1.trans ?_
  calc (((Fintype.card (dA × dB) : ℝ) ^ (2 * k)) /
          ((2 * k).factorial * Matrix.symSubspaceDim (Fintype.card (dA × dB)) (2 * k) : ℝ)) *
          (((2 * k).factorial - k.factorial ^ 2 : ℕ) : ℝ) *
          ∑ z : dB, ∑ z' : dB, traceNorm (condOffDiagBlock σ z z') ^ 2
      ≤ 1 * (((2 * k).factorial - k.factorial ^ 2 : ℕ) : ℝ) *
          ((Fintype.card dA : ℝ) * hsNorm σ ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _))
          (sum_traceNorm_condOffDiagBlock_sq_le σ)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    _ = _ := by ring

end CrossReplicaVariance

end Papers.arxiv_2601_00266
