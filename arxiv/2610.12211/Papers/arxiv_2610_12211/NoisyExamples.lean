module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hazar Yueksel, "Verification with Transfer:
   Exact Information Frontiers and Their Price in Calls", arXiv:2610.12211 (v1),
   https://arxiv.org/abs/2610.12211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12211.FixedSources
public import Papers.arxiv_2610_12211.NoisySep

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counted-Calls Separation and Channel-Shape Separations

Formalizes Proposition 8(ii) (`prop:noisy`(ii), Appendix I) and Appendix L (`sec:channels`,
eq. (31) and Table 1 channel-shape separations) from `arXiv:2610.12211v1` under standard Lean
axioms:

- **Proposition 8(ii) (`prop:noisy`(ii), Appendix I)**: counted-calls separation on the two-source
  Z-channel bank (`zChannelKernel`, `zSourceBank`, interleaved optimum `ε * η`, source-first
  optimum `min (η / 2) (ε * (1 + η) / 2)`, unbounded `1 / (2 * η)` ratio at `ε = η`, failure
  of source-first reordering under noise, and recovery of `ε * η` with two upfront calls).
- **Appendix L (`sec:channels`, eq. (31) & Table 1)**: exact single-source value `sourceValue`
  (`eq31_single_source`), general `(M, ℓ)` balanced-partition vs reveal–erasure separation,
  concrete `M = 256, n = 15` Table 1 values, and `M = 2 ^ (k ^ 2)` asymptotic separation.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Finset Filter InformationTheory

namespace Papers.arxiv_2610_12211

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma logb_two_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Real.logb 2 x < Real.logb 2 y :=
  div_lt_div_of_pos_right (Real.log_lt_log hx hxy) log_two_pos

private lemma logb_two_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.logb 2 x ≤ Real.logb 2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) log_two_pos.le

private lemma logb_two_pow (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = n := by
  rw [Real.logb, Real.log_pow, mul_div_cancel_right₀ _ log_two_pos.ne']

/-! ### Proposition 8(ii): counted-calls separation on the two-source Z-channel bank -/

section CountedCallsSeparation

/-- Z-channel source kernel for request `r : Bool`: outputs `true` with probability `1 - η` when
`θ ≠ r` and `0` when `θ = r` (miss probability `η` on a true `1`, zero false positives). -/
def zChannelKernel (η : ℝ) (_hη0 : 0 ≤ η) (_hη1 : η ≤ 1) (r : Bool) : DiscreteChannel Bool Bool :=
  fun θ ↦ InformationTheory.bernoulliPMF (if θ != r then 1 - η else 0)

lemma zChannelKernel_def (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (r θ : Bool) :
    zChannelKernel η hη0 hη1 r θ =
      InformationTheory.bernoulliPMF (if θ != r then 1 - η else 0) := by rfl

@[simp] lemma toReal_zChannelKernel_apply (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (r θ z : Bool) :
    (zChannelKernel η hη0 hη1 r θ z).toReal =
      if z then (if θ != r then 1 - η else 0) else (if θ != r then η else 1) := by
  rw [zChannelKernel_def,
    toReal_bernoulliPMF_apply (by split_ifs <;> linarith) (by split_ifs <;> linarith)]
  cases z <;> cases θ <;> cases r <;> simp

/-- Fixed two-source Z-channel bank over binary worlds, requests, and replies. -/
def zSourceBank (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : FixedBank Bool Bool Bool where
  avail _ _ := True
  kernel _ r := zChannelKernel η hη0 hη1 r

@[simp] lemma zSourceBank_avail (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (tr : List (Bool × Bool)) (r : Bool) : (zSourceBank η hη0 hη1).avail tr r = True := by rfl

@[simp] lemma zSourceBank_kernel (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (tr : List (Bool × Bool)) (r : Bool) :
    (zSourceBank η hη0 hη1).kernel tr r = zChannelKernel η hη0 hη1 r := by rfl

/-- Interleaved protocol on the Z-channel bank: query `false`, call the source for the favoured
answer `g = !b`, and flip `g` if it reports `true`. -/
def zInterProto (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : FixedProto Bool Bool Bool Bool :=
  .verify false fun b ↦
    .call (!b) (zChannelKernel η hη0 hη1 (!b)) fun z ↦ .stop (if z then b else !b)

lemma zInterProto_def (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    zInterProto η hη0 hη1 = .verify false fun b ↦
      .call (!b) (zChannelKernel η hη0 hη1 (!b)) fun z ↦ .stop (if z then b else !b) := by rfl

/-- Interleaved achievability on the Z-channel bank: `zInterProto` respects `zSourceBank`, uses at
most one call and one noisy query, and attains error probability $\varepsilon\eta$. -/
theorem prop8ii_inter_achieve {ε η : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    let t := zInterProto η hη0 hη1
    t.RespectsBank (zSourceBank η hη0 hη1) [] ∧ t.toProto.qdepth ≤ 1 ∧ t.toProto.vdepth ≤ 1 ∧
      noisyErr ε hε0 hε1 t.toProto = ε * η := by
  dsimp only
  refine ⟨⟨⟨trivial, rfl, fun _ ↦ trivial⟩, ⟨trivial, rfl, fun _ ↦ trivial⟩⟩, ?_, ?_, ?_⟩
  · simp [zInterProto_def]
  · simp [zInterProto_def]
  · rw [noisyErr_def, Proto.pAcc_def]
    simp only [zInterProto_def, FixedProto.toProto_verify, FixedProto.toProto_call,
      FixedProto.toProto_stop, Fintype.sum_bool, toReal_qBool, Proto.acc_verify, Proto.acc_call,
      Proto.acc_stop, uniqAcc_def, toReal_binarySymmetricChannel_apply, toReal_zChannelKernel_apply]
    norm_num; ring

private def zE00 (w : Bool → ℝ) : ℝ := min (w false) (w true)

private def zVopt (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (F : (Bool → ℝ) → ℝ) (w : Bool → ℝ) : ℝ :=
  min (∑ b : Bool, F fun θ ↦ w θ * (binarySymmetricChannel ε hε0 hε1 (uniqAcc θ false) b).toReal)
    (∑ b : Bool, F fun θ ↦ w θ * (binarySymmetricChannel ε hε0 hε1 (uniqAcc θ true) b).toReal)

private def zCopt (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (F : (Bool → ℝ) → ℝ) (w : Bool → ℝ) : ℝ :=
  min (∑ z : Bool, F fun θ ↦ w θ * (zChannelKernel η hη0 hη1 false θ z).toReal)
    (∑ z : Bool, F fun θ ↦ w θ * (zChannelKernel η hη0 hη1 true θ z).toReal)

private def zEm (ε η : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ℕ → ℕ → (Bool → ℝ) → ℝ
  | 0, 0 => zE00
  | 0, _ + 1 => fun w ↦ min (zE00 w) (zVopt ε hε0 hε1 zE00 w)
  | _ + 1, 0 => fun w ↦ min (zE00 w) (zCopt η hη0 hη1 zE00 w)
  | _ + 1, _ + 1 => fun w ↦ min (min (zE00 w) (zVopt ε hε0 hε1
      (fun u ↦ min (zE00 u) (zCopt η hη0 hη1 zE00 u)) w))
      (zCopt η hη0 hη1 (fun u ↦ min (zE00 u) (zVopt ε hε0 hε1 zE00 u)) w)

private lemma zE00_smul (w : Bool → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    zE00 (fun θ ↦ w θ * a) = a * zE00 w := by
  simp only [zE00, mul_min_of_nonneg _ _ ha]; congr 1 <;> ring

private lemma zVopt_smul {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {F : (Bool → ℝ) → ℝ}
    (hF : ∀ w {a : ℝ}, 0 ≤ a → F (fun θ ↦ w θ * a) = a * F w) (w : Bool → ℝ) {a : ℝ}
    (ha : 0 ≤ a) :
    zVopt ε hε0 hε1 F (fun θ ↦ w θ * a) = a * zVopt ε hε0 hε1 F w := by
  have h : ∀ y b, F (fun θ ↦ w θ * a * (binarySymmetricChannel ε hε0 hε1 (uniqAcc θ y) b).toReal) =
      a * F (fun θ ↦ w θ * (binarySymmetricChannel ε hε0 hε1 (uniqAcc θ y) b).toReal) :=
    fun y b ↦ by rw [← hF _ ha]; congr 1; funext θ; ring
  simp only [zVopt, h, ← Finset.mul_sum, mul_min_of_nonneg _ _ ha]

private lemma zCopt_smul {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {F : (Bool → ℝ) → ℝ}
    (hF : ∀ w {a : ℝ}, 0 ≤ a → F (fun θ ↦ w θ * a) = a * F w) (w : Bool → ℝ) {a : ℝ}
    (ha : 0 ≤ a) :
    zCopt η hη0 hη1 F (fun θ ↦ w θ * a) = a * zCopt η hη0 hη1 F w := by
  have h : ∀ r z, F (fun θ ↦ w θ * a * (zChannelKernel η hη0 hη1 r θ z).toReal) =
      a * F (fun θ ↦ w θ * (zChannelKernel η hη0 hη1 r θ z).toReal) := fun r z ↦ by
    rw [← hF _ ha]; congr 1; funext θ; ring
  simp only [zCopt, h, ← Finset.mul_sum, mul_min_of_nonneg _ _ ha]

private lemma zEm_smul {ε η : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ∀ c v (w : Bool → ℝ) {a : ℝ}, 0 ≤ a →
      zEm ε η hε0 hε1 hη0 hη1 c v (fun θ ↦ w θ * a) = a * zEm ε η hε0 hε1 hη0 hη1 c v w
  | 0, 0, w, _, ha => zE00_smul w ha
  | 0, _ + 1, w, _, ha => by
      simp only [zEm, zE00_smul w ha, zVopt_smul hε0 hε1 zE00_smul w ha, mul_min_of_nonneg _ _ ha]
  | _ + 1, 0, w, _, ha => by
      simp only [zEm, zE00_smul w ha, zCopt_smul hη0 hη1 zE00_smul w ha, mul_min_of_nonneg _ _ ha]
  | _ + 1, _ + 1, w, _, ha => by
      have h10 : ∀ u {b : ℝ}, 0 ≤ b → min (zE00 fun θ ↦ u θ * b)
          (zCopt η hη0 hη1 zE00 fun θ ↦ u θ * b) =
          b * min (zE00 u) (zCopt η hη0 hη1 zE00 u) :=
        fun u _ hb ↦ by
          rw [zE00_smul u hb, zCopt_smul hη0 hη1 zE00_smul u hb, mul_min_of_nonneg _ _ hb]
      have h01 : ∀ u {b : ℝ}, 0 ≤ b → min (zE00 fun θ ↦ u θ * b)
          (zVopt ε hε0 hε1 zE00 fun θ ↦ u θ * b) =
          b * min (zE00 u) (zVopt ε hε0 hε1 zE00 u) :=
        fun u _ hb ↦ by
          rw [zE00_smul u hb, zVopt_smul hε0 hε1 zE00_smul u hb, mul_min_of_nonneg _ _ hb]
      simp only [zEm, zE00_smul w ha,
        zVopt_smul (F := fun u ↦ min (zE00 u) (zCopt η hη0 hη1 zE00 u)) hε0 hε1 h10 w ha,
        zCopt_smul (F := fun u ↦ min (zE00 u) (zVopt ε hε0 hε1 zE00 u)) hη0 hη1 h01 w ha,
        mul_min_of_nonneg _ _ ha]

private lemma err_split_pmf {α : Type*} [Fintype α] (w : Bool → ℝ) (K : DiscreteChannel Bool α)
    (a : Bool → α → ℝ) :
    ∑ θ : Bool, w θ * (1 - ∑ z : α, (K θ z).toReal * a θ z) =
      ∑ z : α, ∑ θ : Bool, w θ * (K θ z).toReal * (1 - a θ z) := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun θ _ ↦ ?_
  have h1 : 1 - ∑ z : α, (K θ z).toReal * a θ z = ∑ z : α, (K θ z).toReal * (1 - a θ z) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, (K θ).sum_toReal_eq_one]
  rw [h1, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma zErrMass_ge {ε η : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ∀ (t : FixedProto Bool Bool Bool Bool) (tr : List (Bool × Bool)),
      t.RespectsBank (zSourceBank η hη0 hη1) tr → ∀ c v : ℕ, c ≤ 1 → v ≤ 1 →
      t.toProto.qdepth ≤ c → t.toProto.vdepth ≤ v → ∀ w : Bool → ℝ, (∀ θ, 0 ≤ w θ) →
      zEm ε η hε0 hε1 hη0 hη1 c v w ≤
        ∑ θ : Bool, w θ * (1 - t.toProto.acc uniqAcc (binarySymmetricChannel ε hε0 hε1) θ)
  | .stop y, _, _, c, v, _, _, _, _, w, _ => by
      have hle : zEm ε η hε0 hε1 hη0 hη1 c v w ≤ zE00 w := by
        rcases c with _ | _ <;> rcases v with _ | _
        · exact le_rfl
        · exact min_le_left _ _
        · exact min_le_left _ _
        · exact (min_le_left _ _).trans (min_le_left _ _)
      refine hle.trans ?_; cases y <;> simp [zE00, uniqAcc_def]
  | .verify y next, tr, hB, c, v, hc, hv, hqd, hvd, w, hw => by
      simp only [FixedProto.toProto_verify, Proto.vdepth_verify, Proto.qdepth_verify] at hvd hqd
      have hv1 : v = 1 := by omega
      subst hv1
      simp only [FixedProto.toProto_verify, Proto.acc_verify]
      rw [err_split_pmf w (fun θ ↦ binarySymmetricChannel ε hε0 hε1 (uniqAcc θ y))]
      have hstep : zEm ε η hε0 hε1 hη0 hη1 c 1 w ≤ ∑ b : Bool,
          zEm ε η hε0 hε1 hη0 hη1 c 0 fun θ ↦
            w θ * (binarySymmetricChannel ε hε0 hε1 (uniqAcc θ y) b).toReal := by
        cases c with
        | zero =>
          refine (min_le_right _ _).trans ?_
          cases y <;> [exact min_le_left _ _; exact min_le_right _ _]
        | succ c' =>
          refine (min_le_left _ _).trans ((min_le_right _ _).trans ?_)
          cases y <;> [exact min_le_left _ _; exact min_le_right _ _]
      refine hstep.trans (Finset.sum_le_sum fun b _ ↦ zErrMass_ge hε0 hε1 hη0 hη1 (next b) tr
        (by cases b; exacts [hB.2, hB.1]) c 0 hc (Nat.zero_le _)
        (by cases b <;> [exact (le_max_right _ _).trans hqd; exact (le_max_left _ _).trans hqd])
        (by
          have hmax : (next b).toProto.vdepth ≤
              max (next true).toProto.vdepth (next false).toProto.vdepth := by
            cases b <;> [exact le_max_right _ _; exact le_max_left _ _]
          omega)
        _ fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg)
  | .call r K next, tr, hB, c, v, hc, hv, hqd, hvd, w, hw => by
      simp only [FixedProto.toProto_call, Proto.qdepth_call, Proto.vdepth_call] at hqd hvd
      have hc1 : c = 1 := by omega
      subst hc1
      rcases hB with ⟨_, hK, hB'⟩; simp only [zSourceBank_kernel] at hK; subst hK
      simp only [FixedProto.toProto_call, Proto.acc_call]
      rw [err_split_pmf w (zChannelKernel η hη0 hη1 r)]
      have hstep : zEm ε η hε0 hε1 hη0 hη1 1 v w ≤ ∑ z : Bool,
          zEm ε η hε0 hε1 hη0 hη1 0 v fun θ ↦ w θ * (zChannelKernel η hη0 hη1 r θ z).toReal := by
        cases v <;> refine (min_le_right _ _).trans ?_ <;>
          (cases r <;> [exact min_le_left _ _; exact min_le_right _ _])
      refine hstep.trans (Finset.sum_le_sum fun z _ ↦ zErrMass_ge hε0 hε1 hη0 hη1 (next z)
        (tr ++ [(r, z)]) (hB' z) 0 v (Nat.zero_le _) hv
        (by have := Finset.le_sup (f := fun z' ↦ (next z').toProto.qdepth) (mem_univ z); omega)
        ((Finset.le_sup (f := fun z' ↦ (next z').toProto.vdepth) (mem_univ z)).trans hvd)
        _ fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg)
  | .rand μ next, tr, hB, c, v, hc, hv, hqd, hvd, w, hw => by
      simp only [FixedProto.toProto_rand, Proto.qdepth_rand, Proto.vdepth_rand] at hqd hvd
      simp only [FixedProto.toProto_rand, Proto.acc_rand]
      rw [err_split_pmf w (fun _ ↦ μ)]
      have hsum : zEm ε η hε0 hε1 hη0 hη1 c v w = ∑ z : Bool,
          zEm ε η hε0 hε1 hη0 hη1 c v fun θ ↦ w θ * (μ z).toReal := by
        simp_rw [zEm_smul hε0 hε1 hη0 hη1 c v w ENNReal.toReal_nonneg, ← Finset.sum_mul,
          μ.sum_toReal_eq_one, one_mul]
      rw [hsum]
      exact Finset.sum_le_sum fun z _ ↦ zErrMass_ge hε0 hε1 hη0 hη1 (next z) tr (hB z) c v hc hv
        ((Finset.le_sup (f := fun z' ↦ (next z').toProto.qdepth) (mem_univ z)).trans hqd)
        ((Finset.le_sup (f := fun z' ↦ (next z').toProto.vdepth) (mem_univ z)).trans hvd)
        _ fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg

private lemma le_min_add_min {A B C D X : ℝ} (h1 : X ≤ A + C) (h2 : X ≤ A + D) (h3 : X ≤ B + C)
    (h4 : X ≤ B + D) : X ≤ min A B + min C D := by
  rcases min_cases A B with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases min_cases C D with ⟨hc, _⟩ | ⟨hc, _⟩ <;>
    rw [ha, hc] <;> assumption

private lemma zE10_ge {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {w : Bool → ℝ} (hw : ∀ θ, 0 ≤ w θ) :
    η * zE00 w ≤ min (zE00 w) (zCopt η hη0 hη1 zE00 w) := by
  have hm0 : zE00 w ≤ w false := min_le_left _ _
  have hm1 : zE00 w ≤ w true := min_le_right _ _
  have hE0 : 0 ≤ zE00 w := le_min (hw false) (hw true)
  refine le_min (by nlinarith) (le_min ?_ ?_)
  · rw [Fintype.sum_bool]
    have h0 : 0 ≤ zE00 fun θ ↦ w θ * (zChannelKernel η hη0 hη1 false θ true).toReal :=
      le_min (mul_nonneg (hw false) ENNReal.toReal_nonneg)
        (mul_nonneg (hw true) ENNReal.toReal_nonneg)
    have h1 : η * zE00 w ≤ zE00 fun θ ↦ w θ * (zChannelKernel η hη0 hη1 false θ false).toReal :=
      le_min (by simp [toReal_zChannelKernel_apply]; nlinarith)
        (by simp [toReal_zChannelKernel_apply]; nlinarith)
    linarith
  · rw [Fintype.sum_bool]
    have h0 : 0 ≤ zE00 fun θ ↦ w θ * (zChannelKernel η hη0 hη1 true θ true).toReal :=
      le_min (mul_nonneg (hw false) ENNReal.toReal_nonneg)
        (mul_nonneg (hw true) ENNReal.toReal_nonneg)
    have h1 : η * zE00 w ≤ zE00 fun θ ↦ w θ * (zChannelKernel η hη0 hη1 true θ false).toReal :=
      le_min (by simp [toReal_zChannelKernel_apply]; nlinarith)
        (by simp [toReal_zChannelKernel_apply]; nlinarith)
    linarith

private lemma zE01_ge {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) {w : Bool → ℝ} (hw : ∀ θ, 0 ≤ w θ) :
    emin ε w ≤ min (zE00 w) (zVopt ε hε0 (by linarith) zE00 w) := by
  have hw0 := hw false; have hw1 := hw true
  have e1 : emin ε w ≤ w false := (emin_def ε w ▸ min_le_left _ _).trans (min_le_left _ _)
  have e2 : emin ε w ≤ w true := (emin_def ε w ▸ min_le_left _ _).trans (min_le_right _ _)
  have e3 : emin ε w ≤ ε * (w false + w true) := emin_def ε w ▸ min_le_right _ _
  refine le_min (le_min e1 e2) (le_min ?_ ?_)
  · rw [Fintype.sum_bool]
    simp only [zE00, uniqAcc_def, toReal_binarySymmetricChannel_apply]; norm_num
    apply le_min_add_min <;> nlinarith
  · rw [Fintype.sum_bool]
    simp only [zE00, uniqAcc_def, toReal_binarySymmetricChannel_apply]; norm_num
    apply le_min_add_min <;> nlinarith

/-- Interleaved lower bound on the two-source Z-channel bank: any protocol complying with
`zSourceBank` under `qdepth ≤ 1`, `vdepth ≤ 1` has error at least $\varepsilon\eta$. -/
theorem prop8ii_inter_lower {ε η : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (t : FixedProto Bool Bool Bool Bool) (hB : t.RespectsBank (zSourceBank η hη0 hη1) [])
    (hq : t.toProto.qdepth ≤ 1) (hv : t.toProto.vdepth ≤ 1) :
    ε * η ≤ noisyErr ε hε0 (by linarith) t.toProto := by
  have h1 := zErrMass_ge hε0 (by linarith) hη0 hη1 t [] hB 1 1 le_rfl le_rfl hq hv
    (fun θ ↦ (qBool θ).toReal) fun _ ↦ ENNReal.toReal_nonneg
  have herr : ∑ θ : Bool, (qBool θ).toReal *
      (1 - t.toProto.acc uniqAcc (binarySymmetricChannel ε hε0 (by linarith)) θ) =
      noisyErr ε hε0 (by linarith) t.toProto := by
    rw [noisyErr_def, Proto.pAcc_def]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, qBool.sum_toReal_eq_one]
  refine le_trans ?_ (herr ▸ h1)
  have hεη : ε * η ≤ ε := by nlinarith
  refine le_min (le_min (le_min (by simp; linarith) (by simp; linarith)) ?_) ?_
  · have key : ∀ y : Bool, ε * η ≤ ∑ b : Bool,
        min (zE00 fun θ ↦ (qBool θ).toReal *
            (binarySymmetricChannel ε hε0 (by linarith) (uniqAcc θ y) b).toReal)
          (zCopt η hη0 hη1 zE00 fun θ ↦ (qBool θ).toReal *
            (binarySymmetricChannel ε hε0 (by linarith) (uniqAcc θ y) b).toReal) := fun y ↦ by
      rw [Fintype.sum_bool]
      have hsub : ∀ b : Bool, ε / 2 ≤ zE00 fun θ ↦ (qBool θ).toReal *
          (binarySymmetricChannel ε hε0 (by linarith) (uniqAcc θ y) b).toReal := fun b ↦
        le_min (by cases y <;> cases b <;>
            simp only [toReal_qBool, uniqAcc_def, toReal_binarySymmetricChannel_apply] <;>
            norm_num <;> linarith)
          (by cases y <;> cases b <;>
            simp only [toReal_qBool, uniqAcc_def, toReal_binarySymmetricChannel_apply] <;>
            norm_num <;> linarith)
      have ht := (mul_le_mul_of_nonneg_left (hsub true) hη0).trans
        (zE10_ge hη0 hη1 fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      have hf := (mul_le_mul_of_nonneg_left (hsub false) hη0).trans
        (zE10_ge hη0 hη1 fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      linarith
    exact le_min (key false) (key true)
  · have key : ∀ r : Bool, ε * η ≤ ∑ z : Bool,
        min (zE00 fun θ ↦ (qBool θ).toReal * (zChannelKernel η hη0 hη1 r θ z).toReal)
          (zVopt ε hε0 (by linarith) zE00 fun θ ↦
            (qBool θ).toReal * (zChannelKernel η hη0 hη1 r θ z).toReal) := fun r ↦ by
      rw [Fintype.sum_bool]
      have h0 : 0 ≤ min
          (zE00 fun θ ↦ (qBool θ).toReal * (zChannelKernel η hη0 hη1 r θ true).toReal)
          (zVopt ε hε0 (by linarith) zE00 fun θ ↦
            (qBool θ).toReal * (zChannelKernel η hη0 hη1 r θ true).toReal) :=
        (le_min (le_min (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
          (mul_nonneg hε0 (add_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))).trans
          (emin_def ε _ ▸ zE01_ge hε0 hε1 fun _ ↦
            mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      have h1 : ε * η ≤ emin ε fun θ ↦
          (qBool θ).toReal * (zChannelKernel η hη0 hη1 r θ false).toReal := by
        rw [emin_def]
        exact le_min (le_min
          (by cases r <;> simp only [toReal_qBool, toReal_zChannelKernel_apply] <;> norm_num <;>
            nlinarith)
          (by cases r <;> simp only [toReal_qBool, toReal_zChannelKernel_apply] <;> norm_num <;>
            nlinarith))
          (by cases r <;> simp only [toReal_qBool, toReal_zChannelKernel_apply] <;> norm_num <;>
            nlinarith)
      linarith [h1.trans
        (zE01_ge hε0 hε1 fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    exact le_min (key false) (key true)

/-- Exact interleaved minimum error on the Z-channel bank under `(1, 1)` caps is
$\varepsilon\eta$. -/
theorem prop8ii_inter_isLeast {ε η : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) :
    IsLeast {x : ℝ | ∃ t : FixedProto Bool Bool Bool Bool,
      t.RespectsBank (zSourceBank η hη0 hη1) [] ∧ t.toProto.qdepth ≤ 1 ∧ t.toProto.vdepth ≤ 1 ∧
      x = noisyErr ε hε0 (by linarith) t.toProto} (ε * η) := by
  have ha := prop8ii_inter_achieve (ε := ε) hε0 (by linarith) hη0 hη1
  refine ⟨⟨zInterProto η hη0 hη1, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.symm⟩, ?_⟩
  rintro _ ⟨t, hB, hq, hv, rfl⟩; exact prop8ii_inter_lower hε0 hε1 hη0 hη1 t hB hq hv

private lemma sourceFirst_zErr_le {ε η : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) :
    ∀ (t : FixedProto Bool Bool Bool Bool) (tr : List (Bool × Bool)),
      t.RespectsBank (zSourceBank η hη0 hη1) tr → t.toProto.IsSourceFirst →
      t.toProto.qdepth ≤ 1 → t.toProto.vdepth ≤ 1 →
      ∀ (w : Bool → ℝ), (∀ θ, 0 ≤ w θ) →
      (if t.toProto.qdepth = 0 then emin ε w else
        min (emin ε w) (zCopt η hη0 hη1 (emin ε) w)) ≤
        leafSum (emin ε) t.toProto w
  | .stop _, _, _, _, _, _, _, _ => by simp
  | .verify y next, _, _, _, _, _, w, _ => by
      simp only [FixedProto.toProto_verify, leafSum_verify]
      by_cases hq0 : (Proto.verify y fun a ↦ (next a).toProto).qdepth = 0
      · simp only [hq0, ↓reduceIte, le_rfl]
      · simp only [hq0, ↓reduceIte, min_le_left]
  | .call r K next, tr, hB, hsf, hqd, hvd, w, hw => by
      simp only [FixedProto.toProto_call, Proto.qdepth_call, Proto.vdepth_call] at hqd hvd
      rcases hB with ⟨_, hK, hB'⟩; simp only [zSourceBank_kernel] at hK; subst hK
      have hqz : ∀ z, (next z).toProto.qdepth = 0 := fun z ↦ by
        have := Finset.le_sup (f := fun z' ↦ (next z').toProto.qdepth) (mem_univ z); omega
      have hleaf : ∀ z, leafSum (emin ε) (next z).toProto
          (fun θ ↦ w θ * (zChannelKernel η hη0 hη1 r θ z).toReal) ≥
          emin ε (fun θ ↦ w θ * (zChannelKernel η hη0 hη1 r θ z).toReal) := fun z ↦ by
        have h := sourceFirst_zErr_le hε0 hε1 hη0 hη1 (next z) (tr ++ [(r, z)]) (hB' z) (hsf z)
          (by rw [hqz z]; norm_num)
          ((Finset.le_sup (f := fun z' ↦ (next z').toProto.vdepth) (mem_univ z)).trans hvd)
          (fun θ ↦ w θ * (zChannelKernel η hη0 hη1 r θ z).toReal)
          fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg
        simpa [hqz z] using h
      simp only [FixedProto.toProto_call, Proto.qdepth_call, Nat.add_eq_zero_iff, one_ne_zero,
        false_and, ite_false, leafSum_call]
      have hr : zCopt η hη0 hη1 (emin ε) w ≤
          ∑ z : Bool, emin ε fun θ ↦ w θ * (zChannelKernel η hη0 hη1 r θ z).toReal := by
        cases r <;> [exact min_le_left _ _; exact min_le_right _ _]
      exact (min_le_right _ _).trans (hr.trans (Finset.sum_le_sum fun z _ ↦ hleaf z))
  | .rand μ next, tr, hB, hsf, hqd, hvd, w, hw => by
      simp only [FixedProto.toProto_rand, Proto.qdepth_rand, Proto.vdepth_rand] at hqd hvd
      have hc_smul : ∀ (u : Bool → ℝ) {a : ℝ}, 0 ≤ a →
          min (emin ε fun θ ↦ u θ * a) (zCopt η hη0 hη1 (emin ε) fun θ ↦ u θ * a) =
            a * min (emin ε u) (zCopt η hη0 hη1 (emin ε) u) := fun u _ ha ↦ by
        rw [emin_smul ε u ha, zCopt_smul hη0 hη1 (fun w {a} ha ↦ emin_smul ε w ha) u ha,
          mul_min_of_nonneg _ _ ha]
      have hstep : ∀ z : Bool, (if (FixedProto.rand μ next).toProto.qdepth = 0 then emin ε
          (fun θ ↦ w θ * (μ z).toReal) else min (emin ε (fun θ ↦ w θ * (μ z).toReal))
            (zCopt η hη0 hη1 (emin ε) (fun θ ↦ w θ * (μ z).toReal))) ≤
          leafSum (emin ε) (next z).toProto (fun θ ↦ w θ * (μ z).toReal) := fun z ↦ by
        have hz := sourceFirst_zErr_le hε0 hε1 hη0 hη1 (next z) tr (hB z) (hsf z)
          ((Finset.le_sup (f := fun z' ↦ (next z').toProto.qdepth) (mem_univ z)).trans hqd)
          ((Finset.le_sup (f := fun z' ↦ (next z').toProto.vdepth) (mem_univ z)).trans hvd)
          (fun θ ↦ w θ * (μ z).toReal) fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg
        split_ifs at hz ⊢ with hq0 hz0
        · exact hz
        · exfalso; have := Finset.le_sup (f := fun z' ↦ (next z').toProto.qdepth) (mem_univ z)
          simp only [FixedProto.toProto_rand, Proto.qdepth_rand] at hq0; omega
        · exact (min_le_left _ _).trans hz
        · exact hz
      have hpull : (if (FixedProto.rand μ next).toProto.qdepth = 0 then emin ε w else
          min (emin ε w) (zCopt η hη0 hη1 (emin ε) w)) =
          ∑ z : Bool, if (FixedProto.rand μ next).toProto.qdepth = 0 then
            emin ε (fun θ ↦ w θ * (μ z).toReal) else
            min (emin ε (fun θ ↦ w θ * (μ z).toReal))
              (zCopt η hη0 hη1 (emin ε) (fun θ ↦ w θ * (μ z).toReal)) := by
        split_ifs <;>
          [simp_rw [emin_smul ε w ENNReal.toReal_nonneg, ← Finset.sum_mul, μ.sum_toReal_eq_one,
            one_mul];
          simp_rw [hc_smul w ENNReal.toReal_nonneg, ← Finset.sum_mul, μ.sum_toReal_eq_one,
            one_mul]]
      rw [hpull]
      conv_rhs => rw [FixedProto.toProto_rand, leafSum_rand]
      exact Finset.sum_le_sum fun z _ ↦ hstep z

/-- Source-first lower bound on the Z-channel bank: any source-first protocol under `(1, 1)` caps
has error at least $\min(\eta / 2, \varepsilon (1 + \eta) / 2)$. -/
theorem prop8ii_sourceFirst_lower {ε η : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (t : FixedProto Bool Bool Bool Bool)
    (hB : t.RespectsBank (zSourceBank η hη0 hη1) []) (hsf : t.toProto.IsSourceFirst)
    (hq : t.toProto.qdepth ≤ 1) (hv : t.toProto.vdepth ≤ 1) :
    min (η / 2) (ε * (1 + η) / 2) ≤ noisyErr ε hε0 (by linarith) t.toProto := by
  have h1 := succ_add_leafSum_le hε0 hε1 hsf hv (w := fun θ ↦ (qBool θ).toReal)
    fun _ ↦ ENNReal.toReal_nonneg
  rw [qBool.sum_toReal_eq_one] at h1
  have h2 : leafSum (emin ε) t.toProto (fun θ ↦ (qBool θ).toReal) ≤
      noisyErr ε hε0 (by linarith) t.toProto := by
    rw [noisyErr_def, Proto.pAcc_def]; linarith
  have h3 := sourceFirst_zErr_le hε0 hε1 hη0 hη1 t [] hB hsf hq hv
    (fun θ ↦ (qBool θ).toReal) fun _ ↦ ENNReal.toReal_nonneg
  have hq_em : min (η / 2) (ε * (1 + η) / 2) ≤ emin ε fun θ ↦ (qBool θ).toReal := by
    refine (min_le_right _ _).trans ?_
    simp only [emin_def, toReal_qBool, min_self]; exact le_min (by nlinarith) (by nlinarith)
  have hq_c : min (η / 2) (ε * (1 + η) / 2) ≤
      zCopt η hη0 hη1 (emin ε) fun θ ↦ (qBool θ).toReal := by
    have key : ∀ r : Bool, min (η / 2) (ε * (1 + η) / 2) ≤ ∑ z : Bool,
        emin ε fun θ ↦ (qBool θ).toReal * (zChannelKernel η hη0 hη1 r θ z).toReal := fun r ↦ by
      rw [Fintype.sum_bool]
      have hT : 0 ≤ emin ε fun θ ↦
          (qBool θ).toReal * (zChannelKernel η hη0 hη1 r θ true).toReal := by
        rw [emin_def]
        exact le_min (le_min (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
          (mul_nonneg hε0 (add_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))
      have hF : min (η / 2) (ε * (1 + η) / 2) ≤
          emin ε fun θ ↦ (qBool θ).toReal * (zChannelKernel η hη0 hη1 r θ false).toReal := by
        rw [emin_def]
        have hf1 : (zChannelKernel η hη0 hη1 r false false).toReal = if r then η else 1 := by
          cases r <;> simp
        have ht1 : (zChannelKernel η hη0 hη1 r true false).toReal = if r then 1 else η := by
          cases r <;> simp
        rw [hf1, ht1]
        cases r <;> simp only [toReal_qBool, Bool.false_eq_true, ↓reduceIte]
        · refine le_min (le_min ?_ ?_) ?_
          · exact (min_le_left _ _).trans (by linarith)
          · exact (min_le_left _ _).trans (by linarith)
          · exact (min_le_right _ _).trans (by linarith)
        · refine le_min (le_min ?_ ?_) ?_
          · exact (min_le_left _ _).trans (by linarith)
          · exact (min_le_left _ _).trans (by linarith)
          · exact (min_le_right _ _).trans (by linarith)
      linarith
    exact le_min (key false) (key true)
  refine (le_trans ?_ h3).trans h2
  split_ifs <;> [exact hq_em; exact le_min hq_em hq_c]

/-- Source-first achievability on the Z-channel bank: there is a source-first protocol under
`(1, 1)` caps attaining error $\min(\eta / 2, \varepsilon (1 + \eta) / 2)$. -/
theorem prop8ii_sourceFirst_achieve {ε η : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) :
    ∃ t : FixedProto Bool Bool Bool Bool, t.RespectsBank (zSourceBank η hη0 hη1) [] ∧
      t.toProto.IsSourceFirst ∧ t.toProto.qdepth ≤ 1 ∧ t.toProto.vdepth ≤ 1 ∧
      noisyErr ε hε0 hε1 t.toProto = min (η / 2) (ε * (1 + η) / 2) := by
  by_cases h : η / 2 ≤ ε * (1 + η) / 2
  · let t : FixedProto Bool Bool Bool Bool := .call false (zChannelKernel η hη0 hη1 false) fun z ↦
      .stop z
    refine ⟨t, ⟨trivial, rfl, fun _ ↦ trivial⟩, fun _ ↦ trivial, by simp [t], by simp [t], ?_⟩
    rw [min_eq_left h, noisyErr_def, Proto.pAcc_def]
    simp only [t, FixedProto.toProto_call, FixedProto.toProto_stop, Fintype.sum_bool,
      toReal_qBool, Proto.acc_call, Proto.acc_stop, uniqAcc_def, toReal_zChannelKernel_apply]
    norm_num; ring
  · push Not at h
    let t : FixedProto Bool Bool Bool Bool := .call false (zChannelKernel η hη0 hη1 false) fun z ↦
      if z then .stop true else .verify false fun b ↦ .stop (!b)
    refine ⟨t, ⟨trivial, rfl, fun z ↦ by cases z <;> simp⟩,
      fun z ↦ by cases z <;> simp, ?_, ?_, ?_⟩
    · simp only [t, FixedProto.toProto_call, Proto.qdepth_call]
      have h0 : ∀ z : Bool, (if z then FixedProto.stop true else
          FixedProto.verify false fun b ↦ .stop (!b) :
          FixedProto Bool Bool Bool Bool).toProto.qdepth = 0 := fun z ↦ by cases z <;> simp
      simp [h0]
    · simp only [t, FixedProto.toProto_call, Proto.vdepth_call]
      exact Finset.sup_le fun z _ ↦ by cases z <;> simp
    · rw [min_eq_right h.le, noisyErr_def, Proto.pAcc_def]
      simp only [t, FixedProto.toProto_call, FixedProto.toProto_verify, FixedProto.toProto_stop,
        Fintype.sum_bool, toReal_qBool, Proto.acc_call, ite_true, Bool.false_eq_true, ite_false,
        Proto.acc_verify, Proto.acc_stop, uniqAcc_def, toReal_binarySymmetricChannel_apply,
        toReal_zChannelKernel_apply]; norm_num; ring

/-- Exact source-first minimum error on the Z-channel bank under `(1, 1)` caps. -/
theorem prop8ii_sourceFirst_isLeast {ε η : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) :
    IsLeast {x : ℝ | ∃ t : FixedProto Bool Bool Bool Bool,
      t.RespectsBank (zSourceBank η hη0 hη1) [] ∧ t.toProto.IsSourceFirst ∧
      t.toProto.qdepth ≤ 1 ∧ t.toProto.vdepth ≤ 1 ∧
      x = noisyErr ε hε0 (by linarith) t.toProto} (min (η / 2) (ε * (1 + η) / 2)) := by
  obtain ⟨t, hB, hsf, hq, hv, herr⟩ :=
    prop8ii_sourceFirst_achieve (ε := ε) hε0 (by linarith) hη0 hη1
  refine ⟨⟨t, hB, hsf, hq, hv, herr.symm⟩, ?_⟩
  rintro _ ⟨t', hB', hsf', hq', hv', rfl⟩
  exact prop8ii_sourceFirst_lower hε0 hε1 hη0 hη1 t' hB' hsf' hq' hv'

/-- Failure of source-first reordering under noisy verification: at
$0 < \varepsilon = \eta < 1/2$, the interleaved protocol `zInterProto` achieves strictly higher
accuracy than every source-first protocol complying with the same bank under `(1, 1)` caps. -/
theorem prop8ii_strict_gap {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∃ t : FixedProto Bool Bool Bool Bool, t.RespectsBank (zSourceBank η hη0.le (by linarith)) [] ∧
      t.toProto.qdepth ≤ 1 ∧ t.toProto.vdepth ≤ 1 ∧
      ∀ t' : FixedProto Bool Bool Bool Bool,
        t'.RespectsBank (zSourceBank η hη0.le (by linarith)) [] → t'.toProto.IsSourceFirst →
        t'.toProto.qdepth ≤ 1 → t'.toProto.vdepth ≤ 1 →
        t'.toProto.pAcc uniqAcc (binarySymmetricChannel η hη0.le (by linarith)) qBool <
          t.toProto.pAcc uniqAcc (binarySymmetricChannel η hη0.le (by linarith)) qBool := by
  have ha := prop8ii_inter_achieve (ε := η) hη0.le (by linarith) hη0.le (by linarith)
  refine ⟨zInterProto η hη0.le (by linarith), ha.1, ha.2.1, ha.2.2.1,
    fun t' hB' hsf' hq' hv' ↦ ?_⟩
  have hlb := prop8ii_sourceFirst_lower hη0.le hη1.le hη0.le (by linarith) t' hB' hsf' hq' hv'
  rw [min_eq_left (by nlinarith : η / 2 ≤ η * (1 + η) / 2)] at hlb
  rw [noisyErr_def] at hlb; have := ha.2.2.2; rw [noisyErr_def] at this; nlinarith

/-- At $\varepsilon = \eta > 0$, the optimal source-first error is $\eta / 2$ and its ratio to the
optimal interleaved error $\eta^2$ is $1 / (2\eta)$. -/
theorem prop8ii_ratio {η : ℝ} (hη0 : 0 < η) :
    min (η / 2) (η * (1 + η) / 2) = η / 2 ∧
      min (η / 2) (η * (1 + η) / 2) / (η * η) = 1 / (2 * η) := by
  rw [min_eq_left (by nlinarith : η / 2 ≤ η * (1 + η) / 2)]
  exact ⟨rfl, by field_simp⟩

/-- The counted-calls error ratio $1 / (2\eta)$ diverges to $+\infty$ as $\eta \downarrow 0$. -/
theorem tendsto_prop8ii_ratio : Tendsto (fun η : ℝ ↦ 1 / (2 * η)) (𝓝[>] 0) atTop :=
  ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).congr
    fun _ ↦ by ring

/-- Source-first protocol calling both Z-channel sources upfront before verifying only if both
report `false`. -/
def zBothFirstProto (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : FixedProto Bool Bool Bool Bool :=
  .call false (zChannelKernel η hη0 hη1 false) fun z0 ↦
    if z0 then .stop true else
      .call true (zChannelKernel η hη0 hη1 true) fun z1 ↦
        if z1 then .stop false else .verify false fun b ↦ .stop (!b)

lemma zBothFirstProto_def (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    zBothFirstProto η hη0 hη1 =
      .call false (zChannelKernel η hη0 hη1 false) fun z0 ↦
        if z0 then .stop true else
          .call true (zChannelKernel η hη0 hη1 true) fun z1 ↦
            if z1 then .stop false else .verify false fun b ↦ .stop (!b) := by rfl

/-- Calling both Z-channel sources upfront (`qdepth ≤ 2`, `vdepth ≤ 1`, source-first) recovers the
interleaved error $\varepsilon\eta$. -/
theorem prop8ii_both_sources_first {ε η : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) :
    let t := zBothFirstProto η hη0 hη1
    t.RespectsBank (zSourceBank η hη0 hη1) [] ∧ t.toProto.IsSourceFirst ∧
      t.toProto.qdepth ≤ 2 ∧ t.toProto.vdepth ≤ 1 ∧ noisyErr ε hε0 hε1 t.toProto = ε * η := by
  dsimp only
  refine ⟨⟨trivial, rfl, fun z0 ↦ ?_⟩, fun z0 ↦ ?_, ?_, ?_, ?_⟩
  · cases z0 with
    | false => exact ⟨trivial, rfl, fun z1 ↦ by cases z1 <;> simp⟩
    | true => trivial
  · cases z0 with
    | false => exact fun z1 ↦ by cases z1 <;> simp
    | true => trivial
  · simp only [zBothFirstProto_def, FixedProto.toProto_call, Proto.qdepth_call]
    have h1 : ∀ z0 : Bool, (if z0 then FixedProto.stop true else FixedProto.call true
        (zChannelKernel η hη0 hη1 true) fun z1 ↦ if z1 then .stop false else
          .verify false fun b ↦ .stop (!b) : FixedProto Bool Bool Bool Bool).toProto.qdepth ≤ 1 :=
      fun z0 ↦ by
        cases z0
        · simp only [Bool.false_eq_true, ite_false, FixedProto.toProto_call, Proto.qdepth_call]
          have h0 : ∀ z1 : Bool, (if z1 then FixedProto.stop false else
              FixedProto.verify false fun b ↦ .stop (!b) :
              FixedProto Bool Bool Bool Bool).toProto.qdepth = 0 := fun z1 ↦ by cases z1 <;> simp
          simp [h0]
        · simp
    have := Finset.sup_le (s := Finset.univ) fun z0 _ ↦ h1 z0; omega
  · simp only [zBothFirstProto_def, FixedProto.toProto_call, Proto.vdepth_call]
    refine Finset.sup_le fun z0 _ ↦ ?_
    cases z0
    · simp only [Bool.false_eq_true, ite_false, FixedProto.toProto_call, Proto.vdepth_call]
      exact Finset.sup_le fun z1 _ ↦ by cases z1 <;> simp
    · simp
  · rw [noisyErr_def, Proto.pAcc_def]
    simp only [zBothFirstProto_def, FixedProto.toProto_call, FixedProto.toProto_verify,
      FixedProto.toProto_stop, Fintype.sum_bool, toReal_qBool, Proto.acc_call, ite_true,
      Bool.false_eq_true, ite_false, Proto.acc_verify, Proto.acc_stop, uniqAcc_def,
      toReal_binarySymmetricChannel_apply, toReal_zChannelKernel_apply]; norm_num; ring

end CountedCallsSeparation

/-! ### Appendix L: exact single-source value and channel-shape separations -/

section ChannelShapeSeparations

/-- Single fixed-source bank with one constant channel `K : DiscreteChannel Θ Z`. -/
def singleSourceBank {Θ Z : Type*} (K : DiscreteChannel Θ Z) : FixedBank Θ PUnit.{1} Z where
  avail _ _ := True
  kernel _ _ := K

@[simp] lemma singleSourceBank_avail {Θ Z : Type*} (K : DiscreteChannel Θ Z)
    (tr : List (PUnit.{1} × Z)) (r : PUnit.{1}) :
    (singleSourceBank K).avail tr r = True := by rfl

@[simp] lemma singleSourceBank_kernel {Θ Z : Type*} (K : DiscreteChannel Θ Z)
    (tr : List (PUnit.{1} × Z)) (r : PUnit.{1}) :
    (singleSourceBank K).kernel tr r = K := by rfl

/-- Exact local accuracy value $A_n(K) = \sum_z V_n(q(\cdot) K(z \mid \cdot)) =
\mathbb{E}_Z[V_n(q(\cdot \mid Z))]$ of a single fixed source `K`. -/
def sourceValue {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]
    (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ) (K : DiscreteChannel Θ Z) : ℝ :=
  ∑ z : Z, coverageVal f n fun θ ↦ (q θ).toReal * (K θ z).toReal

lemma sourceValue_def {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]
    (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ) (K : DiscreteChannel Θ Z) :
    sourceValue f n q K = ∑ z : Z, coverageVal f n fun θ ↦ (q θ).toReal * (K θ z).toReal := by
  rfl

private lemma coverageVal_le_sum_kernel {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]
    (f : Θ → Y → Bool) (n : ℕ) (K : DiscreteChannel Θ Z) (w : Θ → ℝ) :
    coverageVal f n w ≤ ∑ z : Z, coverageVal f n fun θ ↦ w θ * (K θ z).toReal := by
  obtain ⟨L, hL⟩ := exists_listCand_eq_coverageVal f n w
  rw [← hL]
  have heq : ∑ θ : Θ, w θ * cov f θ L.val =
      ∑ z : Z, ∑ θ : Θ, (w θ * (K θ z).toReal) * cov f θ L.val := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun θ _ ↦ ?_
    have : ∑ z : Z, w θ * (K θ z).toReal * cov f θ L.val =
        w θ * (∑ z : Z, (K θ z).toReal) * cov f θ L.val := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [this, (K θ).sum_toReal_eq_one, mul_one]
  rw [heq]; exact Finset.sum_le_sum fun z _ ↦ sum_cov_le_coverageVal f n _ L

private lemma leafVal_le_singleSource {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]
    (f : Θ → Y → Bool) (n : ℕ) (K : DiscreteChannel Θ Z) :
    ∀ (σ : FixedProto Θ Y PUnit.{1} Z) (tr : List (PUnit.{1} × Z)),
      σ.RespectsBank (singleSourceBank K) tr → σ.IsSourceOnly → σ.toProto.qdepth ≤ 1 →
      ∀ (w : Θ → ℝ), σ.leafVal f n w ≤ ∑ z : Z, coverageVal f n fun θ ↦ w θ * (K θ z).toReal
  | .stop _, _, _, _, _, w => by
      rw [FixedProto.leafVal_stop]; exact coverageVal_le_sum_kernel f n K w
  | .verify _ _, _, _, hso, _, _ => hso.elim
  | .call _ K' g, tr, hB, hso, hq, w => by
      rcases hB with ⟨_, hK, hB'⟩; simp only [singleSourceBank_kernel] at hK; subst hK
      simp only [FixedProto.toProto_call, Proto.qdepth_call] at hq
      have h0 : ∀ σ' : FixedProto Θ Y PUnit.{1} Z, σ'.IsSourceOnly → σ'.toProto.qdepth = 0 →
          ∀ u : Θ → ℝ, σ'.leafVal f n u = coverageVal f n u := by
        intro σ'; induction σ' with
        | stop _ => intros; exact FixedProto.leafVal_stop _ _ _ _
        | verify _ _ _ => intro hso'; exact hso'.elim
        | call _ _ _ _ => intro _ hq0; simp at hq0
        | rand μ next ih =>
            intro hso' hq0 u
            simp only [FixedProto.leafVal_rand]
            have hqz : ∀ z, (next z).toProto.qdepth = 0 := fun z ↦ by
              have := Finset.le_sup (f := fun z' ↦ (next z').toProto.qdepth) (mem_univ z)
              simp only [FixedProto.toProto_rand, Proto.qdepth_rand] at hq0; omega
            have hsmul : ∀ z, coverageVal f n (fun θ ↦ u θ * (μ z).toReal) =
                (μ z).toReal * coverageVal f n u := fun z ↦ by
              rw [← coverageVal_smul f n ENNReal.toReal_nonneg]; congr 1; funext θ; ring
            have hsub : ∀ z, (next z).leafVal f n (fun θ ↦ u θ * (μ z).toReal) =
                coverageVal f n (fun θ ↦ u θ * (μ z).toReal) :=
              fun z ↦ ih z (hso' z) (hqz z) _
            simp_rw [hsub, hsmul, ← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul]
      simp only [FixedProto.leafVal_call]
      refine le_of_eq (Finset.sum_congr rfl fun z _ ↦ h0 (g z) (hso z) ?_ _)
      have := Finset.le_sup (f := fun z' ↦ (g z').toProto.qdepth) (mem_univ z); omega
  | .rand μ g, tr, hB, hso, hq, w => by
      simp only [FixedProto.leafVal_rand]
      have hsub := Finset.sum_le_sum (s := Finset.univ) fun z _ ↦
        leafVal_le_singleSource f n K (g z) tr (hB z) (hso z)
          ((Finset.le_sup (f := fun z' ↦ (g z').toProto.qdepth) (mem_univ z)).trans hq)
          fun θ ↦ w θ * (μ z).toReal
      refine hsub.trans_eq ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z' _ ↦ ?_
      have hsmul : ∀ z, coverageVal f n (fun θ ↦ w θ * (μ z).toReal * (K θ z').toReal) =
          (μ z).toReal * coverageVal f n (fun θ ↦ w θ * (K θ z').toReal) := fun z ↦ by
        rw [← coverageVal_smul f n ENNReal.toReal_nonneg]; congr 1; funext θ; ring
      simp_rw [hsmul, ← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul]

/-- Exact single-source value identity: for a single fixed source `K`, the maximum accuracy over
all interleaved protocols with at most one call and `n` exact verifications is
`sourceValue f n q K` ($\mathbb{E}_Z[V_n(q(\cdot \mid Z))]$). -/
theorem eq31_single_source {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y] [Fintype Z]
    (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ) (K : DiscreteChannel Θ Z) :
    IsGreatest {x : ℝ | ∃ t : FixedProto Θ Y PUnit.{1} Z,
      t.RespectsBank (singleSourceBank K) [] ∧ t.toProto.qdepth ≤ 1 ∧ t.toProto.vdepth ≤ n ∧
      x = t.toProto.pAcc f exactVerifier q} (sourceValue f n q K) := by
  have hmem : sourceValue f n q K ∈ {x : ℝ | ∃ t : FixedProto Θ Y PUnit.{1} Z,
      t.RespectsBank (singleSourceBank K) [] ∧ t.toProto.qdepth ≤ 1 ∧ t.toProto.vdepth ≤ n ∧
      x = t.toProto.pAcc f exactVerifier q} := by
    have hproto : ∀ z : Z, ∃ t : FixedProto Θ Y PUnit.{1} Z,
        t.RespectsBank (singleSourceBank K) [(PUnit.unit, z)] ∧ t.toProto.qdepth = 0 ∧
        t.toProto.vdepth ≤ n ∧
        ∑ θ : Θ, (q θ).toReal * (K θ z).toReal * t.toProto.acc f exactVerifier θ =
          coverageVal f n fun θ ↦ (q θ).toReal * (K θ z).toReal := fun z ↦ by
      obtain ⟨u, hto, hv, hq0, _, hacc⟩ := prop1_attain (Z := Z) f
        (fun θ ↦ (q θ).toReal * (K θ z).toReal)
        (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) n
      have hlift : ∀ {v : Proto Θ Y Z}, v.IsTargetOnly →
          ∃ t : FixedProto Θ Y PUnit.{1} Z, t.toProto = v ∧
            t.RespectsBank (singleSourceBank K) [(PUnit.unit, z)] := by
        intro v; induction v with
        | stop y => exact fun _ ↦ ⟨.stop y, rfl, trivial⟩
        | verify y g ih =>
            intro hv'
            obtain ⟨tT, hT1, hT2⟩ := ih true hv'.1
            obtain ⟨tF, hF1, hF2⟩ := ih false hv'.2
            refine ⟨.verify y fun b ↦ if b then tT else tF, ?_, hT2, hF2⟩
            simp only [FixedProto.toProto_verify]; congr 1; funext b; cases b <;> simp [hT1, hF1]
        | call _ _ _ => intro hv'; exact hv'.elim
        | rand μ g ih =>
            intro hv'; choose f' hf' using fun z' ↦ ih z' (hv' z')
            refine ⟨.rand μ f', ?_, fun z' ↦ (hf' z').2⟩
            simp only [FixedProto.toProto_rand]; congr 1; exact funext fun z' ↦ (hf' z').1
      obtain ⟨t, htP, htB⟩ := hlift hto
      exact ⟨t, htB, htP.symm ▸ hq0, htP.symm ▸ hv, htP.symm ▸ hacc⟩
    choose g hg using hproto
    refine ⟨.call PUnit.unit K g, ⟨trivial, rfl, fun z ↦ (hg z).1⟩, ?_, ?_, ?_⟩
    · simp only [FixedProto.toProto_call, Proto.qdepth_call, fun z ↦ (hg z).2.1]
      exact Nat.add_le_add_left (Finset.sup_le fun _ _ ↦ le_rfl) 1
    · simp only [FixedProto.toProto_call, Proto.vdepth_call]
      exact Finset.sup_le fun z _ ↦ (hg z).2.2.1
    · rw [sourceValue_def, Proto.pAcc_def]
      simp only [FixedProto.toProto_call, Proto.acc_call, ← sum_mul_comm_triple
        (fun θ ↦ (q θ).toReal) (fun θ z ↦ (K θ z).toReal)]
      exact (Finset.sum_congr rfl fun z _ ↦ (hg z).2.2.2).symm
  refine ⟨hmem, ?_⟩
  rintro _ ⟨t, hB, hq, hv, rfl⟩
  have hval := fixed_value_eq f (singleSourceBank K) q 1 n
  have hle_sup : t.toProto.pAcc f exactVerifier q ≤
      sSup {x : ℝ | ∃ t' : FixedProto Θ Y PUnit.{1} Z,
        t'.RespectsBank (singleSourceBank K) [] ∧ t'.toProto.qdepth ≤ 1 ∧
        t'.toProto.vdepth ≤ n ∧ x = t'.toProto.pAcc f exactVerifier q} := by
    refine le_csSup ⟨1, ?_⟩ ⟨t, hB, hq, hv, rfl⟩
    rintro _ ⟨t', _, _, _, rfl⟩
    rw [Proto.pAcc_def]; exact q.sum_toReal_mul_le Finset.univ zero_le_one fun θ _ ↦ by
      rw [← Proto.succ_eq_acc_of_vdepth_le f exactVerifier le_rfl θ]
      exact Proto.succ_le_one f exactVerifier t'.toProto θ t'.toProto.vdepth
  rw [hval] at hle_sup
  refine hle_sup.trans (csSup_le ⟨_, .stop (Classical.arbitrary Y), trivial, trivial,
    Nat.zero_le 1, rfl⟩ ?_)
  rintro _ ⟨σ, hσB, hσso, hσq, rfl⟩
  rw [← leafVal_eq_sum_condPrior f n q hσso]
  exact leafVal_le_singleSource f n K σ [] hσB hσso hσq fun θ ↦ (q θ).toReal

/-- Deterministic partition source revealing the block `g θ`. -/
def partitionChannel {Θ Z : Type*} (g : Θ → Z) : DiscreteChannel Θ Z := fun θ ↦ PMF.pure (g θ)

lemma partitionChannel_def {Θ Z : Type*} (g : Θ → Z) (θ : Θ) :
    partitionChannel g θ = PMF.pure (g θ) := by rfl

/-- Reveal–erasure source: returns `some θ` with probability `α` and `none` with probability
`1 - α`. -/
def revealErasureChannel {Θ : Type*} [Fintype Θ] [DecidableEq Θ] (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : DiscreteChannel Θ (Option Θ) := fun θ ↦
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (match z with
    | some θ' => if θ = θ' then α else 0 | none => 1 - α)) (by
      rw [Fintype.sum_option]
      have hsum : ∑ θ' : Θ, ENNReal.ofReal (if θ = θ' then α else 0) = ENNReal.ofReal α := by
        simp [apply_ite ENNReal.ofReal]
      rw [hsum, ← ENNReal.ofReal_add (sub_nonneg.mpr hα1) hα0, sub_add_cancel, ENNReal.ofReal_one])

@[simp] lemma toReal_revealErasureChannel_none {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (θ : Θ) :
    (revealErasureChannel α hα0 hα1 θ none).toReal = 1 - α := by
  simp [revealErasureChannel, ENNReal.toReal_ofReal (sub_nonneg.mpr hα1)]

@[simp] lemma toReal_revealErasureChannel_some {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (θ θ' : Θ) :
    (revealErasureChannel α hα0 hα1 θ (some θ')).toReal = if θ = θ' then α else 0 := by
  simp only [revealErasureChannel, PMF.ofFintype_apply]
  split_ifs <;> simp [ENNReal.toReal_ofReal hα0]

/-- Uninformative source outputting a constant unit symbol. -/
def uninformativeChannel {Θ : Type*} : DiscreteChannel Θ PUnit.{1} := fun _ ↦ PMF.pure PUnit.unit

lemma uninformativeChannel_def {Θ : Type*} (θ : Θ) :
    (uninformativeChannel : DiscreteChannel Θ PUnit.{1}) θ = PMF.pure PUnit.unit := by rfl

private lemma coverageVal_uniqAcc_const {Θ : Type*} [Fintype Θ] [DecidableEq Θ] {n : ℕ}
    (hn : n + 1 ≤ Fintype.card Θ) {c : ℝ} (hc : 0 ≤ c) :
    coverageVal uniqAcc n (fun _ : Θ ↦ c) = c * (n + 1) := by
  obtain ⟨L, hcard, _, hval⟩ := Vn_uniq_top n (fun _ : Θ ↦ c) fun _ ↦ hc
  rw [hval, Finset.sum_const, nsmul_eq_mul, hcard, min_eq_left hn]; push_cast; ring

/-- Balanced partition channel on a uniform prior over `Θ` with blocks of size `n + 1`: mutual
information is $\log_2(|\Theta| / (n + 1))$ bits and single-source value is `1`. -/
theorem partition_source_general {Θ Z : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    [Fintype Z] [DecidableEq Z] {n : ℕ} (g : Θ → Z)
    (hg : ∀ z : Z, (Finset.univ.filter fun θ : Θ ↦ g θ = z).card = n + 1) :
    let q := PMF.uniformFintype Θ
    channelMutualInfo q (partitionChannel g) = Real.logb 2 (Fintype.card Θ / (n + 1 : ℝ)) ∧
      sourceValue uniqAcc n q (partitionChannel g) = 1 := by
  dsimp only; set q := PMF.uniformFintype Θ
  set N : ℝ := (Fintype.card Θ : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hq : ∀ θ : Θ, (q θ).toReal = 1 / N := fun θ ↦ by
    simp [q, PMF.uniformFintype_apply, N]
  have hK : ∀ θ z, (partitionChannel g θ z).toReal = if g θ = z then 1 else 0 := fun θ z ↦ by
    simp only [partitionChannel_def, PMF.pure_apply]; split_ifs with h1 h2 <;> simp_all [Eq.comm]
  constructor
  · rw [← charge_pmf_eq_mi, charge_def]
    have hpred : ∀ z : Z, pred (fun θ ↦ (q θ).toReal) (partitionChannel g) z = (n + 1 : ℝ) / N :=
      fun z ↦ by
        rw [pred_def, q.sum_toReal_eq_one, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
          div_one]
        simp_rw [hq, hK, ← Finset.mul_sum, Finset.sum_boole, hg z]; push_cast; ring
    have hrow : ∀ θ : Θ, ∑ z : Z, (q θ).toReal * (partitionChannel g θ z).toReal *
        Real.logb 2 ((partitionChannel g θ z).toReal /
          pred (fun θ' ↦ (q θ').toReal) (partitionChannel g) z) =
        1 / N * Real.logb 2 (N / (n + 1 : ℝ)) := fun θ ↦ by
      rw [Finset.sum_eq_single (g θ) (fun z _ hz ↦ by simp [hK, hz.symm])
        (fun hm ↦ (hm (mem_univ _)).elim)]
      rw [hq, hK, ite_eq_left rfl, hpred, mul_one, one_div_div]
    simp_rw [hrow, Finset.sum_const, card_univ, nsmul_eq_mul]; change N * _ = _; field_simp
  · rw [sourceValue_def]
    have hVz : ∀ z : Z, coverageVal uniqAcc n (fun θ ↦ (q θ).toReal *
        (partitionChannel g θ z).toReal) =
        ∑ θ : Θ, (q θ).toReal * (partitionChannel g θ z).toReal :=
      fun z ↦ le_antisymm (coverageVal_le_sum uniqAcc n fun _ ↦
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) <| by
        let L : ListCand Θ n := ⟨Finset.univ.filter fun θ : Θ ↦ g θ = z, (hg z).le⟩
        refine le_trans (le_of_eq ?_) (sum_cov_le_coverageVal uniqAcc n _ L)
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        rw [cov_uniqAcc]; by_cases h : g θ = z <;> simp [L, hK, h]
    simp_rw [hVz]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (partitionChannel g _).sum_toReal_eq_one, mul_one,
      q.sum_toReal_eq_one]

/-- Reveal–erasure channel on a uniform prior over `Θ` with `n + 1 ≤ |Θ|`: mutual information is
$\alpha \log_2 |\Theta|$ bits and single-source value is
$\alpha + (1 - \alpha) (n + 1) / |\Theta|$. -/
theorem reveal_erasure_source_general {Θ : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ] {n : ℕ}
    (hn : n + 1 ≤ Fintype.card Θ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let q := PMF.uniformFintype Θ
    channelMutualInfo q (revealErasureChannel α hα0 hα1) = α * Real.logb 2 (Fintype.card Θ) ∧
      sourceValue uniqAcc n q (revealErasureChannel α hα0 hα1) =
        α + (1 - α) * (n + 1 : ℝ) / Fintype.card Θ := by
  dsimp only; set q := PMF.uniformFintype Θ; set N : ℝ := (Fintype.card Θ : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hq : ∀ θ : Θ, (q θ).toReal = 1 / N := fun θ ↦ by simp [q, PMF.uniformFintype_apply, N]
  have hsumN : ∑ _θ : Θ, (1 : ℝ) / N = 1 := by
    rw [Finset.sum_const, card_univ, nsmul_eq_mul]; change N * (1 / N) = 1; field_simp
  constructor
  · rw [← charge_pmf_eq_mi, charge_def]
    have hpred_none :
        pred (fun θ ↦ (q θ).toReal) (revealErasureChannel α hα0 hα1) none = 1 - α := by
      rw [pred_def, q.sum_toReal_eq_one, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
        div_one]
      simp_rw [hq, toReal_revealErasureChannel_none, ← Finset.sum_mul, hsumN, one_mul]
    have hpred_some : ∀ θ' : Θ,
        pred (fun θ ↦ (q θ).toReal) (revealErasureChannel α hα0 hα1) (some θ') = α / N :=
      fun θ' ↦ by
        rw [pred_def, q.sum_toReal_eq_one, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
          div_one]
        simp_rw [hq, toReal_revealErasureChannel_some, mul_ite, mul_zero, Finset.sum_ite_eq',
          mem_univ, ite_true]; ring
    have hrow : ∀ θ : Θ, ∑ z : Option Θ,
        (q θ).toReal * (revealErasureChannel α hα0 hα1 θ z).toReal *
          Real.logb 2 ((revealErasureChannel α hα0 hα1 θ z).toReal /
            pred (fun θ' ↦ (q θ').toReal) (revealErasureChannel α hα0 hα1) z) =
        1 / N * (α * Real.logb 2 N) := fun θ ↦ by
      rw [Fintype.sum_option, hpred_none, toReal_revealErasureChannel_none]
      have h0 : (q θ).toReal * (1 - α) * Real.logb 2 ((1 - α) / (1 - α)) = 0 := by
        by_cases h : 1 - α = 0 <;> [rw [h]; rw [div_self h]] <;> simp
      rw [h0, zero_add, Finset.sum_eq_single θ
        (fun θ' _ hne ↦ by simp [toReal_revealErasureChannel_some, Ne.symm hne])
        (fun hm ↦ (hm (mem_univ θ)).elim)]
      rw [hq, toReal_revealErasureChannel_some, ite_eq_left rfl, hpred_some]
      by_cases hα : α = 0
      · rw [hα]; simp
      · rw [div_div_eq_mul_div, mul_div_assoc, mul_div_cancel₀ _ hα]; ring
    simp_rw [hrow, ← Finset.sum_mul, hsumN, one_mul]
  · rw [sourceValue_def, Fintype.sum_option]
    have hnone : coverageVal uniqAcc n (fun θ ↦ (q θ).toReal *
        (revealErasureChannel α hα0 hα1 θ none).toReal) = (1 / N * (1 - α)) * (n + 1) := by
      simp_rw [hq, toReal_revealErasureChannel_none]
      exact coverageVal_uniqAcc_const hn (mul_nonneg (by positivity) (by linarith))
    have hsome : ∀ θ' : Θ, coverageVal uniqAcc n (fun θ ↦ (q θ).toReal *
        (revealErasureChannel α hα0 hα1 θ (some θ')).toReal) = α / N := fun θ' ↦ by
      have htot : ∑ θ : Θ, (q θ).toReal * (revealErasureChannel α hα0 hα1 θ (some θ')).toReal =
          α / N := by
        simp_rw [hq, toReal_revealErasureChannel_some, mul_ite, mul_zero, Finset.sum_ite_eq',
          mem_univ, ite_true]; ring
      refine le_antisymm (htot ▸ coverageVal_le_sum uniqAcc n fun _ ↦
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_
      let L : ListCand Θ n := ⟨{θ'}, by simp⟩
      refine le_trans (le_of_eq ?_) (sum_cov_le_coverageVal uniqAcc n _ L)
      rw [Finset.sum_eq_single θ' (fun θ _ hne ↦ by simp [L, hne])
        (fun hm ↦ (hm (mem_univ θ')).elim)]
      simp [L, hq, toReal_revealErasureChannel_some]; ring
    rw [hnone]; simp_rw [hsome, Finset.sum_const, card_univ, nsmul_eq_mul]
    change 1 / N * (1 - α) * (n + 1 : ℝ) + N * (α / N) = _; field_simp; ring

private lemma uninformative_source_general {Θ : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    {n : ℕ} (hn : n + 1 ≤ Fintype.card Θ) :
    let q := PMF.uniformFintype Θ
    channelMutualInfo q (uninformativeChannel (Θ := Θ)) = 0 ∧
      sourceValue uniqAcc n q (uninformativeChannel (Θ := Θ)) = (n + 1 : ℝ) / Fintype.card Θ := by
  dsimp only; set q := PMF.uniformFintype Θ; set N : ℝ := (Fintype.card Θ : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨by rw [← charge_pmf_eq_mi]; exact charge_const_eq_zero (fun _ ↦ ENNReal.toReal_nonneg) _,
    ?_⟩
  rw [sourceValue_def, Fintype.sum_unique]
  have heq : (fun θ : Θ ↦ (q θ).toReal * (uninformativeChannel θ PUnit.unit).toReal) =
      fun _ ↦ 1 / N := by
    funext θ; simp [q, PMF.uniformFintype_apply, uninformativeChannel_def, N]
  rw [heq, coverageVal_uniqAcc_const hn (by positivity)]; ring

private lemma balanced_partition_exists {M ℓ : ℕ} (hℓ : 0 < ℓ) (hdvd : ℓ ∣ M) :
    ∃ g : Fin M → Fin (M / ℓ), ∀ z, (Finset.univ.filter fun θ : Fin M ↦ g θ = z).card = ℓ := by
  refine ⟨fun θ ↦ ⟨θ.val / ℓ, Nat.div_lt_div_of_lt_of_dvd hdvd θ.isLt⟩, fun z ↦ ?_⟩
  have hlt : ∀ i : Fin ℓ, z.val * ℓ + i.val < M := fun i ↦ by
    have h1 : (z.val + 1) * ℓ ≤ M :=
      (Nat.mul_le_mul_right ℓ z.isLt).trans_eq (Nat.div_mul_cancel hdvd)
    nlinarith [i.isLt]
  refine (Finset.card_bij (s := (Finset.univ : Finset (Fin ℓ)))
    (fun (i : Fin ℓ) _ ↦ (⟨z.val * ℓ + i.val, hlt i⟩ : Fin M))
    (fun i _ ↦ by
      simp only [mem_filter, mem_univ, true_and]; apply Fin.ext; dsimp only
      rw [show z.val * ℓ + i.val = i.val + z.val * ℓ by ring, Nat.add_mul_div_right _ _ hℓ,
        Nat.div_eq_of_lt i.isLt, zero_add])
    (fun i _ j _ h ↦ Fin.ext <| by have := congrArg Fin.val h; dsimp only at this; omega)
    (fun θ hθ ↦ by
      simp only [mem_filter, mem_univ, true_and] at hθ
      have hθz : θ.val / ℓ = z.val := congrArg Fin.val hθ
      refine ⟨⟨θ.val % ℓ, Nat.mod_lt _ hℓ⟩, mem_univ _, Fin.ext ?_⟩
      dsimp only; have := Nat.div_add_mod θ.val ℓ; rw [hθz] at this; linarith)).symm.trans
    (Finset.card_fin ℓ)

/-- General equal-information channel-shape separation on `Fin M` (`2 ≤ M`, `n + 1 ∣ M`):
setting $\alpha = \log_2(M / (n + 1)) / \log_2 M$, both the balanced partition and reveal–erasure
channels carry $\log_2(M / (n + 1))$ bits, with single-source accuracies `1` vs
$\alpha + (1 - \alpha) (n + 1) / M$. -/
theorem channel_shape_equal_info {M n : ℕ} (hM : 2 ≤ M) (hdvd : n + 1 ∣ M) :
    have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
    let q := PMF.uniformFintype (Fin M)
    let α := Real.logb 2 ((M : ℝ) / (n + 1)) / Real.logb 2 M
    0 ≤ α ∧ α ≤ 1 ∧ ∃ (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (g : Fin M → Fin (M / (n + 1))),
      channelMutualInfo q (partitionChannel g) = Real.logb 2 ((M : ℝ) / (n + 1)) ∧
      sourceValue uniqAcc n q (partitionChannel g) = 1 ∧
      channelMutualInfo q (revealErasureChannel α hα0 hα1) = Real.logb 2 ((M : ℝ) / (n + 1)) ∧
      sourceValue uniqAcc n q (revealErasureChannel α hα0 hα1) =
        α + (1 - α) * (n + 1 : ℝ) / M := by
  have hMpos : 0 < M := by omega
  have : Nonempty (Fin M) := ⟨⟨0, hMpos⟩⟩
  dsimp only
  have hnle : n + 1 ≤ M := Nat.le_of_dvd hMpos hdvd
  have hlogM : 0 < Real.logb 2 M := by
    have : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
    simpa using logb_two_lt zero_lt_one this
  have hnum0 : 0 ≤ Real.logb 2 ((M : ℝ) / (n + 1)) := by
    have : (1 : ℝ) ≤ (M : ℝ) / (n + 1) :=
      (one_le_div (by positivity)).mpr (by exact_mod_cast hnle)
    simpa using logb_two_le zero_lt_one this
  have hnumle : Real.logb 2 ((M : ℝ) / (n + 1)) ≤ Real.logb 2 M :=
    logb_two_le (by positivity)
      (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hα0 : 0 ≤ Real.logb 2 ((M : ℝ) / (n + 1)) / Real.logb 2 M := div_nonneg hnum0 hlogM.le
  have hα1 : Real.logb 2 ((M : ℝ) / (n + 1)) / Real.logb 2 M ≤ 1 := (div_le_one hlogM).mpr hnumle
  obtain ⟨g, hg⟩ := balanced_partition_exists (Nat.succ_pos n) hdvd
  have hP := partition_source_general (Θ := Fin M) g hg
  have hR := reveal_erasure_source_general (Θ := Fin M) (by simpa using hnle) hα0 hα1
  simp only [Fintype.card_fin] at hP hR
  exact ⟨hα0, hα1, hα0, hα1, g, hP.1, hP.2,
    by rw [hR.1, div_mul_cancel₀ _ hlogM.ne'], hR.2⟩

/-- Exact table values at `M = 256` uniform worlds and `n = 15` exact queries: balanced
16-block partition (`4` bits, accuracy `1`), reveal–erasure `α = 1/2` (`4` bits, accuracy
`17/32`), reveal–erasure `α = 11/20` (`22/5` bits, accuracy `37/64`), and uninformative (`0` bits,
accuracy `1/16`). -/
theorem channel_shape_table_256 :
    let q := PMF.uniformFintype (Fin 256)
    (∃ g : Fin 256 → Fin 16,
      channelMutualInfo q (partitionChannel g) = 4 ∧
      sourceValue uniqAcc 15 q (partitionChannel g) = 1) ∧
    (channelMutualInfo q (revealErasureChannel (1 / 2) (by norm_num) (by norm_num)) = 4 ∧
      sourceValue uniqAcc 15 q
        (revealErasureChannel (1 / 2) (by norm_num) (by norm_num)) = 17 / 32) ∧
    (channelMutualInfo q (revealErasureChannel (11 / 20) (by norm_num) (by norm_num)) = 22 / 5 ∧
      sourceValue uniqAcc 15 q (revealErasureChannel (11 / 20) (by norm_num) (by norm_num)) =
        37 / 64) ∧
    (channelMutualInfo q (uninformativeChannel (Θ := Fin 256)) = 0 ∧
      sourceValue uniqAcc 15 q (uninformativeChannel (Θ := Fin 256)) = 1 / 16) := by
  dsimp only
  have h256 : Real.logb 2 (256 : ℝ) = 8 := by
    rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, logb_two_pow]; norm_num
  have h16 : Real.logb 2 (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, logb_two_pow]; norm_num
  obtain ⟨g, hg⟩ := balanced_partition_exists (M := 256) (ℓ := 16) (by norm_num) (by norm_num)
  have hP := partition_source_general (Θ := Fin 256) (n := 15) g hg
  have hR1 := reveal_erasure_source_general (Θ := Fin 256) (n := 15) (by simp) (α := 1 / 2)
    (by norm_num) (by norm_num)
  have hR2 := reveal_erasure_source_general (Θ := Fin 256) (n := 15) (by simp) (α := 11 / 20)
    (by norm_num) (by norm_num)
  have hU := uninformative_source_general (Θ := Fin 256) (n := 15) (by simp)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hP hR1 hR2 hU
  exact ⟨⟨g, by rw [hP.1]; norm_num; exact h16, hP.2⟩,
    ⟨by rw [hR1.1, h256]; norm_num, by rw [hR1.2]; norm_num⟩,
    ⟨by rw [hR2.1, h256]; norm_num, by rw [hR2.2]; norm_num⟩,
    ⟨hU.1, by rw [hU.2]; norm_num⟩⟩

/-- Asymptotic channel-shape separation along $M = 2^{k^2}$ and $\ell = 2^{k^2 - k}$ ($k \ge 1$):
both the balanced partition and reveal–erasure ($\alpha = 1/k$) channels carry `k` bits, while
partition accuracy remains `1` and reveal–erasure accuracy $1/k + (1 - 1/k) 2^{-k} \to 0$. -/
theorem channel_shape_asymptotic :
    (∀ (k : ℕ) (hk : 1 ≤ k),
      let M := 2 ^ (k ^ 2); let n := 2 ^ (k ^ 2 - k) - 1
      let q := PMF.uniformFintype (Fin M)
      have hα0 : 0 ≤ (1 : ℝ) / k := by positivity
      have hα1 : (1 : ℝ) / k ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast hk) (Nat.cast_nonneg k)
      (∃ g : Fin M → Fin (M / (n + 1)),
        channelMutualInfo q (partitionChannel g) = k ∧
        sourceValue uniqAcc n q (partitionChannel g) = 1) ∧
      channelMutualInfo q (revealErasureChannel ((1 : ℝ) / k) hα0 hα1) = k ∧
      sourceValue uniqAcc n q (revealErasureChannel ((1 : ℝ) / k) hα0 hα1) =
        1 / (k : ℝ) + (1 - 1 / (k : ℝ)) * (1 / 2 : ℝ) ^ k) ∧
    Tendsto (fun k : ℕ ↦ 1 / (k : ℝ) + (1 - 1 / (k : ℝ)) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
  constructor
  · intro k hk; dsimp only
    have hkk : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hMpos : 0 < 2 ^ (k ^ 2) := Nat.pos_of_ne_zero (by positivity)
    have hℓpos : 0 < 2 ^ (k ^ 2 - k) := Nat.pos_of_ne_zero (by positivity)
    have hsub : 2 ^ (k ^ 2 - k) - 1 + 1 = 2 ^ (k ^ 2 - k) := Nat.sub_add_cancel hℓpos
    have hdvd : 2 ^ (k ^ 2 - k) - 1 + 1 ∣ 2 ^ (k ^ 2) := by
      rw [hsub]; exact Nat.pow_dvd_pow 2 (Nat.sub_le _ _)
    have hsplit : (2 : ℝ) ^ (k ^ 2) = (2 : ℝ) ^ (k ^ 2 - k) * (2 : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkk]
    have hα0 : 0 ≤ (1 : ℝ) / k := by positivity
    have hα1 : (1 : ℝ) / k ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) (Nat.cast_nonneg k)
    obtain ⟨g, hg⟩ := balanced_partition_exists (Nat.succ_pos _) hdvd
    have hP := partition_source_general (Θ := Fin (2 ^ (k ^ 2))) (n := 2 ^ (k ^ 2 - k) - 1) g hg
    have hR := reveal_erasure_source_general (Θ := Fin (2 ^ (k ^ 2))) (n := 2 ^ (k ^ 2 - k) - 1)
      (by rw [Fintype.card_fin]; exact Nat.le_of_dvd hMpos hdvd) hα0 hα1
    simp only [Fintype.card_fin] at hP hR
    have hcast : ((2 ^ (k ^ 2 - k) - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ (k ^ 2 - k) := by
      exact_mod_cast hsub
    refine ⟨⟨g, ?_, hP.2⟩, ?_, ?_⟩
    · rw [hP.1, hcast]; push_cast
      rw [hsplit, mul_div_cancel_left₀ _ (by positivity), logb_two_pow]
    · rw [hR.1]; push_cast; rw [logb_two_pow]; push_cast; field_simp
    · rw [hR.2, hcast]; push_cast; rw [hsplit, one_div_pow]; field_simp
  · have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h1.add ((tendsto_const_nhds.sub h1).mul h2)

end ChannelShapeSeparations

end Papers.arxiv_2610_12211

end
