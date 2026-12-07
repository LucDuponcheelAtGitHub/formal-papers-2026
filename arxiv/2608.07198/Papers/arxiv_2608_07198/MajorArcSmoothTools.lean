module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Heath-Brown identities for
   fractional powers of $\zeta$", arXiv:2608.07198, https://arxiv.org/abs/2608.07198. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07198.ArithAppTools
public import Papers.arxiv_2608_07198.SelbergDelangeInput

import PaperLib.Dynamics.NilfactorGowers.PerronContour
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Papers.arxiv_2608_07198.AnalyticKernelTools

/-!
# Smooth-Number, Moment, and Re-indexing Bounds for Major Arcs

Supporting smooth-number reciprocal sums, logarithmic-moment truncation bounds, character counts,
and index-splitting utilities for Proposition 5.9(ii) (`prop:beta0`) of Nicolas Robles,
"Heath-Brown identities for fractional powers of $\zeta$" (`arXiv:2608.07198`).
-/

public section

namespace Papers.arxiv_2608_07198

open AnalyticNumberTheory Complex Finset Real

/-- Character count $|\widehat{(\mathbb{Z}/q\mathbb{Z})^\times}| = \varphi(q)$. -/
theorem card_dirichletChar_eq_totient (q : ℕ) [NeZero q] :
    Fintype.card (DirichletCharacter ℂ q) = q.totient := by
  have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_one (M := ZMod q)) (1 : ZMod q)
  simp only [map_one, mul_one, ↓reduceIte] at h
  have h1 : ∀ χ : DirichletCharacter ℂ q, χ ((1 : ZMod q)⁻¹) = (1 : ℂ) := fun χ ↦ by
    rw [ZMod.inv_one, map_one]
  have h2 : ∑ χ : DirichletCharacter ℂ q, χ ((1 : ZMod q)⁻¹) =
      (Fintype.card (DirichletCharacter ℂ q) : ℂ) := by
    rw [Finset.sum_congr rfl fun χ _ ↦ h1 χ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
  rw [h2] at h
  exact_mod_cast h

/-- Trivial bound $\|S_\psi(y)\| \le y$ for $|z| \le 1$ and $0 \le y$. -/
theorem norm_charTwistedSum_le {z : ℝ} (hz : |z| ≤ 1) {q : ℕ}
    (ψ : DirichletCharacter ℂ q) {y : ℝ} (hy : 0 ≤ y) :
    ‖charTwistedSum z ψ y‖ ≤ y := by
  rw [charTwistedSum_def]
  calc ‖∑ b ∈ Finset.Icc 1 ⌊y⌋₊, generalizedDivisor (z : ℂ) b * ψ (b : ZMod q)‖
      ≤ ∑ b ∈ Finset.Icc 1 ⌊y⌋₊, ‖generalizedDivisor (z : ℂ) b * ψ (b : ZMod q)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _b ∈ Finset.Icc 1 ⌊y⌋₊, (1 : ℝ) := Finset.sum_le_sum fun b _ ↦ by
        rw [norm_mul]
        exact (mul_le_mul (norm_generalizedDivisor_le_one hz b) (ψ.norm_le_one b)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    _ = (⌊y⌋₊ : ℝ) := by simp
    _ ≤ y := Nat.floor_le hy

/-- Bound $\|c_q(a)\| \le q$ for integer Ramanujan sums. -/
theorem norm_intRamanujanSum_le_q {q : ℕ} (a : ℕ) :
    ‖(ZMod.intRamanujanSum q (a : ℤ) : ℂ)‖ ≤ (q : ℝ) := by
  rw [Complex.norm_intCast]
  exact_mod_cast ZMod.abs_intRamanujanSum_le q (a : ℤ)

/-- Finite smooth-number reciprocal sum bound $\sum_{a \in S} 1/a \le q / \varphi(q)$. -/
theorem sum_rad_inv_le_div_totient {q : ℕ} (hq : 1 ≤ q) (S : Finset ℕ)
    (hS : ∀ a ∈ S, 1 ≤ a ∧ rad a ∣ q) :
    ∑ a ∈ S, ((a : ℝ)⁻¹) ≤ (q : ℝ) / (q.totient : ℝ) := by
  have hsum := hasSum_rad_rpow_neg hq zero_lt_one
  have hprod_eq : (∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-(1 : ℝ)))⁻¹) =
      (q : ℝ) / (q.totient : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have htot : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - ((p : ℝ))⁻¹) := by
      have hcast := congrArg (Rat.cast (K := ℝ)) (Nat.totient_eq_mul_prod_factors q)
      simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
        Rat.cast_inv] using hcast
    rw [htot, div_mul_eq_div_div, div_self hq_pos.ne', one_div, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ by rw [Real.rpow_neg_one]
  let S' : Finset {a : ℕ // 1 ≤ a ∧ rad a ∣ q} := S.attach.map
    ⟨fun x ↦ ⟨x.1, hS x.1 x.2⟩, fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hS'_eq : ∑ a ∈ S, ((a : ℝ)⁻¹) = ∑ a ∈ S', (a.1 : ℝ) ^ (-(1 : ℝ)) := by
    rw [Finset.sum_map, ← Finset.sum_attach S (fun a : ℕ ↦ (a : ℝ)⁻¹)]
    exact Finset.sum_congr rfl fun x _ ↦ (Real.rpow_neg_one (x.1 : ℝ)).symm
  rw [hS'_eq, ← hprod_eq, ← hsum.tsum_eq]
  exact hsum.summable.sum_le_tsum S' (fun a _ ↦ Real.rpow_nonneg (Nat.cast_nonneg a.1) _)

/-- Finite smooth-number tail bound $\sum_{a \in S,\, a > T} 1/a \le 4^{\omega(q)} / \sqrt{T}$. -/
theorem sum_rad_gt_inv_le {q : ℕ} (hq : 1 ≤ q) {T : ℝ} (hT : 1 ≤ T) (S : Finset ℕ)
    (hS : ∀ a ∈ S, 1 ≤ a ∧ rad a ∣ q ∧ T < (a : ℝ)) :
    ∑ a ∈ S, ((a : ℝ)⁻¹) ≤ (4 : ℝ) ^ q.primeFactors.card / Real.sqrt T := by
  have hsum_half := hasSum_rad_rpow_neg hq (by norm_num : (0 : ℝ) < 1 / 2)
  let e : {a : ℕ // 1 ≤ a ∧ rad a ∣ q ∧ T < (a : ℝ)} ↪ {a : ℕ // 1 ≤ a ∧ rad a ∣ q} :=
    ⟨fun a ↦ ⟨a.1, a.2.1, a.2.2.1⟩, fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hsub_summable : Summable (fun a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q ∧ T < (a : ℝ)} ↦
      ((a.1 : ℝ)⁻¹)) := by
    refine ((hsum_half.summable.comp_injective e.injective).mul_left (Real.sqrt T)⁻¹)
      |>.of_nonneg_of_le (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) fun a ↦ ?_
    have ha_pos : (0 : ℝ) < (a.1 : ℝ) := by exact_mod_cast a.2.1
    change (a.1 : ℝ)⁻¹ ≤ (Real.sqrt T)⁻¹ * (a.1 : ℝ) ^ (-(1 / 2 : ℝ))
    rw [Real.rpow_neg ha_pos.le, ← Real.sqrt_eq_rpow,
      show (a.1 : ℝ)⁻¹ = (Real.sqrt (a.1 : ℝ))⁻¹ * (Real.sqrt (a.1 : ℝ))⁻¹ by
        rw [← mul_inv, Real.mul_self_sqrt ha_pos.le]]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt a.2.2.2.le))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  let S' : Finset {a : ℕ // 1 ≤ a ∧ rad a ∣ q ∧ T < (a : ℝ)} := S.attach.map
    ⟨fun x ↦ ⟨x.1, hS x.1 x.2⟩, fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hS'_eq : ∑ a ∈ S, ((a : ℝ)⁻¹) = ∑ a ∈ S', ((a.1 : ℝ)⁻¹) := by
    rw [Finset.sum_map, ← Finset.sum_attach S (fun a : ℕ ↦ (a : ℝ)⁻¹)]; rfl
  rw [hS'_eq]
  exact (hsub_summable.sum_le_tsum S' (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))).trans
    (tsum_rad_tail_le hq hT)

private lemma log_pow_le_rpow_quarter (i : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    (Real.log (a : ℝ)) ^ i ≤ ((i.factorial : ℝ) * (4 : ℝ) ^ i) * (a : ℝ) ^ (1 / 4 : ℝ) := by
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
  have hexp := Real.pow_div_factorial_le_exp ((1 / 4 : ℝ) * Real.log (a : ℝ))
    (mul_nonneg (by norm_num) (Real.log_nonneg ha1)) i
  have hexp_eq : Real.exp ((1 / 4 : ℝ) * Real.log (a : ℝ)) = (a : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos ha_pos, mul_comm]
  rw [hexp_eq, mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos i))] at hexp
  have h4 : (1 / 4 : ℝ) ^ i * (4 : ℝ) ^ i = 1 := by rw [← mul_pow]; norm_num
  calc (Real.log (a : ℝ)) ^ i = ((1 / 4 : ℝ) ^ i * (Real.log (a : ℝ)) ^ i) * (4 : ℝ) ^ i := by
        rw [mul_right_comm, h4, one_mul]
    _ ≤ ((a : ℝ) ^ (1 / 4 : ℝ) * (i.factorial : ℝ)) * (4 : ℝ) ^ i :=
        mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = ((i.factorial : ℝ) * (4 : ℝ) ^ i) * (a : ℝ) ^ (1 / 4 : ℝ) := by ring

private lemma prod_one_sub_inv_rpow_le_four {q : ℕ} {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    (∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-σ))⁻¹) ≤ (4 : ℝ) ^ q.primeFactors.card := by
  have h43 : (4 / 3 : ℝ) ^ 2 ≤ 2 := by norm_num
  have hfac : ∀ p ∈ q.primeFactors, 0 ≤ (1 - (p : ℝ) ^ (-σ))⁻¹ ∧
      (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ 4 := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hsq : (4 / 3 : ℝ) ≤ Real.sqrt (p : ℝ) :=
      (Real.le_sqrt (by norm_num) (by linarith)).mpr (h43.trans hp2)
    have hr : (p : ℝ) ^ (-σ) ≤ 3 / 4 := by
      calc (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = (Real.sqrt (p : ℝ))⁻¹ := by rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]
        _ ≤ (4 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsq
        _ = 3 / 4 := by norm_num
    exact ⟨inv_nonneg.mpr (by linarith),
      (inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 4)).mpr (by linarith)⟩
  calc _ ≤ ∏ _p ∈ q.primeFactors, (4 : ℝ) :=
        Finset.prod_le_prod₀ (fun p hp ↦ (hfac p hp).1) (fun p hp ↦ (hfac p hp).2)
    _ = (4 : ℝ) ^ q.primeFactors.card := Finset.prod_const _

/-- Finite smooth-number logarithmic moment bound
$\sum_{a \in S} (\log a)^i / a \le i! \, 4^i \, 4^{\omega(q)}$. -/
theorem sum_rad_log_pow_div_le {q : ℕ} (hq : 1 ≤ q) (i : ℕ) (S : Finset ℕ)
    (hS : ∀ a ∈ S, 1 ≤ a ∧ rad a ∣ q) :
    ∑ a ∈ S, (Real.log (a : ℝ)) ^ i / (a : ℝ) ≤
      ((i.factorial : ℝ) * (4 : ℝ) ^ i) * (4 : ℝ) ^ q.primeFactors.card := by
  have hsum_34 := hasSum_rad_rpow_neg hq (by norm_num : (0 : ℝ) < 3 / 4)
  let S' : Finset {a : ℕ // 1 ≤ a ∧ rad a ∣ q} := S.attach.map
    ⟨fun x ↦ ⟨x.1, hS x.1 x.2⟩, fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hS'_eq : ∑ a ∈ S, (a : ℝ) ^ (-(3 / 4 : ℝ)) = ∑ a ∈ S', (a.1 : ℝ) ^ (-(3 / 4 : ℝ)) := by
    rw [Finset.sum_map, ← Finset.sum_attach S (fun a : ℕ ↦ (a : ℝ) ^ (-(3 / 4 : ℝ)))]; rfl
  calc ∑ a ∈ S, (Real.log (a : ℝ)) ^ i / (a : ℝ)
      ≤ ∑ a ∈ S, ((i.factorial : ℝ) * (4 : ℝ) ^ i) * (a : ℝ) ^ (-(3 / 4 : ℝ)) :=
        Finset.sum_le_sum fun a ha ↦ by
          have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (hS a ha).1
          calc (Real.log (a : ℝ)) ^ i / (a : ℝ)
              ≤ (((i.factorial : ℝ) * (4 : ℝ) ^ i) * (a : ℝ) ^ (1 / 4 : ℝ)) / (a : ℝ) :=
                div_le_div_of_nonneg_right (log_pow_le_rpow_quarter i (hS a ha).1) ha_pos.le
            _ = ((i.factorial : ℝ) * (4 : ℝ) ^ i) * (a : ℝ) ^ (-(3 / 4 : ℝ)) := by
                rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one (a : ℝ),
                  ← Real.rpow_add ha_pos]; congr 2; norm_num
    _ = ((i.factorial : ℝ) * (4 : ℝ) ^ i) * ∑ a ∈ S', (a.1 : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [← Finset.mul_sum, hS'_eq]
    _ ≤ ((i.factorial : ℝ) * (4 : ℝ) ^ i) * (4 : ℝ) ^ q.primeFactors.card := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (hsum_34.summable.sum_le_tsum S'
          (fun a _ ↦ Real.rpow_nonneg (Nat.cast_nonneg a.1) _)).trans
            (hsum_34.tsum_eq ▸ prod_one_sub_inv_rpow_le_four (by norm_num))

/-- Tail bound for truncating the logarithmic moment $m_i(q)$ at $a \le T$. -/
theorem norm_localLogMoment_sub_trunc_le {z : ℝ} (hz : |z| ≤ 1) {q : ℕ} (hq : 1 ≤ q)
    (i : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    ‖localLogMoment z q i -
        ∑ a ∈ (Finset.Icc 1 ⌊T⌋₊).filter (fun a ↦ rad a ∣ q),
          generalizedDivisor (z : ℂ) a * (ZMod.intRamanujanSum q (a : ℤ) : ℂ) *
            ((Real.log (a : ℝ) : ℂ) ^ i) / (a : ℂ)‖ ≤
      ((i.factorial : ℝ) * (4 : ℝ) ^ i) * (q : ℝ) * (4 : ℝ) ^ q.primeFactors.card *
        T ^ (-(1 / 4 : ℝ)) := by
  classical
  let f : {a : ℕ // 1 ≤ a ∧ rad a ∣ q} → ℂ := fun a ↦
    generalizedDivisor (z : ℂ) a.1 * (ZMod.intRamanujanSum q (a.1 : ℤ) : ℂ) *
      ((Real.log (a.1 : ℝ) : ℂ) ^ i) / (a.1 : ℂ)
  let K : ℝ := (i.factorial : ℝ) * (4 : ℝ) ^ i
  have hsum_half := hasSum_rad_rpow_neg hq (by norm_num : (0 : ℝ) < 1 / 2)
  have hsum_34 := hasSum_rad_rpow_neg hq (by norm_num : (0 : ℝ) < 3 / 4)
  have hf_norm_le : ∀ a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q},
      ‖f a‖ ≤ (K * (q : ℝ)) * (a.1 : ℝ) ^ (-(3 / 4 : ℝ)) := fun a ↦ by
    have ha_pos : (0 : ℝ) < (a.1 : ℝ) := by exact_mod_cast a.2.1
    have hlog_nn : 0 ≤ Real.log (a.1 : ℝ) := Real.log_nonneg (by exact_mod_cast a.2.1)
    dsimp only [f]
    rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hlog_nn,
      Complex.norm_natCast]
    calc ‖generalizedDivisor (z : ℂ) a.1‖ * ‖(ZMod.intRamanujanSum q (a.1 : ℤ) : ℂ)‖ *
            (Real.log (a.1 : ℝ)) ^ i / (a.1 : ℝ)
        ≤ 1 * (q : ℝ) * (K * (a.1 : ℝ) ^ (1 / 4 : ℝ)) / (a.1 : ℝ) := by
          gcongr
          · exact norm_generalizedDivisor_le_one hz a.1
          · exact norm_intRamanujanSum_le_q a.1
          · exact log_pow_le_rpow_quarter i a.2.1
      _ = (K * (q : ℝ)) * (a.1 : ℝ) ^ (-(3 / 4 : ℝ)) := by
          rw [one_mul, show (q : ℝ) * (K * (a.1 : ℝ) ^ (1 / 4 : ℝ)) / (a.1 : ℝ) =
            (K * (q : ℝ)) * ((a.1 : ℝ) ^ (1 / 4 : ℝ) / (a.1 : ℝ)) by ring,
            div_eq_mul_inv, ← Real.rpow_neg_one (a.1 : ℝ), ← Real.rpow_add ha_pos]
          congr 2; norm_num
  have hf_summable : Summable f :=
    ((hsum_34.summable.mul_left (K * (q : ℝ))).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      hf_norm_le).of_norm
  let A_T : Finset ℕ := (Finset.Icc 1 ⌊T⌋₊).filter (fun a ↦ rad a ∣ q)
  let toSub : {a : ℕ // a ∈ A_T} → {a : ℕ // 1 ≤ a ∧ rad a ∣ q} := fun x ↦
    ⟨x.1, (Finset.mem_Icc.mp (Finset.mem_filter.mp x.2).1).1, (Finset.mem_filter.mp x.2).2⟩
  let S : Finset {a : ℕ // 1 ≤ a ∧ rad a ∣ q} := A_T.attach.map
    ⟨toSub, fun _ _ h ↦ Subtype.ext (by simpa [toSub] using congrArg Subtype.val h)⟩
  have hS_sum : ∑ a ∈ A_T,
      generalizedDivisor (z : ℂ) a * (ZMod.intRamanujanSum q (a : ℤ) : ℂ) *
        ((Real.log (a : ℝ) : ℂ) ^ i) / (a : ℂ) = ∑ a ∈ S, f a := by
    rw [Finset.sum_map, ← Finset.sum_attach A_T]; rfl
  rw [localLogMoment_eq_tsum hz hq i, hS_sum]
  let g : {a : ℕ // 1 ≤ a ∧ rad a ∣ q} → ℂ := fun a ↦ if a ∈ S then 0 else f a
  have hsub_eq : (∑' a, f a) - ∑ a ∈ S, f a = ∑' a, g a := by
    have hfin : ∑ a ∈ S, f a = ∑' a, (if a ∈ S then f a else 0) := by
      rw [tsum_eq_sum (s := S) (fun a ha ↦ ite_eq_right ha)]
      exact Finset.sum_congr rfl fun a ha ↦ (ite_eq_left ha).symm
    have hs1 : Summable (fun a ↦ if a ∈ S then f a else 0) :=
      summable_of_ne_finset_zero (s := S) fun a ha ↦ by simp [ha]
    rw [hfin, ← hf_summable.tsum_sub hs1]
    exact tsum_congr fun a ↦ by dsimp only [g]; split_ifs <;> ring
  rw [hsub_eq]
  have hg_le : ∀ a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q},
      ‖g a‖ ≤ (K * (q : ℝ) * T ^ (-(1 / 4 : ℝ))) * (a.1 : ℝ) ^ (-(1 / 2 : ℝ)) := fun a ↦ by
    dsimp only [g]; split_ifs with haS
    · rw [norm_zero]; dsimp only [K]; positivity
    · have hgt : T < (a.1 : ℝ) := by
        by_contra hle; push Not at hle; apply haS
        exact Finset.mem_map.mpr ⟨⟨a.1, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨a.2.1, Nat.le_floor hle⟩, a.2.2⟩⟩, Finset.mem_attach _ _, rfl⟩
      have ha_pos : (0 : ℝ) < (a.1 : ℝ) := by exact_mod_cast a.2.1
      have hpow : (a.1 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ T ^ (-(1 / 4 : ℝ)) * (a.1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [show (-(3 / 4 : ℝ)) = -(1 / 4 : ℝ) + -(1 / 2 : ℝ) by norm_num, Real.rpow_add ha_pos]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by linarith) hgt.le (by norm_num))
          (Real.rpow_nonneg ha_pos.le _)
      calc ‖f a‖ ≤ (K * (q : ℝ)) * (a.1 : ℝ) ^ (-(3 / 4 : ℝ)) := hf_norm_le a
        _ ≤ (K * (q : ℝ)) * (T ^ (-(1 / 4 : ℝ)) * (a.1 : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hpow (by dsimp only [K]; positivity)
        _ = (K * (q : ℝ) * T ^ (-(1 / 4 : ℝ))) * (a.1 : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
  have hg_sn : Summable (fun a ↦ ‖g a‖) :=
    (hsum_half.summable.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg_le
  calc ‖∑' a, g a‖ ≤ ∑' a, ‖g a‖ := norm_tsum_le_tsum_norm hg_sn
    _ ≤ (K * (q : ℝ) * T ^ (-(1 / 4 : ℝ))) *
          ∑' a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q}, (a.1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← tsum_mul_left]; exact hg_sn.tsum_le_tsum hg_le (hsum_half.summable.mul_left _)
    _ ≤ K * (q : ℝ) * (4 : ℝ) ^ q.primeFactors.card * T ^ (-(1 / 4 : ℝ)) := by
        rw [hsum_half.tsum_eq]
        exact (mul_le_mul_of_nonneg_left (prod_one_sub_inv_rpow_le_four le_rfl)
          (by dsimp only [K]; positivity)).trans_eq (by ring)

/-- Principal character sum equals the coprime divisor partial sum. -/
theorem charTwistedSum_one_eq_coprime (z : ℝ) {q : ℕ} (y : ℝ) :
    charTwistedSum z (1 : DirichletCharacter ℂ q) y =
      ∑ b ∈ Finset.Icc 1 ⌊y⌋₊, coprimeDivisorCoeff z q b := by
  rw [charTwistedSum_def]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [coprimeDivisorCoeff_def]
  by_cases hcop : Nat.Coprime b q
  · rw [ite_eq_left hcop, MulChar.one_apply ((ZMod.isUnit_iff_coprime b q).mpr hcop), mul_one]
  · rw [ite_eq_right hcop,
      MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime b q).mp hcop), mul_zero]

/-- Sub-exponential decay bound $(\log x)^P \exp(-c\sqrt{\log x}) \le K$ for $x \ge 3$. -/
theorem real_log_rpow_le_exp_sqrt {c : ℝ} (hc : 0 < c) (P : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 3 ≤ x →
      (Real.log x) ^ P * Real.exp (-c * Real.sqrt (Real.log x)) ≤ K := by
  obtain ⟨K, hK_pos, hK⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.rpow_log_mul_exp_neg_sqrt_le c (max P 0) hc
  refine ⟨K, hK_pos, fun x hx ↦ ?_⟩
  have hL1 : 1 ≤ Real.log x :=
    (by linarith [Real.log_three_gt_d9] : (1 : ℝ) ≤ Real.log 3).trans
      (Real.log_le_log (by norm_num) hx)
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left P 0))
    (Real.exp_pos _).le).trans (hK x hx)

/-- Large-$x$ threshold for Proposition `prop:beta0`(ii). -/
theorem exists_x0_major_beta0 (B : ℝ) :
    ∃ x₀ : ℝ, 9 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      4 ≤ Real.sqrt (Real.log x) ∧
      Real.exp (Real.sqrt (Real.log x)) ≤ Real.sqrt x ∧
      (2 : ℝ) ^ B ≤ Real.log x / 2 := by
  let L₀ : ℝ := max 16 (2 * (2 : ℝ) ^ B)
  refine ⟨Real.exp L₀, ?_, fun x hx ↦ ?_⟩
  · exact (by linarith [Real.add_one_le_exp (16 : ℝ)] : (9 : ℝ) ≤ Real.exp 16).trans
      (Real.exp_le_exp.mpr (le_max_left _ _))
  · have hL : L₀ ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos L₀) hx; rwa [Real.log_exp] at this
    have hL16 : 16 ≤ Real.log x := (le_max_left _ _).trans hL
    have hL_pos : 0 < Real.log x := by linarith
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos L₀) hx
    have hsq_half : Real.sqrt (Real.log x) ≤ Real.log x / 2 := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    refine ⟨(Real.le_sqrt (by norm_num) hL_pos.le).mpr (by linarith), ?_, ?_⟩
    · have hsq_eq : Real.sqrt x = Real.exp (Real.log x / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]; congr 1; ring
      rw [hsq_eq]; exact Real.exp_le_exp.mpr hsq_half
    · linarith [(le_max_right (16 : ℝ) (2 * (2 : ℝ) ^ B)).trans hL]

/-- Re-indexing of a rectangular sum by antidiagonal index $j = j' + i < J$. -/
theorem pair_sum_split {J J₁ I : ℕ} (hJJ₁ : J ≤ J₁) (hJI : J ≤ I) (F : ℕ → ℕ → ℂ) :
    (∑ j' ∈ Finset.range J₁, ∑ i ∈ Finset.range I, F j' i) =
      (∑ j ∈ Finset.range J, ∑ j' ∈ Finset.range (j + 1), F j' (j - j')) +
      ∑ p ∈ (Finset.range J₁ ×ˢ Finset.range I).filter (fun p ↦ J ≤ p.1 + p.2), F p.1 p.2 := by
  classical
  rw [← Finset.sum_product', ← Finset.sum_filter_add_sum_filter_not
    (Finset.range J₁ ×ˢ Finset.range I) (fun p : ℕ × ℕ ↦ p.1 + p.2 < J) (fun p ↦ F p.1 p.2)]
  congr 1
  · have hsig : ∑ j ∈ Finset.range J, ∑ j' ∈ Finset.range (j + 1), F j' (j - j') =
        ∑ q ∈ (Finset.range J).sigma (fun j ↦ Finset.range (j + 1)), F q.2 (q.1 - q.2) :=
      (Finset.sum_sigma (Finset.range J) (fun j ↦ Finset.range (j + 1))
        (fun q : Σ _ : ℕ, ℕ ↦ F q.2 (q.1 - q.2))).symm
    rw [hsig]
    refine Finset.sum_nbij' (fun p : ℕ × ℕ ↦ (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ))
      (fun q : Σ _ : ℕ, ℕ ↦ (q.2, q.1 - q.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hp.2, Finset.mem_range.mpr (by dsimp; omega)⟩
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      ext
      · rfl
      · dsimp; omega
    · intro q hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq
      exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      dsimp; congr 1; omega
  · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext p; simp only [Finset.mem_filter, not_lt]

/-- Bound $\varphi(q)^{-1} \cdot 3^{\omega(q)} q \cdot 4^{\omega(q)} \le K_{12} L^{2B}$. -/
theorem inv_totient_mul_twelve_pow_le {q : ℕ} (hq : 1 ≤ q) {K12 L B : ℝ}
    (hK12 : (12 : ℝ) ^ q.primeFactors.card ≤ K12 * (q : ℝ))
    (hL : 0 < L) (hqB : (q : ℝ) ≤ L ^ B) :
    ((q.totient : ℝ))⁻¹ * ((3 : ℝ) ^ q.primeFactors.card * (q : ℝ) *
      (4 : ℝ) ^ q.primeFactors.card) ≤ K12 * L ^ (2 * B) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h12 : (3 : ℝ) ^ q.primeFactors.card * (4 : ℝ) ^ q.primeFactors.card =
      (12 : ℝ) ^ q.primeFactors.card := by rw [← mul_pow]; norm_num
  have h2_le : (q : ℝ) / (q.totient : ℝ) ≤ (q : ℝ) :=
    div_le_self hq_pos.le (by exact_mod_cast Nat.totient_pos.mpr hq)
  have hq2 : (q : ℝ) ^ 2 ≤ L ^ (2 * B) := by
    calc (q : ℝ) ^ 2 = (q : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ ≤ (L ^ B) ^ (2 : ℝ) := Real.rpow_le_rpow hq_pos.le hqB (by norm_num)
      _ = L ^ (2 * B) := by rw [← Real.rpow_mul hL.le]; ring_nf
  have hK12_nn : 0 ≤ K12 := by
    have : 0 < K12 * (q : ℝ) := lt_of_lt_of_le (by positivity) hK12
    nlinarith
  calc ((q.totient : ℝ))⁻¹ * ((3 : ℝ) ^ q.primeFactors.card * (q : ℝ) *
          (4 : ℝ) ^ q.primeFactors.card)
      = ((q : ℝ) / (q.totient : ℝ)) * (12 : ℝ) ^ q.primeFactors.card := by rw [← h12]; ring
    _ ≤ (q : ℝ) * (K12 * (q : ℝ)) := by gcongr
    _ = K12 * (q : ℝ) ^ 2 := by ring
    _ ≤ K12 * L ^ (2 * B) := by gcongr

end Papers.arxiv_2608_07198
