module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xuandi Ren, Shaoxuan
   Tang, "Strong Inapproximability for a Promise Rank Problem", arXiv:2605.11545,
   https://arxiv.org/abs/2605.11545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11545.Defs
public import Papers.arxiv_2605_11545.RankGapChar2
public import Papers.arxiv_2605_11545.SubsetEnum
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds

/-!
# Complexity-Class Pullbacks, Root Schedules, and Analytic Bounds

This module provides the shared deterministic time-class definitions (`QP` and `SUBEXP`), timed
reduction bridges (`mem_DTIME_qp_of_pad_reduction`, `mem_DTIME_subexp_of_pad_reduction`), NP-hard
pullback lemmas, computable integer $q$-th root schedule `rootQ`, constant-dimension zero-padding
`padInstanceTo`, and elementary real-analysis inequalities used in `MainTheorems.lean` to derive
Theorems 1.1 and 1.2.
-/

public section

namespace Papers.arxiv_2605_11545

open Filter Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Quasipolynomial and subexponential deterministic time classes -/

/-- Quasipolynomial deterministic time $\mathsf{DTIME}(2^{\log^{O(1)} n})$. -/
@[expose] def QP {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ c : ℕ, DTIME enc (fun n => 2 ^ (Nat.log 2 (n + 2) + 1) ^ c)

/-- Subexponential deterministic time $\bigcap_{\delta > 0} \mathsf{DTIME}(2^{n^\delta})$. -/
@[expose] noncomputable def SUBEXP {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋂ (δ : ℝ) (_ : 0 < δ), DTIME enc (fun n => 2 ^ Nat.ceil ((n : ℝ) ^ δ))

/-! ### 2. Polynomial-vs-exponential bounds and NP-hard class pullbacks -/

theorem poly_le_two_pow_log (a d n : ℕ) :
    a * (n + 1) ^ d ≤ 2 ^ ((a + d) * (Nat.log 2 (n + 2) + 1)) := by
  have ha : a ≤ 2 ^ a := Nat.lt_two_pow_self.le
  have h1 : n + 1 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) :=
    (Nat.le_succ (n + 1)).trans (Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n + 2)).le
  have hlog : 1 ≤ Nat.log 2 (n + 2) + 1 := Nat.succ_pos _
  calc a * (n + 1) ^ d
      ≤ 2 ^ a * (2 ^ (Nat.log 2 (n + 2) + 1)) ^ d :=
        Nat.mul_le_mul ha (Nat.pow_le_pow_left h1 d)
    _ ≤ 2 ^ (a * (Nat.log 2 (n + 2) + 1)) * 2 ^ (d * (Nat.log 2 (n + 2) + 1)) := by
        rw [← pow_mul, mul_comm (Nat.log 2 (n + 2) + 1) d]
        exact Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right a hlog))
    _ = 2 ^ ((a + d) * (Nat.log 2 (n + 2) + 1)) := by
        rw [← pow_add, ← add_mul]

theorem log_poly_le_mul_log (a d n : ℕ) :
    Nat.log 2 (a * (n + 1) ^ d + 2) + 1 ≤ (a + d + 2) * (Nat.log 2 (n + 2) + 1) := by
  have hlog : 2 ≤ Nat.log 2 (n + 2) + 1 := by
    have : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by omega) (by omega)
    omega
  have hlt : a * (n + 1) ^ d + 2 < 2 ^ ((a + d + 2) * (Nat.log 2 (n + 2) + 1) - 1) := by
    have h1 := poly_le_two_pow_log a d n
    have h3 : a * (n + 1) ^ d + 2 < 2 ^ ((a + d) * (Nat.log 2 (n + 2) + 1) + 2) := by
      have hpow : 2 ^ ((a + d) * (Nat.log 2 (n + 2) + 1) + 2) =
          2 ^ ((a + d) * (Nat.log 2 (n + 2) + 1)) * 4 := by
        rw [pow_add]; norm_num
      have hpos : 1 ≤ 2 ^ ((a + d) * (Nat.log 2 (n + 2) + 1)) := Nat.one_le_two_pow
      omega
    have hexp : (a + d) * (Nat.log 2 (n + 2) + 1) + 2 ≤
        (a + d + 2) * (Nat.log 2 (n + 2) + 1) - 1 := by
      have hmul : (a + d + 2) * (Nat.log 2 (n + 2) + 1) =
          (a + d) * (Nat.log 2 (n + 2) + 1) + 2 * (Nat.log 2 (n + 2) + 1) := by ring
      omega
    exact lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by omega) hexp)
  have hlg : Nat.log 2 (a * (n + 1) ^ d + 2) <
      (a + d + 2) * (Nat.log 2 (n + 2) + 1) - 1 :=
    Nat.log_lt_of_lt_pow (by omega) hlt
  omega

theorem natLog2_add_one_le_real (n : ℕ) :
    ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) ≤ 2 * (Real.log ((n : ℝ) + 2) + 1) := by
  have h2pow : (2 : ℝ) ^ (Nat.log 2 (n + 2) : ℝ) ≤ (n : ℝ) + 2 := by
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0)
  have hlg := Real.log_le_log (by positivity) h2pow
  rw [Real.log_rpow (by norm_num)] at hlg
  have hln2 : (1 / 2 : ℝ) < Real.log 2 := by
    have he : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
    have h1 : (1 : ℝ) < Real.log 4 := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) he
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
    linarith
  have hnat_le : (Nat.log 2 (n + 2) : ℝ) ≤ 2 * Real.log ((n : ℝ) + 2) := by nlinarith
  push_cast; linarith

/-- If an NP-hard language lies in `DTIME(2 ^ (C * (log m + 1)^c))`, then `NP enc ⊆ QP enc`. -/
theorem np_subset_QP_of_hard_mem {α : Type} {encA : α ↪ List Bool} {A : Set α}
    (hHard : Cslib.Complexity.NPHard encA A) {C c : ℕ}
    (hA : A ∈ DTIME encA (fun m => 2 ^ (C * (Nat.log 2 (m + 2) + 1) ^ c)))
    {β : Type} (enc : β ↪ List Bool) :
    NP enc ⊆ QP enc := by
  intro L hL
  obtain ⟨f, hf, hred⟩ := hHard enc L hL
  obtain ⟨T_f, S_f, hT_pb, hS_pb, hfo⟩ := hf.exists_computableInO
  obtain ⟨cT, dT, hcT⟩ := hT_pb.exists_le
  obtain ⟨cS, dS, hcS⟩ := hS_pb.exists_le
  obtain ⟨cO, hcO⟩ := hfo.length_le
  let K : ℕ := max cT (cO * (cS + 1)) + 1
  let D : ℕ := max dT dS + 1
  have hTf_le : ∀ x : β, T_f x ≤ K * ((enc x).length + 1) ^ D := fun x =>
    (hcT x).trans (Nat.mul_le_mul ((le_max_left _ _).trans (Nat.le_succ _))
      (Nat.pow_le_pow_right (Nat.succ_pos _) ((le_max_left _ _).trans (Nat.le_succ _))))
  have hlen_le : ∀ x : β, (encA (f x)).length ≤ K * ((enc x).length + 1) ^ D := fun x => by
    have hpow : 1 ≤ ((enc x).length + 1) ^ dS := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h3 : S_f x + 1 ≤ (cS + 1) * ((enc x).length + 1) ^ dS := by
      have := hcS x; rw [add_mul, one_mul]; omega
    have h4 : cO * (S_f x + 1) ≤ (cO * (cS + 1)) * ((enc x).length + 1) ^ dS := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left cO h3
    exact (hcO x).trans (h4.trans (Nat.mul_le_mul ((le_max_right _ _).trans (Nat.le_succ _))
      (Nat.pow_le_pow_right (Nat.succ_pos _) ((le_max_right _ _).trans (Nat.le_succ _)))))
  let E : ℕ := (K + D) + C * (K + D + 2) ^ c + 1
  have hL_pre : f ⁻¹' A = L := by ext x; exact (hred x).symm
  have hL_E : L ∈ DTIME enc (fun n => 2 ^ (E * (Nat.log 2 (n + 2) + 1) ^ (c + 1))) := by
    rw [← hL_pre]
    refine preimage_mem_DTIME hA hfo (C := 2) fun x => ?_
    set n := (enc x).length
    have hlog1 : 1 ≤ Nat.log 2 (n + 2) + 1 := Nat.succ_pos _
    have hterm1 : T_f x ≤ 2 ^ (E * (Nat.log 2 (n + 2) + 1) ^ (c + 1)) := by
      refine (hTf_le x).trans ((poly_le_two_pow_log K D n).trans ?_)
      refine Nat.pow_le_pow_right (by omega) ?_
      have hpow : Nat.log 2 (n + 2) + 1 ≤ (Nat.log 2 (n + 2) + 1) ^ (c + 1) :=
        Nat.le_self_pow (Nat.succ_ne_zero c) _
      exact Nat.mul_le_mul (by dsimp [E]; omega) hpow
    have hterm2 : 2 ^ (C * (Nat.log 2 ((encA (f x)).length + 2) + 1) ^ c) ≤
        2 ^ (E * (Nat.log 2 (n + 2) + 1) ^ (c + 1)) := by
      refine Nat.pow_le_pow_right (by omega) ?_
      have hlg := (Nat.add_le_add_right
        (Nat.log_mono_right (Nat.add_le_add_right (hlen_le x) 2)) 1).trans
        (log_poly_le_mul_log K D n)
      have hpow := Nat.pow_le_pow_left hlg c
      rw [mul_pow] at hpow
      have h1 : C * (Nat.log 2 ((encA (f x)).length + 2) + 1) ^ c ≤
          (C * (K + D + 2) ^ c) * (Nat.log 2 (n + 2) + 1) ^ c := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left C hpow
      have h2 : (Nat.log 2 (n + 2) + 1) ^ c ≤ (Nat.log 2 (n + 2) + 1) ^ (c + 1) :=
        Nat.pow_le_pow_right hlog1 (Nat.le_succ c)
      exact h1.trans (Nat.mul_le_mul (by dsimp [E]; omega) h2)
    omega
  refine Set.mem_iUnion.2 ⟨c + 2, ?_⟩
  refine DTIME_mono_of_eventually_le (t₁ := fun n => 2 ^ (E * (Nat.log 2 (n + 2) + 1) ^ (c + 1))) ?_
    hL_E
  rw [eventually_atTop]
  refine ⟨2 ^ E, fun n hn => ?_⟩
  refine Nat.pow_le_pow_right (by omega) ?_
  have hE_le : E ≤ Nat.log 2 (n + 2) + 1 := by
    have h1 : E ≤ Nat.log 2 (2 ^ E) := by rw [Nat.log_pow (by omega : 1 < 2)]
    have h2 : Nat.log 2 (2 ^ E) ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
    omega
  calc E * (Nat.log 2 (n + 2) + 1) ^ (c + 1)
      ≤ (Nat.log 2 (n + 2) + 1) * (Nat.log 2 (n + 2) + 1) ^ (c + 1) :=
        Nat.mul_le_mul_right _ hE_le
    _ = (Nat.log 2 (n + 2) + 1) ^ (c + 2) := by rw [← pow_succ']

/-- Shared quasipolynomial `DTIME` membership helper from a `2 ^ O(ν)` padded reduction to
`gapMinRank K γ ∈ PromiseP`. -/
theorem mem_DTIME_qp_of_pad_reduction
    {α : Type} {encA : α ↪ List Bool} {A : Set α}
    {K : Type} [Field K] [Fintype K] {γ : ℕ → ℝ}
    (hP : gapMinRank K γ ∈ PromiseP (encMatrixSubspaceInstance (encFinField K)))
    {g : α → MatrixSubspaceInstance K} {ν : α → ℕ} {C D : ℕ}
    (hg : ComputableInO g encA (encMatrixSubspaceInstance (encFinField K))
      (fun a => C * 2 ^ (D * ν a) * ((encA a).length + 1) ^ D)
      (fun a => C * 2 ^ (D * ν a) * ((encA a).length + 1) ^ D))
    (hyes : ∀ a ∈ A, g a ∈ (gapMinRank K γ).yes)
    (hno : ∀ a ∉ A, g a ∈ (gapMinRank K γ).no)
    {C_exp a : ℕ}
    (hν_bd : ∀ x : α, ν x ≤ C_exp * (Nat.log 2 ((encA x).length + 2) + 1) ^ (a + 1)) :
    ∃ E_tot : ℕ, A ∈ DTIME encA (fun m => 2 ^ (E_tot * (Nat.log 2 (m + 2) + 1) ^ (a + 1))) := by
  let encI := encMatrixSubspaceInstance (encFinField K)
  obtain ⟨dec, hdec, hsol⟩ := mem_PromiseP_iff.1 hP
  let B : Set (MatrixSubspaceInstance K) := {I | dec I = true}
  have hB_P : B ∈ P encI :=
    ofSet_mem_PromiseP.1 (mem_PromiseP_iff.2 ⟨dec, hdec, fun _ h => h,
      fun _ h => Bool.eq_false_iff.2 h⟩)
  obtain ⟨e, hB_DTIME⟩ := mem_P_iff_exists_mem_DTIME.1 hB_P
  obtain ⟨c_out, hc_out⟩ := hg.length_le
  let E_tot : ℕ := (e + 1) * (D * C_exp + (C + c_out + D + 2)) + 1
  refine ⟨E_tot, ?_⟩
  have hpre : g ⁻¹' B = A := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, B]
    constructor
    · intro hT; by_contra hno'; have hF := hsol.2 (g x) (hno x hno')
      rw [hT] at hF; exact Bool.noConfusion hF
    · intro hx; exact hsol.1 (g x) (hyes x hx)
  rw [← hpre]
  refine preimage_mem_DTIME hB_DTIME hg (C := 2) fun x => ?_
  set m := (encA x).length
  set L := Nat.log 2 (m + 2) + 1
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hLpow : L ≤ L ^ (a + 1) := Nat.le_self_pow (Nat.succ_ne_zero a) L
  have hT_bd : C * 2 ^ (D * ν x) * (m + 1) ^ D ≤
      2 ^ ((D * C_exp + C + D) * L ^ (a + 1)) := by
    have h1 := poly_le_two_pow_log C D m
    have h2 : C * 2 ^ (D * ν x) * (m + 1) ^ D = 2 ^ (D * ν x) * (C * (m + 1) ^ D) := by ring
    rw [h2]
    calc 2 ^ (D * ν x) * (C * (m + 1) ^ D)
        ≤ 2 ^ (D * (C_exp * L ^ (a + 1))) * 2 ^ ((C + D) * L) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left D (hν_bd x))) h1
      _ ≤ 2 ^ ((D * C_exp) * L ^ (a + 1)) * 2 ^ ((C + D) * L ^ (a + 1)) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hLpow))
      _ = 2 ^ ((D * C_exp + C + D) * L ^ (a + 1)) := by rw [← pow_add, ← add_mul]; congr 2; ring
  have hS_bd : c_out * (C * 2 ^ (D * ν x) * (m + 1) ^ D + 1) ≤
      2 ^ ((D * C_exp + C + c_out + D + 2) * L ^ (a + 1)) := by
    have hc : c_out ≤ 2 ^ c_out := Nat.lt_two_pow_self.le
    have hplus : C * 2 ^ (D * ν x) * (m + 1) ^ D + 1 ≤
        2 * 2 ^ ((D * C_exp + C + D) * L ^ (a + 1)) := by
      have hpos : 1 ≤ 2 ^ ((D * C_exp + C + D) * L ^ (a + 1)) := Nat.one_le_two_pow
      omega
    calc c_out * (C * 2 ^ (D * ν x) * (m + 1) ^ D + 1)
        ≤ 2 ^ c_out * (2 * 2 ^ ((D * C_exp + C + D) * L ^ (a + 1))) :=
          Nat.mul_le_mul hc hplus
      _ = 2 ^ (c_out + 1 + (D * C_exp + C + D) * L ^ (a + 1)) := by
          rw [← mul_assoc, ← pow_succ, ← pow_add]
      _ ≤ 2 ^ ((D * C_exp + C + c_out + D + 2) * L ^ (a + 1)) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          have hLpow1 : 1 ≤ L ^ (a + 1) := Nat.one_le_pow _ _ hL1
          nlinarith
  have h1 : C * 2 ^ (D * ν x) * (m + 1) ^ D ≤ 2 ^ (E_tot * L ^ (a + 1)) :=
    hT_bd.trans (Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_right _ (by
        dsimp [E_tot]
        have hle1 : 1 * (D * C_exp + (C + c_out + D + 2)) ≤
            (e + 1) * (D * C_exp + (C + c_out + D + 2)) :=
          Nat.mul_le_mul_right _ (Nat.succ_pos _)
        omega)))
  have h2 : (encI (g x)).length ^ e ≤ 2 ^ (E_tot * L ^ (a + 1)) := by
    refine (Nat.pow_le_pow_left ((hc_out x).trans hS_bd) e).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right (by omega) ?_
    have : (D * C_exp + C + c_out + D + 2) * L ^ (a + 1) * e =
        (e * (D * C_exp + C + c_out + D + 2)) * L ^ (a + 1) := by ring
    rw [this]
    exact Nat.mul_le_mul_right _ (by dsimp [E_tot]; nlinarith)
  omega

/-- Asymptotic dominance: for `0 ≤ α < β` and any real constants `A, B`, eventually
`A * (n + 2)^α * (log (n + 2) + 1) + B ≤ n^β`. -/
theorem eventually_subexp_dom {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (A B : ℝ) :
    ∀ᶠ n : ℕ in atTop, A * ((n : ℝ) + 2) ^ α * (Real.log ((n : ℝ) + 2) + 1) + B ≤ (n : ℝ) ^ β := by
  have hβ0 : 0 < β := lt_of_le_of_lt hα0 hαβ
  have hgap : 0 < (β - α) / 2 := by linarith
  have hlog : (Real.log =o[atTop] fun x : ℝ => x ^ ((β - α) / 2)) :=
    isLittleO_log_rpow_atTop hgap
  have hlog1 : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ ((β - α) / 2) := by
    filter_upwards [hlog.bound (show (0 : ℝ) < 1 by norm_num), eventually_ge_atTop (1 : ℝ)]
      with x hx h1
    have hpos : 0 ≤ x ^ ((β - α) / 2) := Real.rpow_nonneg (by linarith) _
    have hlognn : 0 ≤ Real.log x := Real.log_nonneg h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlognn, abs_of_nonneg hpos, one_mul] at hx
    exact hx
  have hpow_unbdd : ∀ C : ℝ, ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ ((β - α) / 2) := fun C =>
    ((tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)
  have hpow_β : ∀ C : ℝ, ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ β := fun C =>
    ((tendsto_rpow_atTop hβ0).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)
  have hlog_nat : ∀ᶠ n : ℕ in atTop, Real.log ((n : ℝ) + 2) ≤ ((n : ℝ) + 2) ^ ((β - α) / 2) :=
    (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop).eventually hlog1
  let K : ℝ := (|A| + 1) * 2 * (2 : ℝ) ^ ((α + β) / 2)
  filter_upwards [hlog_nat, hpow_unbdd (2 * K), hpow_β (2 * (|B| + 1)), eventually_ge_atTop 2]
    with n hln hK hB hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hadd2 : (n : ℝ) + 2 ≤ 2 * (n : ℝ) := by linarith
  have h1_le : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ ((β - α) / 2) :=
    Real.one_le_rpow (by linarith) hgap.le
  have hlog_bd : Real.log ((n : ℝ) + 2) + 1 ≤ 2 * ((n : ℝ) + 2) ^ ((β - α) / 2) := by linarith
  have hmid_exp : α + (β - α) / 2 = (α + β) / 2 := by ring
  have hterm1 : A * ((n : ℝ) + 2) ^ α * (Real.log ((n : ℝ) + 2) + 1) ≤ (1 / 2) * (n : ℝ) ^ β := by
    have hA_le : A ≤ |A| + 1 := (le_abs_self A).trans (by linarith)
    have hrpow_nn : 0 ≤ ((n : ℝ) + 2) ^ α := Real.rpow_nonneg (by linarith) _
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) + 1 := by
      have : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
      linarith
    calc A * ((n : ℝ) + 2) ^ α * (Real.log ((n : ℝ) + 2) + 1)
        ≤ (|A| + 1) * ((n : ℝ) + 2) ^ α * (2 * ((n : ℝ) + 2) ^ ((β - α) / 2)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hA_le hrpow_nn) hlog_bd hlog_nn
            (mul_nonneg (by positivity) hrpow_nn)
      _ = (|A| + 1) * 2 * (((n : ℝ) + 2) ^ α * ((n : ℝ) + 2) ^ ((β - α) / 2)) := by ring
      _ = (|A| + 1) * 2 * ((n : ℝ) + 2) ^ ((α + β) / 2) := by
          rw [← Real.rpow_add (by linarith : (0 : ℝ) < (n : ℝ) + 2), hmid_exp]
      _ ≤ (|A| + 1) * 2 * (2 * (n : ℝ)) ^ ((α + β) / 2) := by
          refine mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by linarith) hadd2 (by linarith)) (by positivity)
      _ = K * (n : ℝ) ^ ((α + β) / 2) := by
          rw [Real.mul_rpow (by norm_num) hn_pos.le]; dsimp [K]; ring
      _ ≤ ((1 / 2) * (n : ℝ) ^ ((β - α) / 2)) * (n : ℝ) ^ ((α + β) / 2) := by
          refine mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hn_pos.le _)
      _ = (1 / 2) * (n : ℝ) ^ β := by
          rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring
  have hterm2 : B ≤ (1 / 2) * (n : ℝ) ^ β := by
    have : B ≤ |B| + 1 := (le_abs_self B).trans (by linarith)
    linarith
  linarith

/-- Shared subexponential `DTIME` membership helper from a `2 ^ O(ν)` padded reduction to
`gapMinRank K γ ∈ PromiseP`. -/
theorem mem_DTIME_subexp_of_pad_reduction
    {α : Type} {encA : α ↪ List Bool} {A : Set α}
    {K : Type} [Field K] [Fintype K] {γ : ℕ → ℝ}
    (hP : gapMinRank K γ ∈ PromiseP (encMatrixSubspaceInstance (encFinField K)))
    {g : α → MatrixSubspaceInstance K} {ν : α → ℕ} {C D : ℕ}
    (hg : ComputableInO g encA (encMatrixSubspaceInstance (encFinField K))
      (fun a => C * 2 ^ (D * ν a) * ((encA a).length + 1) ^ D)
      (fun a => C * 2 ^ (D * ν a) * ((encA a).length + 1) ^ D))
    (hyes : ∀ a ∈ A, g a ∈ (gapMinRank K γ).yes)
    (hno : ∀ a ∉ A, g a ∈ (gapMinRank K γ).no)
    {q : ℕ} (hq : 1 ≤ q) {δ₀ : ℝ} (hq_lt : (1 : ℝ) / (q : ℝ) < δ₀) {C_ν : ℝ}
    (hν_bd : ∀ a : α, (ν a : ℝ) ≤
      C_ν * (((encA a).length : ℝ) + 2) ^ ((1 : ℝ) / (q : ℝ)) *
        (Real.log (((encA a).length : ℝ) + 2) + 1)) :
    A ∈ DTIME encA (fun m => 2 ^ Nat.ceil ((m : ℝ) ^ δ₀)) := by
  let encI := encMatrixSubspaceInstance (encFinField K)
  obtain ⟨dec, hdec, hsol⟩ := mem_PromiseP_iff.1 hP
  let B : Set (MatrixSubspaceInstance K) := {I | dec I = true}
  have hB_P : B ∈ P encI :=
    ofSet_mem_PromiseP.1 (mem_PromiseP_iff.2 ⟨dec, hdec, fun _ h => h,
      fun _ h => Bool.eq_false_iff.2 h⟩)
  obtain ⟨e, hB_DTIME⟩ := mem_P_iff_exists_mem_DTIME.1 hB_P
  obtain ⟨c_out, hc_out⟩ := hg.length_le
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let C_A : ℝ := ((e + 1 : ℕ) : ℝ) * ((D : ℝ) * C_ν + 2 * ((C + D : ℕ) : ℝ) + (c_out : ℝ) + 1)
  let t₁ : ℕ → ℕ := fun m =>
    2 ^ Nat.ceil (C_A * ((m : ℝ) + 2) ^ ((1 : ℝ) / (q : ℝ)) * (Real.log ((m : ℝ) + 2) + 1))
  have hpre : g ⁻¹' B = A := by
    ext a
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, B]
    constructor
    · intro hT; by_contra hno'; have hF := hsol.2 (g a) (hno a hno')
      rw [hT] at hF; exact Bool.noConfusion hF
    · intro ha; exact hsol.1 (g a) (hyes a ha)
  have hA_t1 : A ∈ DTIME encA t₁ := by
    rw [← hpre]
    refine preimage_mem_DTIME hB_DTIME hg (C := 2) fun a => ?_
    set m := (encA a).length
    let E_a : ℕ := c_out + 1 + D * ν a + (C + D) * (Nat.log 2 (m + 2) + 1)
    have hT_le : C * 2 ^ (D * ν a) * (m + 1) ^ D ≤
        2 ^ (D * ν a + (C + D) * (Nat.log 2 (m + 2) + 1)) := by
      have h1 := poly_le_two_pow_log C D m
      have h2 : C * 2 ^ (D * ν a) * (m + 1) ^ D = 2 ^ (D * ν a) * (C * (m + 1) ^ D) := by ring
      rw [h2, pow_add]
      exact Nat.mul_le_mul_left _ h1
    have hS_le : (encI (g a)).length ≤ 2 ^ E_a := by
      have hc : c_out ≤ 2 ^ c_out := Nat.lt_two_pow_self.le
      have hplus : C * 2 ^ (D * ν a) * (m + 1) ^ D + 1 ≤
          2 * 2 ^ (D * ν a + (C + D) * (Nat.log 2 (m + 2) + 1)) := by
        have hpos : 1 ≤ 2 ^ (D * ν a + (C + D) * (Nat.log 2 (m + 2) + 1)) := Nat.one_le_two_pow
        omega
      refine (hc_out a).trans ((Nat.mul_le_mul hc hplus).trans ?_)
      have heq : 2 ^ c_out * (2 * 2 ^ (D * ν a + (C + D) * (Nat.log 2 (m + 2) + 1))) = 2 ^ E_a := by
        rw [← mul_assoc, ← pow_succ, ← pow_add]; dsimp [E_a]; congr 1; omega
      exact heq.le
    have hlog_ge1 : (1 : ℝ) ≤ Real.log ((m : ℝ) + 2) + 1 := by
      have : 0 ≤ Real.log ((m : ℝ) + 2) := Real.log_nonneg (by linarith); linarith
    have hrpow_ge1 : (1 : ℝ) ≤ ((m : ℝ) + 2) ^ ((1 : ℝ) / (q : ℝ)) :=
      Real.one_le_rpow (by linarith) (div_pos zero_lt_one hq_pos).le
    have hEa_r : (((e + 1) * E_a : ℕ) : ℝ) ≤
        C_A * ((m : ℝ) + 2) ^ ((1 : ℝ) / (q : ℝ)) * (Real.log ((m : ℝ) + 2) + 1) := by
      have h1 : (E_a : ℝ) ≤
          ((D : ℝ) * C_ν + 2 * ((C + D : ℕ) : ℝ) + (c_out : ℝ) + 1) *
            ((m : ℝ) + 2) ^ ((1 : ℝ) / (q : ℝ)) * (Real.log ((m : ℝ) + 2) + 1) := by
        have hνr := hν_bd a
        have hlg := natLog2_add_one_le_real m
        have hprod1 : (1 : ℝ) ≤ ((m : ℝ) + 2) ^ ((1 : ℝ) / (q : ℝ)) *
            (Real.log ((m : ℝ) + 2) + 1) := by nlinarith
        have hmul_c : (c_out : ℝ) + 1 ≤
            ((c_out : ℝ) + 1) * (((m : ℝ) + 2) ^ ((1 : ℝ) / (q : ℝ)) *
              (Real.log ((m : ℝ) + 2) + 1)) :=
          le_mul_of_one_le_right (by positivity) hprod1
        have hmul_cd : ((C + D : ℕ) : ℝ) * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ≤
            (2 * ((C + D : ℕ) : ℝ)) * (((m : ℝ) + 2) ^ ((1 : ℝ) / (q : ℝ)) *
              (Real.log ((m : ℝ) + 2) + 1)) := by
          have ha1 : ((C + D : ℕ) : ℝ) * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ≤
              (2 * ((C + D : ℕ) : ℝ)) * (Real.log ((m : ℝ) + 2) + 1) := by
            have := mul_le_mul_of_nonneg_left hlg (Nat.cast_nonneg (C + D))
            linarith
          have ha2 : (Real.log ((m : ℝ) + 2) + 1) ≤
              ((m : ℝ) + 2) ^ ((1 : ℝ) / (q : ℝ)) * (Real.log ((m : ℝ) + 2) + 1) :=
            le_mul_of_one_le_left (by linarith) hrpow_ge1
          have := mul_le_mul_of_nonneg_left ha2 (show (0 : ℝ) ≤ 2 * ((C + D : ℕ) : ℝ) by positivity)
          linarith
        have hmul_d : (D : ℝ) * (ν a : ℝ) ≤
            (D : ℝ) * C_ν * (((m : ℝ) + 2) ^ ((1 : ℝ) / (q : ℝ)) *
              (Real.log ((m : ℝ) + 2) + 1)) := by
          have := mul_le_mul_of_nonneg_left hνr (Nat.cast_nonneg D)
          linarith
        dsimp [E_a]
        push_cast at hmul_cd ⊢
        linarith
      have hmul_e := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (e + 1))
      dsimp [C_A]
      push_cast at hmul_e ⊢
      linarith
    have hEa_ceil : (e + 1) * E_a ≤
        Nat.ceil (C_A * ((m : ℝ) + 2) ^ ((1 : ℝ) / (q : ℝ)) * (Real.log ((m : ℝ) + 2) + 1)) :=
      Nat.cast_le.1 (hEa_r.trans (Nat.le_ceil _))
    have hterm1 : C * 2 ^ (D * ν a) * (m + 1) ^ D ≤ t₁ m := by
      refine hT_le.trans (Nat.pow_le_pow_right (by omega) ?_)
      have h1 : D * ν a + (C + D) * (Nat.log 2 (m + 2) + 1) ≤ E_a := by dsimp [E_a]; omega
      exact h1.trans ((Nat.le_mul_of_pos_left E_a (Nat.succ_pos e)).trans hEa_ceil)
    have hterm2 : (encI (g a)).length ^ e ≤ t₁ m := by
      refine (Nat.pow_le_pow_left hS_le e).trans ?_
      rw [← pow_mul, mul_comm E_a e]
      exact Nat.pow_le_pow_right (by omega)
        ((Nat.mul_le_mul_right E_a (Nat.le_succ e)).trans hEa_ceil)
    omega
  refine DTIME_mono_of_eventually_le ?_ hA_t1
  have hdom := eventually_subexp_dom (α := (1 : ℝ) / (q : ℝ)) (β := δ₀)
    (div_pos zero_lt_one hq_pos).le hq_lt C_A 0
  filter_upwards [hdom] with m hm
  have hm' : C_A * ((m : ℝ) + 2) ^ ((1 : ℝ) / (q : ℝ)) * (Real.log ((m : ℝ) + 2) + 1) ≤
      (m : ℝ) ^ δ₀ := by linarith
  exact Nat.pow_le_pow_right (by omega) (Nat.ceil_mono hm')

/-- If `NP enc ⊈ SUBEXP enc` and `A` is NP-hard, then there exists a fixed `δ₀ > 0` such that
`A ∉ DTIME encA (fun m => 2 ^ Nat.ceil ((m : ℝ) ^ δ₀))`. -/
theorem exists_notMem_DTIME_subexp_of_np_not_subset_SUBEXP
    {α β : Type} {encA : α ↪ List Bool} {A : Set α} {enc : β ↪ List Bool}
    (hHard : Cslib.Complexity.NPHard encA A) (hnot : ¬ (NP enc ⊆ SUBEXP enc)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ A ∉ DTIME encA (fun m => 2 ^ Nat.ceil ((m : ℝ) ^ δ₀)) := by
  have hex : ∃ L ∈ NP enc, L ∉ SUBEXP enc := by
    by_contra hall; push Not at hall; exact hnot hall
  obtain ⟨L, hL, hLnot⟩ := hex
  have hexδ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ L ∉ DTIME enc (fun n => 2 ^ Nat.ceil ((n : ℝ) ^ δ₁)) := by
    by_contra hall
    push Not at hall
    apply hLnot
    simp only [SUBEXP, Set.mem_iInter]
    exact hall
  obtain ⟨δ₁, hδ₁, hLnotδ⟩ := hexδ
  obtain ⟨f, hf, hred⟩ := hHard enc L hL
  obtain ⟨T_f, S_f, hT_pb, hS_pb, hfo⟩ := hf.exists_computableInO
  obtain ⟨cT, dT, hcT⟩ := hT_pb.exists_le
  obtain ⟨cS, dS, hcS⟩ := hS_pb.exists_le
  obtain ⟨cO, hcO⟩ := hfo.length_le
  let K : ℕ := max cT (cO * (cS + 1)) + 1
  let D : ℕ := max dT dS + 1
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.succ_pos (max dT dS)
  let δ₀ : ℝ := δ₁ / (2 * (D : ℝ))
  have hδ₀ : 0 < δ₀ := div_pos hδ₁ (by positivity)
  refine ⟨δ₀, hδ₀, fun hA => hLnotδ ?_⟩
  have hTf_le : ∀ x : β, T_f x ≤ K * ((enc x).length + 1) ^ D := fun x =>
    (hcT x).trans (Nat.mul_le_mul ((le_max_left _ _).trans (Nat.le_succ _))
      (Nat.pow_le_pow_right (Nat.succ_pos _) ((le_max_left _ _).trans (Nat.le_succ _))))
  have hlen_le : ∀ x : β, (encA (f x)).length ≤ K * ((enc x).length + 1) ^ D := fun x => by
    have hpow : 1 ≤ ((enc x).length + 1) ^ dS := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h3 : S_f x + 1 ≤ (cS + 1) * ((enc x).length + 1) ^ dS := by
      have := hcS x; rw [add_mul, one_mul]; omega
    have h4 : cO * (S_f x + 1) ≤ (cO * (cS + 1)) * ((enc x).length + 1) ^ dS := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left cO h3
    exact (hcO x).trans (h4.trans (Nat.mul_le_mul ((le_max_right _ _).trans (Nat.le_succ _))
      (Nat.pow_le_pow_right (Nat.succ_pos _) ((le_max_right _ _).trans (Nat.le_succ _)))))
  let t₁ : ℕ → ℕ := fun n =>
    K * (n + 1) ^ D + 2 ^ Nat.ceil ((K : ℝ) ^ δ₀ * ((n : ℝ) + 2) ^ (δ₁ / 2))
  have hL_pre : f ⁻¹' A = L := by ext x; exact (hred x).symm
  have hL_t1 : L ∈ DTIME enc t₁ := by
    rw [← hL_pre]
    refine preimage_mem_DTIME hA hfo (C := 1) fun x => ?_
    rw [one_mul]
    have h1 := hTf_le x
    have h2 : ((encA (f x)).length : ℝ) ^ δ₀ ≤
        (K : ℝ) ^ δ₀ * (((enc x).length : ℝ) + 2) ^ (δ₁ / 2) := by
      have hm : ((encA (f x)).length : ℝ) ≤ (K : ℝ) * (((enc x).length : ℝ) + 2) ^ D := by
        have hnat := (hlen_le x).trans (Nat.mul_le_mul_left K
          (Nat.pow_le_pow_left (Nat.le_succ _) D))
        exact_mod_cast hnat
      calc ((encA (f x)).length : ℝ) ^ δ₀
          ≤ ((K : ℝ) * (((enc x).length : ℝ) + 2) ^ D) ^ δ₀ :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hm hδ₀.le
        _ = (K : ℝ) ^ δ₀ * ((((enc x).length : ℝ) + 2) ^ (D : ℝ)) ^ δ₀ := by
            rw [Real.mul_rpow (Nat.cast_nonneg K) (by positivity), Real.rpow_natCast]
        _ = (K : ℝ) ^ δ₀ * (((enc x).length : ℝ) + 2) ^ ((D : ℝ) * δ₀) := by
            rw [← Real.rpow_mul (by positivity)]
        _ = (K : ℝ) ^ δ₀ * (((enc x).length : ℝ) + 2) ^ (δ₁ / 2) := by
            congr 2; dsimp [δ₀]; field_simp
    have h3 : 2 ^ Nat.ceil (((encA (f x)).length : ℝ) ^ δ₀) ≤
        2 ^ Nat.ceil ((K : ℝ) ^ δ₀ * (((enc x).length : ℝ) + 2) ^ (δ₁ / 2)) :=
      Nat.pow_le_pow_right (by omega) (Nat.ceil_mono h2)
    dsimp [t₁]; omega
  have hdom1 := eventually_subexp_dom (α := δ₁ / 2) (β := δ₁) (by linarith) (by linarith)
    ((K : ℝ) ^ δ₀) 0
  have hdom2 := eventually_subexp_dom (α := 0) (β := δ₁) le_rfl hδ₁
    (2 * ((K + D : ℕ) : ℝ)) 0
  have hL_ev : L ∈ DTIME enc (fun n => 2 * 2 ^ Nat.ceil ((n : ℝ) ^ δ₁)) := by
    refine DTIME_mono_of_eventually_le ?_ hL_t1
    filter_upwards [hdom1, hdom2, eventually_ge_atTop 2] with n h1 h2 hn2
    dsimp only [t₁]
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hexp1 : (K : ℝ) ^ δ₀ * ((n : ℝ) + 2) ^ (δ₁ / 2) ≤ (n : ℝ) ^ δ₁ := by
      have hge1 : (1 : ℝ) ≤ Real.log ((n : ℝ) + 2) + 1 := by linarith
      have hnn : 0 ≤ (K : ℝ) ^ δ₀ * ((n : ℝ) + 2) ^ (δ₁ / 2) := by positivity
      calc (K : ℝ) ^ δ₀ * ((n : ℝ) + 2) ^ (δ₁ / 2)
          ≤ (K : ℝ) ^ δ₀ * ((n : ℝ) + 2) ^ (δ₁ / 2) * (Real.log ((n : ℝ) + 2) + 1) :=
            le_mul_of_one_le_right hnn hge1
        _ ≤ (n : ℝ) ^ δ₁ := by linarith
    have hterm2 : 2 ^ Nat.ceil ((K : ℝ) ^ δ₀ * ((n : ℝ) + 2) ^ (δ₁ / 2)) ≤
        2 ^ Nat.ceil ((n : ℝ) ^ δ₁) :=
      Nat.pow_le_pow_right (by omega) (Nat.ceil_mono hexp1)
    have hexp2 : (K + D) * (Nat.log 2 (n + 2) + 1) ≤ Nat.ceil ((n : ℝ) ^ δ₁) := by
      have hbound_r : (((K + D) * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ δ₁ := by
        have h2' : 2 * ((K + D : ℕ) : ℝ) * (Real.log ((n : ℝ) + 2) + 1) ≤ (n : ℝ) ^ δ₁ := by
          simpa using h2
        have hlg := natLog2_add_one_le_real n
        have hmul := mul_le_mul_of_nonneg_left hlg (Nat.cast_nonneg (K + D))
        push_cast at h2' hmul ⊢
        linarith
      exact Nat.cast_le.1 (hbound_r.trans (Nat.le_ceil _))
    have hterm1 : K * (n + 1) ^ D ≤ 2 ^ Nat.ceil ((n : ℝ) ^ δ₁) :=
      (poly_le_two_pow_log K D n).trans (Nat.pow_le_pow_right (by omega) hexp2)
    omega
  exact DTIME_mono_of_le_mul_add (C := 2) (fun n => by omega) hL_ev

/-! ### 3. Elementary real-analysis helpers and integer `q`-th root schedule -/

/-- `Real.exp 1 < Real.log 32` (since `e < 3` and `e^3 < 27 < 32`). -/
theorem exp_one_lt_log_32 : Real.exp 1 < Real.log 32 := by
  have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have he3 : Real.exp 3 < 32 := by
    have h1 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have h2 : (Real.exp 1) ^ 3 < 3 ^ 3 :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    linarith [show (3 : ℝ) ^ 3 = 27 by norm_num]
  have h3 : (3 : ℝ) < Real.log 32 := by
    rw [← Real.log_exp 3]
    exact Real.log_lt_log (Real.exp_pos 3) he3
  linarith

/-- `x ↦ x / Real.log x` is monotone increasing on `[Real.exp 1, ∞)`. -/
theorem div_log_mono {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    x / Real.log x ≤ y / Real.log y := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hlogx : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hlogy : 1 ≤ Real.log y := hlogx.trans (Real.log_le_log hx0 hxy)
  have ht : 1 ≤ y / x := (one_le_div hx0).2 hxy
  have hlogt : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  have hmul : Real.log y ≤ (y / x) * Real.log x := by
    have hsub : Real.log (y / x) = Real.log y - Real.log x := Real.log_div hy0.ne' hx0.ne'
    have hstep : y / x - 1 ≤ (y / x - 1) * Real.log x := le_mul_of_one_le_right (by linarith) hlogx
    linarith
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hmul' := mul_le_mul_of_nonneg_left hmul hx0.le
  rwa [← mul_assoc, mul_div_cancel₀ _ hx0.ne'] at hmul'

/-- For any `c > 0`, there exists `N_min ≥ 32` such that
`1 ≤ c * Real.log N / Real.log (Real.log N)` for every `N ≥ N_min`. -/
theorem exists_Nmin_div_log_ge_one {c : ℝ} (hc : 0 < c) :
    ∃ N_min : ℕ, 32 ≤ N_min ∧
      ∀ N : ℕ, N_min ≤ N → 1 ≤ c * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
  let M₀ : ℕ := Nat.ceil (2 / c) + 2
  refine ⟨max 32 (3 ^ (M₀ ^ 2)), le_max_left 32 _, fun N hN => ?_⟩
  have hN32 : (32 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_left 32 _).trans hN
  have hN3 : ((3 ^ (M₀ ^ 2) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_right 32 _).trans hN
  have hlogN_e : Real.exp 1 < Real.log (N : ℝ) :=
    exp_one_lt_log_32.trans_le (Real.log_le_log (by norm_num) hN32)
  have hlog3 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
  have hlogN_ge : ((M₀ : ℝ) ^ 2) ≤ Real.log (N : ℝ) := by
    have h1 : Real.log ((3 : ℝ) ^ (M₀ ^ 2)) ≤ Real.log (N : ℝ) := by
      refine Real.log_le_log (by positivity) ?_
      simpa using hN3
    rw [Real.log_pow] at h1
    push_cast at h1
    nlinarith
  have hu_pos : 0 < Real.log (N : ℝ) := lt_trans (Real.exp_pos 1) hlogN_e
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by
    rw [← Real.log_one]; exact Real.log_lt_log zero_lt_one (lt_trans (by
      have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num); linarith) hlogN_e)
  have hsqrt_le : Real.log (Real.log (N : ℝ)) ≤ 2 * Real.sqrt (Real.log (N : ℝ)) := by
    have hsq : Real.log (N : ℝ) = (Real.sqrt (Real.log (N : ℝ))) ^ 2 :=
      (Real.sq_sqrt hu_pos.le).symm
    conv_lhs => rw [hsq]
    rw [Real.log_pow]
    have h1 : Real.log (Real.sqrt (Real.log (N : ℝ))) ≤ Real.sqrt (Real.log (N : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hu_pos)
    push_cast; linarith
  have hM0_le_sqrt : (M₀ : ℝ) ≤ Real.sqrt (Real.log (N : ℝ)) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg M₀)]
    exact Real.sqrt_le_sqrt hlogN_ge
  have hcM0 : 2 ≤ c * (M₀ : ℝ) := by
    have h1 : 2 / c ≤ (M₀ : ℝ) := (Nat.le_ceil (2 / c)).trans (by dsimp [M₀]; push_cast; linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at h2
  rw [one_le_div hll_pos]
  have hsqrt_nn : 0 ≤ Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_nonneg _
  have hsqrt_sq : Real.sqrt (Real.log (N : ℝ)) * Real.sqrt (Real.log (N : ℝ)) = Real.log (N : ℝ) :=
    Real.mul_self_sqrt hu_pos.le
  have hstep1 : 2 * Real.sqrt (Real.log (N : ℝ)) ≤ c * (M₀ : ℝ) * Real.sqrt (Real.log (N : ℝ)) :=
    mul_le_mul_of_nonneg_right hcM0 hsqrt_nn
  have hstep2 : c * (M₀ : ℝ) * Real.sqrt (Real.log (N : ℝ)) ≤
      c * Real.sqrt (Real.log (N : ℝ)) * Real.sqrt (Real.log (N : ℝ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM0_le_sqrt hc.le) hsqrt_nn
  have hstep3 : c * Real.sqrt (Real.log (N : ℝ)) * Real.sqrt (Real.log (N : ℝ)) =
      c * Real.log (N : ℝ) := by rw [mul_assoc, hsqrt_sq]
  linarith

/-- Upper integer `q`-th root: `rootQ q m = ⌊m^(1/q)⌋ + 1`. -/
@[expose] def rootQ (q m : ℕ) : ℕ :=
  Nat.findGreatest (fun t => t ^ q ≤ m) m + 1

theorem rpow_inv_lt_rootQ {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    (m : ℝ) ^ ((1 : ℝ) / (q : ℝ)) < (rootQ q m : ℝ) := by
  have hgt : m < (rootQ q m) ^ q := by
    by_contra hle
    push Not at hle
    have hbound : rootQ q m ≤ m := (Nat.le_self_pow (by omega) _).trans hle
    have hfg : rootQ q m ≤ Nat.findGreatest (fun t => t ^ q ≤ m) m :=
      Nat.le_findGreatest hbound hle
    dsimp [rootQ] at hfg; omega
  have hgt_r : (m : ℝ) < ((rootQ q m : ℝ) ^ (q : ℝ)) := by
    rw [Real.rpow_natCast]; exact_mod_cast hgt
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  calc (m : ℝ) ^ ((1 : ℝ) / (q : ℝ))
      < ((rootQ q m : ℝ) ^ (q : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) :=
        Real.rpow_lt_rpow (Nat.cast_nonneg m) hgt_r (div_pos zero_lt_one hqpos)
    _ = (rootQ q m : ℝ) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hqpos.ne', Real.rpow_one]

theorem rootQ_le_rpow_inv_add_one {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    (rootQ q m : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / (q : ℝ)) + 1 := by
  let g := Nat.findGreatest (fun t => t ^ q ≤ m) m
  have hg : g ^ q ≤ m := by
    by_cases h0 : g = 0
    · rw [h0, zero_pow (by omega)]; exact Nat.zero_le m
    · exact Nat.findGreatest_spec (P := fun t => t ^ q ≤ m) (Nat.zero_le m)
        (by rw [zero_pow (by omega)]; exact Nat.zero_le m)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hg_r : (g : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by
    have h1 : ((g : ℝ) ^ (q : ℝ)) ≤ (m : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast hg
    calc (g : ℝ) = ((g : ℝ) ^ (q : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hqpos.ne', Real.rpow_one]
      _ ≤ (m : ℝ) ^ ((1 : ℝ) / (q : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h1 (div_pos zero_lt_one hqpos).le
  change ((g + 1 : ℕ) : ℝ) ≤ _
  push_cast; linarith

theorem computableInPolyTime_rootQ {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (q : ℕ) (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun a => rootQ q (f a)) enc encUnary := by
  have hpred : ComputableInPolyTime
      (fun p : α × ℕ => decide (p.2 ^ q ≤ f p.1)) (encPair enc encUnary) encBool :=
    ComputableInPolyTime.unary_le'
      ((ComputableInPolyTime.unary_pow q).comp (ComputableInPolyTime.snd enc encUnary))
      (hf.comp (ComputableInPolyTime.fst enc encUnary))
  exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.findGreatest hf hpred) (.const 1)

/-! ### 4. Constant-dimension zero-padding `padInstanceTo` -/

/-- Zero-pad a `MatrixSubspaceInstance K` up to at least `N_min` dimensions, preserving `minRank`
and every nonzero matrix's rank. -/
def padInstanceTo (K : Type*) [One K] (N_min : ℕ) (I : MatrixSubspaceInstance K) :
    MatrixSubspaceInstance K :=
  if I.dim < N_min then ⟨N_min, padConstraints K I.dim N_min ++ I.constraints⟩ else I

theorem dim_padInstanceTo (K : Type*) [One K] (N_min : ℕ) (I : MatrixSubspaceInstance K) :
    (padInstanceTo K N_min I).dim = max N_min I.dim := by
  by_cases hlt : I.dim < N_min
  · have hp : padInstanceTo K N_min I = ⟨N_min, padConstraints K I.dim N_min ++ I.constraints⟩ := by
      simp [padInstanceTo, hlt]
    rw [hp]; simp [max_eq_left hlt.le]
  · have hp : padInstanceTo K N_min I = I := by simp [padInstanceTo, hlt]
    rw [hp]; simp [max_eq_right (Nat.not_lt.1 hlt)]

private theorem evalConstraint_pad_eq {K : Type*} [Semiring K] {N₀ N : ℕ} (hle : N₀ ≤ N)
    (c : List (ℕ × ℕ × K)) (A : Matrix (Fin N) (Fin N) K)
    (hzero : ∀ i j : Fin N, (N₀ ≤ i.val ∨ N₀ ≤ j.val) → A i j = 0) :
    MatrixSubspaceInstance.evalConstraint N c A =
      MatrixSubspaceInstance.evalConstraint N₀ c (unpadMatrix hle A) := by
  induction c with
  | nil => simp [MatrixSubspaceInstance.evalConstraint_eq_sum]
  | cons t cs ih =>
    simp only [MatrixSubspaceInstance.evalConstraint_eq_sum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    congr 1
    by_cases h0 : t.1 < N₀ ∧ t.2.1 < N₀
    · have hN : t.1 < N ∧ t.2.1 < N := ⟨lt_of_lt_of_le h0.1 hle, lt_of_lt_of_le h0.2 hle⟩
      rw [dite_eq_left hN, dite_eq_left h0]
      rfl
    · rw [dite_eq_right h0]
      by_cases hN : t.1 < N ∧ t.2.1 < N
      · rw [dite_eq_left hN]
        have hor : N₀ ≤ t.1 ∨ N₀ ≤ t.2.1 := by omega
        rw [hzero ⟨t.1, hN.1⟩ ⟨t.2.1, hN.2⟩ hor, mul_zero]
      · rw [dite_eq_right hN]

theorem padInstanceTo_completeness {K : Type*} [Field K] (N_min : ℕ)
    {I : MatrixSubspaceInstance K} (h1 : minRank I.subspace = 1) :
    minRank (padInstanceTo K N_min I).subspace = 1 := by
  by_cases hlt : I.dim < N_min
  · have hp : padInstanceTo K N_min I = ⟨N_min, padConstraints K I.dim N_min ++ I.constraints⟩ := by
      simp [padInstanceTo, hlt]
    rw [hp]
    obtain ⟨B, hB, _, hBrank⟩ := minRank_eq_one_iff.1 h1
    have hle : I.dim ≤ N_min := hlt.le
    let A := padMatrix hle B
    have hzero : ∀ i j : Fin N_min, (I.dim ≤ i.val ∨ I.dim ≤ j.val) → A i j = 0 := by
      intro i j hij
      dsimp only [A]
      rw [padMatrix_apply]
      rcases hij with hi | hj
      · rw [dite_eq_right (Nat.not_lt.2 hi)]
      · by_cases hi : i.val < I.dim
        · rw [dite_eq_left hi, dite_eq_right (Nat.not_lt.2 hj)]
        · rw [dite_eq_right hi]
    have hA_mem : A ∈ (⟨N_min, padConstraints K I.dim N_min ++ I.constraints⟩ :
        MatrixSubspaceInstance K).subspace := by
      rw [MatrixSubspaceInstance.mem_subspace]
      intro c hc
      rcases List.mem_append.1 hc with hp' | hi
      · exact (evalConstraint_padConstraints_iff A).2 hzero c hp'
      · rw [evalConstraint_pad_eq hle c A hzero, unpadMatrix_padMatrix]
        exact MatrixSubspaceInstance.mem_subspace.1 hB c hi
    have hA_rank : A.rank = 1 := by rw [rank_padMatrix, hBrank]
    have hA0 : A ≠ 0 := fun h0 => by
      rw [h0, Matrix.rank_zero] at hA_rank; exact absurd hA_rank (by decide)
    exact minRank_eq_one_iff.2 ⟨A, hA_mem, hA0, hA_rank⟩
  · have hp : padInstanceTo K N_min I = I := by simp [padInstanceTo, hlt]
    rw [hp]; exact h1

theorem padInstanceTo_soundness {K : Type*} [Field K] (N_min : ℕ) {k : ℕ}
    {I : MatrixSubspaceInstance K} (hs : ∀ B ∈ I.subspace, B ≠ 0 → k < B.rank) :
    ∀ A ∈ (padInstanceTo K N_min I).subspace, A ≠ 0 → k < A.rank := by
  by_cases hlt : I.dim < N_min
  · have hp : padInstanceTo K N_min I = ⟨N_min, padConstraints K I.dim N_min ++ I.constraints⟩ := by
      simp [padInstanceTo, hlt]
    rw [hp]
    intro A hA hA0
    have hle : I.dim ≤ N_min := hlt.le
    have hcons := MatrixSubspaceInstance.mem_subspace.1 hA
    have hzero : ∀ i j : Fin N_min, (I.dim ≤ i.val ∨ I.dim ≤ j.val) → A i j = 0 :=
      (evalConstraint_padConstraints_iff A).1 fun c hc => hcons c (List.mem_append_left _ hc)
    let B := unpadMatrix hle A
    have hB_mem : B ∈ I.subspace := by
      rw [MatrixSubspaceInstance.mem_subspace]
      intro c hc
      rw [← evalConstraint_pad_eq hle c A hzero]
      exact hcons c (List.mem_append_right _ hc)
    have hB0 : B ≠ 0 := fun h0 => hA0 (by
      rw [← padMatrix_unpadMatrix hle hzero]
      change padMatrix hle B = 0
      rw [h0]
      exact (padMatrix_eq_zero_iff hle 0).2 rfl)
    have hBrank : B.rank = A.rank := by
      rw [← rank_padMatrix hle, padMatrix_unpadMatrix hle hzero]
    rw [← hBrank]
    exact hs B hB_mem hB0
  · have hp : padInstanceTo K N_min I = I := by simp [padInstanceTo, hlt]
    rw [hp]; exact hs

theorem computableInPolyTime_padInstanceTo (K : Type) [Field K] [Fintype K] (N_min : ℕ) :
    ComputableInPolyTime (padInstanceTo K N_min)
      (encMatrixSubspaceInstance (encFinField K))
      (encMatrixSubspaceInstance (encFinField K)) := by
  let encK := encFinField K
  let encE := encPair encNat (encPair encNat encK)
  let encC := encList encE
  let encLC := encList encC
  let encI := encMatrixSubspaceInstance encK
  have hbody : ComputableInPolyTime
      (fun I : MatrixSubspaceInstance K => (I.dim, I.constraints)) encI (encPair encNat encLC) :=
    (ComputableInPolyTime.id' (encIn := encI)).of_enc_eq fun _ => rfl
  have hdim : ComputableInPolyTime (fun I : MatrixSubspaceInstance K => I.dim) encI encNat :=
    (ComputableInPolyTime.fst encNat encLC).comp hbody
  have hcons : ComputableInPolyTime
      (fun I : MatrixSubspaceInstance K => I.constraints) encI encLC :=
    (ComputableInPolyTime.snd encNat encLC).comp hbody
  have hcond := ComputableInPolyTime.binary_lt' hdim (ComputableInPolyTime.const N_min)
  have hminU := ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.const N_min) hdim
  have hpad : ComputableInPolyTime
      (fun I : MatrixSubspaceInstance K => padConstraints K (min N_min I.dim) N_min) encI encLC :=
    (computableInPolyTime_padConstraints K).comp (hminU.prod (ComputableInPolyTime.const N_min))
  have hnewC := (ComputableInPolyTime.listAppend encC).comp (hpad.prod hcons)
  have hbranch : ComputableInPolyTime
      (fun I : MatrixSubspaceInstance K =>
        (⟨N_min, padConstraints K (min N_min I.dim) N_min ++ I.constraints⟩ :
          MatrixSubspaceInstance K)) encI encI :=
    ((ComputableInPolyTime.const N_min).prod hnewC).of_enc_eq fun _ => rfl
  exact (hcond.ite' hbranch (ComputableInPolyTime.id' (encIn := encI))).of_enc_eq fun I => by
    dsimp only [padInstanceTo]
    by_cases h : I.dim < N_min
    · have hmin : min N_min I.dim = I.dim := Nat.min_eq_right h.le
      simp [h, hmin, encI, encK]
    · simp [h, encI, encK]

/-! ### 5. Cardinality bound for `subsetsLE` and `char2Degree` threshold helper -/

/-- Cardinality upper bound `|V_{n, d}| ≤ (n + 1) ^ d`. -/
theorem card_subsetsLE_le (n d : ℕ) : (subsetsLE n d).card ≤ (n + 1) ^ d := by
  by_cases hd0 : d = 0
  · subst hd0
    have hsub : subsetsLE n 0 = {∅} := by
      ext S; simp [mem_subsetsLE, Finset.card_eq_zero]
    simp [hsub]
  · have he := Fintype.card_congr (enumSubsetsLEEquiv (n := n) (d := d) (B := (n + 1) ^ d) le_rfl)
    have hcard : (subsetsLE n d).card = (enumSubsetsLE n d ((n + 1) ^ d)).length := by
      simpa using he.symm
    rw [hcard]
    exact enumSubsetsLE_length_le_of_pos (Nat.pos_of_ne_zero hd0)

/-- Degree threshold bound for characteristic-2 soundness: for `r = [K : 𝔽₂]`,
`C_r = Nat.log 2 (2 * r + 2) + 1`, and any `E`,
`char2Degree (r * 2 ^ (E + 1)) ≤ 4 * (E + C_r + 4)`. -/
theorem char2Degree_le_of_exp {r : ℕ} (E : ℕ) :
    let Cr := Nat.log 2 (2 * r + 2) + 1
    char2Degree (r * 2 ^ (E + 1)) ≤ 4 * (E + Cr + 4) := by
  intro Cr
  rw [char2Degree_eq_mul]
  refine Nat.mul_le_mul_left 4 (Nat.add_le_add_right ?_ 3)
  have hCr : 2 * r + 2 ≤ 2 ^ Cr := (Nat.lt_pow_succ_log_self (by omega : 1 < 2) (2 * r + 2)).le
  have hlt : 3 * (r * 2 ^ (E + 1)) / 2 + 1 < 2 ^ (E + Cr + 2) := by
    have h1 : 3 * (r * 2 ^ (E + 1)) / 2 + 1 < (2 * r + 2) * 2 ^ (E + 1) := by
      have hpos : 1 ≤ 2 ^ (E + 1) := Nat.one_le_two_pow
      have hmul : (2 * r + 2) * 2 ^ (E + 1) = 2 * (r * 2 ^ (E + 1)) + 2 * 2 ^ (E + 1) := by ring
      omega
    have h2 : (2 * r + 2) * 2 ^ (E + 1) ≤ 2 ^ Cr * 2 ^ (E + 1) := Nat.mul_le_mul_right _ hCr
    have h3 : 2 ^ Cr * 2 ^ (E + 1) = 2 ^ (E + Cr + 1) := by rw [← pow_add]; congr 1; omega
    have h4 : 2 ^ (E + Cr + 1) ≤ 2 ^ (E + Cr + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact lt_of_lt_of_le h1 (h2.trans (by rw [h3]; exact h4))
  have hlog_lt : Nat.log2 (3 * (r * 2 ^ (E + 1)) / 2 + 1) < E + Cr + 2 :=
    (Nat.log2_lt (by omega)).2 hlt
  omega

end Papers.arxiv_2605_11545
