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
public import Papers.arxiv_2605_11545.Char2Reduction
public import Papers.arxiv_2605_11545.MomentReduction
public import Papers.arxiv_2605_11545.QuadEqHardness
public import Papers.arxiv_2605_11545.TimeBridge
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Analysis.Complex.ExponentialBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Main Inapproximability Theorems (Theorems 1.1 and 1.2)

This module derives the full inapproximability consequences of Theorems 3.1, 3.11, and 4.2 for
the promise minimum-rank problem `gapMinRank`:

* **Theorem 1.1** (`thm_1_1_a_npHard`, `thm_1_1_a`, `thm_1_1_b`, `thm_1_1_c`, and explicit
  `GaloisField 2 r` instantiations `thm_1_1_galoisField_*`): over any fixed finite field of
  characteristic `2` (in particular $\mathbb{F}_{2^r}$), no polynomial-time algorithm distinguishes
  $\mathrm{minrank}(\mathcal{L}) = 1$ from $\mathrm{minrank}(\mathcal{L}) > \gamma$:
  (a) for any constant $\gamma > 1$ assuming $\mathsf{NP} \neq \mathsf{P}$;
  (b) for $\gamma = 2^{(\log N)^{1 - \epsilon}}$ ($0 < \epsilon < 1$) assuming
      $\mathsf{NP} \nsubseteq \mathsf{DTIME}(2^{\log^{O(1)} n})$;
  (c) for $\gamma = N^{c / \log \log N}$ (some $c > 0$) assuming
      $\mathsf{NP} \nsubseteq \bigcap_{\delta > 0} \mathsf{DTIME}(2^{n^\delta})$.
* **Theorem 1.2** (`thm_1_2_a_npHard`, `thm_1_2_a`, `thm_1_2_b`, `thm_1_2_c`): over any fixed
  finite field $\mathbb{F}_q$, the analogous hardness holds for (a) any constant $\gamma > 1$,
  (b) $\gamma = (\log N)^{1 - \epsilon}$, and (c) $\gamma = c \log N / \log \log N$.
* Concrete unconditional non-degenerate YES and NO witnesses (`gapMinRank_nonvacuity_witness`).
-/

public section

namespace Papers.arxiv_2605_11545

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Shared real-log helper avoiding `whnf` unfolding -/

private theorem log_le_mul_log_of_le_pow {N n d : ℕ} (hN : 0 < N) (hN_le : N ≤ (n + 2) ^ d) :
    Real.log (N : ℝ) ≤ (d : ℝ) * Real.log ((n : ℝ) + 2) := by
  have hNr : (N : ℝ) ≤ ((n : ℝ) + 2) ^ d := by
    have h := (Nat.cast_le (α := ℝ)).2 hN_le
    simpa [Nat.cast_pow, Nat.cast_add] using h
  have h1 := Real.log_le_log (Nat.cast_pos.2 hN) hNr
  rwa [Real.log_pow] at h1

private theorem one_lt_two_mul_log_add_two (n : ℕ) : (1 : ℝ) < 2 * Real.log ((n : ℝ) + 2) := by
  have h4 : (4 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have h2 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 h4)
  rw [Real.log_exp, Real.log_pow] at h2
  simpa using h2

private theorem log_add_two_le_natLog_add_two (n : ℕ) :
    Real.log ((n : ℝ) + 2) ≤ ((Nat.log 2 (n + 2) + 2 : ℕ) : ℝ) := by
  have hpow : ((n : ℝ) + 2) ≤ (2 : ℝ) ^ (Nat.log 2 (n + 2) + 1 : ℕ) := by
    have h := (Nat.cast_le (α := ℝ)).2 (Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n + 2)).le
    simpa [Nat.cast_pow, Nat.cast_add] using h
  have hlg := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlg
  have hln2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h1 : ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) * Real.log 2 ≤
      ((Nat.log 2 (n + 2) + 2 : ℕ) : ℝ) := by
    push_cast; nlinarith
  exact hlg.trans h1

private theorem char2_deg_le_mul {Cr E : ℕ} (hE : 1 ≤ E) :
    4 * (E + Cr + 4) ≤ (4 * (Cr + 5)) * E := by
  have h1 : 4 * (Cr + 4) ≤ 4 * (Cr + 4) * E := Nat.le_mul_of_pos_right _ hE
  linarith

/-! ### 2. Theorem 1.1: Strong inapproximability over characteristic-2 finite fields -/

/-- **Theorem 1.1(a) (NP-hardness form)**: over any finite field `K` of characteristic `2`, for
every constant `γ > 1`, `gapMinRank K (fun _ => γ)` is NP-hard. -/
theorem thm_1_1_a_npHard (K : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K]
    {γ : ℝ} (hγ : 1 < γ) :
    PromiseProblem.NPHard (encMatrixSubspaceInstance (encFinField K))
      (gapMinRank K (fun _ => γ)) := by
  let k : ℕ := max 1 (Nat.ceil γ)
  have hk1 : 1 ≤ k := le_max_left 1 _
  have hγk : γ ≤ (k : ℝ) := (Nat.le_ceil γ).trans (by exact_mod_cast le_max_right 1 (Nat.ceil γ))
  have hred := char2Reduction_polyTime K hk1
  have hmono : PromiseProblem.PolyTimeReducible (encMatrixSubspaceInstance (encFinField K))
      (encMatrixSubspaceInstance (encFinField K))
      (gapMinRank K (fun _ => (k : ℝ))) (gapMinRank K (fun _ => γ)) :=
    PromiseProblem.PolyTimeReducible.of_subset (fun _ h => h)
      (fun I hI => ⟨hγ.le, fun A hA hA0 => lt_of_le_of_lt hγk (hI.2 A hA hA0)⟩)
  exact (PromiseProblem.npHard_ofSet_iff.2 ThreeSAT_npHard).trans (hred.trans hmono)

/-- **Theorem 1.1(a)**: assuming `P ≠ NP`, over any finite field `K` of characteristic `2`, no
polynomial-time algorithm solves `gapMinRank K (fun _ => γ)` for any constant `γ > 1`. -/
theorem thm_1_1_a (K : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K]
    {α : Type} {enc : α ↪ List Bool} (hPneNP : P enc ≠ NP enc) {γ : ℝ} (hγ : 1 < γ) :
    gapMinRank K (fun _ => γ) ∉ PromiseP (encMatrixSubspaceInstance (encFinField K)) :=
  (thm_1_1_a_npHard K hγ).notMem_PromiseP hPneNP

/-- **Theorem 1.1(b)**: assuming $\mathsf{NP} \nsubseteq \mathsf{DTIME}(2^{\log^{O(1)} n})$, over
any finite field `K` of characteristic `2`, for every fixed `0 < ε < 1`, no polynomial-time
algorithm solves `gapMinRank K (fun N => 2 ^ ((Real.log N) ^ (1 - ε)))`. -/
theorem thm_1_1_b (K : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K]
    {α : Type} {enc : α ↪ List Bool} (hNPnotQP : ¬ (NP enc ⊆ QP enc))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    gapMinRank K (fun N => (2 : ℝ) ^ ((Real.log (N : ℝ)) ^ (1 - ε))) ∉
      PromiseP (encMatrixSubspaceInstance (encFinField K)) := by
  intro hP
  let r := Module.finrank (ZMod 2) K
  let Cr := Nat.log 2 (2 * r + 2) + 1
  let C₁ : ℕ := 4 * (Cr + 5)
  let a : ℕ := Nat.ceil (1 / ε)
  have ha_ineq : ((a + 1 : ℕ) : ℝ) * (1 - ε) ≤ (a : ℝ) := by
    have h1 : 1 / ε ≤ (a : ℝ) := Nat.le_ceil (1 / ε)
    have h2 : 1 ≤ (a : ℝ) * ε := by
      have := mul_le_mul_of_nonneg_right h1 hε0.le
      rwa [div_mul_cancel₀ _ hε0.ne'] at this
    push_cast; nlinarith
  let m : ℕ := Nat.ceil (1 / ε) + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hm_inv : (1 : ℝ) / (m : ℝ) ≤ ε := by
    have h1 : 1 / ε ≤ (m : ℝ) := (Nat.le_ceil (1 / ε)).trans (by dsimp [m]; push_cast; linarith)
    rw [div_le_iff₀ hm_pos]
    have h2 := mul_le_mul_of_nonneg_right h1 hε0.le
    rw [div_mul_cancel₀ _ hε0.ne'] at h2
    linarith
  let K₀ : ℕ := (C₁ + 2) ^ m
  have hK0_pos : 1 ≤ K₀ := Nat.one_le_pow _ _ (by omega)
  have hK0_dom : ((C₁ : ℝ) * (K₀ : ℝ)) ^ (1 - ε) < (K₀ : ℝ) := by
    have hC1_pos : (0 : ℝ) < (C₁ : ℝ) := by exact_mod_cast (by dsimp [C₁]; omega : 0 < C₁)
    have hK0_r_pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast hK0_pos
    have h1 : (C₁ : ℝ) < (K₀ : ℝ) ^ ε := by
      have hbase : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK0_pos
      have hstep : (C₁ + 2 : ℝ) = (K₀ : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
        dsimp [K₀]; push_cast
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hm_pos.ne', Real.rpow_one]
      have hle := Real.rpow_le_rpow_of_exponent_le hbase hm_inv
      linarith
    have h2 : (C₁ : ℝ) ^ (1 - ε) ≤ (C₁ : ℝ) := by
      have hC1_ge1 : (1 : ℝ) ≤ (C₁ : ℝ) := by exact_mod_cast (by dsimp [C₁]; omega : 1 ≤ C₁)
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hC1_ge1 (show (1 : ℝ) - ε ≤ 1 by linarith)
    calc ((C₁ : ℝ) * (K₀ : ℝ)) ^ (1 - ε)
        = (C₁ : ℝ) ^ (1 - ε) * (K₀ : ℝ) ^ (1 - ε) := Real.mul_rpow hC1_pos.le hK0_r_pos.le
      _ < (K₀ : ℝ) ^ ε * (K₀ : ℝ) ^ (1 - ε) :=
          mul_lt_mul_of_pos_right (lt_of_le_of_lt h2 h1) (Real.rpow_pos_of_pos hK0_r_pos _)
      _ = (K₀ : ℝ) := by
          rw [← Real.rpow_add hK0_r_pos]; ring_nf; exact Real.rpow_one _
  let EFn : CNF ℕ → ℕ := fun φ => K₀ * (Nat.log 2 (normalizeCNFVarCount φ + 2) + 2) ^ a
  let dFn : CNF ℕ → ℕ := fun φ => 4 * (EFn φ + Cr + 4)
  have hdFn : ComputableInPolyTime dFn encCNF encUnary := by
    have hlog := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_log_two.comp
        (ComputableInPolyTime.unary_add' computableInPolyTime_normalizeCNFVarCount (.const 2)))
      (.const 2)
    have hE := ComputableInPolyTime.unary_mul' (.const K₀)
      ((ComputableInPolyTime.unary_pow a).comp hlog)
    have hsum := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hE (.const Cr)) (.const 4)
    exact (ComputableInPolyTime.unary_mul' (.const 4) hsum).of_enc_eq fun _ => rfl
  obtain ⟨C, D, hg⟩ := char2Reduction_computableInO K dFn hdFn
  let g : CNF ℕ → MatrixSubspaceInstance K :=
    fun φ => buildChar2Instance K φ (dFn φ) (2 ^ char2PadExp dFn φ)
  have hyes : ∀ φ ∈ ThreeSAT, g φ ∈ (gapMinRank K
      (fun N => (2 : ℝ) ^ ((Real.log (N : ℝ)) ^ (1 - ε)))).yes := fun φ hφ =>
    buildChar2Instance_completeness hφ (by dsimp [dFn]; omega) (pow_le_two_pow_char2PadExp dFn φ)
  have hno : ∀ φ ∉ ThreeSAT, g φ ∈ (gapMinRank K
      (fun N => (2 : ℝ) ^ ((Real.log (N : ℝ)) ^ (1 - ε)))).no := by
    intro φ hφ
    set n := normalizeCNFVarCount φ
    set L := Nat.log 2 (n + 2) + 2
    set E := EFn φ
    set d := dFn φ
    set N := (g φ).dim
    have hN32 : 32 ≤ N := dim_buildChar2Instance_ge K φ d _
    have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
      have h1 : Real.exp 1 < Real.log (N : ℝ) :=
        exp_one_lt_log_32.trans_le (Real.log_le_log (by norm_num) (Nat.cast_le.2 hN32))
      have h2 := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
      linarith
    have hγ1 : 1 ≤ (2 : ℝ) ^ ((Real.log (N : ℝ)) ^ (1 - ε)) :=
      Real.one_le_rpow (by norm_num) (Real.rpow_nonneg (by linarith) _)
    refine ⟨hγ1, fun A hA hA0 => ?_⟩
    have hrk := buildChar2Instance_soundness hφ (k := 2 ^ (E + 1)) (dvd_mul_right 4 _)
      (char2Degree_le_of_exp E) (pow_le_two_pow_char2PadExp dFn φ) A hA hA0
    have hN_le : N ≤ (n + 2) ^ d := by
      have h1 := (dim_buildChar2Instance_le K φ (pow_le_two_pow_char2PadExp dFn φ)).trans
        (max_le_max_left 32 (card_nonemptySubsetsLE_le n d))
      have h32 : 32 ≤ (n + 2) ^ d := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ (n + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
          _ ≤ (n + 2) ^ d := Nat.pow_le_pow_right (by omega) (by dsimp [d, dFn]; omega)
      exact h1.trans (max_le h32 le_rfl)
    have hE_pos : 1 ≤ E := Nat.mul_pos hK0_pos (Nat.pow_pos (by omega))
    have hd_le : d ≤ C₁ * E := char2_deg_le_mul hE_pos
    have hlogN_le : Real.log (N : ℝ) ≤ (C₁ : ℝ) * (K₀ : ℝ) * (L : ℝ) ^ ((a + 1 : ℕ) : ℝ) := by
      have h1 := log_le_mul_log_of_le_pow (by omega : 0 < N) hN_le
      have h2 : (d : ℝ) * Real.log ((n : ℝ) + 2) ≤ ((C₁ * E : ℕ) : ℝ) * (L : ℝ) :=
        mul_le_mul (Nat.cast_le.2 hd_le) (log_add_two_le_natLog_add_two n)
          (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) (Nat.cast_nonneg _)
      have h3 : ((C₁ * E : ℕ) : ℝ) * (L : ℝ) =
          (C₁ : ℝ) * (K₀ : ℝ) * (L : ℝ) ^ ((a + 1 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; dsimp [E, EFn, L]; push_cast; rw [pow_succ]; ring
      exact h1.trans (h2.trans h3.le)
    have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.2 (by dsimp [L]; omega)
    have hexp_lt : (Real.log (N : ℝ)) ^ (1 - ε) < (E : ℝ) := by
      calc (Real.log (N : ℝ)) ^ (1 - ε)
          ≤ ((C₁ : ℝ) * (K₀ : ℝ) * (L : ℝ) ^ ((a + 1 : ℕ) : ℝ)) ^ (1 - ε) :=
            Real.rpow_le_rpow (by linarith) hlogN_le (by linarith)
        _ = ((C₁ : ℝ) * (K₀ : ℝ)) ^ (1 - ε) * ((L : ℝ) ^ ((a + 1 : ℕ) : ℝ)) ^ (1 - ε) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = ((C₁ : ℝ) * (K₀ : ℝ)) ^ (1 - ε) * (L : ℝ) ^ (((a + 1 : ℕ) : ℝ) * (1 - ε)) := by
            rw [← Real.rpow_mul (by linarith)]
        _ ≤ ((C₁ : ℝ) * (K₀ : ℝ)) ^ (1 - ε) * (L : ℝ) ^ (a : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL_ge1 ha_ineq)
              (by positivity)
        _ < (K₀ : ℝ) * (L : ℝ) ^ (a : ℝ) :=
            mul_lt_mul_of_pos_right hK0_dom (Real.rpow_pos_of_pos (by linarith) _)
        _ = (E : ℝ) := by rw [Real.rpow_natCast]; dsimp [E, EFn, L]; push_cast; rfl
    have hpow_lt : (2 : ℝ) ^ ((Real.log (N : ℝ)) ^ (1 - ε)) < ((2 ^ (E + 1) : ℕ) : ℝ) := by
      have h1 := Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < 2 by norm_num) hexp_lt
      rw [Real.rpow_natCast] at h1
      have h2 : ((2 ^ E : ℕ) : ℝ) ≤ ((2 ^ (E + 1) : ℕ) : ℝ) :=
        Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) (Nat.le_succ E))
      exact lt_of_lt_of_le (by simpa [Nat.cast_pow] using h1) h2
    exact lt_trans hpow_lt (Nat.cast_lt.2 hrk)
  let C_exp : ℕ := C₁ * K₀ * 2 ^ (a + 1)
  obtain ⟨E_tot, h3SAT_DTIME⟩ := mem_DTIME_qp_of_pad_reduction hP hg hyes hno
    (C_exp := C_exp) (a := a) fun φ => by
      have hn_le := normalizeCNFVarCount_le_enc φ
      have hlg_le : Nat.log 2 (normalizeCNFVarCount φ + 2) + 2 ≤
          2 * (Nat.log 2 ((encCNF φ).length + 2) + 1) := by
        have h1 : Nat.log 2 (normalizeCNFVarCount φ + 2) ≤ Nat.log 2 ((encCNF φ).length + 2) :=
          Nat.log_mono_right (by omega)
        omega
      have hE_pos : 1 ≤ EFn φ := Nat.mul_pos hK0_pos (Nat.pow_pos (by omega))
      have hd_le : dFn φ ≤ C₁ * EFn φ := char2_deg_le_mul hE_pos
      have h1 : char2PadExp dFn φ ≤
          C₁ * K₀ * (Nat.log 2 (normalizeCNFVarCount φ + 2) + 2) ^ (a + 1) := by
        rw [char2PadExp_eq_mul, pow_succ, ← mul_assoc]
        have h2 : dFn φ ≤ C₁ * K₀ * (Nat.log 2 (normalizeCNFVarCount φ + 2) + 2) ^ a := by
          simpa [EFn, mul_assoc] using hd_le
        exact Nat.mul_le_mul h2 (Nat.le_succ _)
      have h3 := Nat.pow_le_pow_left hlg_le (a + 1)
      rw [mul_pow] at h3
      calc char2PadExp dFn φ
          ≤ C₁ * K₀ * (2 ^ (a + 1) * (Nat.log 2 ((encCNF φ).length + 2) + 1) ^ (a + 1)) :=
            h1.trans (Nat.mul_le_mul_left _ h3)
        _ = C_exp * (Nat.log 2 ((encCNF φ).length + 2) + 1) ^ (a + 1) := by dsimp [C_exp]; ring
  exact hNPnotQP (np_subset_QP_of_hard_mem ThreeSAT_npHard h3SAT_DTIME enc)

/-- **Theorem 1.1(c)**: assuming
$\mathsf{NP} \nsubseteq \bigcap_{\delta > 0} \mathsf{DTIME}(2^{n^\delta})$,
over any finite field `K` of characteristic `2`, there exists a constant `c > 0` such that no
polynomial-time algorithm solves
`gapMinRank K (fun N => (N : ℝ) ^ (c / Real.log (Real.log N)))`. -/
theorem thm_1_1_c (K : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K]
    {α : Type} {enc : α ↪ List Bool} (hNPnotSubexp : ¬ (NP enc ⊆ SUBEXP enc)) :
    ∃ c : ℝ, 0 < c ∧
      gapMinRank K (fun N => (N : ℝ) ^ (c / Real.log (Real.log (N : ℝ)))) ∉
        PromiseP (encMatrixSubspaceInstance (encFinField K)) := by
  obtain ⟨δ₀, hδ₀, h3SAT_not⟩ :=
    exists_notMem_DTIME_subexp_of_np_not_subset_SUBEXP ThreeSAT_npHard hNPnotSubexp
  let r := Module.finrank (ZMod 2) K
  let Cr := Nat.log 2 (2 * r + 2) + 1
  let C₁ : ℕ := 4 * (Cr + 5)
  let q : ℕ := Nat.ceil (2 / δ₀) + 2
  have hq2 : 2 ≤ q := by dsimp [q]; omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_inv : (1 : ℝ) / (q : ℝ) < δ₀ / 2 := by
    have h1 : 2 / δ₀ < (q : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by dsimp [q]; push_cast; linarith)
    rw [div_lt_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 := mul_lt_mul_of_pos_right h1 hδ₀
    rw [div_mul_cancel₀ _ hδ₀.ne'] at h2
    linarith
  let c : ℝ := Real.log 2 / (2 * (C₁ : ℝ) * (q : ℝ))
  have hc_pos : 0 < c := div_pos (Real.log_pos (by norm_num)) (by
    have : (0 : ℝ) < (C₁ : ℝ) := by exact_mod_cast (by dsimp [C₁]; omega : 0 < C₁)
    positivity)
  refine ⟨c, hc_pos, fun hP => h3SAT_not ?_⟩
  let EFn : CNF ℕ → ℕ := fun φ => rootQ q (normalizeCNFVarCount φ + 2)
  let dFn : CNF ℕ → ℕ := fun φ => 4 * (EFn φ + Cr + 4)
  have hdFn : ComputableInPolyTime dFn encCNF encUnary := by
    have hE := computableInPolyTime_rootQ q
      (ComputableInPolyTime.unary_add' computableInPolyTime_normalizeCNFVarCount (.const 2))
    have hsum := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hE (.const Cr)) (.const 4)
    exact (ComputableInPolyTime.unary_mul' (.const 4) hsum).of_enc_eq fun _ => rfl
  obtain ⟨C, D, hg⟩ := char2Reduction_computableInO K dFn hdFn
  let g : CNF ℕ → MatrixSubspaceInstance K :=
    fun φ => buildChar2Instance K φ (dFn φ) (2 ^ char2PadExp dFn φ)
  have hyes : ∀ φ ∈ ThreeSAT, g φ ∈ (gapMinRank K
      (fun N => (N : ℝ) ^ (c / Real.log (Real.log (N : ℝ))))).yes := fun φ hφ =>
    buildChar2Instance_completeness hφ (by dsimp [dFn]; omega) (pow_le_two_pow_char2PadExp dFn φ)
  have hno : ∀ φ ∉ ThreeSAT, g φ ∈ (gapMinRank K
      (fun N => (N : ℝ) ^ (c / Real.log (Real.log (N : ℝ))))).no := by
    intro φ hφ
    set n := normalizeCNFVarCount φ
    set E := EFn φ
    set d := dFn φ
    set N := (g φ).dim
    have hN32 : 32 ≤ N := dim_buildChar2Instance_ge K φ d _
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
    have hlogN_e : Real.exp 1 < Real.log (N : ℝ) :=
      exp_one_lt_log_32.trans_le (Real.log_le_log (by norm_num) (Nat.cast_le.2 hN32))
    have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by
      have : (1 : ℝ) < Real.log (N : ℝ) := lt_trans (by
        have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num); linarith) hlogN_e
      exact Real.log_pos this
    have hγ1 : 1 ≤ (N : ℝ) ^ (c / Real.log (Real.log (N : ℝ))) :=
      Real.one_le_rpow (Nat.one_le_cast.2 (by omega : 1 ≤ N)) (div_pos hc_pos hll_pos).le
    refine ⟨hγ1, fun A hA hA0 => ?_⟩
    have hrk := buildChar2Instance_soundness hφ (k := 2 ^ (E + 1)) (dvd_mul_right 4 _)
      (char2Degree_le_of_exp E) (pow_le_two_pow_char2PadExp dFn φ) A hA hA0
    have hN_le : N ≤ (n + 2) ^ d := by
      have h1 := (dim_buildChar2Instance_le K φ (pow_le_two_pow_char2PadExp dFn φ)).trans
        (max_le_max_left 32 (card_nonemptySubsetsLE_le n d))
      have h32 : 32 ≤ (n + 2) ^ d := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ (n + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
          _ ≤ (n + 2) ^ d := Nat.pow_le_pow_right (by omega) (by dsimp [d, dFn]; omega)
      exact h1.trans (max_le h32 le_rfl)
    have hE_pos : 1 ≤ E := Nat.succ_pos _
    have hd_le : d ≤ C₁ * E := char2_deg_le_mul hE_pos
    have hlog_n2_pos : 0 < Real.log ((n : ℝ) + 2) :=
      Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    let U : ℝ := 2 * (C₁ : ℝ) * (E : ℝ) * Real.log ((n : ℝ) + 2)
    have hlogN_le_U : Real.log (N : ℝ) ≤ U := by
      have h1 := log_le_mul_log_of_le_pow (by omega : 0 < N) hN_le
      have h2 : (d : ℝ) ≤ (C₁ : ℝ) * (E : ℝ) := by
        have := (Nat.cast_le (α := ℝ)).2 hd_le; simpa [Nat.cast_mul] using this
      have h3 : (d : ℝ) * Real.log ((n : ℝ) + 2) ≤
          (C₁ : ℝ) * (E : ℝ) * Real.log ((n : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right h2 hlog_n2_pos.le
      have h4 : (C₁ : ℝ) * (E : ℝ) * Real.log ((n : ℝ) + 2) ≤ U := by
        dsimp [U]
        have : (0 : ℝ) ≤ (C₁ : ℝ) * (E : ℝ) * Real.log ((n : ℝ) + 2) := by positivity
        linarith
      exact h1.trans (h3.trans h4)
    have hU_ge : ((n : ℝ) + 2) ^ ((1 : ℝ) / (q : ℝ)) < U := by
      have hE_gt : ((n : ℝ) + 2) ^ ((1 : ℝ) / (q : ℝ)) < (E : ℝ) := by
        simpa [E, EFn] using rpow_inv_lt_rootQ (by omega : 1 ≤ q) (n + 2)
      have h2ln := one_lt_two_mul_log_add_two n
      have hC1_ge1 : (1 : ℝ) ≤ (C₁ : ℝ) := Nat.one_le_cast.2 (by dsimp [C₁]; omega)
      have hE_rpos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.2 hE_pos
      have hstep : (E : ℝ) ≤ U := by
        have h1 : (E : ℝ) ≤ (C₁ : ℝ) * (E : ℝ) := le_mul_of_one_le_left hE_rpos.le hC1_ge1
        have h2 : (C₁ : ℝ) * (E : ℝ) ≤ ((C₁ : ℝ) * (E : ℝ)) * (2 * Real.log ((n : ℝ) + 2)) :=
          le_mul_of_one_le_right (by positivity) h2ln.le
        have heq : ((C₁ : ℝ) * (E : ℝ)) * (2 * Real.log ((n : ℝ) + 2)) = U := by dsimp [U]; ring
        exact h1.trans (h2.trans heq.le)
      exact lt_of_lt_of_le hE_gt hstep
    have hlogU_ge : (1 / (q : ℝ)) * Real.log ((n : ℝ) + 2) ≤ Real.log U := by
      have h1 := Real.log_le_log (by positivity) hU_ge.le
      rwa [Real.log_rpow (by positivity)] at h1
    have hlogU_pos : 0 < Real.log U :=
      lt_of_lt_of_le (mul_pos (div_pos zero_lt_one hq_pos) hlog_n2_pos) hlogU_ge
    have hmono := div_log_mono hlogN_e.le hlogN_le_U
    have hlog_lhs_lt : c * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) <
        Real.log ((2 ^ (E + 1) : ℕ) : ℝ) := by
      have hdiv_le : U / Real.log U ≤ 2 * (C₁ : ℝ) * (q : ℝ) * (E : ℝ) := by
        rw [div_le_iff₀ hlogU_pos]
        have h1 := mul_le_mul_of_nonneg_left hlogU_ge
          (show (0 : ℝ) ≤ 2 * (C₁ : ℝ) * (q : ℝ) * (E : ℝ) by positivity)
        have h2 : 2 * (C₁ : ℝ) * (q : ℝ) * (E : ℝ) *
            (1 / (q : ℝ) * Real.log ((n : ℝ) + 2)) = U := by
          dsimp [U]; field_simp
        linarith
      have hc_eq : c * (2 * (C₁ : ℝ) * (q : ℝ) * (E : ℝ)) = (E : ℝ) * Real.log 2 := by
        dsimp [c]
        have hC1_ne : (C₁ : ℝ) ≠ 0 := by exact_mod_cast (by dsimp [C₁]; omega : C₁ ≠ 0)
        field_simp
      have hmul := mul_le_mul_of_nonneg_left (hmono.trans hdiv_le) hc_pos.le
      rw [hc_eq] at hmul
      have hrhs : Real.log ((2 ^ (E + 1) : ℕ) : ℝ) = ((E : ℝ) + 1) * Real.log 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; push_cast; rfl
      rw [hrhs]
      have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith
    have hpow_lt : (N : ℝ) ^ (c / Real.log (Real.log (N : ℝ))) < ((2 ^ (E + 1) : ℕ) : ℝ) := by
      have h1 := Real.exp_lt_exp.2 hlog_lhs_lt
      rw [Real.exp_log (by positivity)] at h1
      have h2 : (N : ℝ) ^ (c / Real.log (Real.log (N : ℝ))) =
          Real.exp (c * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)))) := by
        rw [Real.rpow_def_of_pos hN_pos]; congr 1; ring
      rwa [h2]
    exact lt_trans hpow_lt (Nat.cast_lt.2 hrk)
  exact mem_DTIME_subexp_of_pad_reduction hP hg hyes hno (by omega : 1 ≤ q) (by linarith)
    (C_ν := 4 * (C₁ : ℝ)) fun φ => by
      set m := (encCNF φ).length
      have hE_le : (EFn φ : ℝ) ≤ 2 * ((m : ℝ) + 2) ^ ((1 : ℝ) / (q : ℝ)) := by
        have h1 := rootQ_le_rpow_inv_add_one (by omega : 1 ≤ q) (normalizeCNFVarCount φ + 2)
        have h2 : ((normalizeCNFVarCount φ + 2 : ℕ) : ℝ) ≤ (m : ℝ) + 2 := by
          have := (Nat.cast_le (α := ℝ)).2 (Nat.add_le_add_right (normalizeCNFVarCount_le_enc φ) 2)
          simpa [Nat.cast_add] using this
        have h3 := Real.rpow_le_rpow (by positivity) h2 (div_pos zero_lt_one hq_pos).le
        have h4 : (1 : ℝ) ≤ ((m : ℝ) + 2) ^ ((1 : ℝ) / (q : ℝ)) :=
          Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) m])
            (div_pos zero_lt_one hq_pos).le
        dsimp [EFn]; linarith
      have hE_pos : 1 ≤ EFn φ := Nat.succ_pos _
      have hd_le : dFn φ ≤ C₁ * EFn φ := char2_deg_le_mul hE_pos
      have hlg_m : Nat.log 2 (normalizeCNFVarCount φ + 2) + 1 ≤ Nat.log 2 (m + 2) + 1 :=
        Nat.add_le_add_right
          (Nat.log_mono_right (Nat.add_le_add_right (normalizeCNFVarCount_le_enc φ) 2)) 1
      have h1 : (char2PadExp dFn φ : ℝ) ≤
          (C₁ : ℝ) * (EFn φ : ℝ) * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) := by
        have := (Nat.cast_le (α := ℝ)).2 (Nat.mul_le_mul hd_le hlg_m)
        simpa [char2PadExp_eq_mul, Nat.cast_mul] using this
      have hmul := mul_le_mul hE_le (natLog2_add_one_le_real m) (Nat.cast_nonneg _) (by positivity)
      have hmul' := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg C₁)
      linarith

/-- Explicit instantiation of **Theorem 1.1(a)** for $\mathbb{F}_{2^r}$ (`GaloisField 2 r`). -/
theorem thm_1_1_galoisField_a (r : ℕ) [Fintype (GaloisField 2 r)]
    {α : Type} {enc : α ↪ List Bool} (hPneNP : P enc ≠ NP enc) {γ : ℝ} (hγ : 1 < γ) :
    gapMinRank (GaloisField 2 r) (fun _ => γ) ∉
      PromiseP (encMatrixSubspaceInstance (encFinField (GaloisField 2 r))) :=
  thm_1_1_a (GaloisField 2 r) hPneNP hγ

/-- Explicit instantiation of **Theorem 1.1(b)** for $\mathbb{F}_{2^r}$ (`GaloisField 2 r`). -/
theorem thm_1_1_galoisField_b (r : ℕ) [Fintype (GaloisField 2 r)]
    {α : Type} {enc : α ↪ List Bool} (hNPnotQP : ¬ (NP enc ⊆ QP enc))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    gapMinRank (GaloisField 2 r) (fun N => (2 : ℝ) ^ ((Real.log (N : ℝ)) ^ (1 - ε))) ∉
      PromiseP (encMatrixSubspaceInstance (encFinField (GaloisField 2 r))) :=
  thm_1_1_b (GaloisField 2 r) hNPnotQP hε0 hε1

/-- Explicit instantiation of **Theorem 1.1(c)** for $\mathbb{F}_{2^r}$ (`GaloisField 2 r`). -/
theorem thm_1_1_galoisField_c (r : ℕ) [Fintype (GaloisField 2 r)]
    {α : Type} {enc : α ↪ List Bool} (hNPnotSubexp : ¬ (NP enc ⊆ SUBEXP enc)) :
    ∃ c : ℝ, 0 < c ∧
      gapMinRank (GaloisField 2 r) (fun N => (N : ℝ) ^ (c / Real.log (Real.log (N : ℝ)))) ∉
        PromiseP (encMatrixSubspaceInstance (encFinField (GaloisField 2 r))) :=
  thm_1_1_c (GaloisField 2 r) hNPnotSubexp

/-! ### 3. Theorem 1.2: Inapproximability over arbitrary finite fields -/

/-- **Theorem 1.2(a) (NP-hardness form)**: over any finite field `K`, for every constant `γ > 1`,
`gapMinRank K (fun _ => γ)` is NP-hard. -/
theorem thm_1_2_a_npHard (K : Type) [Field K] [Fintype K] {γ : ℝ} (hγ : 1 < γ) :
    PromiseProblem.NPHard (encMatrixSubspaceInstance (encFinField K))
      (gapMinRank K (fun _ => γ)) := by
  let d : ℕ := max 1 (Nat.ceil γ)
  have hd1 : 1 ≤ d := le_max_left 1 _
  have hγd : γ ≤ (d : ℝ) := (Nat.le_ceil γ).trans (by exact_mod_cast le_max_right 1 (Nat.ceil γ))
  have hred := momentReduction_polyTime K hd1
  have hmono : PromiseProblem.PolyTimeReducible (encMatrixSubspaceInstance (encFinField K))
      (encMatrixSubspaceInstance (encFinField K))
      (gapMinRank K (fun _ => (d : ℝ))) (gapMinRank K (fun _ => γ)) :=
    PromiseProblem.PolyTimeReducible.of_subset (fun _ h => h)
      (fun I hI => ⟨hγ.le, fun A hA hA0 => lt_of_le_of_lt hγd (hI.2 A hA hA0)⟩)
  exact (PromiseProblem.npHard_ofSet_iff.2 (boolQuadEq_npHard K)).trans (hred.trans hmono)

/-- **Theorem 1.2(a)**: assuming `P ≠ NP`, over any finite field `K`, no polynomial-time algorithm
solves `gapMinRank K (fun _ => γ)` for any constant `γ > 1`. -/
theorem thm_1_2_a (K : Type) [Field K] [Fintype K]
    {α : Type} {enc : α ↪ List Bool} (hPneNP : P enc ≠ NP enc) {γ : ℝ} (hγ : 1 < γ) :
    gapMinRank K (fun _ => γ) ∉ PromiseP (encMatrixSubspaceInstance (encFinField K)) :=
  (thm_1_2_a_npHard K hγ).notMem_PromiseP hPneNP

/-- **Theorem 1.2(b)**: assuming $\mathsf{NP} \nsubseteq \mathsf{DTIME}(2^{\log^{O(1)} n})$, over
any finite field `K`, for every fixed `0 < ε < 1`, no polynomial-time algorithm solves
`gapMinRank K (fun N => (Real.log N) ^ (1 - ε))`. -/
theorem thm_1_2_b (K : Type) [Field K] [Fintype K]
    {α : Type} {enc : α ↪ List Bool} (hNPnotQP : ¬ (NP enc ⊆ QP enc))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    gapMinRank K (fun N => (Real.log (N : ℝ)) ^ (1 - ε)) ∉
      PromiseP (encMatrixSubspaceInstance (encFinField K)) := by
  intro hP
  let a : ℕ := Nat.ceil (1 / ε)
  have ha_ineq : ((a + 1 : ℕ) : ℝ) * (1 - ε) ≤ (a : ℝ) := by
    have h1 : 1 / ε ≤ (a : ℝ) := Nat.le_ceil (1 / ε)
    have h2 : 1 ≤ (a : ℝ) * ε := by
      have := mul_le_mul_of_nonneg_right h1 hε0.le
      rwa [div_mul_cancel₀ _ hε0.ne'] at this
    push_cast; nlinarith
  let m : ℕ := Nat.ceil (1 / ε) + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hm_inv : (1 : ℝ) / (m : ℝ) ≤ ε := by
    have h1 : 1 / ε ≤ (m : ℝ) := (Nat.le_ceil (1 / ε)).trans (by dsimp [m]; push_cast; linarith)
    rw [div_le_iff₀ hm_pos]
    have h2 := mul_le_mul_of_nonneg_right h1 hε0.le
    rw [div_mul_cancel₀ _ hε0.ne'] at h2
    linarith
  let K₀ : ℕ := 8 ^ m
  have hK0_ge5 : 5 ≤ K₀ := by
    have : 8 ^ 1 ≤ 8 ^ m := Nat.pow_le_pow_right (by omega) (Nat.succ_pos _)
    dsimp [K₀]; omega
  have hK0_dom : ((6 : ℝ) * (K₀ : ℝ)) ^ (1 - ε) < (K₀ : ℝ) := by
    have hK0_r_pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast (by omega : 0 < K₀)
    have h1 : (6 : ℝ) < (K₀ : ℝ) ^ ε := by
      have hbase : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ K₀)
      have hstep : (8 : ℝ) = (K₀ : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
        dsimp [K₀]; push_cast
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          mul_one_div_cancel hm_pos.ne', Real.rpow_one]
      have hle := Real.rpow_le_rpow_of_exponent_le hbase hm_inv
      linarith
    have h2 : (6 : ℝ) ^ (1 - ε) ≤ (6 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 6 by norm_num)
          (show (1 : ℝ) - ε ≤ 1 by linarith)
    calc ((6 : ℝ) * (K₀ : ℝ)) ^ (1 - ε)
        = (6 : ℝ) ^ (1 - ε) * (K₀ : ℝ) ^ (1 - ε) := Real.mul_rpow (by norm_num) hK0_r_pos.le
      _ < (K₀ : ℝ) ^ ε * (K₀ : ℝ) ^ (1 - ε) :=
          mul_lt_mul_of_pos_right (lt_of_le_of_lt h2 h1) (Real.rpow_pos_of_pos hK0_r_pos _)
      _ = (K₀ : ℝ) := by rw [← Real.rpow_add hK0_r_pos]; ring_nf; exact Real.rpow_one _
  let dFn : BoolQuadSystem K → ℕ :=
    fun F => K₀ * (Nat.log 2 (normalizeQuadVarCount F + 2) + 2) ^ a
  have hdFn : ComputableInPolyTime dFn (encBoolQuadSystem (encFinField K)) encUnary := by
    have hlog := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_log_two.comp
        (ComputableInPolyTime.unary_add' (computableInPolyTime_normalizeQuadVarCount K) (.const 2)))
      (.const 2)
    exact (ComputableInPolyTime.unary_mul' (.const K₀)
      ((ComputableInPolyTime.unary_pow a).comp hlog)).of_enc_eq fun _ => rfl
  obtain ⟨C, D, hg⟩ := momentReduction_computableInO K dFn hdFn
  let g : BoolQuadSystem K → MatrixSubspaceInstance K :=
    fun F => buildMomentInstance K F (dFn F) (2 ^ momentPadExp dFn F)
  have hd5 : ∀ F, 5 ≤ dFn F := fun F =>
    hK0_ge5.trans (Nat.le_mul_of_pos_right K₀ (Nat.pow_pos (by omega)))
  have hyes : ∀ F ∈ BoolQuadEq K, g F ∈ (gapMinRank K
      (fun N => (Real.log (N : ℝ)) ^ (1 - ε))).yes := fun F hF =>
    buildMomentInstance_completeness hF ((by omega : 1 ≤ 5).trans (hd5 F))
      (pow_le_two_pow_momentPadExp dFn F)
  have hno : ∀ F ∉ BoolQuadEq K, g F ∈ (gapMinRank K
      (fun N => (Real.log (N : ℝ)) ^ (1 - ε))).no := by
    intro F hF
    set n := normalizeQuadVarCount F
    set L := Nat.log 2 (n + 2) + 2
    set d := dFn F
    set N := (g F).dim
    have hN32 : 32 ≤ N := dim_buildMomentInstance_ge K F d _
    have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
      have h1 : Real.exp 1 < Real.log (N : ℝ) :=
        exp_one_lt_log_32.trans_le (Real.log_le_log (by norm_num) (Nat.cast_le.2 hN32))
      have h2 := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
      linarith
    have hγ1 : 1 ≤ (Real.log (N : ℝ)) ^ (1 - ε) := Real.one_le_rpow hlogN_ge1 (by linarith)
    refine ⟨hγ1, fun A hA hA0 => ?_⟩
    have hrk := buildMomentInstance_soundness hF ((by omega : 1 ≤ 5).trans (hd5 F))
      (pow_le_two_pow_momentPadExp dFn F) A hA hA0
    have hN_le : N ≤ (n + 2) ^ d := by
      have h1 := (dim_buildMomentInstance_le K F (pow_le_two_pow_momentPadExp dFn F)).trans
        (max_le_max_left 32
          ((card_subsetsLE_le n d).trans (Nat.pow_le_pow_left (show n + 1 ≤ n + 2 by omega) d)))
      have h32 : 32 ≤ (n + 2) ^ d := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ (n + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
          _ ≤ (n + 2) ^ d := Nat.pow_le_pow_right (by omega) (hd5 F)
      exact h1.trans (max_le h32 le_rfl)
    have hlogN_le : Real.log (N : ℝ) ≤ (6 : ℝ) * (K₀ : ℝ) * (L : ℝ) ^ ((a + 1 : ℕ) : ℝ) := by
      have h1 := log_le_mul_log_of_le_pow (by omega : 0 < N) hN_le
      have h2 : (d : ℝ) * Real.log ((n : ℝ) + 2) ≤ (d : ℝ) * (L : ℝ) :=
        mul_le_mul_of_nonneg_left (log_add_two_le_natLog_add_two n) (Nat.cast_nonneg _)
      have h3 : (d : ℝ) * (L : ℝ) = (K₀ : ℝ) * (L : ℝ) ^ ((a + 1 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; dsimp [d, dFn, L]; push_cast; rw [pow_succ]; ring
      have h4 : (K₀ : ℝ) * (L : ℝ) ^ ((a + 1 : ℕ) : ℝ) ≤
          (6 : ℝ) * (K₀ : ℝ) * (L : ℝ) ^ ((a + 1 : ℕ) : ℝ) := by
        have : (0 : ℝ) ≤ (K₀ : ℝ) * (L : ℝ) ^ ((a + 1 : ℕ) : ℝ) := by positivity
        linarith
      exact h1.trans (h2.trans (h3.le.trans h4))
    have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.2 (by dsimp [L]; omega)
    have hγ_lt : (Real.log (N : ℝ)) ^ (1 - ε) < (d : ℝ) := by
      calc (Real.log (N : ℝ)) ^ (1 - ε)
          ≤ ((6 : ℝ) * (K₀ : ℝ) * (L : ℝ) ^ ((a + 1 : ℕ) : ℝ)) ^ (1 - ε) :=
            Real.rpow_le_rpow (by linarith) hlogN_le (by linarith)
        _ = ((6 : ℝ) * (K₀ : ℝ)) ^ (1 - ε) * ((L : ℝ) ^ ((a + 1 : ℕ) : ℝ)) ^ (1 - ε) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = ((6 : ℝ) * (K₀ : ℝ)) ^ (1 - ε) * (L : ℝ) ^ (((a + 1 : ℕ) : ℝ) * (1 - ε)) := by
            rw [← Real.rpow_mul (by linarith)]
        _ ≤ ((6 : ℝ) * (K₀ : ℝ)) ^ (1 - ε) * (L : ℝ) ^ (a : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL_ge1 ha_ineq)
              (by positivity)
        _ < (K₀ : ℝ) * (L : ℝ) ^ (a : ℝ) :=
            mul_lt_mul_of_pos_right hK0_dom (Real.rpow_pos_of_pos (by linarith) _)
        _ = (d : ℝ) := by rw [Real.rpow_natCast]; dsimp [d, dFn, L]; push_cast; rfl
    exact lt_trans hγ_lt (Nat.cast_lt.2 hrk)
  let C_exp : ℕ := 2 * K₀ * 2 ^ (a + 1)
  obtain ⟨E_tot, hQ_DTIME⟩ := mem_DTIME_qp_of_pad_reduction hP hg hyes hno
    (C_exp := C_exp) (a := a) fun F => by
      have hn_le := normalizeQuadVarCount_le_enc F
      have hlg_le : Nat.log 2 (normalizeQuadVarCount F + 2) + 2 ≤
          2 * (Nat.log 2 ((encBoolQuadSystem (encFinField K) F).length + 2) + 1) := by
        have h1 : Nat.log 2 (normalizeQuadVarCount F + 2) ≤
            Nat.log 2 ((encBoolQuadSystem (encFinField K) F).length + 2) :=
          Nat.log_mono_right (by omega)
        omega
      have h1 : momentPadExp dFn F ≤
          2 * K₀ * (Nat.log 2 (normalizeQuadVarCount F + 2) + 2) ^ (a + 1) := by
        rw [momentPadExp_eq_mul]
        dsimp only [dFn]
        rw [pow_succ, ← mul_assoc, ← mul_assoc]
        refine Nat.mul_le_mul le_rfl ?_
        have : Nat.log 2 (normalizeQuadVarCount F + 1) ≤
            Nat.log 2 (normalizeQuadVarCount F + 2) := Nat.log_mono_right (by omega)
        omega
      have h2 := Nat.pow_le_pow_left hlg_le (a + 1)
      rw [mul_pow] at h2
      calc momentPadExp dFn F
          ≤ 2 * K₀ * (2 ^ (a + 1) *
              (Nat.log 2 ((encBoolQuadSystem (encFinField K) F).length + 2) + 1) ^ (a + 1)) :=
            h1.trans (Nat.mul_le_mul_left _ h2)
        _ = C_exp *
              (Nat.log 2 ((encBoolQuadSystem (encFinField K) F).length + 2) + 1) ^ (a + 1) := by
            dsimp [C_exp]; ring
  exact hNPnotQP (np_subset_QP_of_hard_mem (boolQuadEq_npHard K) hQ_DTIME enc)

/-- **Theorem 1.2(c)**: assuming
$\mathsf{NP} \nsubseteq \bigcap_{\delta > 0} \mathsf{DTIME}(2^{n^\delta})$,
over any finite field `K`, there exists a constant `c > 0` such that no polynomial-time algorithm
solves `gapMinRank K (fun N => c * Real.log N / Real.log (Real.log N))`. -/
theorem thm_1_2_c (K : Type) [Field K] [Fintype K]
    {α : Type} {enc : α ↪ List Bool} (hNPnotSubexp : ¬ (NP enc ⊆ SUBEXP enc)) :
    ∃ c : ℝ, 0 < c ∧
      gapMinRank K (fun N => c * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) ∉
        PromiseP (encMatrixSubspaceInstance (encFinField K)) := by
  obtain ⟨δ₀, hδ₀, hQ_not⟩ :=
    exists_notMem_DTIME_subexp_of_np_not_subset_SUBEXP (boolQuadEq_npHard K) hNPnotSubexp
  let q : ℕ := Nat.ceil (2 / δ₀) + 2
  have hq2 : 2 ≤ q := by dsimp [q]; omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_inv : (1 : ℝ) / (q : ℝ) < δ₀ / 2 := by
    have h1 : 2 / δ₀ < (q : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by dsimp [q]; push_cast; linarith)
    rw [div_lt_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 := mul_lt_mul_of_pos_right h1 hδ₀
    rw [div_mul_cancel₀ _ hδ₀.ne'] at h2
    linarith
  let c : ℝ := 1 / (4 * (q : ℝ))
  have hc_pos : 0 < c := div_pos zero_lt_one (by positivity)
  obtain ⟨N_min, hNmin32, hNmin_ge⟩ := exists_Nmin_div_log_ge_one hc_pos
  let D_min : ℕ := Nat.log 2 N_min + 2
  have hDmin_pow : N_min ≤ 2 ^ D_min :=
    (Nat.lt_pow_succ_log_self (by omega : 1 < 2) N_min).le.trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  refine ⟨c, hc_pos, fun hP => hQ_not ?_⟩
  let encF := encBoolQuadSystem (encFinField K)
  let encI := encMatrixSubspaceInstance (encFinField K)
  let dFn : BoolQuadSystem K → ℕ := fun F => D_min + rootQ q (normalizeQuadVarCount F + 2)
  have hdFn : ComputableInPolyTime dFn encF encUnary :=
    ComputableInPolyTime.unary_add' (.const D_min)
      (computableInPolyTime_rootQ q
        (ComputableInPolyTime.unary_add' (computableInPolyTime_normalizeQuadVarCount K) (.const 2)))
  have harg : ComputableInPolyTime
      (fun p : BoolQuadSystem K × ℕ => (p.1, (dFn p.1, p.2)))
      (encPair encF encUnary) (encPair encF (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.fst encF encUnary).prod
      ((hdFn.comp (ComputableInPolyTime.fst encF encUnary)).prod
        (ComputableInPolyTime.snd encF encUnary))
  have hbase : ComputableInPolyTime
      (fun p : BoolQuadSystem K × ℕ => buildMomentInstance K p.1 (dFn p.1) p.2)
      (encPair encF encUnary) encI :=
    ((computableInPolyTime_buildMomentInstance K).comp harg).of_enc_eq fun _ => rfl
  have hf_pad : ComputableInPolyTime
      (fun p : BoolQuadSystem K × ℕ =>
        padInstanceTo K N_min (buildMomentInstance K p.1 (dFn p.1) p.2))
      (encPair encF encUnary) encI :=
    ((computableInPolyTime_padInstanceTo K N_min).comp hbase).of_enc_eq fun _ => rfl
  have hν : ComputableInPolyTime (momentPadExp dFn) encF encUnary := by
    have h2d := ComputableInPolyTime.unary_add' hdFn hdFn
    have hlog := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_log_two.comp
        (ComputableInPolyTime.unary_add' (computableInPolyTime_normalizeQuadVarCount K)
          (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.const 1)
    exact (ComputableInPolyTime.unary_mul' h2d hlog).of_enc_eq fun F => by
      simp [momentPadExp_eq_mul, two_mul]
  obtain ⟨C, D, hg⟩ := hf_pad.exists_computableInO_pad hν
  let g : BoolQuadSystem K → MatrixSubspaceInstance K := fun F =>
    padInstanceTo K N_min (buildMomentInstance K F (dFn F) (2 ^ momentPadExp dFn F))
  have hd_ge1 : ∀ F, 1 ≤ dFn F := fun F => Nat.le_add_left 1 _
  have hyes : ∀ F ∈ BoolQuadEq K, g F ∈ (gapMinRank K
      (fun N => c * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)))).yes := fun F hF =>
    padInstanceTo_completeness N_min
      (buildMomentInstance_completeness hF (hd_ge1 F) (pow_le_two_pow_momentPadExp dFn F))
  have hno : ∀ F ∉ BoolQuadEq K, g F ∈ (gapMinRank K
      (fun N => c * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)))).no := by
    intro F hF
    set n := normalizeQuadVarCount F
    set d := dFn F
    set N := (g F).dim
    have hN_ge : N_min ≤ N := by dsimp only [N, g]; rw [dim_padInstanceTo]; exact le_max_left _ _
    have hN32 : 32 ≤ N := hNmin32.trans hN_ge
    refine ⟨hNmin_ge N hN_ge, fun A hA hA0 => ?_⟩
    have hrk := padInstanceTo_soundness N_min
      (buildMomentInstance_soundness hF (hd_ge1 F) (pow_le_two_pow_momentPadExp dFn F)) A hA hA0
    have hN_le : N ≤ (n + 2) ^ d := by
      have hbase_le := (dim_buildMomentInstance_le K F (pow_le_two_pow_momentPadExp dFn F)).trans
        (max_le_max_left 32
          ((card_subsetsLE_le n d).trans (Nat.pow_le_pow_left (show n + 1 ≤ n + 2 by omega) d)))
      have hNmin_le : N_min ≤ (n + 2) ^ d := by
        calc N_min ≤ 2 ^ D_min := hDmin_pow
          _ ≤ (n + 2) ^ D_min := Nat.pow_le_pow_left (by omega) D_min
          _ ≤ (n + 2) ^ d := Nat.pow_le_pow_right (by omega) (Nat.le_add_right D_min _)
      have h32_le : 32 ≤ (n + 2) ^ d := hNmin32.trans hNmin_le
      rw [show N = max N_min (buildMomentInstance K F d (2 ^ momentPadExp dFn F)).dim from
        dim_padInstanceTo K N_min _]
      exact max_le hNmin_le (hbase_le.trans (max_le h32_le le_rfl))
    have hlogN_e : Real.exp 1 < Real.log (N : ℝ) :=
      exp_one_lt_log_32.trans_le (Real.log_le_log (by norm_num) (Nat.cast_le.2 hN32))
    have hlog_n2_pos : 0 < Real.log ((n : ℝ) + 2) :=
      Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    let U : ℝ := 2 * (d : ℝ) * Real.log ((n : ℝ) + 2)
    have hlogN_le_U : Real.log (N : ℝ) ≤ U := by
      have h1 := log_le_mul_log_of_le_pow (by omega : 0 < N) hN_le
      dsimp [U]; nlinarith
    have hU_ge : ((n : ℝ) + 2) ^ ((1 : ℝ) / (q : ℝ)) < U := by
      have hd_gt : ((n : ℝ) + 2) ^ ((1 : ℝ) / (q : ℝ)) < (d : ℝ) := by
        have h1 : ((n : ℝ) + 2) ^ ((1 : ℝ) / (q : ℝ)) < (rootQ q (n + 2) : ℝ) := by
          simpa using rpow_inv_lt_rootQ (by omega : 1 ≤ q) (n + 2)
        have h2 : (rootQ q (n + 2) : ℝ) ≤ (d : ℝ) :=
          Nat.cast_le.2 (Nat.le_add_left (rootQ q (n + 2)) D_min)
        exact lt_of_lt_of_le h1 h2
      have h2ln := one_lt_two_mul_log_add_two n
      have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (hd_ge1 F)
      dsimp [U]; nlinarith
    have hlogU_ge : (1 / (q : ℝ)) * Real.log ((n : ℝ) + 2) ≤ Real.log U := by
      have h1 := Real.log_le_log (by positivity) hU_ge.le
      rwa [Real.log_rpow (by positivity)] at h1
    have hlogU_pos : 0 < Real.log U :=
      lt_of_lt_of_le (mul_pos (div_pos zero_lt_one hq_pos) hlog_n2_pos) hlogU_ge
    have hmono := div_log_mono hlogN_e.le hlogN_le_U
    have hdiv_le : U / Real.log U ≤ 2 * (q : ℝ) * (d : ℝ) := by
      rw [div_le_iff₀ hlogU_pos]
      have h1 := mul_le_mul_of_nonneg_left hlogU_ge
        (show (0 : ℝ) ≤ 2 * (q : ℝ) * (d : ℝ) by positivity)
      have h2 : 2 * (q : ℝ) * (d : ℝ) * (1 / (q : ℝ) * Real.log ((n : ℝ) + 2)) = U := by
        dsimp [U]; field_simp
      linarith
    have hγ_lt : c * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) < (d : ℝ) := by
      rw [mul_div_assoc]
      have h1 := mul_le_mul_of_nonneg_left (hmono.trans hdiv_le) hc_pos.le
      have h2 : c * (2 * (q : ℝ) * (d : ℝ)) = (d : ℝ) / 2 := by dsimp [c]; field_simp; ring
      have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (hd_ge1 F)
      linarith
    exact lt_trans hγ_lt (Nat.cast_lt.2 hrk)
  exact mem_DTIME_subexp_of_pad_reduction hP hg hyes hno (by omega : 1 ≤ q) (by linarith)
    (C_ν := 4 * ((D_min + 2 : ℕ) : ℝ)) fun F => by
      set m := (encF F).length
      have hn_le : normalizeQuadVarCount F ≤ m := normalizeQuadVarCount_le_enc F
      have hr_le : (dFn F : ℝ) ≤ ((D_min + 2 : ℕ) : ℝ) * ((m : ℝ) + 2) ^ ((1 : ℝ) / (q : ℝ)) := by
        have h1 := rootQ_le_rpow_inv_add_one (by omega : 1 ≤ q) (normalizeQuadVarCount F + 2)
        have h2 : ((normalizeQuadVarCount F + 2 : ℕ) : ℝ) ≤ (m : ℝ) + 2 := by
          have := (Nat.cast_le (α := ℝ)).2 (Nat.add_le_add_right hn_le 2)
          simpa [Nat.cast_add] using this
        have h3 := Real.rpow_le_rpow (by positivity) h2 (div_pos zero_lt_one hq_pos).le
        have h4 : (1 : ℝ) ≤ ((m : ℝ) + 2) ^ ((1 : ℝ) / (q : ℝ)) :=
          Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) m])
            (div_pos zero_lt_one hq_pos).le
        dsimp [dFn]; push_cast; nlinarith
      have hlg_m : Nat.log 2 (normalizeQuadVarCount F + 1) + 1 ≤ Nat.log 2 (m + 2) + 1 :=
        Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
      have h1 : (momentPadExp dFn F : ℝ) ≤
          2 * (dFn F : ℝ) * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) := by
        have := (Nat.cast_le (α := ℝ)).2 (Nat.mul_le_mul_left (2 * dFn F) hlg_m)
        simpa [momentPadExp_eq_mul, Nat.cast_mul] using this
      have hmul := mul_le_mul hr_le (natLog2_add_one_le_real m) (Nat.cast_nonneg _) (by positivity)
      linarith

/-! ### 4. Unconditional non-degenerate joint-hypothesis witnesses -/

/-- Unconditional non-degenerate witness that the YES and NO promise sets of `gapMinRank (ZMod 2)`
and the characteristic-2 reduction are non-empty on non-trivial formulas and subspaces
(`dim ≥ 32`). -/
theorem gapMinRank_nonvacuity_witness :
    ∃ (I_yes I_no : MatrixSubspaceInstance (ZMod 2)),
      32 ≤ I_yes.dim ∧ 32 ≤ I_no.dim ∧
      I_yes ∈ (gapMinRank (ZMod 2) (fun _ => (2 : ℝ))).yes ∧
      I_no ∈ (gapMinRank (ZMod 2) (fun _ => (2 : ℝ))).no := by
  let φ_yes : CNF ℕ := [[(0, true), (1, false)], [(1, true)]]
  let φ_no : CNF ℕ := [[(0, true)], [(0, false)]]
  let d := char2Degree (Module.finrank (ZMod 2) (ZMod 2) * 2)
  let I_yes := buildChar2Instance (ZMod 2) φ_yes d ((normalizeCNFVarCount φ_yes + 2) ^ d)
  let I_no := buildChar2Instance (ZMod 2) φ_no d ((normalizeCNFVarCount φ_no + 2) ^ d)
  have hsat : φ_yes ∈ ThreeSAT := ⟨by decide, ⟨fun _ => true, by decide⟩⟩
  have hunsat : φ_no ∉ ThreeSAT := by
    rintro ⟨_, σ, hσ⟩
    have h1 : σ 0 = true := by
      simpa [Clause.eval, Literal.eval] using
        (CNF.eval_eq_true_iff σ φ_no).1 hσ [(0, true)] (by simp [φ_no])
    have h2 : (!σ 0) = true := by
      simpa [Clause.eval, Literal.eval] using
        (CNF.eval_eq_true_iff σ φ_no).1 hσ [(0, false)] (by simp [φ_no])
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hd4 : 4 ∣ d := four_dvd_char2Degree _
  have hd_ge : 4 ≤ d := (by omega : 4 ≤ 8).trans (eight_le_char2Degree _)
  refine ⟨I_yes, I_no, dim_buildChar2Instance_ge _ _ _ _, dim_buildChar2Instance_ge _ _ _ _,
    buildChar2Instance_completeness hsat hd_ge le_rfl, ⟨by norm_num, fun A hA hA0 => ?_⟩⟩
  dsimp only
  exact_mod_cast buildChar2Instance_soundness hunsat hd4 le_rfl le_rfl A hA hA0

end Papers.arxiv_2605_11545
