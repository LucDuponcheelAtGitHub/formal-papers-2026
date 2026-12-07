module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25391.GWTreeMessageDefs
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2610_25391.GWBlockMessageLp
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Independence.InfinitePi

/-!
# Block-Tree Message Exponential Moments (`prop:block-message-bound` Part 3)

Formalizes the power-series majorant operators (`psMulE`, `psPowE`, `psExpE`, `psEvalE`,
`psTail1`), coefficient-wise one-step moment recursions for the truncated block-tree messages
`X_h` and `Y_h`, and finiteness of frontier-weighted cumulative-cost exponential moments
supporting `prop:block-message-bound` (part 3) for `arXiv:2610.25391v2`.

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

- `Papers.arxiv_2610_25391.psMulE`, `Papers.arxiv_2610_25391.psPowE`,
  `Papers.arxiv_2610_25391.psExpE`, `Papers.arxiv_2610_25391.psEvalE`,
  `Papers.arxiv_2610_25391.psTail1`: `ℝ≥0∞`-valued formal power-series operations and frontier
  product inequality (`lintegral_psExpE_sum_frontier`).
- `Papers.arxiv_2610_25391.blockMsgTerm1`, `Papers.arxiv_2610_25391.blockMsgTermGen`,
  `Papers.arxiv_2610_25391.lintegral_psExpE_X_compl_le`,
  `Papers.arxiv_2610_25391.lintegral_psExpE_Y_compl_le`,
  `Papers.arxiv_2610_25391.lintegral_psExpE_XY_mark_le`,
  `Papers.arxiv_2610_25391.lintegral_cumCost_mul_psPowE_lt_top`: one-step coefficient
  recursions and finiteness bounds for `prop:block-message-bound` (part 3).

## Source correspondence

`appendix/Poisson-estimation.tex` (`arXiv:2610.25391v2`, lines
278–688).
-/

public section

namespace Papers.arxiv_2610_25391

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat Topology

/-! ### 1. Coefficient-Wise Exponential Power-Series Majorant Helpers -/

section BlockExponentialMoments

/-- Cauchy product of `ℝ≥0∞`-valued formal power series `f` and `g`. -/
noncomputable def psMulE (f g : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range (n + 1), f i * g (n - i)

/-- Definitional equation for `psMulE`. -/
lemma psMulE_def (f g : ℕ → ℝ≥0∞) (n : ℕ) :
    psMulE f g n = ∑ i ∈ Finset.range (n + 1), f i * g (n - i) := by rfl

/-- `k`-th Cauchy power of an `ℝ≥0∞`-valued formal power series `f`. -/
noncomputable def psPowE (f : ℕ → ℝ≥0∞) : ℕ → ℕ → ℝ≥0∞
  | 0 => fun n ↦ if n = 0 then 1 else 0
  | k + 1 => psMulE f (psPowE f k)

/-- Zero-power case of `psPowE`. -/
lemma psPowE_zero (f : ℕ → ℝ≥0∞) (n : ℕ) :
    psPowE f 0 n = if n = 0 then 1 else 0 := by rfl

/-- Successor-power case of `psPowE`. -/
lemma psPowE_succ (f : ℕ → ℝ≥0∞) (k : ℕ) :
    psPowE f (k + 1) = psMulE f (psPowE f k) := by rfl

/-- Exponential Taylor coefficient sequence `x^n / n!` in `ℝ≥0∞`. -/
noncomputable def psExpE (x : ℝ) (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (x ^ n / (n ! : ℝ))

/-- Definitional equation for `psExpE`. -/
lemma psExpE_def (x : ℝ) (n : ℕ) :
    psExpE x n = ENNReal.ofReal (x ^ n / (n ! : ℝ)) := by rfl

/-- Evaluation `∑' n, f n * s ^ n` of an `ℝ≥0∞`-valued formal power series at `s : ℝ≥0∞`. -/
noncomputable def psEvalE (f : ℕ → ℝ≥0∞) (s : ℝ≥0∞) : ℝ≥0∞ := ∑' n : ℕ, f n * s ^ n

/-- Definitional equation for `psEvalE`. -/
lemma psEvalE_def (f : ℕ → ℝ≥0∞) (s : ℝ≥0∞) :
    psEvalE f s = ∑' n : ℕ, f n * s ^ n := by rfl

/-- Coefficient-wise monotonicity of the Cauchy product `psMulE`. -/
lemma psMulE_mono {f₁ f₂ g₁ g₂ : ℕ → ℝ≥0∞} (hf : ∀ n, f₁ n ≤ f₂ n)
    (hg : ∀ n, g₁ n ≤ g₂ n) (n : ℕ) : psMulE f₁ g₁ n ≤ psMulE f₂ g₂ n :=
  Finset.sum_le_sum fun _ _ ↦ mul_le_mul' (hf _) (hg _)

/-- Commutativity of the Cauchy product `psMulE`. -/
lemma psMulE_comm (f g : ℕ → ℝ≥0∞) : psMulE f g = psMulE g f := funext fun n ↦ by
  rw [psMulE, psMulE, ← Finset.sum_flip]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), mul_comm]

/-- Associativity of the Cauchy product `psMulE`. -/
lemma psMulE_assoc (f g h : ℕ → ℝ≥0∞) (n : ℕ) :
    psMulE (psMulE f g) h n = psMulE f (psMulE g h) n := by
  simp only [psMulE, Finset.sum_mul, Finset.mul_sum]; symm
  calc ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1), f i * (g j * h (n - i - j))
      = ∑ p ∈ (Finset.range (n + 1)).sigma (fun i ↦ Finset.range (n - i + 1)),
          f p.1 * g p.2 * h (n - (p.1 + p.2)) := by
        rw [Finset.sum_sigma']
        refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Nat.sub_sub, mul_assoc]
    _ = ∑ q ∈ (Finset.range (n + 1)).sigma (fun k ↦ Finset.range (k + 1)),
          f q.2 * g (q.1 - q.2) * h (n - q.1) := by
        refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
        · rintro ⟨i, j⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
        · rintro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ heq
          simp only [Sigma.mk.inj_iff] at heq; obtain ⟨_, rfl⟩ := heq; congr 1; omega
        · rintro ⟨k, i⟩ hq
          simp only [Finset.mem_sigma, Finset.mem_range] at hq
          have hik : i ≤ k := Nat.lt_succ_iff.mp hq.2
          exact ⟨⟨i, k - i⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
            Sigma.ext (Nat.add_sub_of_le hik) (by simp)⟩
        · rintro ⟨i, j⟩ _; simp
    _ = ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1), f i * g (k - i) * h (n - k) := by
        symm; exact Finset.sum_sigma' _ _ _

/-- First-order residual bound for `psPowE (A + B) N` in terms of `psPowE A N` and `B`. -/
lemma psPowE_add_le (A B : ℕ → ℝ≥0∞) :
    ∀ N n : ℕ, psPowE (fun k ↦ A k + B k) N n ≤
      psPowE A N n + (N : ℝ≥0∞) * psMulE B (psPowE (fun k ↦ A k + B k) (N - 1)) n
  | 0, _ => by simp [psPowE]
  | 1, n => by
    simp only [psPowE, psMulE, Nat.cast_one, one_mul, Nat.sub_self]
    rw [Finset.sum_eq_single n (fun i hi _ ↦ by
          have := Finset.mem_range.mp hi; simp [show n - i ≠ 0 by omega]) (by simp),
      Finset.sum_eq_single n (fun i hi _ ↦ by
          have := Finset.mem_range.mp hi; simp [show n - i ≠ 0 by omega]) (by simp),
      Finset.sum_eq_single n (fun i hi _ ↦ by
          have := Finset.mem_range.mp hi; simp [show n - i ≠ 0 by omega]) (by simp)]
    simp
  | N + 2, n => by
    let S := fun k ↦ A k + B k
    have ih := psPowE_add_le A B (N + 1)
    have h1 : psPowE S (N + 2) n =
        psMulE A (psPowE S (N + 1)) n + psMulE B (psPowE S (N + 1)) n := by
      simp only [psPowE, psMulE, S, add_mul, Finset.sum_add_distrib]
    rw [h1]
    refine (add_le_add (psMulE_mono (fun _ ↦ le_rfl) ih n) le_rfl).trans ?_
    have hdist : psMulE A (fun m ↦ psPowE A (N + 1) m +
        ((N + 1 : ℕ) : ℝ≥0∞) * psMulE B (psPowE S (N + 1 - 1)) m) n =
        psPowE A (N + 2) n + ((N + 1 : ℕ) : ℝ≥0∞) * psMulE A (psMulE B (psPowE S N)) n := by
      simp only [psPowE, psMulE, Nat.add_sub_cancel, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_left_comm]
    rw [hdist, add_assoc]; refine add_le_add le_rfl ?_
    have h2 : psMulE A (psMulE B (psPowE S N)) n ≤ psMulE B (psPowE S (N + 1)) n := by
      rw [← psMulE_assoc, psMulE_comm A B, psMulE_assoc]
      exact psMulE_mono (fun _ ↦ le_rfl)
        (fun m ↦ psMulE_mono (fun k ↦ le_self_add) (fun _ ↦ le_rfl) m) n
    calc ((N + 1 : ℕ) : ℝ≥0∞) * psMulE A (psMulE B (psPowE S N)) n + psMulE B (psPowE S (N + 1)) n
        ≤ ((N + 1 : ℕ) : ℝ≥0∞) * psMulE B (psPowE S (N + 1)) n +
            1 * psMulE B (psPowE S (N + 1)) n := by
          rw [one_mul]; exact add_le_add (mul_le_mul_right h2 _) le_rfl
      _ = ((N + 2 : ℕ) : ℝ≥0∞) * psMulE B (psPowE S (N + 1)) n := by
          rw [← add_mul]; norm_cast

/-- Multiplicativity of formal series evaluation `psEvalE` under `psMulE`. -/
lemma psEvalE_psMulE (f g : ℕ → ℝ≥0∞) (s : ℝ≥0∞) :
    psEvalE (psMulE f g) s = psEvalE f s * psEvalE g s := by
  let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun p := (p.2.val, p.1 - p.2.val)
      invFun q := ⟨q.1 + q.2, ⟨q.1, by omega⟩⟩
      left_inv := fun ⟨n, ⟨i, hi⟩⟩ ↦ Sigma.ext (by dsimp; omega)
        ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl)
      right_inv := fun ⟨i, j⟩ ↦ Prod.ext rfl (by dsimp; omega) }
  calc psEvalE (psMulE f g) s
      = ∑' n : ℕ, ∑' i : Fin (n + 1),
          (f i.val * s ^ i.val) * (g (n - i.val) * s ^ (n - i.val)) :=
        tsum_congr fun n ↦ by
          rw [psMulE, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range, tsum_fintype]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show s ^ n = s ^ i.val * s ^ (n - i.val) by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]]
          ring
    _ = ∑' p : (Σ n : ℕ, Fin (n + 1)),
          (f p.2.val * s ^ p.2.val) * (g (p.1 - p.2.val) * s ^ (p.1 - p.2.val)) :=
        (tsum_sigma (f := fun (n : ℕ) (i : Fin (n + 1)) ↦
          (f i.val * s ^ i.val) * (g (n - i.val) * s ^ (n - i.val)))).symm
    _ = ∑' q : ℕ × ℕ, (f q.1 * s ^ q.1) * (g q.2 * s ^ q.2) :=
        Equiv.tsum_eq e fun q ↦ (f q.1 * s ^ q.1) * (g q.2 * s ^ q.2)
    _ = psEvalE f s * psEvalE g s := by
        rw [tsum_prod']; simp_rw [ENNReal.tsum_mul_left]; rw [ENNReal.tsum_mul_right]; rfl

/-- Evaluation of `psPowE f k` at `s` equals `(psEvalE f s) ^ k`. -/
lemma psEvalE_psPowE (f : ℕ → ℝ≥0∞) (s : ℝ≥0∞) :
    ∀ k : ℕ, psEvalE (psPowE f k) s = (psEvalE f s) ^ k
  | 0 => by
    simp only [psPowE, psEvalE, pow_zero, ite_mul, one_mul, zero_mul]
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn])]; simp
  | k + 1 => by rw [psPowE, psEvalE_psMulE, psEvalE_psPowE f s k, pow_succ']

/-- Evaluation of `psExpE x` at `ENNReal.ofReal s` equals `ENNReal.ofReal (Real.exp (s * x))`. -/
lemma psEvalE_psExpE {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    psEvalE (psExpE x) (ENNReal.ofReal s) = ENNReal.ofReal (Real.exp (s * x)) := by
  have hsum : HasSum (fun n : ℕ ↦ (x ^ n / (n ! : ℝ)) * s ^ n) (Real.exp (s * x)) := by
    simpa [Real.exp_eq_exp_ℝ, mul_pow, div_mul_eq_mul_div, mul_comm s x] using
      NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (s * x)
  rw [psEvalE, ← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable]
  exact tsum_congr fun n ↦ by
    rw [psExpE, ← ENNReal.ofReal_pow hs, ← ENNReal.ofReal_mul (by positivity)]

/-- Exponential Cauchy product identity `psExpE (x + y) = psMulE (psExpE x) (psExpE y)`. -/
lemma psExpE_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    psExpE (x + y) n = psMulE (psExpE x) (psExpE y) n := by
  simp only [psExpE, psMulE, add_pow, div_eq_mul_inv, Finset.sum_mul]
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity)]; refine congrArg ENNReal.ofReal ?_
  have h1 : (n.choose i : ℝ) * (i ! : ℝ) * ((n - i)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast
      Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have : ((n - i)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  field_simp
  calc x ^ i * y ^ (n - i) * (n.choose i : ℝ) * (i ! : ℝ) * ((n - i)! : ℝ)
      = x ^ i * y ^ (n - i) * ((n.choose i : ℝ) * (i ! : ℝ) * ((n - i)! : ℝ)) := by ring
    _ = x ^ i * y ^ (n - i) * (n ! : ℝ) := by rw [h1]

/-- Measurability of `fun a ↦ psExpE (f a) n` for measurable `f`. -/
lemma measurable_psExpE {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) (n : ℕ) : Measurable (fun a ↦ psExpE (f a) n) :=
  ENNReal.measurable_ofReal.comp ((hf.pow_const n).div_const _)

/-- Frontier product inequality for Taylor coefficients of `∑ u ∈ S, V (y u)` under an i.i.d.
product measure. -/
lemma lintegral_psExpE_sum_frontier {ι : Type*} (P : Measure MarkedBlockTree)
    [IsProbabilityMeasure P] {V : MarkedBlockTree → ℝ} (hVm : Measurable V)
    (hV0 : ∀ q, 0 ≤ V q) {Φ : ℕ → ℝ≥0∞}
    (hVΦ : ∀ k : ℕ, ∫⁻ q, psExpE (V q) k ∂P ≤ Φ k) (S : Finset ι) :
    ∀ n : ℕ, ∫⁻ y : ι → MarkedBlockTree, psExpE (∑ u ∈ S, V (y u)) n
        ∂Measure.infinitePi (fun _ : ι ↦ P) ≤ psPowE Φ S.card n := by
  classical
  induction S using Finset.induction_on with
  | empty => intro n; cases n <;> simp [psExpE, psPowE]
  | @insert u S hu ih =>
    intro n
    have hVsum : Measurable (fun y : ι → MarkedBlockTree ↦ ∑ w ∈ S, V (y w)) :=
      Finset.measurable_sum S fun w _ ↦ hVm.comp (measurable_pi_apply w)
    have hrew : (fun y : ι → MarkedBlockTree ↦ psExpE (∑ w ∈ insert u S, V (y w)) n) =
        fun y ↦ ∑ i ∈ Finset.range (n + 1),
          psExpE (V (y u)) i * psExpE (∑ w ∈ S, V (y w)) (n - i) := funext fun y ↦ by
      rw [Finset.sum_insert hu, psExpE_add (hV0 _) (Finset.sum_nonneg fun _ _ ↦ hV0 _)]; rfl
    rw [hrew, lintegral_finsetSum (f := fun i (y : ι → MarkedBlockTree) ↦
        psExpE (V (y u)) i * psExpE (∑ w ∈ S, V (y w)) (n - i)) _
        fun i _ ↦ ((measurable_psExpE hVm i).comp (measurable_pi_apply u)).mul
          (measurable_psExpE hVsum (n - i)), Finset.card_insert_of_notMem hu, psPowE, psMulE]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hind := (TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : ι ↦ P) (Set.disjoint_singleton_left.mpr (Finset.mem_coe.not.mpr hu))).comp
      ((measurable_psExpE hVm i).comp (measurable_pi_apply ⟨u, Set.mem_singleton u⟩))
      (measurable_psExpE (Finset.measurable_sum S.attach fun w _ ↦
        hVm.comp (measurable_pi_apply (⟨w.1, w.2⟩ : ↥(S : Set ι)))) (n - i))
    have hind' :
        (fun y : ι → MarkedBlockTree ↦ psExpE (V (y u)) i) ⟂ᵢ[Measure.infinitePi fun _ ↦ P]
        (fun y ↦ psExpE (∑ w ∈ S, V (y w)) (n - i)) := by
      have h2 : ((fun a : ↥(S : Set ι) → MarkedBlockTree ↦
          psExpE (∑ j ∈ S.attach, V (a ⟨j.1, j.2⟩)) (n - i)) ∘ fun x ↦ (S : Set ι).domRestrict x) =
          fun y : ι → MarkedBlockTree ↦ psExpE (∑ w ∈ S, V (y w)) (n - i) :=
        funext fun y ↦ congrArg (psExpE · (n - i)) (Finset.sum_attach S fun w ↦ V (y w))
      simpa [Function.comp_def] using h2 ▸ hind
    have hmul_eq :
        ∫⁻ y : ι → MarkedBlockTree,
          psExpE (V (y u)) i * psExpE (∑ w ∈ S, V (y w)) (n - i) ∂Measure.infinitePi (fun _ ↦ P) =
        ∫⁻ y : ι → MarkedBlockTree,
          ((fun z : ι → MarkedBlockTree ↦ psExpE (V (z u)) i) *
            fun z : ι → MarkedBlockTree ↦ psExpE (∑ w ∈ S, V (z w)) (n - i)) y
          ∂Measure.infinitePi (fun _ ↦ P) := rfl
    have heval : ∫⁻ y : ι → MarkedBlockTree, psExpE (V (y u)) i ∂Measure.infinitePi (fun _ ↦ P) =
        ∫⁻ q, psExpE (V q) i ∂P := by
      have hm := (measurePreserving_eval_infinitePi (fun _ : ι ↦ P) u).map_eq
      calc ∫⁻ y : ι → MarkedBlockTree, psExpE (V (y u)) i ∂Measure.infinitePi (fun _ ↦ P)
          = ∫⁻ q, psExpE (V q) i ∂(Measure.infinitePi (fun _ : ι ↦ P)).map (Function.eval u) :=
            (lintegral_map (measurable_psExpE hVm i) (measurable_pi_apply u)).symm
        _ = ∫⁻ q, psExpE (V q) i ∂P := by rw [hm]
    rw [hmul_eq, lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      (f := fun z : ι → MarkedBlockTree ↦ psExpE (V (z u)) i)
      (g := fun z : ι → MarkedBlockTree ↦ psExpE (∑ w ∈ S, V (z w)) (n - i))
      ((measurable_psExpE hVm i).comp (measurable_pi_apply u)) (measurable_psExpE hVsum (n - i))
      hind', heval]
    exact mul_le_mul' (hVΦ i) (ih (n - i))

end BlockExponentialMoments

/-! ### 2. Coefficient-Wise Message Recursions and Exponential Moment Bounds -/

section BlockMessageExponential

/-- Discrete measurable space on `List ℕ`. -/
local instance instMeasurableSpaceListNatExp2 : MeasurableSpace (List ℕ) := ⊤
local instance instDiscreteMeasurableSpaceListNatExp2 : DiscreteMeasurableSpace (List ℕ) :=
  ⟨fun _ ↦ trivial⟩

/-- Measurability of `fun p : MarkedBlockTree ↦ blockTreeMsgX α D R L_b p.1 p.2`. -/
@[fun_prop]
theorem measurable_blockTreeMsgX (α : ℝ) (D R L_b : ℕ) :
    Measurable (fun p : MarkedBlockTree ↦ blockTreeMsgX α D R L_b p.1 p.2) := by
  simp_rw [blockTreeMsgX_def]
  exact Measurable.iSup fun h ↦
    ENNReal.measurable_ofReal.comp (measurable_blockTreeMsgCutX α D R L_b h)

/-- Measurability of `fun p : MarkedBlockTree ↦ blockTreeMsgY α D R L_b p.1 p.2`. -/
@[fun_prop]
theorem measurable_blockTreeMsgY (α : ℝ) (D R L_b : ℕ) :
    Measurable (fun p : MarkedBlockTree ↦ blockTreeMsgY α D R L_b p.1 p.2) := by
  simp_rw [blockTreeMsgY_def]
  exact Measurable.iSup fun h ↦
    ENNReal.measurable_ofReal.comp (measurable_blockTreeMsgCutY α D R L_b h)

/-- Tail power series removing the degree-0 constant term. -/
def psTail1 (f : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := if n = 0 then 0 else f n

/-- Definitional equation for `psTail1`. -/
lemma psTail1_def (f : ℕ → ℝ≥0∞) (n : ℕ) :
    psTail1 f n = if n = 0 then 0 else f n := by rfl

/-- Degree-0 evaluation of `psTail1` vanishes. -/
@[simp]
lemma psTail1_zero (f : ℕ → ℝ≥0∞) : psTail1 f 0 = 0 := by rfl

/-- Coefficient-wise domination `psTail1 f n ≤ f n`. -/
lemma psTail1_le (f : ℕ → ℝ≥0∞) (n : ℕ) : psTail1 f n ≤ f n := by
  dsimp only [psTail1]; split_ifs <;> simp

/-- Monotonicity of `psTail1` in the power-series coefficients. -/
lemma psTail1_mono {f g : ℕ → ℝ≥0∞} (h : ∀ n, f n ≤ g n) (n : ℕ) :
    psTail1 f n ≤ psTail1 g n := by
  dsimp only [psTail1]; split_ifs <;> simp [h]

/-- Monotonicity of `psPowE` in the base power series. -/
lemma psPowE_mono {f₁ f₂ : ℕ → ℝ≥0∞} (hf : ∀ n, f₁ n ≤ f₂ n) :
    ∀ k n, psPowE f₁ k n ≤ psPowE f₂ k n
  | 0, _ => le_rfl
  | k + 1, n => psMulE_mono hf (psPowE_mono hf k) n

/-- Constant coefficient of `psPowE f k` equals `1` when `f 0 = 1`. -/
lemma psPowE_zero_eq_one {f : ℕ → ℝ≥0∞} (hf0 : f 0 = 1) :
    ∀ k : ℕ, psPowE f k 0 = 1
  | 0 => by simp [psPowE]
  | k + 1 => by simp [psPowE, psMulE, hf0, psPowE_zero_eq_one hf0 k]

/-- Degree-`k` congruence of `psPowE` when the base series agree through degree `k`. -/
lemma psPowE_congr_le {f₁ f₂ : ℕ → ℝ≥0∞} :
    ∀ k N : ℕ, (∀ m ≤ k, f₁ m = f₂ m) → psPowE f₁ N k = psPowE f₂ N k
  | _, 0, _ => rfl
  | k, N + 1, h => by
    simp only [psPowE, psMulE]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [h i hik, psPowE_congr_le (k - i) N fun m hm ↦ h m (hm.trans (Nat.sub_le k i))]

/-- Degree-`n` decomposition of `psMulE B (psPowE (A + B) (N - 1))` isolating the linear term
`B n` from strictly lower-degree terms `B_prev`. -/
lemma psPowE_add_step_eq {A B : ℕ → ℝ≥0∞} (hA0 : A 0 = 1) {P n : ℕ}
    (hB_low : ∀ k ≤ P, B k = 0) (N : ℕ) :
    let B_prev := fun k ↦ if k < n then B k else 0
    psMulE B (psPowE (fun k ↦ A k + B k) (N - 1)) n =
      B n + psMulE B_prev (psTail1 (psPowE (fun k ↦ A k + B_prev k) (N - 1))) n := by
  intro B_prev
  have hAB0 : (fun k ↦ A k + B k) 0 = 1 := by simp [hA0, hB_low 0 (Nat.zero_le P)]
  rw [psMulE, Finset.sum_range_succ, Nat.sub_self, psPowE_zero_eq_one hAB0 (N - 1), mul_one,
    add_comm]
  congr 1
  rw [psMulE, Finset.sum_range_succ, Nat.sub_self, psTail1_zero, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i < n := Finset.mem_range.mp hi
  by_cases hi0 : i = 0
  · subst hi0; simp [hB_low 0 (Nat.zero_le P), B_prev]
  · have hni_lt : n - i < n := Nat.sub_lt (by omega) (Nat.pos_of_ne_zero hi0)
    have hni_ne : n - i ≠ 0 := by omega
    simp only [B_prev, hin, ↓reduceIte, psTail1, hni_ne]
    congr 1; exact psPowE_congr_le (n - i) (N - 1) fun m hm ↦ by
      simp [show m < n from lt_of_le_of_lt hm hni_lt]

/-- Scaling property `psExpE (c * x) n = (ENNReal.ofReal c)^n * psExpE x n` for `0 ≤ c`. -/
lemma psExpE_mul_nonneg {c x : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    psExpE (c * x) n = (ENNReal.ofReal c) ^ n * psExpE x n := by
  simp only [psExpE, mul_pow, mul_div_assoc]
  rw [ENNReal.ofReal_mul (pow_nonneg hc n), ENNReal.ofReal_pow hc]

/-- Monotonicity of `psExpE x n` for `0 ≤ x ≤ y`. -/
lemma psExpE_mono {x y : ℝ} (hxy : x ≤ y) (hx : 0 ≤ x) (n : ℕ) :
    psExpE x n ≤ psExpE y n :=
  ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy n) (by positivity))

private lemma range_fold_max_pow_le' (m : ℕ) {f : ℕ → ℝ} (hf : ∀ i ∈ Finset.range m, 0 ≤ f i)
    {p : ℕ} (hp : 1 ≤ p) :
    ((Finset.range m).fold max (0 : ℝ) f) ^ p ≤ ∑ i ∈ Finset.range m, f i ^ p := by
  induction m with
  | zero => simp [show p ≠ 0 by omega]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self]
    have hfm := hf m (Finset.mem_range.mpr (Nat.lt_succ_self m))
    have hfold_nn : 0 ≤ (Finset.range m).fold max (0 : ℝ) f :=
      (Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl)
    refine (?_ : _ ≤ ((Finset.range m).fold max (0 : ℝ) f) ^ p + f m ^ p).trans (add_le_add
      (ih fun i hi ↦ hf i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))
      le_rfl)
    rcases le_total (f m) ((Finset.range m).fold max (0 : ℝ) f) with hle | hle
    · rw [max_eq_right hle]; exact le_add_of_nonneg_right (pow_nonneg hfm p)
    · rw [max_eq_left hle]; exact le_add_of_nonneg_left (pow_nonneg hfold_nn p)

private lemma mul_fold_max_range {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (f : ℕ → ℝ) :
    β * (Finset.range m).fold max (0 : ℝ) f =
      (Finset.range m).fold max (0 : ℝ) (fun i ↦ β * f i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self,
      mul_max_of_nonneg _ _ hβ, ih]

private lemma psExpE_fold_max_le {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) {f : ℕ → ℝ}
    (hf : ∀ i ∈ Finset.range m, 0 ≤ f i) (n : ℕ) :
    psExpE (β * (Finset.range m).fold max (0 : ℝ) f) n ≤
      (if n = 0 then 1 else 0) + ∑ i ∈ Finset.range m, psTail1 (psExpE (β * f i)) n := by
  cases n with
  | zero => simp [psExpE, psTail1]
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, psTail1, mul_fold_max_range hβ, psExpE]
    refine (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (range_fold_max_pow_le' m (fun i hi ↦ mul_nonneg hβ (hf i hi)) (Nat.succ_pos n))
      (by positivity))).trans_eq ?_
    rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun i hi ↦ div_nonneg
      (pow_nonneg (mul_nonneg hβ (hf i hi)) _) (Nat.cast_nonneg _)]

/-- Additivity of `psEvalE` in the power series argument. -/
lemma psEvalE_add (f g : ℕ → ℝ≥0∞) (s : ℝ≥0∞) :
    psEvalE (fun n ↦ f n + g n) s = psEvalE f s + psEvalE g s := by
  simp only [psEvalE, add_mul, tsum_add]

/-- Splitting `psEvalE f s` into constant term `f 0` and tail `psEvalE (psTail1 f) s`. -/
lemma psEvalE_psTail1 (f : ℕ → ℝ≥0∞) (s : ℝ≥0∞) :
    psEvalE f s = f 0 + psEvalE (psTail1 f) s := by
  rw [psEvalE, tsum_eq_add_tsum_ite (0 : ℕ), pow_zero, mul_one]
  congr 1; exact tsum_congr fun n ↦ by dsimp only [psTail1]; split_ifs with hn <;> simp [hn]

/-- Evaluation of `psTail1 f` when `f 0 = 1` and `psEvalE f (ENNReal.ofReal s) = ENNReal.ofReal y`
for `1 ≤ y`. -/
lemma psEvalE_psTail1_of_one {f : ℕ → ℝ≥0∞} (hf0 : f 0 = 1) {s y : ℝ}
    (hy : 1 ≤ y) (hfe : psEvalE f (ENNReal.ofReal s) = ENNReal.ofReal y) :
    psEvalE (psTail1 f) (ENNReal.ofReal s) = ENNReal.ofReal (y - 1) := by
  have h1 := psEvalE_psTail1 f (ENNReal.ofReal s)
  rw [hf0, hfe] at h1
  have h2 : (1 : ℝ≥0∞) + ENNReal.ofReal (y - 1) = ENNReal.ofReal y := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr hy),
      add_sub_cancel]
  exact add_right_injective_of_ne_top (1 : ℝ≥0∞) ENNReal.one_ne_top (h1.symm.trans h2.symm)

/-- Evaluation of `psTail1 (psExpE x)` at `ENNReal.ofReal s` equals
`ENNReal.ofReal (exp (s * x) - 1)`. -/
lemma psEvalE_psTail1_exp {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    psEvalE (psTail1 (psExpE x)) (ENNReal.ofReal s) = ENNReal.ofReal (Real.exp (s * x) - 1) :=
  psEvalE_psTail1_of_one (by simp [psExpE]) (Real.one_le_exp (mul_nonneg hs hx))
    (psEvalE_psExpE hx hs)

/-- Evaluation of `psTail1 (psPowE f N)` at `ENNReal.ofReal s`. -/
lemma psEvalE_psTail1_pow {f : ℕ → ℝ≥0∞} (hf0 : f 0 = 1) {s y : ℝ}
    (hy : 1 ≤ y) (hfe : psEvalE f (ENNReal.ofReal s) = ENNReal.ofReal y) (N : ℕ) :
    psEvalE (psTail1 (psPowE f N)) (ENNReal.ofReal s) = ENNReal.ofReal (y ^ N - 1) :=
  psEvalE_psTail1_of_one (psPowE_zero_eq_one hf0 N) (one_le_pow₀ hy)
    (by rw [psEvalE_psPowE, hfe, ← ENNReal.ofReal_pow (zero_le_one.trans hy)])

private lemma blockCumCost_treeOfPref (a : ℝ) {j k : ℕ} (hjk : j ≤ k) (p : MarkedBlockTree) :
    blockCumCost a j (treeOfPref k (blockPref k p)) = blockCumCost a j p.1 := by
  rw [blockCumCost_def, blockCumCost_def]; congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : m + 1 ≤ k := by rw [Finset.mem_range] at hm; omega
  have hg (r : ℕ) (hr : r ≤ k) :
      ulamHarrisGenSize (treeOfPref k (blockPref k p)) r = ulamHarrisGenSize p.1 r := by
    rw [ulamHarrisGenSize_apply, ulamHarrisGenSize_apply]
    exact congrArg Finset.card (ulamHarrisGenFinset_congr_of_length_lt (n := r) fun w hw ↦ by
      simp [treeOfPref_def, show w.length < k by omega, blockPref_def])
  rw [hg m (by omega), hg (m + 1) hm1]

private lemma sum_ulamHarrisGenFinset_eq_sum_prefGenFinset (j : ℕ) (p : MarkedBlockTree)
    (V : MarkedBlockTree → ℝ) :
    ∑ u ∈ ulamHarrisGenFinset p.1 j, V (ulamHarrisShift u p.1, fun w ↦ p.2 (u ++ w)) =
      ∑ u ∈ prefGenFinset j (blockPref j p), V (blockSub j p u) := by
  have hcongr : ulamHarrisGenFinset (treeOfPref j (blockPref j p)) j = ulamHarrisGenFinset p.1 j :=
    ulamHarrisGenFinset_congr_of_length_lt fun u hu ↦ by simp [treeOfPref_def, hu, blockPref_def]
  rw [prefGenFinset_def, hcongr, toFrontierFinset_def,
    Finset.sum_biUnion (toFrontierFinset_disj j _)]
  exact Finset.sum_congr rfl fun u hu ↦ by simp [(mem_ulamHarrisGenFinset.mp hu).1, blockSub_def]

/-- First-level block-message power-series recursion term for `X_h` on `(blockNearMarkEvent)ᶜ`. -/
noncomputable def blockMsgTerm1 (μ_Z : Measure ℕ) (δ : unitInterval) (α : ℝ)
    (D R L_b : ℕ) (A : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  let P_blk := markedBlockTreeMeasure μ_Z δ
  let a := blockCostScale α D R
  let β := blockDecay α L_b
  ∫⁻ p, psExpE (a * (1 + (p.1 [] : ℝ))) n ∂P_blk +
    ∑ r ∈ Finset.range n,
      (∫⁻ p, psExpE (a * (1 + (p.1 [] : ℝ))) r * (p.1 [] : ℝ≥0∞) ∂P_blk) *
        (ENNReal.ofReal β) ^ (n - r) * A (n - r)

/-- Definitional equation for `blockMsgTerm1`. -/
lemma blockMsgTerm1_def (μ_Z : Measure ℕ) (δ : unitInterval) (α : ℝ)
    (D R L_b : ℕ) (A : ℕ → ℝ≥0∞) (n : ℕ) :
    blockMsgTerm1 μ_Z δ α D R L_b A n =
      ∫⁻ p, psExpE (blockCostScale α D R * (1 + (p.1 [] : ℝ))) n ∂markedBlockTreeMeasure μ_Z δ +
        ∑ r ∈ Finset.range n,
          (∫⁻ p, psExpE (blockCostScale α D R * (1 + (p.1 [] : ℝ))) r * (p.1 [] : ℝ≥0∞)
              ∂markedBlockTreeMeasure μ_Z δ) *
            (ENNReal.ofReal (blockDecay α L_b)) ^ (n - r) * A (n - r) := by rfl

/-- Generation-`k` block-message power-series recursion term over event `E`. -/
noncomputable def blockMsgTermGen (μ_Z : Measure ℕ) (δ : unitInterval) (α : ℝ)
    (D R k : ℕ) (E : Set MarkedBlockTree) (A : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  let P_blk := markedBlockTreeMeasure μ_Z δ
  let a := blockCostScale α D R
  ∑ r ∈ Finset.range (n + 1),
    ∫⁻ p, E.indicator (fun q ↦
      psExpE (blockCumCost a k q.1) r * psPowE A (ulamHarrisGenSize q.1 k) (n - r)) p ∂P_blk

/-- Definitional equation for `blockMsgTermGen`. -/
lemma blockMsgTermGen_def (μ_Z : Measure ℕ) (δ : unitInterval) (α : ℝ)
    (D R k : ℕ) (E : Set MarkedBlockTree) (A : ℕ → ℝ≥0∞) (n : ℕ) :
    blockMsgTermGen μ_Z δ α D R k E A n =
      ∑ r ∈ Finset.range (n + 1),
        ∫⁻ p, E.indicator (fun q ↦
          psExpE (blockCumCost (blockCostScale α D R) k q.1) r *
            psPowE A (ulamHarrisGenSize q.1 k) (n - r)) p ∂markedBlockTreeMeasure μ_Z δ := by rfl

private lemma lintegral_psExpE_sum_frontier_block (μ_Z : Measure ℕ) [IsProbabilityMeasure μ_Z]
    (δ : unitInterval) (k j : ℕ) {F : (PrefixDom j → ℕ × Bool) → ℝ≥0∞} (hF : Measurable F)
    {V : MarkedBlockTree → ℝ} (hVm : Measurable V) (hV0 : ∀ q, 0 ≤ V q)
    {Φ : ℕ → ℝ≥0∞} (hVΦ : ∀ m, ∫⁻ q, psExpE (V q) m ∂markedBlockTreeMeasure μ_Z δ ≤ Φ m) :
    ∫⁻ p, F (blockPref j p) * psExpE (∑ u ∈ ulamHarrisGenFinset p.1 j,
        V (ulamHarrisShift u p.1, fun w ↦ p.2 (u ++ w))) k ∂markedBlockTreeMeasure μ_Z δ ≤
      ∫⁻ p, F (blockPref j p) * psPowE Φ (ulamHarrisGenSize p.1 j) k
        ∂markedBlockTreeMeasure μ_Z δ := by
  let P_blk := markedBlockTreeMeasure μ_Z δ
  let G : Finset (FrontierDom j) × (FrontierDom j → MarkedBlockTree) → ℝ≥0∞ :=
    fun q ↦ psExpE (∑ u ∈ q.1, V (q.2 u)) k
  have hGm : Measurable G := measurable_from_prod_countable_right fun s ↦
    measurable_psExpE (Finset.measurable_sum s fun u _ ↦ hVm.comp (measurable_pi_apply u)) k
  have hrew (p : MarkedBlockTree) :
      psExpE (∑ u ∈ ulamHarrisGenFinset p.1 j,
          V (ulamHarrisShift u p.1, fun w ↦ p.2 (u ++ w))) k =
        G (prefGenFinset j (blockPref j p), blockSub j p) := by
    dsimp only [G]; rw [sum_ulamHarrisGenFinset_eq_sum_prefGenFinset]
  simp_rw [hrew]
  rw [splitAtDepth_pref_sub μ_Z δ j hF (Φ := fun s y ↦ G (s, y)) hGm]
  refine lintegral_mono fun p ↦ mul_le_mul' le_rfl ?_
  have hbd := lintegral_psExpE_sum_frontier P_blk hVm hV0 hVΦ (prefGenFinset j (blockPref j p)) k
  rwa [card_prefGenFinset] at hbd

private lemma measurable_frontier_psExpE (k j : ℕ) {V : MarkedBlockTree → ℝ} (hVm : Measurable V) :
    Measurable (fun p : MarkedBlockTree ↦ psExpE (∑ u ∈ ulamHarrisGenFinset p.1 j,
      V (ulamHarrisShift u p.1, fun z ↦ p.2 (u ++ z))) k) := by
  let G : Finset (FrontierDom j) × (FrontierDom j → MarkedBlockTree) → ℝ≥0∞ :=
    fun z ↦ psExpE (∑ u ∈ z.1, V (z.2 u)) k
  have hG : Measurable G := measurable_from_prod_countable_right fun s ↦
    measurable_psExpE (Finset.measurable_sum s fun u _ ↦ hVm.comp (measurable_pi_apply u)) k
  rw [show (fun p : MarkedBlockTree ↦ psExpE (∑ u ∈ ulamHarrisGenFinset p.1 j,
        V (ulamHarrisShift u p.1, fun z ↦ p.2 (u ++ z))) k) =
      fun p ↦ G (prefGenFinset j (blockPref j p), blockSub j p) from funext fun p ↦
    congrArg (psExpE · k) (sum_ulamHarrisGenFinset_eq_sum_prefGenFinset j p V)]
  exact hG.comp (((measurable_prefGenFinset j).comp (measurable_blockPref j)).prodMk
    (measurable_blockSub j))

/-- One-step coefficient recursion bound for `X_{h+1}` on `(blockNearMarkEvent)ᶜ`. -/
lemma lintegral_psExpE_X_compl_le (μ_Z : Measure ℕ) [IsProbabilityMeasure μ_Z]
    (δ : unitInterval) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (D R L_b h : ℕ)
    {A : ℕ → ℝ≥0∞}
    (hA : ∀ m, ∫⁻ q, psExpE (blockTreeMsgCutX α D R L_b h q.1 q.2) m
      ∂markedBlockTreeMeasure μ_Z δ ≤ A m) (n : ℕ) :
    ∫⁻ p, (blockNearMarkEventᶜ).indicator (fun q ↦
        psExpE (blockTreeMsgCutX α D R L_b (h + 1) q.1 q.2) n) p
      ∂markedBlockTreeMeasure μ_Z δ ≤ blockMsgTerm1 μ_Z δ α D R L_b A n := by
  let a := blockCostScale α D R
  let β := blockDecay α L_b
  have ha : 0 ≤ a := (blockCostScale_pos hα1 D R).le
  have hβ : 0 ≤ β := pow_nonneg hα0 L_b
  have hpt (p : MarkedBlockTree) :
      (blockNearMarkEventᶜ).indicator (fun q ↦
          psExpE (blockTreeMsgCutX α D R L_b (h + 1) q.1 q.2) n) p ≤
        psExpE (a * (1 + (p.1 [] : ℝ))) n +
          ∑ r ∈ Finset.range n, psExpE (a * (1 + (p.1 [] : ℝ))) r *
            ((ENNReal.ofReal β) ^ (n - r) *
              ∑ u ∈ ulamHarrisGenFinset p.1 1, psExpE (blockTreeMsgCutX α D R L_b h
                (ulamHarrisShift u p.1) (fun z ↦ p.2 (u ++ z))) (n - r)) := by
    by_cases hp : p ∈ blockNearMarkEvent
    · simp only [Set.mem_compl_iff, hp, not_true_eq_false, Set.indicator_of_notMem,
        not_false_eq_true, zero_le]
    · simp only [Set.mem_compl_iff, hp, not_false_eq_true, Set.indicator_of_mem]
      have hcut := blockTreeMsgCutX_compl_le hα0 hα1 D R L_b (h + 1) hp
      simp only [Nat.add_sub_cancel] at hcut
      refine (psExpE_mono hcut (blockTreeMsgCut_nonneg hα0 hα1 D R L_b _ _ _ _ _) n).trans ?_
      rw [psExpE_add (mul_nonneg ha (by positivity))
        (mul_nonneg hβ ((Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl))) n]
      refine (psMulE_mono (fun _ ↦ le_rfl) (psExpE_fold_max_le hβ (p.1 [])
        (f := fun i ↦ blockTreeMsgCutX α D R L_b h
          (ulamHarrisShift [i] p.1) (fun z ↦ p.2 ([i] ++ z)))
        (fun _ _ ↦ blockTreeMsgCut_nonneg hα0 hα1 D R L_b _ _ _ _ _)) n).trans_eq ?_
      rw [psMulE, Finset.sum_range_succ, Nat.sub_self]
      simp only [↓reduceIte, psTail1_zero, Finset.sum_const_zero, add_zero, mul_one]
      rw [add_comm]; congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hnr : n - r ≠ 0 := by rw [Finset.mem_range] at hr; omega
      simp only [hnr, ↓reduceIte, zero_add, psTail1]
      rw [ulamHarrisGenFinset_succ, ulamHarrisGenFinset_zero, Finset.singleton_biUnion]
      simp_rw [List.nil_append]
      rw [Finset.sum_image (fun _ _ _ _ heq ↦ List.singleton_inj.mp heq)]
      congr 1; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ psExpE_mul_nonneg hβ (n - r)
  have hm_cost (r : ℕ) : Measurable (fun p : MarkedBlockTree ↦
      psExpE (a * (1 + (p.1 [] : ℝ))) r) :=
    measurable_psExpE (measurable_const.mul (measurable_const.add
      ((measurable_of_countable _).comp ((measurable_pi_apply []).comp measurable_fst)))) r
  have hm_sum (r : ℕ) : Measurable (fun p : MarkedBlockTree ↦
      ∑ u ∈ ulamHarrisGenFinset p.1 1, psExpE (blockTreeMsgCutX α D R L_b h
        (ulamHarrisShift u p.1) (fun z ↦ p.2 (u ++ z))) r) := by
    let G : Finset (FrontierDom 1) × (FrontierDom 1 → MarkedBlockTree) → ℝ≥0∞ :=
      fun z ↦ ∑ u ∈ z.1, psExpE (blockTreeMsgCutX α D R L_b h (z.2 u).1 (z.2 u).2) r
    have hG : Measurable G := measurable_from_prod_countable_right fun s ↦
      Finset.measurable_sum s fun u _ ↦
        (measurable_psExpE (measurable_blockTreeMsgCutX α D R L_b h) r).comp
          (measurable_pi_apply u)
    rw [show (fun p : MarkedBlockTree ↦ ∑ u ∈ ulamHarrisGenFinset p.1 1,
          psExpE (blockTreeMsgCutX α D R L_b h (ulamHarrisShift u p.1) (fun z ↦ p.2 (u ++ z))) r) =
        fun p ↦ G (prefGenFinset 1 (blockPref 1 p), blockSub 1 p) from funext fun p ↦ by
      have hcongr : ulamHarrisGenFinset (treeOfPref 1 (blockPref 1 p)) 1 =
          ulamHarrisGenFinset p.1 1 :=
        ulamHarrisGenFinset_congr_of_length_lt fun u hu ↦ by
          simp [treeOfPref_def, hu, blockPref_def]
      dsimp only [G]; rw [prefGenFinset_def, hcongr, toFrontierFinset_def,
        Finset.sum_biUnion (toFrontierFinset_disj 1 _)]
      exact Finset.sum_congr rfl fun u hu ↦ by
        simp [(mem_ulamHarrisGenFinset.mp hu).1, blockSub_def]]
    exact hG.comp (((measurable_prefGenFinset 1).comp (measurable_blockPref 1)).prodMk
      (measurable_blockSub 1))
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left (hm_cost n), lintegral_finsetSum (Finset.range n)
    (f := fun r (p : MarkedBlockTree) ↦ psExpE (a * (1 + (p.1 [] : ℝ))) r *
      ((ENNReal.ofReal β) ^ (n - r) * ∑ u ∈ ulamHarrisGenFinset p.1 1,
        psExpE (blockTreeMsgCutX α D R L_b h (ulamHarrisShift u p.1)
          (fun z ↦ p.2 (u ++ z))) (n - r)))
    fun r _ ↦ (hm_cost r).mul (measurable_const.mul (hm_sum (n - r)))]
  refine add_le_add le_rfl (Finset.sum_le_sum fun r _ ↦ ?_)
  let F₁ : (PrefixDom 1 → ℕ × Bool) → ℝ≥0∞ :=
    fun x ↦ psExpE (a * (1 + ((x ⟨[], Nat.zero_lt_one⟩).1 : ℝ))) r
  have hF₁ : Measurable F₁ := measurable_psExpE (measurable_const.mul (measurable_const.add
    ((measurable_of_countable _).comp
      (measurable_fst.comp (measurable_pi_apply (⟨[], Nat.zero_lt_one⟩ : PrefixDom 1)))))) r
  have hrew_prod (p : MarkedBlockTree) :
      psExpE (a * (1 + (p.1 [] : ℝ))) r * ((ENNReal.ofReal β) ^ (n - r) *
          ∑ u ∈ ulamHarrisGenFinset p.1 1, psExpE (blockTreeMsgCutX α D R L_b h
            (ulamHarrisShift u p.1) (fun z ↦ p.2 (u ++ z))) (n - r)) =
        (ENNReal.ofReal β) ^ (n - r) * (F₁ (blockPref 1 p) *
          ∑ u ∈ ulamHarrisGenFinset p.1 1, psExpE (blockTreeMsgCutX α D R L_b h
            (ulamHarrisShift u p.1) (fun z ↦ p.2 (u ++ z))) (n - r)) := by
    simp only [F₁, blockPref_def]; ring
  simp_rw [hrew_prod]
  rw [lintegral_const_mul' ((ENNReal.ofReal β) ^ (n - r)) _
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    lintegral_pref_sum_sub μ_Z δ 1 hF₁ (measurable_psExpE (measurable_blockTreeMsgCutX α D R L_b h)
      (n - r))]
  simp only [F₁, blockPref_def, ulamHarrisGenSize_one]
  rw [← mul_assoc, mul_comm ((ENNReal.ofReal β) ^ (n - r))]
  exact mul_le_mul' le_rfl (hA (n - r))

/-- One-step coefficient recursion bound for `Y_{h+1}` on `(blockNearMarkEvent)ᶜ`. -/
lemma lintegral_psExpE_Y_compl_le (μ_Z : Measure ℕ) [IsProbabilityMeasure μ_Z]
    (δ : unitInterval) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (D R L_b h : ℕ)
    {A : ℕ → ℝ≥0∞}
    (hA : ∀ m, ∫⁻ q, psExpE (blockTreeMsgCutX α D R L_b (h + 1 - 2) q.1 q.2) m
      ∂markedBlockTreeMeasure μ_Z δ ≤ A m) (n : ℕ) :
    ∫⁻ p, (blockNearMarkEventᶜ).indicator (fun q ↦
        psExpE (blockTreeMsgCutY α D R L_b (h + 1) q.1 q.2) n) p
      ∂markedBlockTreeMeasure μ_Z δ ≤ blockMsgTermGen μ_Z δ α D R 2 Set.univ A n := by
  let a := blockCostScale α D R
  have ha : 0 ≤ a := (blockCostScale_pos hα1 D R).le
  let F₂ (r : ℕ) : (PrefixDom 2 → ℕ × Bool) → ℝ≥0∞ :=
    fun x ↦ psExpE (blockCumCost a 2 (treeOfPref 2 x)) r
  have hF₂ (r : ℕ) : Measurable (F₂ r) :=
    measurable_psExpE ((measurable_blockCumCost a 2).comp (measurable_treeOfPref 2)) r
  have hpt (p : MarkedBlockTree) :
      (blockNearMarkEventᶜ).indicator (fun q ↦
          psExpE (blockTreeMsgCutY α D R L_b (h + 1) q.1 q.2) n) p ≤
        ∑ r ∈ Finset.range (n + 1), F₂ r (blockPref 2 p) *
          psExpE (∑ u ∈ ulamHarrisGenFinset p.1 2, blockTreeMsgCutX α D R L_b (h + 1 - 2)
            (ulamHarrisShift u p.1) (fun z ↦ p.2 (u ++ z))) (n - r) := by
    by_cases hp : p ∈ blockNearMarkEvent
    · simp [hp]
    · simp only [Set.mem_compl_iff, hp, not_false_eq_true, Set.indicator_of_mem, F₂,
        blockCumCost_treeOfPref a le_rfl p]
      refine (psExpE_mono (blockTreeMsgCutY_compl_le hα0 hα1 D R L_b (h + 1) hp)
        (blockTreeMsgCut_nonneg hα0 hα1 D R L_b _ _ _ _ _) n).trans_eq ?_
      exact psExpE_add (blockCumCost_nonneg ha 2 p.1) (Finset.sum_nonneg fun _ _ ↦
        blockTreeMsgCut_nonneg hα0 hα1 D R L_b _ _ _ _ _) n
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum (Finset.range (n + 1)) (f := fun r (p : MarkedBlockTree) ↦
      F₂ r (blockPref 2 p) * psExpE (∑ u ∈ ulamHarrisGenFinset p.1 2,
        blockTreeMsgCutX α D R L_b (h + 1 - 2) (ulamHarrisShift u p.1)
          (fun z ↦ p.2 (u ++ z))) (n - r))
    fun r _ ↦ ((hF₂ r).comp (measurable_blockPref 2)).mul
      (measurable_frontier_psExpE (n - r) 2
        (V := fun q ↦ blockTreeMsgCutX α D R L_b (h + 1 - 2) q.1 q.2)
        (measurable_blockTreeMsgCutX α D R L_b (h + 1 - 2)))]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  refine (lintegral_psExpE_sum_frontier_block μ_Z δ (n - r) 2 (hF₂ r)
    (V := fun q ↦ blockTreeMsgCutX α D R L_b (h + 1 - 2) q.1 q.2)
    (measurable_blockTreeMsgCutX α D R L_b (h + 1 - 2))
    (fun _ ↦ blockTreeMsgCut_nonneg hα0 hα1 D R L_b _ _ _ _ _) hA).trans_eq ?_
  exact lintegral_congr fun p ↦ by
    simp only [Set.indicator_univ, F₂, blockCumCost_treeOfPref a le_rfl p, a]

/-- One-step coefficient recursion bound for `X_{h+1}` and `Y_{h+1}` on `blockNearMarkEvent`. -/
lemma lintegral_psExpE_XY_mark_le (μ_Z : Measure ℕ) [IsProbabilityMeasure μ_Z]
    (δ : unitInterval) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (D R L_b h : ℕ)
    {B : ℕ → ℝ≥0∞}
    (hB : ∀ m, ∫⁻ q, psExpE (blockTreeMsgCutY α D R L_b (h + 1 - 3) q.1 q.2) m
      ∂markedBlockTreeMeasure μ_Z δ ≤ B m) (n : ℕ) :
    ∫⁻ p, blockNearMarkEvent.indicator (fun q ↦
        psExpE (blockTreeMsgCutX α D R L_b (h + 1) q.1 q.2) n) p
      ∂markedBlockTreeMeasure μ_Z δ ≤ blockMsgTermGen μ_Z δ α D R 3 blockNearMarkEvent B n ∧
    ∫⁻ p, blockNearMarkEvent.indicator (fun q ↦
        psExpE (blockTreeMsgCutY α D R L_b (h + 1) q.1 q.2) n) p
      ∂markedBlockTreeMeasure μ_Z δ ≤ blockMsgTermGen μ_Z δ α D R 3 blockNearMarkEvent B n := by
  classical
  let P_blk := markedBlockTreeMeasure μ_Z δ
  let a := blockCostScale α D R
  have ha : 0 ≤ a := (blockCostScale_pos hα1 D R).le
  let F₃ (r : ℕ) : (PrefixDom 3 → ℕ × Bool) → ℝ≥0∞ :=
    fun x ↦ if nearMarkPref3 x then psExpE (blockCumCost a 3 (treeOfPref 3 x)) r else 0
  have hF₃ (r : ℕ) : Measurable (F₃ r) :=
    Measurable.ite measurable_nearMarkPref3
      (measurable_psExpE ((measurable_blockCumCost a 3).comp (measurable_treeOfPref 3)) r)
      measurable_const
  have hpt (p : MarkedBlockTree) :
      blockNearMarkEvent.indicator (fun q ↦
          psExpE (blockTreeMsgCutY α D R L_b (h + 1) q.1 q.2) n) p ≤
        ∑ r ∈ Finset.range (n + 1), F₃ r (blockPref 3 p) *
          psExpE (∑ u ∈ ulamHarrisGenFinset p.1 3, blockTreeMsgCutY α D R L_b (h + 1 - 3)
            (ulamHarrisShift u p.1) (fun z ↦ p.2 (u ++ z))) (n - r) := by
    by_cases hp : p ∈ blockNearMarkEvent
    · have hp3 : nearMarkPref3 (blockPref 3 p) := (mem_blockNearMarkEvent_iff_pref3 p).mp hp
      simp only [hp, Set.indicator_of_mem, F₃, hp3, ↓reduceIte,
        blockCumCost_treeOfPref a le_rfl p]
      refine (psExpE_mono (blockTreeMsgCutY_le_depthThree hα0 hα1 D R L_b (h + 1) p.1 p.2)
        (blockTreeMsgCut_nonneg hα0 hα1 D R L_b _ _ _ _ _) n).trans_eq ?_
      exact psExpE_add (blockCumCost_nonneg ha 3 p.1) (Finset.sum_nonneg fun _ _ ↦
        blockTreeMsgCut_nonneg hα0 hα1 D R L_b _ _ _ _ _) n
    · have hp3 : ¬ nearMarkPref3 (blockPref 3 p) := mt (mem_blockNearMarkEvent_iff_pref3 p).mpr hp
      simp [hp, F₃, hp3]
  have hY : ∫⁻ p, blockNearMarkEvent.indicator (fun q ↦
        psExpE (blockTreeMsgCutY α D R L_b (h + 1) q.1 q.2) n) p ∂P_blk ≤
      blockMsgTermGen μ_Z δ α D R 3 blockNearMarkEvent B n := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_finsetSum (Finset.range (n + 1)) (f := fun r (p : MarkedBlockTree) ↦
        F₃ r (blockPref 3 p) * psExpE (∑ u ∈ ulamHarrisGenFinset p.1 3,
          blockTreeMsgCutY α D R L_b (h + 1 - 3) (ulamHarrisShift u p.1)
            (fun z ↦ p.2 (u ++ z))) (n - r))
      fun r _ ↦ ((hF₃ r).comp (measurable_blockPref 3)).mul
        (measurable_frontier_psExpE (n - r) 3
          (V := fun q ↦ blockTreeMsgCutY α D R L_b (h + 1 - 3) q.1 q.2)
          (measurable_blockTreeMsgCutY α D R L_b (h + 1 - 3)))]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    refine (lintegral_psExpE_sum_frontier_block μ_Z δ (n - r) 3 (hF₃ r)
      (V := fun q ↦ blockTreeMsgCutY α D R L_b (h + 1 - 3) q.1 q.2)
      (measurable_blockTreeMsgCutY α D R L_b (h + 1 - 3))
      (fun _ ↦ blockTreeMsgCut_nonneg hα0 hα1 D R L_b _ _ _ _ _) hB).trans_eq ?_
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ blockNearMarkEvent
    · have hp3 : nearMarkPref3 (blockPref 3 p) := (mem_blockNearMarkEvent_iff_pref3 p).mp hp
      simp only [hp, Set.indicator_of_mem, F₃, hp3, ↓reduceIte,
        blockCumCost_treeOfPref a le_rfl p, a]
    · have hp3 : ¬ nearMarkPref3 (blockPref 3 p) := mt (mem_blockNearMarkEvent_iff_pref3 p).mpr hp
      simp [hp, F₃, hp3]
  refine ⟨(lintegral_mono fun p ↦ Set.indicator_le_indicator ?_).trans hY, hY⟩
  have hXY : blockTreeMsgCutX α D R L_b (h + 1) p.1 p.2 ≤
      blockTreeMsgCutY α D R L_b (h + 1) p.1 p.2 :=
    blockTreeMsgCut_mono_local_bad hα0 hα1 D R L_b p.1 p.1 p.2 p.2 false true [] (fun _ ↦ rfl)
      (fun w hb ↦ by
        rw [blockIsBad_eq_true_iff] at hb ⊢
        exact hb.imp (fun hc ↦ absurd hc.1 Bool.false_ne_true) id)
      (h + 1) []
  exact psExpE_mono hXY (blockTreeMsgCut_nonneg hα0 hα1 D R L_b _ _ _ _ _) n

private lemma psPowE_psExpE {c : ℝ} (hc : 0 ≤ c) :
    ∀ k n : ℕ, psPowE (psExpE c) k n = psExpE ((k : ℝ) * c) n
  | 0, n => by cases n <;> simp [psPowE, psExpE]
  | k + 1, n => by
    have ih : psPowE (psExpE c) k = psExpE ((k : ℝ) * c) :=
      funext (psPowE_psExpE hc k)
    rw [psPowE, ih, ← psExpE_add hc (mul_nonneg (Nat.cast_nonneg k) hc)]
    congr 2; push_cast; ring

private lemma psPowE_le_psExpE {H : ℕ → ℝ≥0∞} (hH0 : H 0 = 1) (m : ℕ)
    (hH : ∀ j ≤ m, H j ≠ ⊤) :
    ∃ c ≥ 1, ∀ k j : ℕ, j ≤ m → psPowE H k j ≤ psExpE ((k : ℝ) * c) j := by
  let c : ℝ := 1 + ∑ j ∈ Finset.Icc 1 m, (j ! : ℝ) * (H j).toReal
  have hc1 : 1 ≤ c := le_add_of_nonneg_right
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
  let H' : ℕ → ℝ≥0∞ := fun i ↦ if i ≤ m then H i else 0
  have hle (i : ℕ) : H' i ≤ psExpE c i := by
    dsimp only [H']; split_ifs with hi
    · cases i with
      | zero => simp [hH0, psExpE]
      | succ i =>
        have him : i + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, hi⟩
        have hterm : ((i + 1)! : ℝ) * (H (i + 1)).toReal ≤ c :=
          (Finset.single_le_sum (f := fun t ↦ (t ! : ℝ) * (H t).toReal)
            (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) him).trans
            (le_add_of_nonneg_left zero_le_one)
        have hpow : (H (i + 1)).toReal ≤ c ^ (i + 1) / ((i + 1)! : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)), mul_comm]
          exact hterm.trans (le_self_pow₀ hc1 (Nat.succ_ne_zero i))
        rw [← ENNReal.ofReal_toReal (hH (i + 1) hi)]
        exact ENNReal.ofReal_le_ofReal hpow
    · exact zero_le
  refine ⟨c, hc1, fun k j hj ↦ ?_⟩
  rw [psPowE_congr_le j k fun i hi ↦
    (ite_eq_left_iff.mpr fun hn ↦ absurd (hi.trans hj) hn).symm]
  exact (psPowE_mono hle k j).trans_eq (psPowE_psExpE (zero_le_one.trans hc1) k j)

private lemma integrable_pow_of_exp {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hfm : Measurable f) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun ω ↦ Real.exp (θ * f ω)) ν) (d : ℕ) :
    Integrable (fun ω ↦ f ω ^ d) ν := by
  refine (hint.const_mul ((d ! : ℝ) / θ ^ d)).mono' (hfm.pow_const d).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (hf0 ω) d), div_mul_eq_mul_div, le_div_iff₀ (pow_pos hθ d)]
  have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos d))).mp
    (mul_pow θ (f ω) d ▸ Real.pow_div_factorial_le_exp (θ * f ω) (mul_nonneg hθ.le (hf0 ω)) d)
  linarith [show (θ ^ d * f ω ^ d) * (d ! : ℝ) = f ω ^ d * (d ! : ℝ) * θ ^ d by ring]

private lemma lintegral_T3_pow_lt_top (μ_Z : Measure ℕ)
    (δ : unitInterval) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun ω ↦ Real.exp (θ * (ulamHarrisBallSize ω 3 : ℝ))) (gwTreeMeasure μ_Z))
    {C : ℝ} (hC : 0 ≤ C) (d : ℕ) :
    ∫⁻ p : MarkedBlockTree, ENNReal.ofReal (C * (ulamHarrisBallSize p.1 3 : ℝ) ^ d)
      ∂markedBlockTreeMeasure μ_Z δ < ⊤ := by
  have hint_d : Integrable (fun ω : List ℕ → ℕ ↦ (ulamHarrisBallSize ω 3 : ℝ) ^ d)
      (gwTreeMeasure μ_Z) :=
    integrable_pow_of_exp (fun _ ↦ Nat.cast_nonneg _) (by fun_prop) hθ hint d
  have hprod : Integrable (fun p : MarkedBlockTree ↦ C * (ulamHarrisBallSize p.1 3 : ℝ) ^ d)
      (markedBlockTreeMeasure μ_Z δ) := by
    rw [markedBlockTreeMeasure_def]
    exact (hint_d.const_mul C).comp_fst
      (ν := Measure.infinitePi fun _ : List ℕ ↦ bernoulliMeasure true false δ)
  exact (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦
    mul_nonneg hC (pow_nonneg (Nat.cast_nonneg _) d))).mp hprod.hasFiniteIntegral

/-- Finiteness of cumulative cost exponential moments weighted by frontier power-series powers. -/
lemma lintegral_cumCost_mul_psPowE_lt_top (μ_Z : Measure ℕ)
    (δ : unitInterval) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun ω ↦ Real.exp (θ * (ulamHarrisBallSize ω 3 : ℝ))) (gwTreeMeasure μ_Z))
    {a : ℝ} (ha : 0 ≤ a) {k : ℕ} (hk : k ≤ 3) {H : ℕ → ℝ≥0∞} (hH0 : H 0 = 1) (m : ℕ)
    (hH : ∀ j ≤ m, H j ≠ ⊤) (r : ℕ) :
    (∫⁻ p : MarkedBlockTree, psExpE (blockCumCost a k p.1) r *
      psPowE H (ulamHarrisGenSize p.1 k) m ∂markedBlockTreeMeasure μ_Z δ < ⊤) ∧
    (∫⁻ p : MarkedBlockTree, psExpE (blockCumCost a k p.1) r *
      ((ulamHarrisGenSize p.1 k : ℝ≥0∞) * psPowE H (ulamHarrisGenSize p.1 k - 1) m)
      ∂markedBlockTreeMeasure μ_Z δ < ⊤) := by
  obtain ⟨c, hc1, hHc⟩ := psPowE_le_psExpE hH0 m hH
  have hgen_le (p : MarkedBlockTree) : (ulamHarrisGenSize p.1 k : ℝ) ≤ ulamHarrisBallSize p.1 3 :=
    Nat.cast_le.mpr <| by
      rw [ulamHarrisBallSize_eq_sum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hcost_le (p : MarkedBlockTree) :
      blockCumCost a k p.1 ≤ 2 * a * (ulamHarrisBallSize p.1 3 : ℝ) :=
    blockCumCost_le_two_mul_ballSize ha hk p.1
  let K₁ : ℝ := (2 * a) ^ r / (r ! : ℝ) * (c ^ m / (m ! : ℝ))
  have h1 : ∀ p : MarkedBlockTree, psExpE (blockCumCost a k p.1) r *
      psPowE H (ulamHarrisGenSize p.1 k) m ≤
      ENNReal.ofReal (K₁ * (ulamHarrisBallSize p.1 3 : ℝ) ^ (r + m)) := fun p ↦ by
    refine (mul_le_mul' (psExpE_mono (hcost_le p) (blockCumCost_nonneg ha k p.1) r)
      ((hHc _ m le_rfl).trans (psExpE_mono (mul_le_mul_of_nonneg_right (hgen_le p)
        (by positivity)) (by positivity) m))).trans_eq ?_
    rw [psExpE_def, psExpE_def, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; simp only [mul_pow, pow_add, K₁]; ring
  have h2 : ∀ p : MarkedBlockTree, psExpE (blockCumCost a k p.1) r *
      ((ulamHarrisGenSize p.1 k : ℝ≥0∞) * psPowE H (ulamHarrisGenSize p.1 k - 1) m) ≤
      ENNReal.ofReal (K₁ * (ulamHarrisBallSize p.1 3 : ℝ) ^ (r + 1 + m)) := fun p ↦ by
    refine (mul_le_mul' (psExpE_mono (hcost_le p) (blockCumCost_nonneg ha k p.1) r)
      (mul_le_mul' ((ENNReal.ofReal_natCast _).symm.trans_le
          (ENNReal.ofReal_le_ofReal (hgen_le p)))
        ((hHc _ m le_rfl).trans (psExpE_mono (mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr (Nat.sub_le _ 1)).trans (hgen_le p)) (by positivity))
          (by positivity) m)))).trans_eq ?_
    rw [psExpE_def, psExpE_def, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; simp only [mul_pow, pow_add, pow_one, K₁]; ring
  exact ⟨(lintegral_mono h1).trans_lt (lintegral_T3_pow_lt_top μ_Z δ hθ hint (by positivity) _),
    (lintegral_mono h2).trans_lt (lintegral_T3_pow_lt_top μ_Z δ hθ hint (by positivity) _)⟩

end BlockMessageExponential

end Papers.arxiv_2610_25391
