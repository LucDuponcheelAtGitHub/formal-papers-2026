module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Anzhi Sheng, Xin Mao, Can Chen,
   "Maximum-Entropy Random Walks on Hypergraphs", arXiv:2603.12098 (v2),
   https://arxiv.org/abs/2603.12098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12098.BroadcastSinkhorn
import Papers.arxiv_2603_12098.NonuniformBroadcastCounterexamples
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General-Arity Broadcasting Sinkhorn Linear Convergence and Mixed-Arity Witness

Formalizes global linear convergence (`broadcastSinkhorn_linear_convergence`) and induced projected
Markov kernel convergence (`broadcastSinkhorn_projectedKernel_tendsto`) for the repaired
broadcasting Sinkhorn-Schrodinger iteration `dampedSinkhornBroadcastStep` (`main.tex:395-477`,
`alg:sinkhorn-broadcast-nonuniform`, Proposition 3) for arbitrary maximum arity `K ≥ 2` and sparse
Slater-feasible reference tensor families `A` via finite-dimensional dual coordinate ascent,
together with the non-degenerate `K = 3, n = 3` loopless mixed-arity witness
`witnessBroadcastSinkhorn_mixed_arity`. All results use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2603_12098

open Finset BigOperators Matrix TauCeti

/-! ### Private Elementary Convexity, Pinsker, Sublevel, and Linear-Lift Lemmas -/

private lemma broadcastArityScale_nonneg_at {k n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    {A : CubicalTensor k n} (hA : IsNonnegTensor A) {u v : Fin n → ℝ} (hu : ∀ i, 0 < u i)
    (hv : ∀ i, 0 < v i) (j : Fin k → Fin n) :
    0 ≤ broadcastArityScale k n (broadcastPrior p A) u v j :=
  isNonnegTensor_iff.mp (isNonnegTensor_broadcastArityScale
    (isNonnegTensor_broadcastPrior (fun i ↦ (hp i).le) hA) (fun i ↦ (hu i).le) hv) j

private lemma card_receiverModes {k : ℕ} (hk : 0 < k) :
    #(Finset.univ.filter fun i : Fin k ↦ 0 < i.val) = k - 1 := by
  rw [show (Finset.univ.filter fun i : Fin k ↦ 0 < i.val) = Finset.univ.erase ⟨0, hk⟩ from by
      ext ⟨i, _⟩; simp [Fin.ext_iff]; omega,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

private lemma exp_convex_lower (a b : ℝ) : Real.exp a * (b - a) ≤ Real.exp b - Real.exp a := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b - a)) (Real.exp_pos a).le
  rw [← Real.exp_add, add_sub_cancel] at h; linarith

private lemma exp_strong_convex_lower {m a b : ℝ} (ha : m ≤ a) (hb : m ≤ b) :
    Real.exp a * (b - a) + Real.exp m / 2 * (b - a) ^ 2 ≤ Real.exp b - Real.exp a := by
  let φ : ℝ → ℝ := fun u ↦
    Real.exp u - Real.exp a - Real.exp a * (u - a) - Real.exp m / 2 * (u - a) ^ 2
  have hφ_d (u : ℝ) : HasDerivAt φ (Real.exp u - Real.exp a - Real.exp m * (u - a)) u := by
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp a * (x - a)) (Real.exp a) u := by
      simpa using ((hasDerivAt_id u).sub_const a).const_mul (Real.exp a)
    have hsq : HasDerivAt (fun x : ℝ ↦ (x - a) ^ 2) (2 * (u - a)) u := by
      simpa using ((hasDerivAt_id u).sub_const a).fun_pow 2
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.exp m / 2 * (x - a) ^ 2) (Real.exp m * (u - a)) u := by
      convert hsq.const_mul (Real.exp m / 2) using 1; ring
    exact (((Real.hasDerivAt_exp u).sub_const _).sub h2).sub h3
  have hφa : φ a = 0 := by simp [φ]
  have hφb : 0 ≤ φ b := by
    rcases le_total a b with hab | hba
    · have hmono := monotoneOn_of_deriv_nonneg (convex_Ici a)
        (fun u _ ↦ (hφ_d u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hφ_d u).differentiableAt.differentiableWithinAt) fun u hu ↦ by
          rw [(hφ_d u).deriv]
          have h1 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha)
            (sub_nonneg.mpr (Set.mem_Ici.mp (interior_subset hu)))
          linarith [exp_convex_lower a u]
      rw [← hφa]; exact hmono le_rfl hab hab
    · have hanti := antitoneOn_of_deriv_nonpos (convex_Icc m a)
        (fun u _ ↦ (hφ_d u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hφ_d u).differentiableAt.differentiableWithinAt) fun u hu ↦ by
          have huo := Set.mem_Icc.mp (interior_subset hu)
          rw [(hφ_d u).deriv]
          have h1 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr huo.1) (sub_nonneg.mpr huo.2)
          linarith [exp_convex_lower u a]
      rw [← hφa]; exact hanti ⟨hb, hba⟩ ⟨ha, le_rfl⟩ hba
  dsimp only [φ] at hφb; linarith

private lemma exp_lipschitz_le {M a b : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp b - Real.exp a| ≤ Real.exp M * |b - a| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
      abs_of_nonneg (sub_nonneg.mpr hab)]
    have h1 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (sub_nonneg.mpr hab)
    linarith [exp_convex_lower b a]
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hba)),
      abs_of_nonpos (sub_nonpos.mpr hba)]
    have h1 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (sub_nonneg.mpr hba)
    linarith [exp_convex_lower a b]

private lemma dual_sublevel_bounds {ι : Type*} [Fintype ι] [Nonempty ι]
    {w m0 : ι → ℝ} (hw : ∀ e, 0 < w e) (hm0 : ∀ e, 0 < m0 e) (B : ℝ) :
    ∃ t_min t_max : ℝ, ∀ t : ι → ℝ,
      (∑ e : ι, (w e * Real.exp (t e) - m0 e * t e)) ≤ B →
      ∀ e : ι, t_min ≤ t e ∧ t e ≤ t_max := by
  let u₀ (e : ι) : ℝ := Real.log (m0 e / w e)
  have hu₀ (e : ι) : w e * Real.exp (u₀ e) = m0 e := by
    rw [Real.exp_log (div_pos (hm0 e) (hw e)), mul_div_cancel₀ _ (hw e).ne']
  have hge (t : ι → ℝ) (e : ι) : 0 ≤ m0 e * (Real.exp (t e - u₀ e) - 1 - (t e - u₀ e)) :=
    mul_nonneg (hm0 e).le (by linarith [Real.add_one_le_exp (t e - u₀ e)])
  let cmin : ℝ := ∑ e : ι, (m0 e - m0 e * u₀ e)
  let D : ℝ := max 0 (B - cmin)
  refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun e ↦ u₀ e - 1 - D / m0 e),
    Finset.univ.sup' Finset.univ_nonempty (fun e ↦ u₀ e + 1 + 4 * (D / m0 e)), fun t ht e ↦ ?_⟩
  have hdiff : ∑ e' : ι, m0 e' * (Real.exp (t e' - u₀ e') - 1 - (t e' - u₀ e')) =
      (∑ e' : ι, (w e' * Real.exp (t e') - m0 e' * t e')) - cmin := by
    dsimp only [cmin]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    have hexp : w e' * Real.exp (t e') = m0 e' * Real.exp (t e' - u₀ e') := by
      rw [← hu₀ e', mul_assoc, ← Real.exp_add, add_sub_cancel]
    linarith
  have hsingle : m0 e * (Real.exp (t e - u₀ e) - 1 - (t e - u₀ e)) ≤ D :=
    (Finset.single_le_sum (fun e' _ ↦ hge t e') (Finset.mem_univ e)).trans
      (hdiff ▸ (sub_le_sub_right ht cmin).trans (le_max_right (0 : ℝ) _))
  have hd : Real.exp (t e - u₀ e) - 1 - (t e - u₀ e) ≤ D / m0 e :=
    (le_div_iff₀ (hm0 e)).mpr (by linarith)
  have hhi : t e - u₀ e ≤ 1 + 4 * (D / m0 e) := by
    rcases le_total (t e - u₀ e) 1 with h1 | h1
    · linarith [div_nonneg (le_max_left (0 : ℝ) (B - cmin)) (hm0 e).le]
    · have hexp := Real.add_one_le_exp ((t e - u₀ e) / 2)
      have hsq : (1 + (t e - u₀ e) / 2) ^ 2 ≤ Real.exp (t e - u₀ e) := by
        calc (1 + (t e - u₀ e) / 2) ^ 2 ≤ (Real.exp ((t e - u₀ e) / 2)) ^ 2 := by nlinarith
          _ = Real.exp (t e - u₀ e) := by rw [sq, ← Real.exp_add, add_halves]
      nlinarith
  exact ⟨(Finset.inf'_le (f := fun e' ↦ u₀ e' - 1 - D / m0 e') (Finset.mem_univ e)).trans
      (by linarith [Real.exp_pos (t e - u₀ e)]),
    le_trans (by linarith) (Finset.le_sup' (f := fun e' ↦ u₀ e' + 1 + 4 * (D / m0 e'))
      (Finset.mem_univ e))⟩

private lemma dual_convex_sub {ι : Type*} [Fintype ι] {w m0 : ι → ℝ} (hw : ∀ e, 0 ≤ w e)
    (t s : ι → ℝ) :
    ∑ e : ι, (w e * Real.exp (t e) - m0 e) * (s e - t e) ≤
      (∑ e : ι, (w e * Real.exp (s e) - m0 e * s e)) -
        (∑ e : ι, (w e * Real.exp (t e) - m0 e * t e)) := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun e _ ↦ by
    linarith [mul_le_mul_of_nonneg_left (exp_convex_lower (t e) (s e)) (hw e)]

private lemma dual_strong_convex_sub {ι : Type*} [Fintype ι] {w m0 : ι → ℝ}
    {w_min t_min : ℝ} (hw : ∀ e, w_min ≤ w e) (hw_min : 0 ≤ w_min)
    {t s : ι → ℝ} (ht : ∀ e, t_min ≤ t e) (hs : ∀ e, t_min ≤ s e) :
    (∑ e : ι, (w e * Real.exp (t e) - m0 e) * (s e - t e)) +
      (w_min * Real.exp t_min / 2) * ∑ e : ι, (s e - t e) ^ 2 ≤
      (∑ e : ι, (w e * Real.exp (s e) - m0 e * s e)) -
        (∑ e : ι, (w e * Real.exp (t e) - m0 e * t e)) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have h1 := mul_le_mul_of_nonneg_left (exp_strong_convex_lower (ht e) (hs e)) (hw_min.trans (hw e))
  have h2 := mul_le_mul_of_nonneg_right (hw e)
    (show 0 ≤ Real.exp t_min / 2 * (s e - t e) ^ 2 by positivity)
  linarith

private lemma exists_linear_lift_bound_snd {α β ι : Type*} [Finite α] [Fintype β] [Fintype ι]
    (L : ((α → ℝ) × (β → ℝ)) →ₗ[ℝ] (ι → ℝ)) :
    ∃ C_L : ℝ, 0 ≤ C_L ∧ ∀ v ∈ LinearMap.range L,
      ∃ yz : (α → ℝ) × (β → ℝ), L yz = v ∧
        ∑ b : β, (yz.2 b) ^ 2 ≤ C_L * ∑ e : ι, (v e) ^ 2 := by
  have : Fintype α := Fintype.ofFinite α
  let L_clm := L.rangeRestrict.toContinuousLinearMap
  have hrange : (L_clm : ((α → ℝ) × (β → ℝ)) →ₗ[ℝ] LinearMap.range L).range = ⊤ :=
    LinearMap.range_eq_top.mpr fun y ↦ let ⟨x, hx⟩ := L.surjective_rangeRestrict y
      ⟨x, by simpa [L_clm, LinearMap.coe_toContinuousLinearMap'] using hx⟩
  obtain ⟨R, hR⟩ := ContinuousLinearMap.exists_rightInverse_of_surjective L_clm hrange
  refine ⟨(Fintype.card β : ℝ) * ‖R‖ ^ 2, by positivity, fun v hv ↦ ?_⟩
  let yz := R ⟨v, hv⟩
  have hnorm_v : ‖v‖ ^ 2 ≤ ∑ e : ι, (v e) ^ 2 := by
    have hv_le : ‖v‖ ≤ Real.sqrt (∑ e : ι, (v e) ^ 2) := (pi_norm_le_iff_of_nonneg
      (Real.sqrt_nonneg _)).mpr fun e ↦ by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e))
    exact (pow_le_pow_left₀ (norm_nonneg v) hv_le 2).trans_eq
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hterm (b : β) : (yz.2 b) ^ 2 ≤ ‖R‖ ^ 2 * ∑ e : ι, (v e) ^ 2 := by
    have hb : |yz.2 b| ≤ ‖R‖ * ‖v‖ := ((Real.norm_eq_abs _).symm.trans_le
      ((norm_le_pi_norm yz.2 b).trans (le_max_right _ _))).trans (R.le_opNorm ⟨v, hv⟩)
    calc (yz.2 b) ^ 2 = |yz.2 b| ^ 2 := (sq_abs _).symm
      _ ≤ (‖R‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = ‖R‖ ^ 2 * ‖v‖ ^ 2 := by ring
      _ ≤ ‖R‖ ^ 2 * ∑ e : ι, (v e) ^ 2 := mul_le_mul_of_nonneg_left hnorm_v (sq_nonneg _)
  refine ⟨yz, (by simp [L_clm, LinearMap.coe_toContinuousLinearMap'] : L yz = (L_clm yz).1).trans
    (congrArg Subtype.val (DFunLike.congr_fun hR ⟨v, hv⟩)), (Finset.sum_le_sum fun b _ ↦
      hterm b).trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring)⟩

private lemma log_mul_sub_ge_simple {x : ℝ} (hx : 0 < x) :
    (x - 1) ^ 2 / (2 * (x + 1)) ≤ x * Real.log x - x + 1 := by
  rcases le_total x 1 with hx1 | hx1
  · let φ₁ : ℝ → ℝ := fun u ↦ u * Real.log u - u + 1 - (u - 1) ^ 2 / 2
    have hd₁ (u : ℝ) (hu : 0 < u) : HasDerivAt φ₁ (Real.log u - (u - 1)) u := by
      have hsq : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2 / 2) (u - 1) u := by
        simpa using ((((hasDerivAt_id' u).sub_const 1).fun_pow 2).div_const 2).congr_deriv (by ring)
      exact ((((Real.hasDerivAt_mul_log hu.ne').sub (hasDerivAt_id' u)).add_const 1).sub
        hsq).congr_deriv (by ring)
    have hanti := antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
      (fun u hu ↦ (hd₁ u (Set.mem_Ioc.mp hu).1).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd₁ u
        (Set.mem_Ioc.mp (interior_subset hu)).1).differentiableAt.differentiableWithinAt)
      fun u hu ↦ by
        have hu0 := (Set.mem_Ioc.mp (interior_subset hu)).1
        rw [(hd₁ u hu0).deriv]; linarith [Real.log_le_sub_one_of_pos hu0]
    have hφ : 0 ≤ φ₁ x := (by simp [φ₁] : φ₁ 1 = 0) ▸ hanti ⟨hx, hx1⟩ ⟨zero_lt_one, le_rfl⟩ hx1
    have hle : (x - 1) ^ 2 / (2 * (x + 1)) ≤ (x - 1) ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_two (by linarith)
    dsimp only [φ₁] at hφ; linarith
  · let φ₂ : ℝ → ℝ := fun u ↦ u * Real.log u - u + 1 - (u / 2 - 1 + (2 * u)⁻¹)
    have hd₂ (u : ℝ) (hu : 0 < u) : HasDerivAt φ₂ (Real.log u - (1 - (u⁻¹) ^ 2) / 2) u := by
      have hlin : HasDerivAt (fun t : ℝ ↦ t / 2 - 1) (1 / 2) u := by
        simpa using ((hasDerivAt_id' u).div_const 2).sub_const 1
      have hinv : HasDerivAt (fun t : ℝ ↦ (2 * t)⁻¹) (-2 / (2 * u) ^ 2) u := by
        simpa [neg_div] using ((hasDerivAt_id' u).const_mul 2).fun_inv (by linarith)
      exact ((((Real.hasDerivAt_mul_log hu.ne').sub (hasDerivAt_id' u)).add_const 1).sub
        (hlin.add hinv)).congr_deriv (by rw [inv_pow]; field_simp [hu.ne']; ring)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun u hu ↦ (hd₂ u
        (zero_lt_one.trans_le (Set.mem_Ici.mp hu))).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd₂ u (zero_lt_one.trans_le
        (Set.mem_Ici.mp (interior_subset hu)))).differentiableAt.differentiableWithinAt)
      fun u hu ↦ by
        have hu1 : 1 ≤ u := Set.mem_Ici.mp (interior_subset hu)
        have hu0 : 0 < u := zero_lt_one.trans_le hu1
        have hlog : 1 - u⁻¹ ≤ Real.log u := by
          have := Real.log_le_sub_one_of_pos (inv_pos.mpr hu0); rw [Real.log_inv] at this; linarith
        rw [(hd₂ u hu0).deriv]; nlinarith [sq_nonneg (1 - u⁻¹)]
    have hφ : 0 ≤ φ₂ x := (by norm_num [φ₂] : φ₂ 1 = 0) ▸ hmono le_rfl hx1 hx1
    have hrat : x / 2 - 1 + (2 * x)⁻¹ = (x - 1) ^ 2 / (2 * x) := by field_simp [hx.ne']; ring
    have hle : (x - 1) ^ 2 / (2 * (x + 1)) ≤ (x - 1) ^ 2 / (2 * x) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    dsimp only [φ₂] at hφ; linarith

private lemma finite_pinsker {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hp1 : ∑ i : ι, p i = 1) (hq1 : ∑ i : ι, q i = 1) :
    (1 / 4 : ℝ) * ∑ i : ι, (p i - q i) ^ 2 ≤ ∑ i : ι, p i * Real.log (p i / q i) := by
  have hpt (i : ι) :
      (p i - q i) ^ 2 / (2 * (p i + q i)) ≤ p i * Real.log (p i / q i) - p i + q i := by
    have h1 := mul_le_mul_of_nonneg_left (log_mul_sub_ge_simple (div_pos (hp i) (hq i))) (hq i).le
    have hqi := (hq i).ne'; have hpq : p i + q i ≠ 0 := by linarith [hp i, hq i]
    rwa [show q i * ((p i / q i - 1) ^ 2 / (2 * (p i / q i + 1))) =
        (p i - q i) ^ 2 / (2 * (p i + q i)) by field_simp,
      show q i * ((p i / q i) * Real.log (p i / q i) - p i / q i + 1) =
        p i * Real.log (p i / q i) - p i + q i by field_simp] at h1
  have hsum_rat : (1 / 2 : ℝ) * ∑ i : ι, (p i - q i) ^ 2 / (p i + q i) ≤
      ∑ i : ι, p i * Real.log (p i / q i) := by
    have h2 : ∑ i : ι, (p i - q i) ^ 2 / (2 * (p i + q i)) ≤ ∑ i : ι, p i * Real.log (p i / q i) :=
      (Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq (by
        simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp1, hq1]; ring)
    have hhalf : (1 / 2 : ℝ) * ∑ i : ι, (p i - q i) ^ 2 / (p i + q i) =
        ∑ i : ι, (p i - q i) ^ 2 / (2 * (p i + q i)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        have hpq : p i + q i ≠ 0 := by linarith [hp i, hq i]
        field_simp
    exact hhalf.le.trans h2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i ↦ |p i - q i| / Real.sqrt (p i + q i)) (fun i ↦ Real.sqrt (p i + q i))
  have hprod (i : ι) : |p i - q i| / Real.sqrt (p i + q i) * Real.sqrt (p i + q i) = |p i - q i| :=
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by linarith [hp i, hq i])).ne'
  have hsq1 (i : ι) :
      (|p i - q i| / Real.sqrt (p i + q i)) ^ 2 = (p i - q i) ^ 2 / (p i + q i) := by
    rw [div_pow, sq_abs, Real.sq_sqrt (by linarith [hp i, hq i])]
  have hsq2 : ∑ i : ι, (Real.sqrt (p i + q i)) ^ 2 = 2 := by
    simp_rw [fun i ↦ Real.sq_sqrt (by linarith [hp i, hq i] : 0 ≤ p i + q i),
      Finset.sum_add_distrib, hp1, hq1]; norm_num
  simp_rw [hprod, hsq1] at hcs; rw [hsq2] at hcs
  have hl2 : ∑ i : ι, (p i - q i) ^ 2 ≤ (∑ i : ι, |p i - q i|) ^ 2 := by
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (fun i _ ↦ abs_nonneg (p i - q i))
  linarith

/-! ### Private General-`K` Broadcast Dual Coordinate-Ascent Helpers -/

private lemma broadcast_slater_piv_rec {K n : ℕ} {lam : ℕ → ℝ}
    (hlam : ∀ k ∈ Finset.Icc 2 K, 0 < lam k) {p : Fin n → ℝ} (hp : p ∈ PosProbSimplex n)
    {A B₀ : LayeredTensor n} (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k))
    (hB₀ : B₀ ∈ NonuniformBroadcastFeasible K n lam p A) :
    0 < n ∧
      (∀ a : Fin n, ∃ k, ∃ hk : k ∈ Finset.Icc 2 K, ∃ j : Fin k → Fin n,
        j ⟨0, by have := (Finset.mem_Icc.mp hk).1; omega⟩ = a ∧ 0 < lam k ∧ 0 < A k j) ∧
      ∀ r : Fin n, ∃ k, ∃ hk : k ∈ Finset.Icc 2 K, ∃ j : Fin k → Fin n,
        j ⟨1, by have := (Finset.mem_Icc.mp hk).1; omega⟩ = r ∧ 0 < lam k ∧ 0 < A k j := by
  have hp_pos := (mem_posProbSimplex_iff.mp hp).2
  have hp_sum := (mem_posProbSimplex_iff.mp hp).1.2
  have hn : 0 < n := by
    by_contra hn0; have hn' : n = 0 := by omega
    subst hn'; simp at hp_sum
  rcases mem_nonuniformBroadcastFeasible_iff.mp hB₀ with ⟨hAdm, hSupp, _⟩
  rcases mem_nonuniformBroadcastAdmissible_iff.mp hAdm with ⟨_, hRow, hStep⟩
  refine ⟨hn, fun a ↦ ?_, fun r ↦ ?_⟩
  · obtain ⟨k, hk, hknz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hRow a]; exact one_ne_zero)
    have hk0 : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hrnz := right_ne_zero_of_mul hknz; rw [broadcastRowSum_of_pos hk0] at hrnz
    obtain ⟨j, hj, hjnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrnz
    exact ⟨k, hk, j, (Finset.mem_filter.mp hj).2, hlam k hk,
      lt_of_le_of_ne (isNonnegTensor_iff.mp (hA k hk) j)
        fun h0 ↦ hjnz (supportSubset_iff.mp (hSupp k hk) j h0.symm)⟩
  · obtain ⟨k, hk, hknz⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [← nonuniformBroadcastStep_apply, hStep]; exact (hp_pos r).ne')
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hsnz := right_ne_zero_of_mul hknz; rw [broadcastStep_of_two_le hk2] at hsnz
    obtain ⟨j, hj, hjnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsnz
    exact ⟨k, hk, j, (Finset.mem_filter.mp hj).2, hlam k hk,
      lt_of_le_of_ne (isNonnegTensor_iff.mp (hA k hk) j)
        fun h0 ↦ hjnz (by rw [supportSubset_iff.mp (hSupp k hk) j h0.symm, mul_zero])⟩

private lemma sum_broadcast_L {K n : ℕ} {lam : ℕ → ℝ} {p : Fin n → ℝ}
    {A T : LayeredTensor n} (hA_nn : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k))
    (hT_symm : ∀ k ∈ Finset.Icc 2 K, IsFrontSymmetric (T k))
    (hT_supp : ∀ k ∈ Finset.Icc 2 K, SupportSubset (T k) (A k)) (y' z' : Fin n → ℝ) :
    let E := {kj : Σ k : Finset.Icc 2 K, (Fin k.1 → Fin n) // 0 < A kj.1.1 kj.2}
    ∑ e : E, (lam e.1.1.1 * p (e.1.2 ⟨0, by have := (Finset.mem_Icc.mp e.1.1.2).1; omega⟩) *
        T e.1.1.1 e.1.2) *
        (y' (e.1.2 ⟨0, by have := (Finset.mem_Icc.mp e.1.1.2).1; omega⟩) +
          (1 / ((e.1.1.1 - 1 : ℕ) : ℝ)) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin e.1.1.1 ↦ 0 < i.val), z' (e.1.2 i)) =
      (∑ a : Fin n, p a * (∑ k ∈ Finset.Icc 2 K, lam k * broadcastRowSum (T k) a) * y' a) +
      ∑ r : Fin n, (∑ k ∈ Finset.Icc 2 K, lam k * broadcastStep (T k) p r) * z' r := by
  classical
  intro E; let Idx := Σ k : Finset.Icc 2 K, (Fin k.1 → Fin n)
  let Ffull (kj : Idx) : ℝ :=
    (lam kj.1.1 * p (kj.2 ⟨0, by have := (Finset.mem_Icc.mp kj.1.2).1; omega⟩) * T kj.1.1 kj.2) *
    (y' (kj.2 ⟨0, by have := (Finset.mem_Icc.mp kj.1.2).1; omega⟩) +
      (1 / ((kj.1.1 - 1 : ℕ) : ℝ)) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin kj.1.1 ↦ 0 < i.val), z' (kj.2 i))
  have hsub : ∑ e : E, Ffull e.1 = ∑ kj : Idx, Ffull kj := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun kj : Idx ↦ 0 < A kj.1.1 kj.2)
      (fun _ ↦ by simp)]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun kj _ hkj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hkj
    dsimp only [Ffull]
    rw [supportSubset_iff.mp (hT_supp kj.1.1 kj.1.2) _
      (le_antisymm hkj (isNonnegTensor_iff.mp (hA_nn kj.1.1 kj.1.2) _)), mul_zero, zero_mul]
  change ∑ e : E, Ffull e.1 = _
  rw [hsub, show ∑ kj : Idx, Ffull kj =
      (∑ kj : Idx, (lam kj.1.1 * p (kj.2 ⟨0, by have := (Finset.mem_Icc.mp kj.1.2).1; omega⟩) *
        T kj.1.1 kj.2) * y' (kj.2 ⟨0, by have := (Finset.mem_Icc.mp kj.1.2).1; omega⟩)) +
      ∑ kj : Idx, (lam kj.1.1 * p (kj.2 ⟨0, by have := (Finset.mem_Icc.mp kj.1.2).1; omega⟩) *
        T kj.1.1 kj.2) * ((1 / ((kj.1.1 - 1 : ℕ) : ℝ)) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin kj.1.1 ↦ 0 < i.val), z' (kj.2 i)) by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun kj _ ↦ by dsimp only [Ffull]; ring]
  congr 1
  · rw [Fintype.sum_sigma]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans ((Finset.sum_coe_sort (Finset.Icc 2 K)
      (fun k ↦ ∑ a : Fin n, p a * (lam k * broadcastRowSum (T k) a) * y' a)).trans ?_)
    · have hk0 : 0 < k.1 := by have := (Finset.mem_Icc.mp k.2).1; omega
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin k.1 → Fin n)) (fun j ↦ j ⟨0, hk0⟩)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [broadcastRowSum_of_pos hk0]; simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]; ring
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ by
        simp only [Finset.mul_sum, Finset.sum_mul]
  · rw [Fintype.sum_sigma]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans ((Finset.sum_coe_sort (Finset.Icc 2 K)
      (fun k ↦ ∑ r : Fin n, (lam k * broadcastStep (T k) p r) * z' r)).trans ?_)
    · have hk2 : 2 ≤ k.1 := (Finset.mem_Icc.mp k.2).1
      have hk0 : 0 < k.1 := by omega
      have hk1 : 1 < k.1 := by omega
      let Sk : Finset (Fin k.1) := Finset.univ.filter fun i : Fin k.1 ↦ 0 < i.val
      rw [Finset.sum_congr rfl (fun j _ ↦ show (lam k.1 * p (j ⟨0, hk0⟩) * T k.1 j) *
            ((1 / ((k.1 - 1 : ℕ) : ℝ)) * ∑ i ∈ Sk, z' (j i)) =
          ∑ i ∈ Sk, (lam k.1 * (1 / ((k.1 - 1 : ℕ) : ℝ))) *
            (p (j ⟨0, hk0⟩) * T k.1 j * z' (j i)) by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring),
        Finset.sum_comm]
      have hi_eq : ∀ i ∈ Sk, ∑ j : Fin k.1 → Fin n, (lam k.1 * (1 / ((k.1 - 1 : ℕ) : ℝ))) *
            (p (j ⟨0, hk0⟩) * T k.1 j * z' (j i)) =
          (lam k.1 * (1 / ((k.1 - 1 : ℕ) : ℝ))) *
            ∑ j : Fin k.1 → Fin n, p (j ⟨0, hk0⟩) * T k.1 j * z' (j ⟨1, hk1⟩) := fun i hi ↦ by
        rw [← Finset.mul_sum]; congr 1
        have hi0 : 0 < i.val := (Finset.mem_filter.mp hi).2
        let σ := Equiv.swap (⟨1, hk1⟩ : Fin k.1) i
        have hσ0 : σ ⟨0, hk0⟩ = ⟨0, hk0⟩ := Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ by simp [Fin.ext_iff] at h) (fun h ↦ by simp [Fin.ext_iff] at h; omega)
        refine Fintype.sum_equiv ⟨(· ∘ σ), (· ∘ σ), fun _ ↦ by ext; simp [σ],
            fun _ ↦ by ext; simp [σ]⟩ _ _ fun j ↦ ?_
        change p (j ⟨0, hk0⟩) * T k.1 j * z' (j i) =
          p (j (σ ⟨0, hk0⟩)) * T k.1 (j ∘ σ) * z' (j (σ ⟨1, hk1⟩))
        rw [hσ0, isFrontSymmetric_iff.mp (hT_symm k.1 k.2) σ (fun m hm ↦ by
          rw [show m = ⟨0, hk0⟩ from Fin.ext hm]; exact hσ0) j, Equiv.swap_apply_left]
      rw [Finset.sum_congr rfl hi_eq, Finset.sum_const, card_receiverModes hk0, nsmul_eq_mul]
      have hkne : ((k.1 - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show ((k.1 - 1 : ℕ) : ℝ) * (lam k.1 * (1 / ((k.1 - 1 : ℕ) : ℝ)) *
          ∑ j : Fin k.1 → Fin n, p (j ⟨0, hk0⟩) * T k.1 j * z' (j ⟨1, hk1⟩)) =
        lam k.1 * ∑ j : Fin k.1 → Fin n, p (j ⟨0, hk0⟩) * T k.1 j * z' (j ⟨1, hk1⟩) by
          field_simp [hkne],
        ← Finset.sum_fiberwise (Finset.univ : Finset (Fin k.1 → Fin n)) (fun j ↦ j ⟨1, hk1⟩),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [broadcastStep_of_two_le hk2]; simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]; ring
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_mul]

/-! ### General `K ≥ 2` Sparse Linear Convergence via Dual Coordinate Ascent -/

/-- Global linear convergence of the repaired broadcasting Sinkhorn-Schrodinger iteration
`dampedSinkhornBroadcastStep` (`alg:sinkhorn-broadcast-nonuniform`, Proposition 3) for ALL
`K ≥ 2` and ALL sparse Slater-feasible reference tensor families `A`. -/
theorem broadcastSinkhorn_linear_convergence {K n : ℕ} (hK : 2 ≤ K) {lam : ℕ → ℝ}
    (hlam : ∀ k ∈ Finset.Icc 2 K, 0 < lam k) {p : Fin n → ℝ} (hp : p ∈ PosProbSimplex n)
    {A : LayeredTensor n}
    (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k) ∧ IsFrontSymmetric (A k))
    (hSlater : ∃ B₀ ∈ NonuniformBroadcastFeasible K n lam p A,
      ∀ k ∈ Finset.Icc 2 K, HasSameSupport (B₀ k) (A k))
    {u₀ v₀ : Fin n → ℝ} (hu₀ : ∀ i, 0 < u₀ i) (hv₀ : ∀ i, 0 < v₀ i) :
    let step := dampedSinkhornBroadcastStep K n lam p A
    let B_t : ℕ → LayeredTensor n := fun t k ↦
      if k ∈ Finset.Icc 2 K then
        broadcastArityScale k n (broadcastPrior p (A k))
          ((step^[t] (u₀, v₀)).1) ((step^[t] (u₀, v₀)).2)
      else 0
    ∃ (BStar : LayeredTensor n) (C ρ : ℝ),
      0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      BStar ∈ NonuniformBroadcastFeasible K n lam p A ∧
      (∀ B ∈ NonuniformBroadcastFeasible K n lam p A,
        nonuniformPivotBroadcastKL K n lam p BStar A ≤
          nonuniformPivotBroadcastKL K n lam p B A) ∧
      (∀ t : ℕ, (∀ i, 0 < (step^[t] (u₀, v₀)).1 i) ∧ (∀ i, 0 < (step^[t] (u₀, v₀)).2 i)) ∧
      (∀ t : ℕ, ∀ a : Fin n, ∑ k ∈ Finset.Icc 2 K, lam k * broadcastRowSum
        (broadcastArityScale k n (broadcastPrior p (A k))
          ((step^[t + 1] (u₀, v₀)).1) ((step^[t] (u₀, v₀)).2)) a = 1) ∧
      (∀ t : ℕ, ∑ k ∈ Finset.Icc 2 K, ∑ j : Fin k → Fin n,
        |B_t t k j - BStar k j| ≤ C * ρ ^ t) ∧
      Filter.Tendsto B_t Filter.atTop (nhds BStar) := by
  classical
  intro step B_t
  let S := Finset.Icc 2 K
  let Sc (k : ℕ) (u v : Fin n → ℝ) := broadcastArityScale k n (broadcastPrior p (A k)) u v
  let u_t (t : ℕ) : Fin n → ℝ := (step^[t] (u₀, v₀)).1
  let v_t (t : ℕ) : Fin n → ℝ := (step^[t] (u₀, v₀)).2
  rcases hSlater with ⟨B₀, hB₀_feas, hB₀_supp⟩
  have hp_pos := (mem_posProbSimplex_iff.mp hp).2
  have hp_sum := (mem_posProbSimplex_iff.mp hp).1.2
  have hA_nn : ∀ k ∈ S, IsNonnegTensor (A k) := fun k hk ↦ (hA k hk).1
  obtain ⟨hn, hPiv, hRec⟩ := broadcast_slater_piv_rec hlam hp hA_nn hB₀_feas
  have hlam_nn : ∀ k ∈ S, 0 ≤ lam k := fun k hk ↦ (hlam k hk).le
  have hpos_iter : ∀ t : ℕ, (∀ i, 0 < u_t t i) ∧ (∀ i, 0 < v_t t i) := fun t ↦ by
    induction t with
    | zero => exact ⟨hu₀, hv₀⟩
    | succ t ih =>
      have h1 : step^[t + 1] (u₀, v₀) = step (u_t t, v_t t) := Function.iterate_succ_apply' _ _ _
      have hs := dampedSinkhornBroadcastStep_pos_and_phi hK hlam_nn hp_pos hA_nn hPiv hRec ih.1 ih.2
      exact ⟨fun i ↦ by simpa [u_t, h1] using hs.1 i, fun i ↦ by simpa [v_t, h1] using hs.2.1 i⟩
  have hrow_mid (t : ℕ) (a : Fin n) :
      ∑ k ∈ S, lam k * broadcastRowSum (Sc k (u_t (t + 1)) (v_t t)) a = 1 := by
    have h1 : step^[t + 1] (u₀, v₀) = step (u_t t, v_t t) := Function.iterate_succ_apply' _ _ _
    have hs := (dampedSinkhornBroadcastStep_pos_and_phi hK hlam_nn hp_pos hA_nn hPiv hRec
      (hpos_iter t).1 (hpos_iter t).2).2.2 a
    simpa [u_t, v_t, h1] using hs
  obtain ⟨uStar, vStar, huStar, hvStar, hfixStar⟩ :=
    exists_dampedSinkhornBroadcastStep_fixedPoint hK hlam hp hA ⟨B₀, hB₀_feas, hB₀_supp⟩
  let BStar : LayeredTensor n := fun k ↦ if k ∈ S then Sc k uStar vStar else 0
  obtain ⟨hBStar_feas, hBStar_min, _⟩ :=
    dampedSinkhornBroadcastStep_fixedPoint_min hlam hp hA huStar hvStar hfixStar
  have hBStar_adm := mem_nonuniformBroadcastAdmissible_iff.mp
    (mem_nonuniformBroadcastFeasible_iff.mp hBStar_feas).1
  let dPhi (u v : Fin n → ℝ) (a : Fin n) : ℝ := ∑ k ∈ S, lam k * broadcastRowSum (Sc k u v) a
  let dEta (u v : Fin n → ℝ) (r : Fin n) : ℝ := ∑ k ∈ S, lam k * broadcastStep (Sc k u v) p r
  have hphiStar (a : Fin n) : dPhi uStar vStar a = 1 :=
    (Finset.sum_congr rfl fun k hk ↦ by
      dsimp only [BStar, Sc]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk))]).symm.trans (hBStar_adm.2.1 a)
  have hetaStar (r : Fin n) : dEta uStar vStar r = p r :=
    (Finset.sum_congr rfl fun k hk ↦ by
      dsimp only [BStar, Sc]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk))]).symm.trans
      ((congrFun (nonuniformBroadcastStep_def K n lam BStar p) r).symm.trans
        (congrFun hBStar_adm.2.2 r))
  let Idx := Σ k : S, (Fin k.1 → Fin n)
  let E := {kj : Idx // 0 < A kj.1.1 kj.2}
  obtain ⟨k₀, hk₀, j₀, _, _, hAj₀⟩ := hPiv ⟨0, hn⟩
  let e₀ : E := ⟨⟨⟨k₀, hk₀⟩, j₀⟩, hAj₀⟩
  have hE_ne : Nonempty E := ⟨e₀⟩
  let w (e : E) : ℝ :=
    lam e.1.1.1 * (p (e.1.2 ⟨0, by have := (Finset.mem_Icc.mp e.1.1.2).1; omega⟩)) ^ 2 *
      A e.1.1.1 e.1.2
  let m0 (e : E) : ℝ :=
    lam e.1.1.1 * p (e.1.2 ⟨0, by have := (Finset.mem_Icc.mp e.1.1.2).1; omega⟩) *
      B₀ e.1.1.1 e.1.2
  let L : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun yz e ↦
        yz.1 (e.1.2 ⟨0, by have := (Finset.mem_Icc.mp e.1.1.2).1; omega⟩) +
          (1 / ((e.1.1.1 - 1 : ℕ) : ℝ)) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin e.1.1.1 ↦ 0 < i.val), yz.2 (e.1.2 i)
      map_add' := fun x y ↦ funext fun e ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]; ring
      map_smul' := fun c yz ↦ funext fun e ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← Finset.mul_sum]; ring }
  let g (u : E → ℝ) : ℝ := ∑ e : E, (w e * Real.exp (u e) - m0 e * u e)
  have hw_pos (e : E) : 0 < w e :=
    mul_pos (mul_pos (hlam _ e.1.1.2) (sq_pos_of_pos (hp_pos _))) e.2
  have hm0_pos (e : E) : 0 < m0 e := by
    have hB₀_adm := mem_nonuniformBroadcastAdmissible_iff.mp
      (mem_nonuniformBroadcastFeasible_iff.mp hB₀_feas).1
    have hB₀_ne : B₀ e.1.1.1 e.1.2 ≠ 0 :=
      fun h0 ↦ e.2.ne' ((hasSameSupport_iff.mp (hB₀_supp _ e.1.1.2) _).mp h0)
    exact mul_pos (mul_pos (hlam _ e.1.1.2) (hp_pos _))
      (lt_of_le_of_ne (isNonnegTensor_iff.mp (hB₀_adm.1 _ e.1.1.2).1 _) hB₀_ne.symm)
  let w_min : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  have hw_min_pos : 0 < w_min := by
    obtain ⟨e_m, _, he_m⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty w
    dsimp only [w_min]; rw [he_m]; exact hw_pos e_m
  have hw_min_le (e : E) : w_min ≤ w e := Finset.inf'_le w (Finset.mem_univ e)
  let y_t (t : ℕ) (a : Fin n) : ℝ := Real.log (u_t t a)
  let z_t (t : ℕ) (r : Fin n) : ℝ := Real.log (v_t t r)
  let yStar (a : Fin n) : ℝ := Real.log (uStar a)
  let zStar (r : Fin n) : ℝ := Real.log (vStar r)
  have hL_sub (y₁ y₂ z₁ z₂ : Fin n → ℝ) (e : E) :
      L (y₁, z₁) e - L (y₂, z₂) e = L (y₁ - y₂, z₁ - z₂) e := by
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]; ring
  have hB_exp (u v y z : Fin n → ℝ) (hu : ∀ i, Real.exp (y i) = u i)
      (hv : ∀ i, Real.exp (z i) = v i) (e : E) :
      Sc e.1.1.1 u v e.1.2 = broadcastPrior p (A e.1.1.1) e.1.2 * Real.exp (L (y, z) e) := by
    have hk0 : 0 < e.1.1.1 := by have := (Finset.mem_Icc.mp e.1.1.2).1; omega
    let α : ℝ := (1 : ℝ) / ((e.1.1.1 - 1 : ℕ) : ℝ)
    rw [show Sc e.1.1.1 u v e.1.2 = broadcastArityScale e.1.1.1 n (broadcastPrior p (A e.1.1.1)) u v
        e.1.2 from rfl, broadcastArityScale_apply, broadcastScale_apply_of_pos hk0, ← hu _,
      show (∏ i ∈ Finset.univ.filter (fun i : Fin e.1.1.1 ↦ 0 < i.val), (v (e.1.2 i)) ^ α) =
        Real.exp (α * ∑ i ∈ Finset.univ.filter (fun i : Fin e.1.1.1 ↦ 0 < i.val), z (e.1.2 i)) by
        rw [Finset.mul_sum, Real.exp_sum]; refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← hv _, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]]
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, α]; rw [Real.exp_add]; ring
  have hw_exp (u v y z : Fin n → ℝ) (hu : ∀ i, Real.exp (y i) = u i)
      (hv : ∀ i, Real.exp (z i) = v i) (e : E) :
      w e * Real.exp (L (y, z) e) =
        lam e.1.1.1 * p (e.1.2 ⟨0, by have := (Finset.mem_Icc.mp e.1.1.2).1; omega⟩) *
          Sc e.1.1.1 u v e.1.2 := by
    have hk0 : 0 < e.1.1.1 := by have := (Finset.mem_Icc.mp e.1.1.2).1; omega
    rw [hB_exp u v y z hu hv e, broadcastPrior_apply_of_pos hk0]; dsimp only [w]; ring
  have hB_symm (u v : Fin n → ℝ) :
      (∀ k ∈ S, IsFrontSymmetric (Sc k u v)) ∧ (∀ k ∈ S, SupportSubset (Sc k u v) (A k)) :=
    ⟨fun k hk ↦
        isFrontSymmetric_broadcastArityScale (isFrontSymmetric_broadcastPrior p (hA k hk).2) u v,
      fun k hk ↦ supportSubset_iff.mpr fun j hAj ↦ by
        have hk0 : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
        dsimp only [Sc]; rw [broadcastArityScale_apply, broadcastScale_apply_of_pos hk0,
          broadcastPrior_apply_of_pos hk0, hAj, mul_zero, zero_mul, zero_mul]⟩
  have hgrad_at (u v y z : Fin n → ℝ) (hu : ∀ i, Real.exp (y i) = u i)
      (hv : ∀ i, Real.exp (z i) = v i) (y' z' : Fin n → ℝ) :
      ∑ e : E, (w e * Real.exp (L (y, z) e) - m0 e) * L (y', z') e =
        (∑ a : Fin n, p a * (dPhi u v a - 1) * y' a) + ∑ r : Fin n, (dEta u v r - p r) * z' r := by
    have hB0_adm := mem_nonuniformBroadcastAdmissible_iff.mp
      (mem_nonuniformBroadcastFeasible_iff.mp hB₀_feas).1
    have hL1 := sum_broadcast_L (lam := lam) (p := p) hA_nn (hB_symm u v).1 (hB_symm u v).2 y' z'
    have hL2 := sum_broadcast_L (lam := lam) (p := p) hA_nn (fun k hk ↦ (hB0_adm.1 k hk).2)
      (mem_nonuniformBroadcastFeasible_iff.mp hB₀_feas).2.1 y' z'
    rw [show ∑ e : E, (w e * Real.exp (L (y, z) e) - m0 e) * L (y', z') e =
        (∑ e : E, w e * Real.exp (L (y, z) e) * L (y', z') e) - ∑ e : E, m0 e * L (y', z') e by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    simp_rw [fun e ↦ hw_exp u v y z hu hv e]
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, m0]
    change (∑ e : E, _) - (∑ e : E, _) = _; rw [hL1, hL2]
    have hstep_B0 (r : Fin n) : ∑ k ∈ Finset.Icc 2 K, lam k * broadcastStep (B₀ k) p r = p r := by
      rw [← nonuniformBroadcastStep_apply, hB0_adm.2.2]
    simp_rw [hB0_adm.2.1, hstep_B0]
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ ↦ by dsimp only [dPhi]; ring)
      (Finset.sum_congr rfl fun r _ ↦ by dsimp only [dEta]; ring)
  have hy_exp (t : ℕ) (a : Fin n) : Real.exp (y_t t a) = u_t t a := Real.exp_log ((hpos_iter t).1 a)
  have hz_exp (t : ℕ) (r : Fin n) : Real.exp (z_t t r) = v_t t r := Real.exp_log ((hpos_iter t).2 r)
  have hyStar_exp (a : Fin n) : Real.exp (yStar a) = uStar a := Real.exp_log (huStar a)
  have hzStar_exp (r : Fin n) : Real.exp (zStar r) = vStar r := Real.exp_log (hvStar r)
  have hgrad_star (y' z' : Fin n → ℝ) :
      ∑ e : E, (w e * Real.exp (L (yStar, zStar) e) - m0 e) * L (y', z') e = 0 := by
    rw [hgrad_at uStar vStar yStar zStar hyStar_exp hzStar_exp y' z']; simp [hphiStar, hetaStar]
  have hgrad_mid (t : ℕ) (y' : Fin n → ℝ) :
      ∑ e : E, (w e * Real.exp (L (y_t (t + 1), z_t t) e) - m0 e) * L (y', 0) e = 0 := by
    rw [hgrad_at _ _ _ _ (hy_exp (t + 1)) (hz_exp t) y' 0]
    have hs : ∑ a : Fin n, p a * (dPhi (u_t (t + 1)) (v_t t) a - 1) * y' a = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by rw [show dPhi _ _ a = 1 from hrow_mid t a]; ring
    rw [hs]; simp
  have hcv_zero (y₁ y₂ z₁ z₂ : Fin n → ℝ)
      (h0 : ∑ e : E, (w e * Real.exp (L (y₁, z₁) e) - m0 e) * L (y₂ - y₁, z₂ - z₁) e = 0) :
      g (L (y₁, z₁)) ≤ g (L (y₂, z₂)) := by
    have hcv := dual_convex_sub (m0 := m0) (fun e ↦ (hw_pos e).le) (L (y₁, z₁)) (L (y₂, z₂))
    have hdiff : ∑ e : E, (w e * Real.exp (L (y₁, z₁) e) - m0 e) *
        (L (y₂, z₂) e - L (y₁, z₁) e) = 0 := by simp_rw [hL_sub]; exact h0
    dsimp only [g]; linarith
  have hg_star_le (y z : Fin n → ℝ) : g (L (yStar, zStar)) ≤ g (L (y, z)) :=
    hcv_zero yStar y zStar z (hgrad_star _ _)
  have hg_mid_le (t : ℕ) : g (L (y_t (t + 1), z_t t)) ≤ g (L (y_t t, z_t t)) :=
    hcv_zero (y_t (t + 1)) (y_t t) (z_t t) (z_t t)
      (by simpa using hgrad_mid t (y_t t - y_t (t + 1)))
  have hz_drop_and_eta (t : ℕ) :
      let eta_t := dEta (u_t (t + 1)) (v_t t)
      (1 / 4 : ℝ) * ∑ r : Fin n, (p r - eta_t r) ^ 2 ≤
        g (L (y_t (t + 1), z_t t)) - g (L (y_t (t + 1), z_t (t + 1))) := by
    intro eta_t
    have hstep_eq :
        step^[t + 1] (u₀, v₀) = dampedSinkhornBroadcastStep K n lam p A (u_t t, v_t t) :=
      Function.iterate_succ_apply' step t (u₀, v₀)
    have hv'_eq (r : Fin n) : v_t (t + 1) r = v_t t r * (p r / eta_t r) := by
      have hu'_eq : u_t (t + 1) = (dampedSinkhornBroadcastStep K n lam p A (u_t t, v_t t)).1 :=
        congrArg Prod.fst hstep_eq
      have hv := congrFun (congrArg Prod.snd hstep_eq) r
      change v_t (t + 1) r = _ at hv; rw [dampedSinkhornBroadcastStep_def] at hv hu'_eq
      dsimp only at hv hu'_eq; rwa [← hu'_eq] at hv
    have heta_pos (r : Fin n) : 0 < eta_t r := by
      have hnn : 0 ≤ eta_t r := Finset.sum_nonneg fun k hk ↦ mul_nonneg (hlam_nn k hk) (by
        rw [broadcastStep_of_two_le (Finset.mem_Icc.mp hk).1]
        exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp_pos _).le
          (broadcastArityScale_nonneg_at hp_pos (hA_nn k hk)
            (hpos_iter (t + 1)).1 (hpos_iter t).2 j))
      refine lt_of_le_of_ne hnn fun h0 ↦ ?_
      have hv0 := hv'_eq r; rw [← h0, div_zero, mul_zero] at hv0
      exact ((hpos_iter (t + 1)).2 r).ne' hv0
    have hdz (r : Fin n) : z_t (t + 1) r - z_t t r = Real.log (p r / eta_t r) := by
      change Real.log (v_t (t + 1) r) - Real.log (v_t t r) = Real.log (p r / eta_t r)
      rw [← Real.log_div ((hpos_iter (t + 1)).2 r).ne' ((hpos_iter t).2 r).ne', hv'_eq r,
        mul_div_cancel_left₀ _ ((hpos_iter t).2 r).ne']
    have hL_pair (y' z' : Fin n → ℝ) :
        ∑ e : E, w e * Real.exp (L (y_t (t + 1), z_t t) e) * L (y', z') e =
          (∑ a : Fin n, p a * y' a) + ∑ r : Fin n, eta_t r * z' r := by
      have h := sum_broadcast_L (lam := lam) (p := p) hA_nn (hB_symm (u_t (t + 1)) (v_t t)).1
        (hB_symm (u_t (t + 1)) (v_t t)).2 y' z'
      simp_rw [← hw_exp _ _ (y_t (t + 1)) (z_t t) (hy_exp (t + 1)) (hz_exp t)] at h
      refine h.trans ?_
      simp_rw [show ∀ a, ∑ k ∈ Finset.Icc 2 K,
          lam k * broadcastRowSum (Sc k (u_t (t + 1)) (v_t t)) a = 1
        from hrow_mid t, mul_one]; rfl
    have hL_q : ∑ e : E, w e * Real.exp (L (y_t (t + 1), z_t t) e) = 1 := by
      have h := hL_pair 1 0
      have h10 (e : E) : L (1, 0) e = 1 := by dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]; simp
      simp only [h10, mul_one, Pi.one_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        add_zero, hp_sum] at h; exact h
    have heta_sum : ∑ r : Fin n, eta_t r = 1 := by
      have h := hL_pair 0 1
      have h01 (e : E) : L (0, 1) e = 1 := by
        have hk2 : 2 ≤ e.1.1.1 := (Finset.mem_Icc.mp e.1.1.2).1
        dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Pi.zero_apply, Pi.one_apply, Finset.sum_const,
          card_receiverModes (by omega : 0 < e.1.1.1), nsmul_eq_mul, mul_one, zero_add]
        exact one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega))
      simp only [h01, mul_one, Pi.zero_apply, Pi.one_apply, mul_zero, Finset.sum_const_zero,
        zero_add, hL_q] at h
      exact h.symm
    have hexp_jensen : ∑ e : E, w e * Real.exp (L (y_t (t + 1), z_t (t + 1)) e) ≤ 1 := by
      let f (r : Fin n) : ℝ := p r / eta_t r
      have hpt (e : E) : w e * Real.exp (L (y_t (t + 1), z_t (t + 1)) e) ≤
          w e * Real.exp (L (y_t (t + 1), z_t t) e) * L (0, f) e := by
        have hk2 : 2 ≤ e.1.1.1 := (Finset.mem_Icc.mp e.1.1.2).1
        let Sk := Finset.univ.filter (fun i : Fin e.1.1.1 ↦ 0 < i.val)
        let α : ℝ := 1 / ((e.1.1.1 - 1 : ℕ) : ℝ)
        have hkne : ((e.1.1.1 - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hjens := convexOn_exp.map_sum_le (t := Sk) (w := fun _ ↦ α)
          (p := fun i ↦ z_t (t + 1) (e.1.2 i) - z_t t (e.1.2 i))
          (fun _ _ ↦ by positivity) (by dsimp only [Sk]; simp only [Finset.sum_const,
            card_receiverModes (by omega : 0 < e.1.1.1), nsmul_eq_mul, α]; field_simp [hkne])
          (fun _ _ ↦ Set.mem_univ _)
        simp only [smul_eq_mul, ← Finset.mul_sum] at hjens
        have hexp_eq : Real.exp (L (y_t (t + 1), z_t (t + 1)) e) =
            Real.exp (L (y_t (t + 1), z_t t) e) *
              Real.exp (α * ∑ i ∈ Sk, (z_t (t + 1) (e.1.2 i) - z_t t (e.1.2 i))) := by
          rw [← Real.exp_add]; congr 1
          dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, α, Sk]
          rw [Finset.sum_congr rfl (fun i _ ↦ show z_t (t + 1) (e.1.2 i) =
            z_t t (e.1.2 i) + (z_t (t + 1) (e.1.2 i) - z_t t (e.1.2 i)) by ring),
            Finset.sum_add_distrib]; ring
        have hsum_f : α * ∑ i ∈ Sk, Real.exp (z_t (t + 1) (e.1.2 i) - z_t t (e.1.2 i)) =
            L (0, f) e := by
          dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, α, Sk, f]
          simp only [Pi.zero_apply, zero_add]; congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [hdz (e.1.2 i), Real.exp_log (div_pos (hp_pos _) (heta_pos _))]
        rw [hsum_f] at hjens; rw [hexp_eq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hjens (mul_pos (hw_pos e) (Real.exp_pos _)).le
      have hLf := hL_pair 0 f
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at hLf
      calc ∑ e : E, w e * Real.exp (L (y_t (t + 1), z_t (t + 1)) e)
          ≤ ∑ e : E, w e * Real.exp (L (y_t (t + 1), z_t t) e) * L (0, f) e :=
            Finset.sum_le_sum fun e _ ↦ hpt e
        _ = ∑ r : Fin n, eta_t r * f r := hLf
        _ = 1 := by simp_rw [f, mul_div_cancel₀ _ (heta_pos _).ne', hp_sum]
    have hm0_diff : ∑ e : E, m0 e * (L (y_t (t + 1), z_t (t + 1)) e - L (y_t (t + 1), z_t t) e) =
        ∑ r : Fin n, p r * Real.log (p r / eta_t r) := by
      have hB0_adm := mem_nonuniformBroadcastAdmissible_iff.mp
        (mem_nonuniformBroadcastFeasible_iff.mp hB₀_feas).1
      have hL_m0 := sum_broadcast_L (lam := lam) (p := p) hA_nn (fun k hk ↦ (hB0_adm.1 k hk).2)
        (mem_nonuniformBroadcastFeasible_iff.mp hB₀_feas).2.1 0 (z_t (t + 1) - z_t t)
      have hstep_B0 (r : Fin n) : ∑ k ∈ Finset.Icc 2 K, lam k * broadcastStep (B₀ k) p r = p r := by
        rw [← nonuniformBroadcastStep_apply, hB0_adm.2.2]
      simp_rw [hstep_B0, Pi.sub_apply, hdz] at hL_m0
      simp_rw [fun e : E ↦ (by rw [hL_sub]; simp :
        L (y_t (t + 1), z_t (t + 1)) e - L (y_t (t + 1), z_t t) e = L (0, z_t (t + 1) - z_t t) e)]
      simpa [L, m0, ← Finset.sum_sub_distrib, hdz] using hL_m0
    have hrew : g (L (y_t (t + 1), z_t t)) - g (L (y_t (t + 1), z_t (t + 1))) =
        ((∑ e : E, w e * Real.exp (L (y_t (t + 1), z_t t) e)) -
          ∑ e : E, w e * Real.exp (L (y_t (t + 1), z_t (t + 1)) e)) +
        ∑ e : E, m0 e * (L (y_t (t + 1), z_t (t + 1)) e - L (y_t (t + 1), z_t t) e) := by
      dsimp only [g]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    exact (finite_pinsker hp_pos heta_pos hp_sum heta_sum).trans
      (by rw [hrew, hL_q, hm0_diff]; linarith)
  have hg_next_le (t : ℕ) : g (L (y_t (t + 1), z_t (t + 1))) ≤ g (L (y_t (t + 1), z_t t)) := by
    have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) * ∑ r : Fin n, (p r - dEta (u_t (t + 1)) (v_t t) r) ^ 2 := by
      positivity
    linarith [hz_drop_and_eta t]
  have hg_t_le (t : ℕ) : g (L (y_t t, z_t t)) ≤ g (L (y_t 0, z_t 0)) := by
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact (hg_next_le t).trans ((hg_mid_le t).trans ih)
  obtain ⟨t_min, t_max, ht_sub⟩ := dual_sublevel_bounds hw_pos hm0_pos (g (L (y_t 0, z_t 0)))
  have ht_t (t : ℕ) (e : E) := ht_sub _ (hg_t_le t) e
  have ht_mid (t : ℕ) (e : E) := ht_sub _ ((hg_mid_le t).trans (hg_t_le t)) e
  have ht_star (e : E) := ht_sub _ (hg_star_le (y_t 0) (z_t 0)) e
  let σ : ℝ := w_min * Real.exp t_min
  have hσ_pos : 0 < σ := mul_pos hw_min_pos (Real.exp_pos t_min)
  let Δ (t : ℕ) : ℝ := g (L (y_t t, z_t t)) - g (L (yStar, zStar))
  let Δ_mid (t : ℕ) : ℝ := g (L (y_t (t + 1), z_t t)) - g (L (yStar, zStar))
  have hΔ_nn (t : ℕ) : 0 ≤ Δ t := sub_nonneg.mpr (hg_star_le (y_t t) (z_t t))
  have hΔ_mid_nn (t : ℕ) : 0 ≤ Δ_mid t := sub_nonneg.mpr (hg_star_le (y_t (t + 1)) (z_t t))
  have hΔ_sq_le (y z : Fin n → ℝ) (hyz : ∀ e : E, t_min ≤ L (y, z) e) :
      ∑ e : E, (L (y, z) e - L (yStar, zStar) e) ^ 2 ≤
        (2 / σ) * (g (L (y, z)) - g (L (yStar, zStar))) := by
    have hsc :=
      dual_strong_convex_sub (m0 := m0) hw_min_le hw_min_pos.le (fun e ↦ (ht_star e).1) hyz
    have hdiff : ∑ e : E, (w e * Real.exp (L (yStar, zStar) e) - m0 e) *
        (L (y, z) e - L (yStar, zStar) e) = 0 := by
      simp_rw [hL_sub]; exact hgrad_star (y - yStar) (z - zStar)
    rw [hdiff, zero_add] at hsc
    exact le_of_eq_of_le (by field_simp [hσ_pos.ne'])
      (mul_le_mul_of_nonneg_left (show (σ / 2) * ∑ e : E,
        (L (y, z) e - L (yStar, zStar) e) ^ 2 ≤ g (L (y, z)) - g (L (yStar, zStar)) from hsc)
        (by positivity))
  obtain ⟨C_L, hC_L_nn, hLift⟩ := exists_linear_lift_bound_snd L
  let M_c : ℝ := 8 * C_L / σ
  have hM_c_nn : 0 ≤ M_c := by positivity
  let r : ℝ := M_c / (1 + M_c)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hΔ_rec (t : ℕ) : Δ (t + 1) ≤ r * Δ t := by
    obtain ⟨⟨y', z'⟩, hLyz', hz'_sq⟩ := hLift _ ⟨(yStar - y_t (t + 1), zStar - z_t t), rfl⟩
    let eta_t := dEta (u_t (t + 1)) (v_t t)
    have hΔ_ub : Δ_mid t ≤ ∑ r' : Fin n, (p r' - eta_t r') * z' r' := by
      have hcv := dual_convex_sub (m0 := m0) (fun e ↦ (hw_pos e).le)
        (L (y_t (t + 1), z_t t)) (L (yStar, zStar))
      have hsum_neg : ∑ e : E, (w e * Real.exp (L (y_t (t + 1), z_t t) e) - m0 e) *
          (L (yStar, zStar) e - L (y_t (t + 1), z_t t) e) =
          -∑ e : E, (w e * Real.exp (L (y_t (t + 1), z_t t) e) - m0 e) * L (-y', -z') e := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun e _ ↦ by
          have hLm : L (-y', -z') e = -L (y', z') e := by
            dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
            simp only [Pi.neg_apply, Finset.sum_neg_distrib]; ring
          rw [(hL_sub _ _ _ _ e).trans (congrFun hLyz' e).symm, hLm]; ring
      have hgrad_neg := hgrad_at _ _ _ _ (hy_exp (t + 1)) (hz_exp t) (-y') (-z')
      have hphi_zero : ∑ a : Fin n, p a * (dPhi (u_t (t + 1)) (v_t t) a - 1) * (-y') a = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by rw [show dPhi _ _ a = 1 from hrow_mid t a]; ring
      rw [hphi_zero, zero_add] at hgrad_neg
      rw [hgrad_neg, show ∑ r' : Fin n, (eta_t r' - p r') * (-z') r' =
        ∑ r' : Fin n, (p r' - eta_t r') * z' r' from Finset.sum_congr rfl fun _ _ ↦ by
          simp only [Pi.neg_apply]; ring] at hsum_neg
      dsimp only [Δ_mid, g]; linarith
    have heta_sq : ∑ r' : Fin n, (p r' - eta_t r') ^ 2 ≤ 4 * (Δ t - Δ (t + 1)) := by
      have hz := hz_drop_and_eta t; dsimp only [Δ_mid, Δ] at *; linarith [hg_mid_le t]
    have hz'_le : ∑ r' : Fin n, (z' r') ^ 2 ≤ C_L * ((2 / σ) * Δ_mid t) := by
      rw [show ∑ e : E, (L (yStar - y_t (t + 1), zStar - z_t t) e) ^ 2 =
        ∑ e : E, (L (y_t (t + 1), z_t t) e - L (yStar, zStar) e) ^ 2 from
          Finset.sum_congr rfl fun e _ ↦ by rw [← hL_sub]; ring] at hz'_sq
      exact hz'_sq.trans (mul_le_mul_of_nonneg_left (hΔ_sq_le _ _ fun e ↦ (ht_mid t e).1) hC_L_nn)
    have hsub_nn : 0 ≤ Δ t - Δ (t + 1) := by
      have := (hg_next_le t).trans (hg_mid_le t); dsimp only [Δ]; linarith
    have hsq_le : (Δ_mid t) ^ 2 ≤ M_c * (Δ t - Δ (t + 1)) * Δ_mid t := calc
      (Δ_mid t) ^ 2 ≤ (∑ r' : Fin n, (p r' - eta_t r') * z' r') ^ 2 :=
          pow_le_pow_left₀ (hΔ_mid_nn t) hΔ_ub 2
      _ ≤ (∑ r' : Fin n, (p r' - eta_t r') ^ 2) * ∑ r' : Fin n, (z' r') ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r' ↦ p r' - eta_t r') z'
      _ ≤ (4 * (Δ t - Δ (t + 1))) * (C_L * ((2 / σ) * Δ_mid t)) :=
          mul_le_mul heta_sq hz'_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = M_c * (Δ t - Δ (t + 1)) * Δ_mid t := by dsimp only [M_c]; ring
    have hlin_mid : Δ_mid t ≤ M_c * (Δ t - Δ (t + 1)) := by
      rcases (hΔ_mid_nn t).eq_or_lt with h0 | hpos
      · rw [← h0]; exact mul_nonneg hM_c_nn hsub_nn
      · exact le_of_mul_le_mul_right (by simpa [sq] using hsq_le) hpos
    have hlin : Δ (t + 1) ≤ M_c * (Δ t - Δ (t + 1)) :=
      (show Δ (t + 1) ≤ Δ_mid t by dsimp only [Δ, Δ_mid]; linarith [hg_next_le t]).trans hlin_mid
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith
  have hΔ_geom (t : ℕ) : Δ t ≤ r ^ t * Δ 0 := by
    induction t with | zero => simp | succ t ih =>
      exact (hΔ_rec t).trans ((mul_le_mul_of_nonneg_left ih hr0).trans_eq (by rw [pow_succ']; ring))
  let pr_max : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun e : E ↦ broadcastPrior p (A e.1.1.1) e.1.2)
  have hpr_max_nn : 0 ≤ pr_max := le_trans (by
    have hk0 : 0 < e₀.1.1.1 := by have := (Finset.mem_Icc.mp e₀.1.1.2).1; omega
    rw [broadcastPrior_apply_of_pos hk0]; exact mul_nonneg (hp_pos _).le e₀.2.le)
    (Finset.le_sup' _ (Finset.mem_univ e₀))
  let C : ℝ := pr_max * Real.exp t_max * Real.sqrt ((Fintype.card E : ℝ) * (2 / σ) * Δ 0)
  let ρ : ℝ := Real.sqrt r
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg r
  have hρ1 : ρ < 1 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [Real.sq_sqrt hr0, one_pow]; exact hr1)
  have hl1_bound (t : ℕ) : ∑ k ∈ S, ∑ j : Fin k → Fin n, |B_t t k j - BStar k j| ≤ C * ρ ^ t := by
    have hsum_E : ∑ k ∈ S, ∑ j : Fin k → Fin n, |B_t t k j - BStar k j| =
        ∑ e : E, |B_t t e.1.1.1 e.1.2 - BStar e.1.1.1 e.1.2| := by
      let F (kj : Idx) : ℝ := |B_t t kj.1.1 kj.2 - BStar kj.1.1 kj.2|
      rw [← Finset.sum_coe_sort S (fun k ↦ ∑ j : Fin k → Fin n, |B_t t k j - BStar k j|),
        ← Fintype.sum_sigma (f := F)]
      symm
      change ∑ e : E, F e.1 = ∑ kj : Idx, F kj
      rw [← Finset.sum_subtype (Finset.univ.filter fun kj : Idx ↦ 0 < A kj.1.1 kj.2)
        (fun _ ↦ by simp)]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun kj _ hkj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hkj
      have hk0 : 0 < kj.1.1 := by have := (Finset.mem_Icc.mp kj.1.2).1; omega
      have hPr0 : broadcastPrior p (A kj.1.1) kj.2 = 0 := by
        rw [broadcastPrior_apply_of_pos hk0,
          le_antisymm hkj (isNonnegTensor_iff.mp (hA_nn kj.1.1 kj.1.2) _), mul_zero]
      dsimp only [F, B_t, BStar, Sc]
      simp only [show kj.1.1 ∈ Finset.Icc 2 K from kj.1.2, kj.1.2, ↓reduceIte,
        broadcastArityScale_apply, broadcastScale_apply_of_pos hk0, hPr0, zero_mul, sub_self,
        abs_zero]
    have hpt (e : E) : |B_t t e.1.1.1 e.1.2 - BStar e.1.1.1 e.1.2| ≤
        pr_max * Real.exp t_max * |L (y_t t, z_t t) e - L (yStar, zStar) e| := by
      have hk0 : 0 < e.1.1.1 := by have := (Finset.mem_Icc.mp e.1.1.2).1; omega
      have hpr_nn : 0 ≤ broadcastPrior p (A e.1.1.1) e.1.2 := by
        rw [broadcastPrior_apply_of_pos hk0]; exact mul_nonneg (hp_pos _).le e.2.le
      dsimp only [B_t, BStar]
      simp only [show e.1.1.1 ∈ Finset.Icc 2 K from e.1.1.2, e.1.1.2, ↓reduceIte]
      change |Sc e.1.1.1 (u_t t) (v_t t) e.1.2 - Sc e.1.1.1 uStar vStar e.1.2| ≤ _
      rw [hB_exp _ _ (y_t t) (z_t t) (hy_exp t) (hz_exp t) e,
        hB_exp uStar vStar yStar zStar hyStar_exp hzStar_exp e, ← mul_sub, abs_mul,
        abs_of_nonneg hpr_nn, mul_assoc]
      exact mul_le_mul (Finset.le_sup' (f := fun e' : E ↦ broadcastPrior p (A e'.1.1.1) e'.1.2)
        (Finset.mem_univ e)) (exp_lipschitz_le (ht_star e).2 (ht_t t e).2) (abs_nonneg _)
        hpr_max_nn
    have hdiff_l1 : ∑ e : E, |L (y_t t, z_t t) e - L (yStar, zStar) e| ≤
        Real.sqrt ((Fintype.card E : ℝ) * (2 / σ) * Δ 0) * ρ ^ t := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset E)
        (fun _ ↦ (1 : ℝ)) (fun e ↦ |L (y_t t, z_t t) e - L (yStar, zStar) e|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        sq_abs] at hcs
      have hsq : (∑ e : E, |L (y_t t, z_t t) e - L (yStar, zStar) e|) ^ 2 ≤
          (Real.sqrt ((Fintype.card E : ℝ) * (2 / σ) * Δ 0) * ρ ^ t) ^ 2 := calc
        (∑ e : E, |L (y_t t, z_t t) e - L (yStar, zStar) e|) ^ 2
          ≤ (Fintype.card E : ℝ) * ∑ e : E, (L (y_t t, z_t t) e - L (yStar, zStar) e) ^ 2 := hcs
        _ ≤ (Fintype.card E : ℝ) * ((2 / σ) * Δ t) :=
            mul_le_mul_of_nonneg_left (hΔ_sq_le _ _ fun e ↦ (ht_t t e).1) (Nat.cast_nonneg _)
        _ ≤ (Fintype.card E : ℝ) * ((2 / σ) * (r ^ t * Δ 0)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hΔ_geom t) (by positivity))
              (Nat.cast_nonneg _)
        _ = (Real.sqrt ((Fintype.card E : ℝ) * (2 / σ) * Δ 0) * ρ ^ t) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm t 2, pow_mul,
              Real.sq_sqrt (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (hΔ_nn 0)),
              Real.sq_sqrt hr0]; ring
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
    calc ∑ k ∈ S, ∑ j : Fin k → Fin n, |B_t t k j - BStar k j|
        = ∑ e : E, |B_t t e.1.1.1 e.1.2 - BStar e.1.1.1 e.1.2| := hsum_E
      _ ≤ ∑ e : E, pr_max * Real.exp t_max * |L (y_t t, z_t t) e - L (yStar, zStar) e| :=
          Finset.sum_le_sum fun e _ ↦ hpt e
      _ = pr_max * Real.exp t_max * ∑ e : E, |L (y_t t, z_t t) e - L (yStar, zStar) e| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C * ρ ^ t := (mul_le_mul_of_nonneg_left hdiff_l1 (mul_nonneg hpr_max_nn
          (Real.exp_pos _).le)).trans_eq (by dsimp only [C]; ring)
  refine ⟨BStar, C, ρ, by positivity, hρ0, hρ1, hBStar_feas, hBStar_min, hpos_iter, hrow_mid,
    hl1_bound, tendsto_pi_nhds.mpr fun k ↦ tendsto_pi_nhds.mpr fun j ↦ ?_⟩
  by_cases hk : k ∈ S
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (g := fun t : ℕ ↦ C * ρ ^ t)
      (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C))
    rw [Real.norm_eq_abs]
    exact (Finset.single_le_sum (f := fun j' : Fin k → Fin n ↦ |B_t t k j' - BStar k j'|)
      (fun j' _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans ((Finset.single_le_sum
        (f := fun k' ↦ ∑ j' : Fin k' → Fin n, |B_t t k' j' - BStar k' j'|)
        (fun k' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hk).trans (hl1_bound t))
  · simp only [B_t, BStar, show k ∉ Finset.Icc 2 K from hk, show k ∉ S from hk, ↓reduceIte,
      Pi.zero_apply]; exact tendsto_const_nhds

/-- Entrywise geometric convergence and `Filter.Tendsto` for `projectedBroadcastKernel` induced
by `ℓ₁` tensor convergence. -/
theorem broadcastSinkhorn_projectedKernel_tendsto {K n : ℕ} {lam : ℕ → ℝ}
    {B_t : ℕ → LayeredTensor n} {BStar : LayeredTensor n} {C ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hl1 : ∀ t : ℕ, ∑ k ∈ Finset.Icc 2 K, ∑ j : Fin k → Fin n, |B_t t k j - BStar k j| ≤
      C * ρ ^ t) :
    (∀ t : ℕ, ∀ a r : Fin n,
      |projectedBroadcastKernel K n lam (B_t t) a r - projectedBroadcastKernel K n lam BStar a r| ≤
        (∑ k ∈ Finset.Icc 2 K, |lam k|) * C * ρ ^ t) ∧
    Filter.Tendsto (fun t ↦ projectedBroadcastKernel K n lam (B_t t)) Filter.atTop
      (nhds (projectedBroadcastKernel K n lam BStar)) := by
  classical
  let L_sum : ℝ := ∑ k ∈ Finset.Icc 2 K, |lam k|
  have hL_nn : 0 ≤ L_sum := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hentry (t : ℕ) (a r : Fin n) :
      |projectedBroadcastKernel K n lam (B_t t) a r - projectedBroadcastKernel K n lam BStar a r| ≤
        L_sum * C * ρ ^ t := by
    rw [projectedBroadcastKernel_apply, projectedBroadcastKernel_apply, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hlayer (k : ℕ) (hk : k ∈ Finset.Icc 2 K) :
        |lam k * (if hk2 : 2 ≤ k then ∑ j ∈ Finset.univ.filter
            (fun j : Fin k → Fin n ↦ j ⟨0, by omega⟩ = a ∧ j ⟨1, by omega⟩ = r), B_t t k j
          else 0) -
          lam k * (if hk2 : 2 ≤ k then ∑ j ∈ Finset.univ.filter
            (fun j : Fin k → Fin n ↦ j ⟨0, by omega⟩ = a ∧ j ⟨1, by omega⟩ = r), BStar k j
          else 0)| ≤ L_sum * ∑ j : Fin k → Fin n, |B_t t k j - BStar k j| := by
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      simp only [hk2, ↓reduceDIte, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
      refine mul_le_mul (Finset.single_le_sum (fun m _ ↦ abs_nonneg (lam m)) hk) ?_
        (abs_nonneg _) hL_nn
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _)
    calc ∑ k ∈ Finset.Icc 2 K, _
        ≤ ∑ k ∈ Finset.Icc 2 K, L_sum * ∑ j : Fin k → Fin n, |B_t t k j - BStar k j| :=
          Finset.sum_le_sum hlayer
      _ = L_sum * ∑ k ∈ Finset.Icc 2 K, ∑ j : Fin k → Fin n, |B_t t k j - BStar k j| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ L_sum * (C * ρ ^ t) := mul_le_mul_of_nonneg_left (hl1 t) hL_nn
      _ = L_sum * C * ρ ^ t := by ring
  refine ⟨hentry, tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun r ↦ ?_⟩
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (g := fun t : ℕ ↦ L_sum * C * ρ ^ t)
    (fun _ ↦ norm_nonneg _) (fun t ↦ by simpa [Real.norm_eq_abs] using hentry t a r)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul (L_sum * C)))

/-! ### Non-Degenerate `K = 3, n = 3` Loopless Mixed-Arity Witness -/

/-- Non-degenerate `K = 3, n = 3` loopless mixed-arity witness with positive mixture weights
`lam = (1/2, 1/2)` and non-uniform target distribution `p ∈ PosProbSimplex 3`. Instantiates
`exists_dampedSinkhornBroadcastStep_fixedPoint`,
`dampedSinkhornBroadcastStep_fixedPoint_gauge_bipartite2`, `broadcastSinkhorn_linear_convergence`,
and `broadcastSinkhorn_projectedKernel_tendsto` on the Slater-feasible pair of complete loopless
`2`- and `3`-uniform one-tail directed hypergraphs on `Fin 3`, where no shared un-damped
`broadcastScale` represents the unique KL minimizer `BStar`. -/
theorem witnessBroadcastSinkhorn_mixed_arity :
    let lam : ℕ → ℝ := fun k ↦ if k = 2 ∨ k = 3 then 1 / 2 else 0
    ∃ (p : Fin 3 → ℝ) (H₂ H₃ : DirectedHypergraph (Fin 3)),
      let A : LayeredTensor 3 := fun k ↦
        if h2 : k = 2 then h2 ▸ broadcastAdjTensor 2 3 H₂
        else if h3 : k = 3 then h3 ▸ broadcastAdjTensor 3 3 H₃ else 0
      IsOneTailUniform 2 H₂ ∧ IsOneTailUniform 3 H₃ ∧
        (∀ k ∈ Finset.Icc 2 3, 0 < lam k) ∧ (∑ k ∈ Finset.Icc 2 3, lam k = 1) ∧
        p ∈ PosProbSimplex 3 ∧
        (∀ k ∈ Finset.Icc 2 3, IsNonnegTensor (A k) ∧ IsFrontSymmetric (A k)) ∧
        (∀ a : Fin 3, A 2 ![a, a] = 0) ∧
        (∃ a r : Fin 3, 0 < A 2 ![a, r]) ∧
        (∃ j : Fin 3 → Fin 3, 0 < A 3 j) ∧
        (∃ B₀ ∈ NonuniformBroadcastFeasible 3 3 lam p A,
          ∀ k ∈ Finset.Icc 2 3, HasSameSupport (B₀ k) (A k)) ∧
        (∃ uStar vStar : Fin 3 → ℝ, (∀ i, 0 < uStar i) ∧ (∀ i, 0 < vStar i) ∧
          dampedSinkhornBroadcastStep 3 3 lam p A (uStar, vStar) = (uStar, vStar)) ∧
        (∀ u₁ v₁ u₂ v₂ : Fin 3 → ℝ,
          (∀ i, 0 < u₁ i) → (∀ i, 0 < v₁ i) → (∀ i, 0 < u₂ i) → (∀ i, 0 < v₂ i) →
          dampedSinkhornBroadcastStep 3 3 lam p A (u₁, v₁) = (u₁, v₁) →
          dampedSinkhornBroadcastStep 3 3 lam p A (u₂, v₂) = (u₂, v₂) →
          ∃ c : ℝ, 0 < c ∧ u₂ = c • u₁ ∧ v₂ = c⁻¹ • v₁) ∧
        ∃ BStar ∈ NonuniformBroadcastFeasible 3 3 lam p A,
          (∀ B ∈ NonuniformBroadcastFeasible 3 3 lam p A,
            nonuniformPivotBroadcastKL 3 3 lam p BStar A ≤
              nonuniformPivotBroadcastKL 3 3 lam p B A) ∧
          (¬ ∃ u v : Fin 3 → ℝ, ∀ k ∈ Finset.Icc 2 3,
            BStar k = broadcastScale (broadcastPrior p (A k)) u v) ∧
          ∀ u₀ v₀ : Fin 3 → ℝ, (∀ i, 0 < u₀ i) → (∀ i, 0 < v₀ i) →
            let step := dampedSinkhornBroadcastStep 3 3 lam p A
            let B_t : ℕ → LayeredTensor 3 := fun t k ↦
              if k ∈ Finset.Icc 2 3 then
                broadcastArityScale k 3 (broadcastPrior p (A k))
                  ((step^[t] (u₀, v₀)).1) ((step^[t] (u₀, v₀)).2)
              else 0
            ∃ C ρ : ℝ, 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
              (∀ t : ℕ, ∑ k ∈ Finset.Icc 2 3, ∑ j : Fin k → Fin 3,
                |B_t t k j - BStar k j| ≤ C * ρ ^ t) ∧
              Filter.Tendsto B_t Filter.atTop (nhds BStar) ∧
              (∀ t : ℕ, ∀ a r : Fin 3,
                |projectedBroadcastKernel 3 3 lam (B_t t) a r -
                  projectedBroadcastKernel 3 3 lam BStar a r| ≤
                  (∑ k ∈ Finset.Icc 2 3, |lam k|) * C * ρ ^ t) ∧
              Filter.Tendsto (fun t ↦ projectedBroadcastKernel 3 3 lam (B_t t))
                Filter.atTop (nhds (projectedBroadcastKernel 3 3 lam BStar)) := by
  intro lam
  refine ⟨mixedProb3, completeDigraph3, completeOneTail3x3, ?_⟩
  intro A
  have hIcc : (Finset.Icc 2 3 : Finset ℕ) = {2, 3} := by decide
  obtain ⟨hU2, hU3, hlam_pos, hlam_sum, hp_mem, hFeas0, hSame2, hSame3, hOpt0, hNoShared⟩ :=
    nonuniform_broadcast_no_shared_v
  have hA_prop : ∀ k ∈ Finset.Icc 2 3, IsNonnegTensor (A k) ∧ IsFrontSymmetric (A k) := by
    intro k hk
    rw [hIcc] at hk
    fin_cases hk
    · simp only [A, ↓reduceDIte]
      exact ⟨isNonnegTensor_broadcastAdjTensor 2 3 _, isFrontSymmetric_broadcastAdjTensor 2 3 _⟩
    · simp only [A, Nat.reduceEqDiff, ↓reduceDIte]
      exact ⟨isNonnegTensor_broadcastAdjTensor 3 3 _, isFrontSymmetric_broadcastAdjTensor 3 3 _⟩
  have hA2_val (a r : Fin 3) : A 2 ![a, r] = if a = r then 0 else 1 / 2 := by
    simp only [A, ↓reduceDIte]
    exact broadcastAdjTensor_K3_apply a r
  have hA3_val (j : Fin 3 → Fin 3) :
      A 3 j = if j 0 ≠ j 1 ∧ j 0 ≠ j 2 ∧ j 1 ≠ j 2 then 1 / 2 else 0 := by
    simp only [A, Nat.reduceEqDiff, ↓reduceDIte]
    exact broadcastAdjTensor_3_3_apply j
  have hSlater : ∃ B₀ ∈ NonuniformBroadcastFeasible 3 3 lam mixedProb3 A,
      ∀ k ∈ Finset.Icc 2 3, HasSameSupport (B₀ k) (A k) :=
    ⟨mixedOptimalKernel, hFeas0, fun k hk ↦ by
      rw [hIcc] at hk
      fin_cases hk
      · exact hSame2
      · exact hSame3⟩
  have hConn : ∀ x y : Fin 3 ⊕ Fin 3, Relation.EqvGen (fun x y : Fin 3 ⊕ Fin 3 ↦
      ∃ a r : Fin 3, (x = Sum.inl a ∧ y = Sum.inr r ∨ x = Sum.inr r ∧ y = Sum.inl a) ∧
        0 < A 2 ![a, r]) x y := by
    let R : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → Prop := fun x y ↦
      ∃ a r : Fin 3, (x = Sum.inl a ∧ y = Sum.inr r ∨ x = Sum.inr r ∧ y = Sum.inl a) ∧
        0 < A 2 ![a, r]
    have hlr {a r : Fin 3} (h : a ≠ r) : Relation.EqvGen R (Sum.inl a) (Sum.inr r) :=
      Relation.EqvGen.rel _ _ ⟨a, r, Or.inl ⟨rfl, rfl⟩, by rw [hA2_val]; simp [h]⟩
    have hrl {a r : Fin 3} (h : a ≠ r) : Relation.EqvGen R (Sum.inr r) (Sum.inl a) :=
      (hlr h).symm
    have h0 (x : Fin 3 ⊕ Fin 3) : Relation.EqvGen R (Sum.inl 0) x := by
      have h0_1 : Relation.EqvGen R (Sum.inl 0) (Sum.inr 1) := hlr (by decide)
      have h0_2l : Relation.EqvGen R (Sum.inl 0) (Sum.inl 2) :=
        h0_1.trans _ _ _ (hrl (by decide))
      have h0_0r : Relation.EqvGen R (Sum.inl 0) (Sum.inr 0) :=
        h0_2l.trans _ _ _ (hlr (by decide))
      have h0_1l : Relation.EqvGen R (Sum.inl 0) (Sum.inl 1) :=
        h0_0r.trans _ _ _ (hrl (by decide))
      have h0_2r : Relation.EqvGen R (Sum.inl 0) (Sum.inr 2) := hlr (by decide)
      cases x with
      | inl a => fin_cases a <;> first | exact Relation.EqvGen.refl _ | exact h0_1l | exact h0_2l
      | inr r => fin_cases r <;> first | exact h0_0r | exact h0_1 | exact h0_2r
    exact fun x y ↦ (h0 x).symm.trans _ _ _ (h0 y)
  have hFix :=
    exists_dampedSinkhornBroadcastStep_fixedPoint (by omega) hlam_pos hp_mem hA_prop hSlater
  refine ⟨hU2, hU3, hlam_pos, hlam_sum, hp_mem, hA_prop,
    fun a ↦ by rw [hA2_val]; simp,
    ⟨0, 1, by rw [hA2_val]; norm_num⟩,
    ⟨![0, 1, 2], by rw [hA3_val]; norm_num⟩,
    hSlater, hFix,
    fun u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hf₁ hf₂ ↦
      dampedSinkhornBroadcastStep_fixedPoint_gauge_bipartite2 (by omega) (by omega)
        hlam_pos hp_mem hA_prop hConn hu₁ hv₁ hu₂ hv₂ hf₁ hf₂,
    mixedOptimalKernel, hFeas0, fun B hB ↦ (hOpt0 B hB).1, hNoShared, fun u₀ v₀ hu₀ hv₀ ↦ ?_⟩
  intro step B_t
  obtain ⟨BStar, C, ρ, hC, hρ0, hρ1, hBStar_feas, hBStar_min, _, _, hl1, htend⟩ :=
    broadcastSinkhorn_linear_convergence (by omega) hlam_pos hp_mem hA_prop hSlater hu₀ hv₀
  have hEq : BStar = mixedOptimalKernel :=
    (hOpt0 BStar hBStar_feas).2 (hBStar_min mixedOptimalKernel hFeas0)
  subst hEq
  obtain ⟨hproj_bd, hproj_tend⟩ := broadcastSinkhorn_projectedKernel_tendsto hρ0 hρ1 hl1
  exact ⟨C, ρ, hC, hρ0, hρ1, hl1, htend, hproj_bd, hproj_tend⟩

end Papers.arxiv_2603_12098
