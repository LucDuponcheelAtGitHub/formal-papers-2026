module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Scholten,
   "Long Time Behaviour of the Two-Component Becker--Döring System",
   arXiv:2609.29891 (v2), https://arxiv.org/abs/2609.29891v2.
   Original paper copyright (c) 2026 Jens Scholten, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2609_29891.OneComponentDefs
public import Papers.arxiv_2609_29891.EntropyDissipation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Compactness.Compact
import TauCeti.Topology.Order.MonotoneConvergence

/-!
# One-Component Relative-Entropy Dissipation and Equilibrium Trajectory Convergence

This module establishes the relative-entropy dissipation inequality, uniform coordinate Lipschitz
continuity, $\omega$-limit equilibrium characterization, weak* asymptotic energy continuity, and
full-trajectory equilibrium convergence $c_r(t) \to z_*^r Q_r$ for unique global mild solutions of
the one-component Becker--Döring system (`MainTheorem.tex` §3.3, `theorems/longtimeSlemrod.tex` in
`arXiv:2609.29891v2`), all under standard Lean axioms:

1. **Dissipation contraction under `binomialProj` (`logDissKernel_add_le`,
   `ocDissipation_binomialProj_le`)**: proves joint subadditivity of `logDissKernel` on
   $[0, \infty)^2$ via the log-sum inequality and deduces
   $D_1(\mathrm{binomialProj}(C)) \le D_2(C)$ for two-component binomial-lift kernels.
2. **One-component relative-entropy dissipation (`hasRootBounds_twoCompQ`,
   `ocIsGlobalMildSolution_concat`, `ocRelEntropy_dissipation_of_unique`)**: lifts initial slices
   $c(t_1)$ by `binomialLift (1 / 2)`, applies `entropyInequality` and
   `entropyInequality_relEntropy` to the symmetric two-component system, concatenates trajectories,
   and uses uniqueness of one-component mild solutions to transfer monotonicity and integrated
   dissipation bounds to $H_1[c(t) \mid \bar{c}^{z_s / 2}]$.
3. **Uniform Lipschitz bounds and $\omega$-limit equilibria (`ocIsGlobalMildSolution_lipschitz`,
   `omegaLimit_eq_ocEquil`)**: derives uniform coordinate Lipschitz continuity from $O(r)$ rate
   bounds and mass conservation, then extracts vanishing flux $a_n y_1 y_n = b_{n+1} y_{n+1}$ at
   every sequential limit point to show $y_r = y_1^r Q_r$ with $y_1 \in [0, z_s]$.
4. **Weak* energy continuity and unique asymptotic fugacity (`tendsto_ocRelEntropy_weakStar`,
   `strictAntiOn_ocAsymptoticEnergy`, `exists_tendsto_ocEquil_of_unique`)**: proves weak*
   continuity of the mass-corrected relative entropy on bounded-mass fibers, strict antitonicity of
   $z \mapsto H_1[\bar{c}^z \mid \bar{c}^{z_0}] + (\rho - \rho(\bar{c}^z)) \ln(z_s / z_0)$, and
   full convergence $c_r(t) \to z_*^r Q_r$ as $t \to \infty$ for a unique $z_* \in [0, z_s]$.

## Source correspondence

* One-component dynamics, free energy, and equilibria: `Introduction.tex` lines 5–37.
* Binomial reduction and Theorem 3.10 (`longtimeSlemrod`): `MainTheorem.tex` lines 71–83,
  `theorems/longtimeSlemrod.tex` (`arXiv:2609.29891v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29891

open scoped ENNReal Interval
open Filter Topology Set MeasureTheory

/-! ### Subadditivity of `logDissKernel` and Projection Contraction of Dissipation -/

private lemma mul_log_div_add_le {u₁ u₂ v₁ v₂ : ℝ}
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    (u₁ + u₂) * Real.log ((u₁ + u₂) / (v₁ + v₂)) ≤
      u₁ * Real.log (u₁ / v₁) + u₂ * Real.log (u₂ / v₂) := by
  set U := u₁ + u₂
  set V := v₁ + v₂
  have hU : 0 < U := add_pos hu₁ hu₂
  have hV : 0 < V := add_pos hv₁ hv₂
  have hstep : ∀ {u v : ℝ}, 0 < u → 0 < v →
      u * (Real.log (U / V) - Real.log (u / v)) ≤ v * U / V - u := fun {u v} hu hv ↦ by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hv hU) (mul_pos hu hV))
    have heq : (v * U) / (u * V) = (U / V) / (u / v) := by field_simp [hu.ne', hv.ne', hV.ne']
    rw [heq, Real.log_div (div_pos hU hV).ne' (div_pos hu hv).ne'] at hlog
    have hm := mul_le_mul_of_nonneg_left hlog hu.le
    have hsimp : u * ((U / V) / (u / v) - 1) = v * U / V - u := by
      field_simp [hu.ne', hv.ne', hV.ne']
    linarith
  have h1 := hstep hu₁ hv₁
  have h2 := hstep hu₂ hv₂
  have hsum : v₁ * U / V + v₂ * U / V - (u₁ + u₂) = 0 := by
    have : (v₁ + v₂) * U / V = U := by change V * U / V = U; field_simp [hV.ne']
    linarith [show v₁ * U / V + v₂ * U / V = (v₁ + v₂) * U / V by ring]
  have htot : U * Real.log (U / V) - (u₁ * Real.log (u₁ / v₁) + u₂ * Real.log (u₂ / v₂)) =
      u₁ * (Real.log (U / V) - Real.log (u₁ / v₁)) +
        u₂ * (Real.log (U / V) - Real.log (u₂ / v₂)) := by dsimp [U]; ring
  linarith

private lemma logDissKernel_of_pos_se {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logDissKernel x y = ENNReal.ofReal ((x - y) * Real.log (x / y)) := by
  rw [logDissKernel_def, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_le.mpr hx)),
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx, hy⟩ h)]

private lemma logDissKernel_eq_top_of_mismatch {x y : ℝ}
    (hm : (x = 0 ∧ 0 < y) ∨ (0 < x ∧ y = 0)) : logDissKernel x y = ⊤ := by
  rw [logDissKernel_def]
  rcases hm with ⟨rfl, hy0⟩ | ⟨hx0, rfl⟩
  · simp [not_le.mpr hy0]
  · simp [not_le.mpr hx0]

/-- Joint subadditivity of `logDissKernel` on non-negative arguments. -/
theorem logDissKernel_add_le {u₁ u₂ v₁ v₂ : ℝ}
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    logDissKernel (u₁ + u₂) (v₁ + v₂) ≤ logDissKernel u₁ v₁ + logDissKernel u₂ v₂ := by
  rcases hu₁.eq_or_lt with rfl | hu₁p <;> rcases hv₁.eq_or_lt with rfl | hv₁p
  · simp
  · rw [logDissKernel_eq_top_of_mismatch (Or.inl ⟨rfl, hv₁p⟩)]; simp
  · rw [logDissKernel_eq_top_of_mismatch (Or.inr ⟨hu₁p, rfl⟩)]; simp
  · rcases hu₂.eq_or_lt with rfl | hu₂p <;> rcases hv₂.eq_or_lt with rfl | hv₂p
    · simp
    · rw [logDissKernel_eq_top_of_mismatch (Or.inl ⟨rfl, hv₂p⟩)]; simp
    · rw [logDissKernel_eq_top_of_mismatch (Or.inr ⟨hu₂p, rfl⟩)]; simp
    · have hU := add_pos hu₁p hu₂p
      have hV := add_pos hv₁p hv₂p
      have hnn : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 ≤ (x - y) * Real.log (x / y) :=
        fun {x y} hx hy ↦ by
          rcases le_or_gt y x with hle | hlt
          · exact mul_nonneg (sub_nonneg.mpr hle) (Real.log_nonneg ((one_le_div hy).mpr hle))
          · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le)
              (Real.log_nonpos (div_pos hx hy).le ((div_le_one hy).mpr hlt.le))
      rw [logDissKernel_of_pos_se hU hV, logDissKernel_of_pos_se hu₁p hv₁p,
        logDissKernel_of_pos_se hu₂p hv₂p,
        ← ENNReal.ofReal_add (hnn hu₁p hv₁p) (hnn hu₂p hv₂p)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hA := mul_log_div_add_le hu₁p hu₂p hv₁p hv₂p
      have hB := mul_log_div_add_le hv₁p hv₂p hu₁p hu₂p
      have hflip : ∀ {x y : ℝ}, 0 < x → 0 < y →
          x * Real.log (x / y) + y * Real.log (y / x) = (x - y) * Real.log (x / y) :=
        fun {x y} hx hy ↦ by
          rw [Real.log_div hx.ne' hy.ne', Real.log_div hy.ne' hx.ne']; ring
      linarith [hflip hU hV, hflip hu₁p hv₁p, hflip hu₂p hv₂p]

private lemma logDissKernel_sum_le {ι : Type*} (s : Finset ι) {u v : ι → ℝ}
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    logDissKernel (∑ i ∈ s, u i) (∑ i ∈ s, v i) ≤ ∑ i ∈ s, logDissKernel (u i) (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    have hu_t : ∀ i ∈ t, 0 ≤ u i := fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    have hv_t : ∀ i ∈ t, 0 ≤ v i := fun i hi ↦ hv i (Finset.mem_insert_of_mem hi)
    exact (logDissKernel_add_le (hu j (Finset.mem_insert_self j t)) (Finset.sum_nonneg hu_t)
      (hv j (Finset.mem_insert_self j t)) (Finset.sum_nonneg hv_t)).trans
      (add_le_add_right (ih hu_t hv_t) _)

private lemma sum_slice_frag_se (B : ℕ → ℝ) (C : ℕ × ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ omegaEq n, (twoCompB B (p.1 + 1, p.2) * C (p.1 + 1, p.2) +
      twoCompBDot B (p.1, p.2 + 1) * C (p.1, p.2 + 1)) =
      B (n + 1) * binomialProj C (n + 1) := by
  have hswap : ∀ (f : ℕ × ℕ → ℝ) (m : ℕ), ∑ p ∈ omegaEq m, f p.swap = ∑ p ∈ omegaEq m, f p :=
    fun f m ↦ Finset.sum_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ mem_omegaEq_iff.mpr (by dsimp; linarith [mem_omegaEq_iff.mp hp]))
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, mem_omegaEq_iff.mpr (by dsimp; linarith [mem_omegaEq_iff.mp hp]),
        Prod.swap_swap p⟩) fun _ _ ↦ rfl
  have hb (d : ℕ × ℕ → ℝ) : ∑ p ∈ omegaEq n, twoCompB B (p.1 + 1, p.2) * d (p.1 + 1, p.2) =
      ∑ p ∈ omegaEq (n + 1), ((p.1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * B (n + 1) * d p := by
    rw [sum_omegaEq, sum_omegaEq]; symm
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, Finset.sum_range_succ', Nat.cast_zero, zero_div,
      zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have := Finset.mem_range.mp hr
    rw [twoCompB_def, ite_eq_right_iff.mpr (by dsimp; omega),
      show n + 1 - (r + 1) = n - r by omega]
    dsimp only; rw [show r + 1 + (n - r) = n + 1 by omega]
  have h2 : ∑ p ∈ omegaEq n, twoCompBDot B (p.1, p.2 + 1) * C (p.1, p.2 + 1) =
      ∑ p ∈ omegaEq (n + 1), ((p.2 : ℝ) / ((n + 1 : ℕ) : ℝ)) * B (n + 1) * C p := by
    rw [← hswap (fun p ↦ twoCompBDot B (p.1, p.2 + 1) * C (p.1, p.2 + 1)) n]
    have hbs : ∀ q : ℕ × ℕ, twoCompBDot B q = twoCompB B q.swap := fun q ↦ by
      simp [twoCompBDot_def, twoCompB_def, Nat.add_comm]
    simp only [Prod.fst_swap, Prod.snd_swap, hbs, Prod.swap_prod_mk]
    exact (hb (C ∘ Prod.swap)).trans (hswap _ (n + 1)).symm
  rw [Finset.sum_add_distrib, hb C, h2, ← Finset.sum_add_distrib, binomialProj_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← add_mul, ← add_mul, ← add_div,
    show (p.1 : ℝ) + p.2 = ((n + 1 : ℕ) : ℝ) by exact_mod_cast mem_omegaEq_iff.mp hp,
    div_self (by positivity), one_mul]

/-- Projecting $C \in X^+$ along homogeneous slices contracts entropy dissipation:
$D_1(\mathrm{binomialProj}(C)) \le D_2(C)$. -/
theorem ocDissipation_binomialProj_le {a b : ℕ → ℝ} {C : ℕ × ℕ → ℝ}
    (hRates : ∀ r ≥ 1, 0 ≤ a r ∧ 0 ≤ b (r + 1)) (hC : InXPlus C) :
    ocDissipation a b (binomialProj C) ≤
      dissipation (twoCompA a) (twoCompA a) (twoCompB b) (twoCompBDot b) C := by
  let e : (Σ n : OcOmega, {p : ℕ × ℕ // p ∈ omegaEq n.1}) ≃ Omega :=
    { toFun := fun s ↦ ⟨s.2.1, mem_Omega_iff.mpr (by rw [mem_omegaEq_iff.mp s.2.2]; exact s.1.2)⟩
      invFun := fun p ↦ ⟨⟨p.1.1 + p.1.2, p.2⟩, ⟨p.1, mem_omegaEq_iff.mpr rfl⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, hp⟩⟩ ↦ by have h := mem_omegaEq_iff.mp hp; subst h; rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  let term (p : ℕ × ℕ) : ℝ≥0∞ :=
    logDissKernel (twoCompA a p * C (1, 0) * C p) (twoCompB b (p.1 + 1, p.2) * C (p.1 + 1, p.2)) +
      logDissKernel (twoCompA a p * C (0, 1) * C p)
        (twoCompBDot b (p.1, p.2 + 1) * C (p.1, p.2 + 1))
  have hdiss : dissipation (twoCompA a) (twoCompA a) (twoCompB b) (twoCompBDot b) C =
      ∑' n : OcOmega, ∑ p ∈ omegaEq n.1, term p := by
    rw [dissipation_def, show (∑' p : Omega, _) = ∑' p : Omega, term p.1 from rfl,
      ← e.tsum_eq (fun p : Omega ↦ term p.1), tsum_sigma']
    exact tsum_congr fun n ↦ (tsum_fintype _).trans (Finset.sum_coe_sort (omegaEq n.1) term)
  rw [ocDissipation_def, hdiss]
  exact tsum_le_tsum (fun n ↦ by
    have hb_nn : ∀ p ∈ omegaEq n.1, 0 ≤ twoCompB b (p.1 + 1, p.2) ∧
        0 ≤ twoCompBDot b (p.1, p.2 + 1) := fun p hp ↦ by
      have hpeq := mem_omegaEq_iff.mp hp
      have hn1 : 1 ≤ n.1 := n.2
      refine ⟨?_, ?_⟩
      · rw [twoCompB_def, ite_eq_right_iff.mpr (by dsimp; omega)]; dsimp only
        rw [show p.1 + 1 + p.2 = n.1 + 1 by omega]
        exact mul_nonneg (by positivity) (hRates n.1 hn1).2
      · rw [twoCompBDot_def, ite_eq_right_iff.mpr (by dsimp; omega)]; dsimp only
        rw [show p.1 + (p.2 + 1) = n.1 + 1 by omega]
        exact mul_nonneg (by positivity) (hRates n.1 hn1).2
    let u (p : ℕ × ℕ) : ℝ := twoCompA a p * C (1, 0) * C p + twoCompA a p * C (0, 1) * C p
    let v (p : ℕ × ℕ) : ℝ := twoCompB b (p.1 + 1, p.2) * C (p.1 + 1, p.2) +
      twoCompBDot b (p.1, p.2 + 1) * C (p.1, p.2 + 1)
    have hu_sum : ∑ p ∈ omegaEq n.1, u p = a n.1 * binomialProj C 1 * binomialProj C n.1 := by
      have h1 : binomialProj C 1 = C (0, 1) + C (1, 0) := by
        rw [binomialProj_apply, sum_omegaEq 1, Finset.sum_range_succ, Finset.sum_range_one]
      rw [h1, binomialProj_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      dsimp only [u]; rw [twoCompA_apply, mem_omegaEq_iff.mp hp]; ring
    have hv_sum : ∑ p ∈ omegaEq n.1, v p = b (n.1 + 1) * binomialProj C (n.1 + 1) :=
      sum_slice_frag_se b C n.1
    rw [← hu_sum, ← hv_sum]
    refine (logDissKernel_sum_le (omegaEq n.1)
      (fun p hp ↦ ?_) (fun p hp ↦ ?_)).trans (Finset.sum_le_sum fun p hp ↦ ?_)
    · have hpo : p ∈ Omega := mem_Omega_iff.mpr (mem_omegaEq_iff.mp hp ▸ n.2)
      have ha0 : 0 ≤ twoCompA a p := by
        rw [twoCompA_apply, mem_omegaEq_iff.mp hp]; exact (hRates _ n.2).1
      exact add_nonneg (mul_nonneg (mul_nonneg ha0 (hC.nonneg one_zero_mem_Omega)) (hC.nonneg hpo))
        (mul_nonneg (mul_nonneg ha0 (hC.nonneg zero_one_mem_Omega)) (hC.nonneg hpo))
    · exact add_nonneg
        (mul_nonneg (hb_nn p hp).1 (hC.nonneg (succ_fst_mem_Omega p)))
        (mul_nonneg (hb_nn p hp).2 (hC.nonneg (succ_snd_mem_Omega p)))
    · have hpo : p ∈ Omega := mem_Omega_iff.mpr (mem_omegaEq_iff.mp hp ▸ n.2)
      have ha0 : 0 ≤ twoCompA a p := by
        rw [twoCompA_apply, mem_omegaEq_iff.mp hp]; exact (hRates _ n.2).1
      exact logDissKernel_add_le
        (mul_nonneg (mul_nonneg ha0 (hC.nonneg one_zero_mem_Omega)) (hC.nonneg hpo))
        (mul_nonneg (mul_nonneg ha0 (hC.nonneg zero_one_mem_Omega)) (hC.nonneg hpo))
        (mul_nonneg (hb_nn p hp).1 (hC.nonneg (succ_fst_mem_Omega p)))
        (mul_nonneg (hb_nn p hp).2 (hC.nonneg (succ_snd_mem_Omega p))))

/-! ### Binomial Root Bounds, Trajectory Concatenation, and 1-Component Entropy Dissipation -/

/-- One-component root convergence $\lim_{r\to\infty} Q_r^{1/r} = 1 / z_s$ implies
`HasRootBounds (twoCompQ Q)`. -/
theorem hasRootBounds_twoCompQ {Q : ℕ → ℝ} {zs : ℝ} (hQp : ∀ r ≥ 1, 0 < Q r) (hzs : 0 < zs)
    (hRoot : Tendsto (fun r : ℕ ↦ (Q r) ^ (1 / (r : ℝ))) atTop (nhds (1 / zs))) :
    HasRootBounds (twoCompQ Q) := by
  have hlo_ev := (tendsto_order.mp hRoot).1 (1 / (2 * zs))
    (one_div_lt_one_div_of_lt hzs (by linarith))
  have hhi_ev := (tendsto_order.mp hRoot).2 (2 / zs) (by
    rw [one_div, div_eq_mul_inv]; linarith [inv_pos.mpr hzs])
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hlo_ev
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hhi_ev
  rw [hasRootBounds_def]
  refine ⟨fun p hp ↦ mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right _ _))) (hQp _ hp),
    ⟨1 / (2 * zs), by positivity, max N₁ 1, fun p hp hN ↦ ?_⟩,
    ⟨4 / zs, by positivity, max N₂ 1, fun p hp hN ↦ ?_⟩⟩
  · set n := p.1 + p.2
    have hn1 : 1 ≤ n := mem_Omega_iff.mp hp
    have hnn : 0 ≤ 1 / (n : ℝ) := by positivity
    have hch : Q n ≤ twoCompQ Q p := by
      rw [twoCompQ_apply]
      exact le_mul_of_one_le_left (hQp n hn1).le
        (by exact_mod_cast Nat.choose_pos (Nat.le_add_right p.1 p.2))
    exact (hN₁ n ((le_max_left _ _).trans hN)).le.trans
      (Real.rpow_le_rpow (hQp n hn1).le hch hnn)
  · set n := p.1 + p.2
    have hn1 : 1 ≤ n := mem_Omega_iff.mp hp
    have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hch_nat : Nat.choose n p.1 ≤ 2 ^ n := by
      rw [← Nat.sum_range_choose n]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega : p.1 < n + 1))
    have hch : twoCompQ Q p ≤ (2 : ℝ) ^ n * Q n := by
      rw [twoCompQ_apply]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hch_nat) (hQp n hn1).le
    have h2pow : ((2 : ℝ) ^ n) ^ (1 / (n : ℝ)) = 2 := by
      rw [← Real.rpow_natCast 2 n, ← Real.rpow_mul zero_le_two, mul_one_div_cancel hnp.ne',
        Real.rpow_one]
    calc
      (twoCompQ Q p) ^ (1 / (n : ℝ)) ≤ ((2 : ℝ) ^ n * Q n) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) (hQp n hn1).le) hch (by positivity)
      _ = 2 * (Q n) ^ (1 / (n : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (hQp n hn1).le, h2pow]
      _ ≤ 2 * (2 / zs) := mul_le_mul_of_nonneg_left (hN₂ n ((le_max_left _ _).trans hN)).le
        zero_le_two
      _ = 4 / zs := by ring

private lemma ocReaction_summable_bound {a b : ℕ → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hRates : ∀ r ≥ 1, 0 ≤ a r ∧ 0 ≤ b r)
    (hSub : ∀ r ≥ 1, a r ≤ C * (r : ℝ) ∧ b r ≤ C * (r : ℝ))
    {x : ℕ → ℝ} (hx : OcInXPlus x) :
    Summable (fun n : OcOmega ↦ a n.1 * x n.1 + b (n.1 + 1) * x (n.1 + 1)) ∧
    (∑' n : OcOmega, (a n.1 * x n.1 + b (n.1 + 1) * x (n.1 + 1))) ≤ 2 * C * ocMass x ∧
    Summable (fun n : OcOmega ↦ |ocFlux a b x n.1|) ∧
    (∑' n : OcOmega, |ocFlux a b x n.1|) ≤ max (ocMass x) 1 * (2 * C * ocMass x) := by
  let sh : OcOmega → OcOmega := fun n ↦ ⟨n.1 + 1, show 1 ≤ n.1 + 1 from Nat.le_add_left 1 n.1⟩
  have hinj : Function.Injective sh := fun _ _ h ↦
    Subtype.ext (Nat.succ.inj (congrArg Subtype.val h))
  have hs1 : Summable (fun n : OcOmega ↦ C * ((n.1 : ℝ) * x n.1)) := hx.summable.mul_left C
  have hs2 : Summable (fun n : OcOmega ↦ C * (((n.1 + 1 : ℕ) : ℝ) * x (n.1 + 1))) :=
    (hs1.comp_injective hinj).congr fun _ ↦ rfl
  have hle_w : ∀ n : OcOmega, a n.1 * x n.1 + b (n.1 + 1) * x (n.1 + 1) ≤
      C * ((n.1 : ℝ) * x n.1) + C * (((n.1 + 1 : ℕ) : ℝ) * x (n.1 + 1)) := fun n ↦ by
    have hn1 : 1 ≤ n.1 + 1 := Nat.le_add_left 1 n.1
    have h1 := mul_le_mul_of_nonneg_right (hSub n.1 n.2).1 (hx.nonneg n.2)
    have h2 := mul_le_mul_of_nonneg_right (hSub (n.1 + 1) hn1).2 (hx.nonneg hn1)
    linarith
  have hnn_w : ∀ n : OcOmega, 0 ≤ a n.1 * x n.1 + b (n.1 + 1) * x (n.1 + 1) := fun n ↦
    add_nonneg (mul_nonneg (hRates n.1 n.2).1 (hx.nonneg n.2))
      (mul_nonneg (hRates (n.1 + 1) (Nat.le_add_left 1 n.1)).2
        (hx.nonneg (Nat.le_add_left 1 n.1)))
  have hsum_w : Summable (fun n : OcOmega ↦ a n.1 * x n.1 + b (n.1 + 1) * x (n.1 + 1)) :=
    Summable.of_nonneg_of_le hnn_w hle_w (hs1.add hs2)
  have hts_sh : (∑' n : OcOmega, C * (((n.1 + 1 : ℕ) : ℝ) * x (n.1 + 1))) ≤ C * ocMass x := by
    have h := tsum_comp_le_tsum_of_inj hs1
      (fun n ↦ mul_nonneg hC0 (mul_nonneg (Nat.cast_nonneg _) (hx.nonneg n.2))) hinj
    rw [tsum_mul_left, ← ocMass_def] at h
    simpa [sh, Function.comp_def, tsum_mul_left] using h
  have hbd_w : (∑' n : OcOmega, (a n.1 * x n.1 + b (n.1 + 1) * x (n.1 + 1))) ≤
      2 * C * ocMass x := by
    have h := (hsum_w.tsum_le_tsum hle_w (hs1.add hs2)).trans_eq (hs1.tsum_add hs2)
    rw [tsum_mul_left, ← ocMass_def] at h; linarith
  have hle_j : ∀ n : OcOmega, |ocFlux a b x n.1| ≤
      max (ocMass x) 1 * (a n.1 * x n.1 + b (n.1 + 1) * x (n.1 + 1)) := fun n ↦ by
    have hx1 : x 1 ≤ max (ocMass x) 1 := (monomer_le_ocMass hx).trans (le_max_left _ _)
    have hp1 : 0 ≤ a n.1 * x 1 * x n.1 :=
      mul_nonneg (mul_nonneg (hRates n.1 n.2).1 (hx.nonneg le_rfl)) (hx.nonneg n.2)
    have hp2 : 0 ≤ b (n.1 + 1) * x (n.1 + 1) :=
      mul_nonneg (hRates (n.1 + 1) (Nat.le_add_left 1 n.1)).2
        (hx.nonneg (Nat.le_add_left 1 n.1))
    have hab := abs_sub (a n.1 * x 1 * x n.1) (b (n.1 + 1) * x (n.1 + 1))
    rw [abs_of_nonneg hp1, abs_of_nonneg hp2] at hab
    rw [ocFlux_apply]
    linarith [mul_le_mul_of_nonneg_right hx1 (mul_nonneg (hRates n.1 n.2).1 (hx.nonneg n.2)),
      le_mul_of_one_le_left hp2 (le_max_right (ocMass x) 1)]
  have hsum_j := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle_j
    (hsum_w.mul_left (max (ocMass x) 1))
  have hbd_j : (∑' n : OcOmega, |ocFlux a b x n.1|) ≤
      max (ocMass x) 1 * (2 * C * ocMass x) := by
    refine (hsum_j.tsum_le_tsum hle_j (hsum_w.mul_left _)).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hbd_w (le_trans zero_le_one (le_max_right _ _))
  exact ⟨hsum_w, hbd_w, hsum_j, hbd_j⟩

private lemma continuousOn_paste_Ici {t₁ : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0)) (heq : f t₁ = g 0) :
    ContinuousOn (fun t ↦ if t ≤ t₁ then f t else g (t - t₁)) (Ici 0) := by
  intro t ht
  rcases lt_trichotomy t t₁ with hlt | rfl | hgt
  · refine (hf t ht).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs
      exact ite_eq_left_iff.mpr fun hns ↦ absurd (le_of_lt hs) hns
    · exact ite_eq_left_iff.mpr fun hns ↦ absurd hlt.le hns
  · have h1 : ContinuousWithinAt (fun s ↦ if s ≤ t then f s else g (s - t)) (Ici 0 ∩ Iic t) t :=
      ((hf t ht).mono inter_subset_left).congr
        (fun _ hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h)
        (ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h)
    have hg0 : ContinuousWithinAt (fun s ↦ g (s - t)) (Ici 0 ∩ Ici t) t := by
      have hc : ContinuousWithinAt (fun s : ℝ ↦ s - t) (Ici 0 ∩ Ici t) t :=
        (continuous_id.sub continuous_const).continuousWithinAt
      have hsub : MapsTo (fun s : ℝ ↦ s - t) (Ici 0 ∩ Ici t) (Ici 0) :=
        fun _ hs ↦ sub_nonneg.mpr hs.2
      have hgt0 : ContinuousWithinAt g (Ici 0) (t - t) := by rw [sub_self]; exact hg 0 le_rfl
      exact ContinuousWithinAt.comp (g := g) (f := fun s : ℝ ↦ s - t) hgt0 hc hsub
    have h2 : ContinuousWithinAt (fun s ↦ if s ≤ t then f s else g (s - t)) (Ici 0 ∩ Ici t) t :=
      hg0.congr (fun s hs ↦ by
        split_ifs with hle
        · have : s = t := le_antisymm hle hs.2
          rw [this, sub_self, heq]
        · rfl) (by rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, sub_self, heq])
    have hunion : Ici (0 : ℝ) ∩ Iic t ∪ Ici 0 ∩ Ici t = Ici 0 := by
      ext s; simp only [mem_union, mem_inter_iff, mem_Ici, mem_Iic]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hs ↦ (le_total s t).imp (⟨hs, ·⟩) (⟨hs, ·⟩)⟩
    exact hunion ▸ h1.union h2
  · have hc : ContinuousWithinAt (fun s ↦ s - t₁) (Ioi t₁) t :=
      (continuous_id.sub continuous_const).continuousWithinAt
    have hsub : MapsTo (fun s ↦ s - t₁) (Ioi t₁) (Ici 0) := fun s hs ↦ sub_nonneg.mpr hs.le
    have hg_at : ContinuousWithinAt (fun s ↦ g (s - t₁)) (Ioi t₁) t :=
      ContinuousWithinAt.comp (hg (t - t₁) (sub_nonneg.mpr hgt.le)) hc hsub
    have hg_Ici : ContinuousWithinAt (fun s ↦ g (s - t₁)) (Ici 0) t :=
      hg_at.mono_of_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hgt))
    refine hg_Ici.congr_of_eventuallyEq ?_ (ite_eq_right_iff.mpr fun hle ↦ absurd hgt hle.not_gt)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with s hs
    exact ite_eq_right_iff.mpr fun hle ↦ absurd hs hle.not_gt

private lemma intervalIntegral_paste_eq {t₁ t : ℝ} (hgt : t₁ < t)
    {F1 F2 G : ℝ → ℝ} (hInt1 : IntervalIntegrable F1 volume 0 t₁)
    (hInt2 : IntervalIntegrable F1 volume t₁ t)
    (heq1 : ∀ τ ∈ [[(0 : ℝ), t₁]], F1 τ = F2 τ)
    (heq2 : ∀ τ ∈ Ioc t₁ t, F1 τ = G (τ - t₁)) :
    ∫ τ in (0 : ℝ)..t, F1 τ = (∫ τ in (0 : ℝ)..t₁, F2 τ) + ∫ s in (0 : ℝ)..(t - t₁), G s := by
  rw [← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2,
    intervalIntegral.integral_congr heq1]
  congr 1
  have hsh : (∫ τ in t₁..t, G (τ - t₁)) = ∫ s in (0 : ℝ)..(t - t₁), G s := by
    rw [intervalIntegral.integral_comp_sub_right G t₁, sub_self]
  rw [← hsh, intervalIntegral.integral_of_le hgt.le, intervalIntegral.integral_of_le hgt.le]
  exact setIntegral_congr_fun measurableSet_Ioc heq2

private noncomputable def ocG1 (a b : ℕ → ℝ) (d : ℕ → ℝ) : ℝ :=
  ocFlux a b d 1 + ∑' n : OcOmega, ocFlux a b d n.1

private noncomputable def ocGn (a b : ℕ → ℝ) (n : ℕ) (d : ℕ → ℝ) : ℝ :=
  ocFlux a b d n - ocFlux a b d (n - 1)

private lemma integrableOn_ocG1 {a b : ℕ → ℝ} {C ρ T : ℝ} (hC0 : 0 ≤ C)
    (hR0 : ∀ r ≥ 1, 0 ≤ a r ∧ 0 ≤ b r) (hC : ∀ r ≥ 1, a r ≤ C * (r : ℝ) ∧ b r ≤ C * (r : ℝ))
    {y : ℝ → ℕ → ℝ} (hy_X : ∀ τ ≥ 0, OcInXPlus (y τ) ∧ ocMass (y τ) = ρ)
    (hy_cont : ∀ n ≥ 1, ContinuousOn (fun τ ↦ y τ n) (Ici 0)) :
    IntegrableOn (fun τ ↦ ocG1 a b (y τ)) (Icc 0 T) volume := by
  have hfl : ∀ k ≥ 1, ContinuousOn (fun τ ↦ ocFlux a b (y τ) k) (Icc 0 T) := fun k hk ↦
    (((continuousOn_const.mul (hy_cont 1 le_rfl)).mul (hy_cont k hk)).sub
      (continuousOn_const.mul (hy_cont (k + 1) (by omega)))).mono Icc_subset_Ici_self
  have hmeas : AEStronglyMeasurable (fun τ ↦ ocG1 a b (y τ)) (volume.restrict (Icc 0 T)) :=
    ((hfl 1 le_rfl).aestronglyMeasurable measurableSet_Icc).add
      (AEStronglyMeasurable.tsum fun n ↦ (hfl n.1 n.2).aestronglyMeasurable measurableSet_Icc)
  refine (integrableOn_const (hs := measure_Icc_lt_top.ne)
    (C := 2 * (max ρ 1 * (2 * C * ρ)))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  obtain ⟨hX, hm⟩ := hy_X τ hτ.1
  have hb := ocReaction_summable_bound hC0 hR0 hC hX
  have hsn : Summable (fun n : OcOmega ↦ ‖ocFlux a b (y τ) n.1‖) := by
    simpa only [Real.norm_eq_abs] using hb.2.2.1
  have h1 : |ocFlux a b (y τ) 1| ≤ ∑' n : OcOmega, |ocFlux a b (y τ) n.1| :=
    hb.2.2.1.le_tsum ⟨1, mem_OcOmega_iff.mpr le_rfl⟩ fun _ _ ↦ abs_nonneg _
  have h2 : |∑' n : OcOmega, ocFlux a b (y τ) n.1| ≤ ∑' n : OcOmega, |ocFlux a b (y τ) n.1| :=
    (Real.norm_eq_abs _).symm ▸ norm_tsum_le_tsum_norm hsn
  rw [Real.norm_eq_abs, ocG1]; rw [hm] at hb
  linarith [abs_add_le (ocFlux a b (y τ) 1) (∑' n : OcOmega, ocFlux a b (y τ) n.1), hb.2.2.2]

/-- Concatenation of two one-component global mild solutions at $t_1 \ge 0$ under $O(r)$ rates. -/
theorem ocIsGlobalMildSolution_concat {a b c0 : ℕ → ℝ} {c x : ℝ → ℕ → ℝ} {t₁ : ℝ}
    (hPos : ∀ r ≥ 1, 0 < a r ∧ 0 < b r)
    (hSub : ∃ C : ℝ, ∀ r ≥ 1, a r ≤ C * (r : ℝ) ∧ b r ≤ C * (r : ℝ))
    (ht₁ : 0 ≤ t₁) (hSol1 : OcIsGlobalMildSolution a b c0 c)
    (hSol2 : OcIsGlobalMildSolution a b (c t₁) x) :
    OcIsGlobalMildSolution a b c0 (fun t r ↦ if t ≤ t₁ then c t r else x (t - t₁) r) := by
  obtain ⟨C, hC⟩ := hSub
  have hC0 : 0 ≤ C := by
    have h1 := (hPos 1 le_rfl).1; have h2 := (hC 1 le_rfl).1
    rw [Nat.cast_one, mul_one] at h2; linarith
  have hR0 : ∀ r ≥ 1, 0 ≤ a r ∧ 0 ≤ b r := fun r hr ↦ ⟨(hPos r hr).1.le, (hPos r hr).2.le⟩
  have hRates : ∀ r ≥ 1, 0 ≤ a r ∧ 0 ≤ b (r + 1) :=
    fun r hr ↦ ⟨(hPos r hr).1.le, (hPos (r + 1) (by omega)).2.le⟩
  let y (t : ℝ) (r : ℕ) : ℝ := if t ≤ t₁ then c t r else x (t - t₁) r
  let ρ := ocMass c0
  have hy_X : ∀ t ≥ 0, OcInXPlus (y t) ∧ ocMass (y t) = ρ := fun t ht ↦ by
    dsimp only [y]; split_ifs with hle
    · have hdom : t ∈ timeDom ⊤ := mem_timeDom_iff.mpr ⟨ht, ENNReal.ofReal_lt_top⟩
      exact ⟨hSol1.2.1 t hdom, ocMass_eq_of_ocIsMildSolution hSol1 hRates hdom⟩
    · have hs : t - t₁ ∈ timeDom ⊤ :=
        mem_timeDom_iff.mpr ⟨sub_nonneg.mpr (le_of_not_ge hle), ENNReal.ofReal_lt_top⟩
      have ht1_dom : t₁ ∈ timeDom ⊤ := mem_timeDom_iff.mpr ⟨ht₁, ENNReal.ofReal_lt_top⟩
      have hm1 := ocMass_eq_of_ocIsMildSolution hSol1 hRates ht1_dom
      exact ⟨hSol2.2.1 (t - t₁) hs,
        (ocMass_eq_of_ocIsMildSolution hSol2 hRates hs).trans hm1⟩
  have hy_cont : ∀ n ≥ 1, ContinuousOn (fun t ↦ y t n) (Ici 0) := fun n hn ↦ by
    have hc1 := hSol1.2.2.2.2.1 n hn; rw [timeDom_top] at hc1
    have hc2 := hSol2.2.2.2.2.1 n hn; rw [timeDom_top] at hc2
    exact continuousOn_paste_Ici hc1 hc2 (hSol2.2.2.2.1 n hn).symm
  have hy_int : ∀ t ∈ timeDom ⊤,
      (∀ᵐ τ ∂(volume.restrict (Icc 0 t)),
        Summable (fun n : OcOmega ↦ a n.1 * y τ n.1 + b (n.1 + 1) * y τ (n.1 + 1))) ∧
      IntegrableOn (fun τ ↦ ∑' n : OcOmega, (a n.1 * y τ n.1 + b (n.1 + 1) * y τ (n.1 + 1)))
        (Icc 0 t) volume := fun t _ ↦ by
    have hdet : ∀ τ ∈ Icc 0 t,
        Summable (fun n : OcOmega ↦ a n.1 * y τ n.1 + b (n.1 + 1) * y τ (n.1 + 1)) ∧
        (∑' n : OcOmega, (a n.1 * y τ n.1 + b (n.1 + 1) * y τ (n.1 + 1))) ≤ 2 * C * ρ :=
      fun τ hτ ↦ let ⟨hX, hm⟩ := hy_X τ hτ.1; let hb := ocReaction_summable_bound hC0 hR0 hC hX
        ⟨hb.1, hm ▸ hb.2.1⟩
    refine ⟨Filter.Eventually.mp (ae_restrict_mem measurableSet_Icc)
      (Eventually.of_forall fun τ hτ ↦ (hdet τ hτ).1), ?_⟩
    have hmeas : AEStronglyMeasurable
        (fun τ ↦ ∑' n : OcOmega, (a n.1 * y τ n.1 + b (n.1 + 1) * y τ (n.1 + 1)))
        (volume.restrict (Icc 0 t)) :=
      AEStronglyMeasurable.tsum fun n ↦
        (((continuousOn_const.mul (hy_cont n.1 n.2)).add
          (continuousOn_const.mul (hy_cont (n.1 + 1) (by omega)))).mono
            Icc_subset_Ici_self).aestronglyMeasurable measurableSet_Icc
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := 2 * C * ρ)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    have hnn : 0 ≤ ∑' n : OcOmega, (a n.1 * y τ n.1 + b (n.1 + 1) * y τ (n.1 + 1)) :=
      tsum_nonneg fun n ↦ add_nonneg
        (mul_nonneg (hR0 n.1 n.2).1 ((hy_X τ hτ.1).1.nonneg n.2))
        (mul_nonneg (hR0 (n.1 + 1) (by omega)).2 ((hy_X τ hτ.1).1.nonneg (by omega)))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact (hdet τ hτ).2
  refine ⟨ENNReal.zero_lt_top, fun t ht ↦ (hy_X t (mem_timeDom_iff.mp ht).1).1,
    ⟨ρ, by rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact (hy_X t (mem_timeDom_iff.mp ht).1).2.le⟩,
    fun n hn ↦ by
      dsimp [y]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht₁ h]; exact hSol1.2.2.2.1 n hn,
    fun n hn ↦ by rw [timeDom_top]; exact hy_cont n hn, hy_int, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (mem_timeDom_iff.mp ht).1
  have hG1_int : IntegrableOn (fun τ ↦ ocG1 a b (y τ)) (Icc 0 t) volume :=
    integrableOn_ocG1 hC0 hR0 hC hy_X hy_cont
  have hGn_cont : ∀ n ≥ 2, ContinuousOn (fun τ ↦ ocGn a b n (y τ)) (Ici 0) := fun n hn ↦ by
    have hfl : ∀ k ≥ 1, ContinuousOn (fun τ ↦ ocFlux a b (y τ) k) (Ici 0) := fun k hk ↦
      ((continuousOn_const.mul (hy_cont 1 le_rfl)).mul (hy_cont k hk)).sub
        (continuousOn_const.mul (hy_cont (k + 1) (by omega)))
    exact (hfl n (by omega)).sub (hfl (n - 1) (by omega))
  by_cases hle : t ≤ t₁
  · have hy_c_eq : ∀ τ ∈ [[(0 : ℝ), t]], y τ = c τ := fun τ hτ ↦ by
      rw [uIcc_of_le ht0] at hτ
      exact funext fun r ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hτ.2.trans hle) h
    refine ⟨?_, fun n hn ↦ ?_⟩
    · dsimp only [y]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      change c t 1 = c0 1 - ∫ τ in (0 : ℝ)..t, ocG1 a b (y τ)
      rw [intervalIntegral.integral_congr (fun τ hτ ↦ congrArg (ocG1 a b) (hy_c_eq τ hτ))]
      exact (hSol1.2.2.2.2.2.2 t ht).1
    · dsimp only [y]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      change c t n = c0 n - ∫ τ in (0 : ℝ)..t, ocGn a b n (y τ)
      rw [intervalIntegral.integral_congr (fun τ hτ ↦ congrArg (ocGn a b n) (hy_c_eq τ hτ))]
      exact (hSol1.2.2.2.2.2.2 t ht).2 n hn
  · have hgt : t₁ < t := lt_of_not_ge hle
    have ht1_dom : t₁ ∈ timeDom ⊤ := mem_timeDom_iff.mpr ⟨ht₁, ENNReal.ofReal_lt_top⟩
    have hs_dom : t - t₁ ∈ timeDom ⊤ :=
      mem_timeDom_iff.mpr ⟨sub_nonneg.mpr hgt.le, ENNReal.ofReal_lt_top⟩
    have hy_seg1 : ∀ τ ∈ [[(0 : ℝ), t₁]], y τ = c τ := fun τ hτ ↦ by
      rw [uIcc_of_le ht₁] at hτ
      exact funext fun r ↦ ite_eq_left_iff.mpr fun h ↦ absurd hτ.2 h
    have hy_seg2 : ∀ τ ∈ Ioc t₁ t, y τ = x (τ - t₁) := fun τ hτ ↦
      funext fun r ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hτ.1.not_ge
    refine ⟨?_, fun n hn ↦ ?_⟩
    · dsimp only [y]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
      change x (t - t₁) 1 = c0 1 - ∫ τ in (0 : ℝ)..t, ocG1 a b (y τ)
      have hi1 : IntervalIntegrable (fun τ ↦ ocG1 a b (y τ)) volume 0 t₁ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁).mpr
          (hG1_int.mono_set (Icc_subset_Icc_right hgt.le))
      have hi2 : IntervalIntegrable (fun τ ↦ ocG1 a b (y τ)) volume t₁ t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hgt.le).mpr
          (hG1_int.mono_set (Icc_subset_Icc_left ht₁))
      rw [intervalIntegral_paste_eq hgt hi1 hi2
        (F2 := fun τ ↦ ocG1 a b (c τ)) (G := fun s ↦ ocG1 a b (x s))
        (fun τ hτ ↦ congrArg (ocG1 a b) (hy_seg1 τ hτ))
        (fun τ hτ ↦ congrArg (ocG1 a b) (hy_seg2 τ hτ))]
      have eq1 := (hSol1.2.2.2.2.2.2 t₁ ht1_dom).1
      have eq2 := (hSol2.2.2.2.2.2.2 (t - t₁) hs_dom).1
      change c t₁ 1 = c0 1 - ∫ τ in (0 : ℝ)..t₁, ocG1 a b (c τ) at eq1
      change x (t - t₁) 1 = c t₁ 1 - ∫ s in (0 : ℝ)..(t - t₁), ocG1 a b (x s) at eq2
      linarith
    · dsimp only [y]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
      change x (t - t₁) n = c0 n - ∫ τ in (0 : ℝ)..t, ocGn a b n (y τ)
      have hi1 : IntervalIntegrable (fun τ ↦ ocGn a b n (y τ)) volume 0 t₁ :=
        ((hGn_cont n hn).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht₁
      have hi2 : IntervalIntegrable (fun τ ↦ ocGn a b n (y τ)) volume t₁ t :=
        ((hGn_cont n hn).mono ((Icc_subset_Ici_iff hgt.le).mpr ht₁)).intervalIntegrable_of_Icc
          hgt.le
      rw [intervalIntegral_paste_eq hgt hi1 hi2
        (F2 := fun τ ↦ ocGn a b n (c τ)) (G := fun s ↦ ocGn a b n (x s))
        (fun τ hτ ↦ congrArg (ocGn a b n) (hy_seg1 τ hτ))
        (fun τ hτ ↦ congrArg (ocGn a b n) (hy_seg2 τ hτ))]
      have eq1 := (hSol1.2.2.2.2.2.2 t₁ ht1_dom).2 n hn
      have eq2 := (hSol2.2.2.2.2.2.2 (t - t₁) hs_dom).2 n hn
      change c t₁ n = c0 n - ∫ τ in (0 : ℝ)..t₁, ocGn a b n (c τ) at eq1
      change x (t - t₁) n = c t₁ n - ∫ s in (0 : ℝ)..(t - t₁), ocGn a b n (x s) at eq2
      linarith

private lemma setLIntegral_Icc_shift (f : ℝ → ℝ≥0∞) {t₁ t₂ : ℝ} :
    ∫⁻ s in Icc 0 (t₂ - t₁), f (t₁ + s) = ∫⁻ τ in Icc t₁ t₂, f τ := by
  have hA : MeasurableEmbedding (fun s : ℝ ↦ t₁ + s) :=
    (Homeomorph.addLeft t₁).isClosedEmbedding.measurableEmbedding
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
  have hmap : Measure.map (fun s : ℝ ↦ t₁ + s) volume = volume := map_add_left_eq_self volume t₁
  conv_rhs => rw [← hmap, hA.lintegral_map]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs : s ∈ Icc 0 (t₂ - t₁)
  · have hmem : t₁ + s ∈ Icc t₁ t₂ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp [hs, hmem]
  · have hnmem : t₁ + s ∉ Icc t₁ t₂ := fun h ↦ hs ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [hs, hnmem]

/-- **One-component relative-entropy dissipation inequality**: for a unique global mild solution $c$
with positive mass $\mathrm{ocMass}(c^0) > 0$, $t \mapsto H_1[c(t) \mid \bar{c}^{z_s / 2}]$ is
non-negative and antitone on $[0, \infty)$ and controls integrated `ocDissipation` on every
interval $[t_1, t_2] \subseteq [0, \infty)$. -/
theorem ocRelEntropy_dissipation_of_unique {a b Q c0 : ℕ → ℝ} {zs : ℝ} {c : ℝ → ℕ → ℝ}
    (hPos : ∀ r ≥ 1, 0 < a r ∧ 0 < b r)
    (hSub : ∃ C : ℝ, ∀ r ≥ 1, a r ≤ C * (r : ℝ) ∧ b r ≤ C * (r : ℝ))
    (hDB : OcSatisfiesDetailedBalance a b Q) (hzs : 0 < zs)
    (hRoot : Tendsto (fun r : ℕ ↦ (Q r) ^ (1 / (r : ℝ))) atTop (nhds (1 / zs)))
    (hρ : 0 < ocMass c0) (hSol : OcIsGlobalMildSolution a b c0 c)
    (hUniq : ∀ c' : ℝ → ℕ → ℝ, OcIsGlobalMildSolution a b c0 c' →
      ∀ t ≥ 0, ∀ r ≥ 1, c' t r = c t r) :
    (∀ t ≥ 0, 0 ≤ ocRelEntropy (c t) (ocEquil Q (zs / 2))) ∧
    AntitoneOn (fun t ↦ ocRelEntropy (c t) (ocEquil Q (zs / 2))) (Ici 0) ∧
    ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
      ∫⁻ τ in Icc t₁ t₂, ocDissipation a b (c τ) ≤
        ENNReal.ofReal (ocRelEntropy (c t₁) (ocEquil Q (zs / 2)) -
          ocRelEntropy (c t₂) (ocEquil Q (zs / 2))) := by
  set z0 := zs / 2
  have hz0 : 0 < z0 := half_pos hzs
  have hz0_lt : z0 < zs := half_lt_self hzs
  have hnn : ∀ t ≥ 0, 0 ≤ ocRelEntropy (c t) (ocEquil Q z0) := fun t _ ↦ by
    rw [ocRelEntropy_def]
    exact tsum_nonneg fun n ↦ mul_nonneg
      (mul_nonneg (pow_nonneg hz0.le _) (hDB.1 n.1 n.2).le) (psi_nonneg _)
  have hstep : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
      ocRelEntropy (c t₂) (ocEquil Q z0) ≤ ocRelEntropy (c t₁) (ocEquil Q z0) ∧
      ∫⁻ τ in Icc t₁ t₂, ocDissipation a b (c τ) ≤
        ENNReal.ofReal (ocRelEntropy (c t₁) (ocEquil Q z0) -
          ocRelEntropy (c t₂) (ocEquil Q z0)) := fun t₁ t₂ ht₁ ht₁₂ ↦ by
    obtain ⟨C_sub, hC_sub⟩ := hSub
    have hRates : ∀ r ≥ 1, 0 ≤ a r ∧ 0 ≤ b (r + 1) :=
      fun r hr ↦ ⟨(hPos r hr).1.le, (hPos (r + 1) (by omega)).2.le⟩
    have hCoag2 : HasSublinearCoag (twoCompA a) (twoCompA a) :=
      ⟨fun p hp ↦ ⟨(hPos _ hp).1.le, (hPos _ hp).1.le⟩, 2 * C_sub, fun p hp ↦ by
        have := (hC_sub _ hp).1; rw [twoCompA_apply]; linarith⟩
    have hPos2 : ∀ p ∈ Omega, 0 < twoCompA a p ∧ 0 < twoCompA a p ∧
        0 < twoCompB b (p.1 + 1, p.2) ∧ 0 < twoCompBDot b (p.1, p.2 + 1) := fun p hp ↦ by
      have hp1 := mem_Omega_iff.mp hp
      refine ⟨(hPos _ hp1).1, (hPos _ hp1).1, ?_, ?_⟩
      · rw [twoCompB_def, ite_eq_right_iff.mpr (by dsimp; omega)]; dsimp only
        exact mul_pos (by positivity) (hPos _ (by omega)).2
      · rw [twoCompBDot_def, ite_eq_right_iff.mpr (by dsimp; omega)]; dsimp only
        exact mul_pos (by positivity) (hPos _ (by omega)).2
    have hDB2 := satisfiesDetailedBalance_twoComp hDB
    have hRoot2 := hasRootBounds_twoCompQ hDB.1 hzs hRoot
    have hq_Icc : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
    have hq_Ioo : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    have hc_t₁ : OcInXPlus (c t₁) := hSol.2.1 t₁ (mem_timeDom_iff.mpr ⟨ht₁, ENNReal.ofReal_lt_top⟩)
    have hm_t₁ : ocMass (c t₁) = ocMass c0 :=
      ocMass_eq_of_ocIsMildSolution hSol hRates (mem_timeDom_iff.mpr ⟨ht₁, ENNReal.ofReal_lt_top⟩)
    let C0 := binomialLift (1 / 2) (c t₁)
    have hC0 : InXPlus C0 := (inXPlus_binomialLift_iff hq_Icc).mpr hc_t₁
    have hmasses := masses_binomialLift hq_Icc hc_t₁
    have hρI : typeIMass C0 ≠ 0 := by rw [hmasses.1, hm_t₁]; positivity
    have hσII : typeIIMass C0 ≠ 0 := by rw [hmasses.2, hm_t₁]; positivity
    obtain ⟨C, hCSol, _, hCEnt⟩ := entropyInequality hCoag2 hPos2 hDB2 hRoot2 hC0 hρI hσII
    have hb2 : ∀ p ∈ Omega, 0 ≤ twoCompB b (p.1 + 1, p.2) ∧ 0 ≤ twoCompBDot b (p.1, p.2 + 1) :=
      fun p hp ↦ ⟨(hPos2 p hp).2.2.1.le, (hPos2 p hp).2.2.2.le⟩
    have heq_z0 : equil (twoCompQ Q) ((1 / 2) * z0) ((1 - 1 / 2) * z0) =
        binomialLift (1 / 2) (ocEquil Q z0) := funext fun p ↦ by
      simp only [equil_apply, twoCompQ_apply, binomialLift_apply, ocEquil_apply, mul_pow, pow_add]
      ring
    have hzw_mem : ((1 / 2) * z0, (1 - 1 / 2) * z0) ∈ regionOfExistence (twoCompQ Q) := by
      rw [mem_regionOfExistence_iff, heq_z0]
      exact ⟨by positivity, by positivity, (inXPlus_binomialLift_iff hq_Icc).mpr
        (ocInXPlus_ocEquil_of_lt hDB.1 hzs hRoot hz0.le hz0_lt)⟩
    obtain ⟨hCAnti, hCDiss⟩ := entropyInequality_relEntropy hCoag2 hb2 hRoot2 hCSol hCEnt
      (by positivity) (by positivity) hzw_mem
    have hxSol : OcIsGlobalMildSolution a b (c t₁) (fun s ↦ binomialProj (C s)) := by
      have hbp := ocIsGlobalMildSolution_binomialProj hRates hCSol
      have hproj_eq0 : binomialProj C0 = c t₁ := funext (binomialProj_binomialLift (1 / 2) (c t₁))
      rwa [hproj_eq0] at hbp
    let cCat (t : ℝ) (r : ℕ) : ℝ := if t ≤ t₁ then c t r else binomialProj (C (t - t₁)) r
    have hCatSol : OcIsGlobalMildSolution a b c0 cCat :=
      ocIsGlobalMildSolution_concat hPos ⟨C_sub, hC_sub⟩ ht₁ hSol hxSol
    have hproj_eq : ∀ s ≥ 0, ∀ r ≥ 1, binomialProj (C s) r = c (t₁ + s) r := fun s hs r hr ↦ by
      rcases hs.eq_or_lt with rfl | hsp
      · rw [add_zero]
        have h0 : binomialProj (C 0) r = binomialProj C0 r :=
          Finset.sum_congr rfl fun p hp ↦
            hCSol.2.2.1 p (mem_Omega_iff.mpr (mem_omegaEq_iff.mp hp ▸ hr))
        rw [h0, binomialProj_binomialLift]
      · have hu := hUniq cCat hCatSol (t₁ + s) (by linarith) r hr
        dsimp [cCat] at hu
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by linarith : t₁ < t₁ + s) h.not_gt),
          add_sub_cancel_left] at hu
        exact hu
    set Δ := t₂ - t₁
    have hΔ : 0 ≤ Δ := sub_nonneg.mpr ht₁₂
    have hH0 : relEntropy (C 0) (equil (twoCompQ Q) ((1 / 2) * z0) ((1 - 1 / 2) * z0)) =
        ocRelEntropy (c t₁) (ocEquil Q z0) := by
      have hcongr : relEntropy (C 0) (equil (twoCompQ Q) ((1 / 2) * z0) ((1 - 1 / 2) * z0)) =
          relEntropy C0 (equil (twoCompQ Q) ((1 / 2) * z0) ((1 - 1 / 2) * z0)) := by
        rw [relEntropy_def, relEntropy_def]
        exact tsum_congr fun p ↦ by rw [hCSol.2.2.1 p.1 p.2]
      rw [hcongr, relEntropy_binomialLift_eq (c t₁) Q hq_Ioo hz0 hDB.1]
    have hHΔ : ocRelEntropy (c t₂) (ocEquil Q z0) ≤
        relEntropy (C Δ) (equil (twoCompQ Q) ((1 / 2) * z0) ((1 - 1 / 2) * z0)) := by
      have hcongr : ocRelEntropy (c t₂) (ocEquil Q z0) =
          ocRelEntropy (binomialProj (C Δ)) (ocEquil Q z0) := by
        rw [ocRelEntropy_def, ocRelEntropy_def]
        refine tsum_congr fun n ↦ ?_
        rw [hproj_eq Δ hΔ n.1 n.2, show t₁ + Δ = t₂ by ring]
      rw [hcongr]
      exact ocRelEntropy_binomialProj_le_symm
        (hCSol.2.1 Δ (mem_timeDom_iff.mpr ⟨hΔ, ENNReal.ofReal_lt_top⟩)) hq_Ioo hz0 hDB.1
    have hAntiΔ := hCAnti (le_rfl : (0 : ℝ) ∈ Ici 0) hΔ hΔ
    have hDissΔ := (hCDiss 0 Δ le_rfl hΔ).2.1
    have hmon_H : ocRelEntropy (c t₂) (ocEquil Q z0) ≤ ocRelEntropy (c t₁) (ocEquil Q z0) :=
      hHΔ.trans (hAntiΔ.trans_eq hH0)
    refine ⟨hmon_H, ?_⟩
    rw [← setLIntegral_Icc_shift (fun τ ↦ ocDissipation a b (c τ))]
    have hpt_diss : ∀ s ∈ Icc 0 Δ,
        ocDissipation a b (c (t₁ + s)) ≤
          dissipation (twoCompA a) (twoCompA a) (twoCompB b) (twoCompBDot b) (C s) :=
      fun s hs ↦ by
        have hcongr : ocDissipation a b (c (t₁ + s)) =
            ocDissipation a b (binomialProj (C s)) := by
          rw [ocDissipation_def, ocDissipation_def]
          refine tsum_congr fun n ↦ ?_
          rw [hproj_eq s hs.1 1 le_rfl, hproj_eq s hs.1 n.1 n.2,
            hproj_eq s hs.1 (n.1 + 1) (by omega)]
        rw [hcongr]
        exact ocDissipation_binomialProj_le hRates
          (hCSol.2.1 s (mem_timeDom_iff.mpr ⟨hs.1, ENNReal.ofReal_lt_top⟩))
    calc
      ∫⁻ s in Icc 0 Δ, ocDissipation a b (c (t₁ + s))
          ≤ ∫⁻ s in Icc 0 Δ,
              dissipation (twoCompA a) (twoCompA a) (twoCompB b) (twoCompBDot b) (C s) :=
            setLIntegral_mono' measurableSet_Icc hpt_diss
      _ ≤ ENNReal.ofReal
            (relEntropy (C 0) (equil (twoCompQ Q) ((1 / 2) * z0) ((1 - 1 / 2) * z0)) -
              relEntropy (C Δ) (equil (twoCompQ Q) ((1 / 2) * z0) ((1 - 1 / 2) * z0))) := hDissΔ
      _ ≤ ENNReal.ofReal
            (ocRelEntropy (c t₁) (ocEquil Q z0) - ocRelEntropy (c t₂) (ocEquil Q z0)) :=
            ENNReal.ofReal_le_ofReal (by linarith)
  exact ⟨hnn, fun t₁ ht₁ t₂ _ ht₁₂ ↦ (hstep t₁ t₂ ht₁ ht₁₂).1,
    fun t₁ t₂ ht₁ ht₁₂ ↦ (hstep t₁ t₂ ht₁ ht₁₂).2⟩

/-! ### Uniform Coordinate Lipschitz Continuity and $\omega$-Limit Equilibria -/

/-- Under $O(r)$ rates, every one-component global mild solution has uniformly Lipschitz
coordinates on $[0, \infty)$. -/
theorem ocIsGlobalMildSolution_lipschitz {a b c0 : ℕ → ℝ} {c : ℝ → ℕ → ℝ}
    (hPos : ∀ r ≥ 1, 0 < a r ∧ 0 < b r)
    (hSub : ∃ C : ℝ, ∀ r ≥ 1, a r ≤ C * (r : ℝ) ∧ b r ≤ C * (r : ℝ))
    (hSol : OcIsGlobalMildSolution a b c0 c) :
    ∃ L > 0, ∀ r ≥ 1, ∀ t₁ ≥ 0, ∀ t₂ ≥ t₁, |c t₂ r - c t₁ r| ≤ L * (t₂ - t₁) := by
  obtain ⟨C, hC⟩ := hSub
  have hC0 : 0 ≤ C := by
    have h1 := (hPos 1 le_rfl).1; have h2 := (hC 1 le_rfl).1
    rw [Nat.cast_one, mul_one] at h2; linarith
  have hR0 : ∀ r ≥ 1, 0 ≤ a r ∧ 0 ≤ b r := fun r hr ↦ ⟨(hPos r hr).1.le, (hPos r hr).2.le⟩
  have hRates : ∀ r ≥ 1, 0 ≤ a r ∧ 0 ≤ b (r + 1) :=
    fun r hr ↦ ⟨(hPos r hr).1.le, (hPos (r + 1) (by omega)).2.le⟩
  set ρ := ocMass c0
  let B := 2 * (max ρ 1 * (2 * C * ρ))
  refine ⟨B + 1, by have hρ0 := ocMass_nonneg hSol.ocInXPlus_init; dsimp [B]; positivity,
    fun r hr t₁ ht₁ t₂ ht₁₂ ↦ ?_⟩
  have ht₂ : 0 ≤ t₂ := ht₁.trans ht₁₂
  have hdom₁ : t₁ ∈ timeDom ⊤ := mem_timeDom_iff.mpr ⟨ht₁, ENNReal.ofReal_lt_top⟩
  have hdom₂ : t₂ ∈ timeDom ⊤ := mem_timeDom_iff.mpr ⟨ht₂, ENNReal.ofReal_lt_top⟩
  have hcont : ∀ k ≥ 1, ContinuousOn (fun τ ↦ ocFlux a b (c τ) k) (Ici 0) := fun k hk ↦ by
    have hc1 := hSol.2.2.2.2.1 1 le_rfl; have hck := hSol.2.2.2.2.1 k hk
    have hck1 := hSol.2.2.2.2.1 (k + 1) (by omega)
    rw [timeDom_top] at hc1 hck hck1
    exact ((continuousOn_const.mul hc1).mul hck).sub (continuousOn_const.mul hck1)
  have hpt_bd : ∀ τ ≥ 0, (∀ k ≥ 1, |ocFlux a b (c τ) k| ≤ max ρ 1 * (2 * C * ρ)) ∧
      |∑' n : OcOmega, ocFlux a b (c τ) n.1| ≤ max ρ 1 * (2 * C * ρ) := fun τ hτ ↦ by
    have hτ_dom : τ ∈ timeDom ⊤ := mem_timeDom_iff.mpr ⟨hτ, ENNReal.ofReal_lt_top⟩
    have hX := hSol.2.1 τ hτ_dom
    have hm := ocMass_eq_of_ocIsMildSolution hSol hRates hτ_dom
    have hb := ocReaction_summable_bound hC0 hR0 hC hX
    rw [hm] at hb
    have hsn : Summable (fun n : OcOmega ↦ ‖ocFlux a b (c τ) n.1‖) := by
      simpa only [Real.norm_eq_abs] using hb.2.2.1
    refine ⟨fun k hk ↦ (hb.2.2.1.le_tsum ⟨k, mem_OcOmega_iff.mpr hk⟩ fun _ _ ↦
      abs_nonneg _).trans hb.2.2.2, ?_⟩
    exact ((Real.norm_eq_abs _).symm ▸ norm_tsum_le_tsum_norm hsn).trans hb.2.2.2
  have hstep : ∀ g : ℝ → ℝ, IntegrableOn g (Icc 0 t₂) volume →
      (∀ τ ≥ 0, |g τ| ≤ B) →
      c t₁ r = c0 r - (∫ τ in (0 : ℝ)..t₁, g τ) →
      c t₂ r = c0 r - (∫ τ in (0 : ℝ)..t₂, g τ) →
      |c t₂ r - c t₁ r| ≤ (B + 1) * (t₂ - t₁) := fun g hInt hg eq1 eq2 ↦ by
    have hi1 : IntervalIntegrable g volume 0 t₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁).mpr
        (hInt.mono_set (Icc_subset_Icc_right ht₁₂))
    have hi2 : IntervalIntegrable g volume t₁ t₂ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁₂).mpr
        (hInt.mono_set (Icc_subset_Icc_left ht₁))
    have hdiff : c t₂ r - c t₁ r = -(∫ τ in t₁..t₂, g τ) := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      linarith
    rw [hdiff, abs_neg, ← Real.norm_eq_abs]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂) (C := B)
      (f := g) fun τ hτ ↦ by
        rw [uIoc_of_le ht₁₂] at hτ
        simpa [Real.norm_eq_abs] using hg τ (ht₁.trans hτ.1.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht₁₂)] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr ht₁₂))
  rcases eq_or_lt_of_le hr with rfl | hr2
  · let g (τ : ℝ) := ocFlux a b (c τ) 1 + ∑' n : OcOmega, ocFlux a b (c τ) n.1
    have hg_bd : ∀ τ ≥ 0, |g τ| ≤ B := fun τ hτ ↦ by
      obtain ⟨h1, h2⟩ := hpt_bd τ hτ
      have h1' := h1 1 le_rfl
      dsimp only [g, B]
      exact (abs_add_le _ _).trans (by linarith)
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Icc 0 t₂)) :=
      (((hcont 1 le_rfl).mono Icc_subset_Ici_self).aestronglyMeasurable measurableSet_Icc).add
        (AEStronglyMeasurable.tsum fun n ↦
          ((hcont n.1 n.2).mono Icc_subset_Ici_self).aestronglyMeasurable measurableSet_Icc)
    have hg_int : IntegrableOn g (Icc 0 t₂) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := B)).mono' hg_meas <| by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
        simpa [Real.norm_eq_abs] using hg_bd τ hτ.1
    exact hstep g hg_int hg_bd (hSol.2.2.2.2.2.2 t₁ hdom₁).1 (hSol.2.2.2.2.2.2 t₂ hdom₂).1
  · let g (τ : ℝ) := ocFlux a b (c τ) r - ocFlux a b (c τ) (r - 1)
    have hg_bd : ∀ τ ≥ 0, |g τ| ≤ B := fun τ hτ ↦ by
      obtain ⟨h1, _⟩ := hpt_bd τ hτ
      have hr1 := h1 r (by omega)
      have hr2' := h1 (r - 1) (by omega)
      dsimp only [g, B]
      exact (abs_sub _ _).trans (by linarith)
    have hg_int : IntegrableOn g (Icc 0 t₂) volume :=
      (((hcont r (by omega)).sub (hcont (r - 1) (by omega))).mono
        Icc_subset_Ici_self).integrableOn_Icc
    exact hstep g hg_int hg_bd ((hSol.2.2.2.2.2.2 t₁ hdom₁).2 r hr2)
      ((hSol.2.2.2.2.2.2 t₂ hdom₂).2 r hr2)

private lemma sq_le_logDissKernel_max {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ENNReal.ofReal ((u - v) ^ 2) ≤ logDissKernel u v * ENNReal.ofReal (max u v) := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · rw [show (u - v) ^ 2 = (v - u) ^ 2 by ring, logDissKernel_symm u v, max_eq_right hlt.le]
    exact sq_le_logDissKernel_mul hu hlt
  · simp
  · rw [max_eq_left hgt.le]
    exact sq_le_logDissKernel_mul hv hgt

/-- Every sequential coordinate limit $c_r(t_k) \to y_r$ ($t_k \to \infty$) of a unique global mild
solution with positive mass is a finite-mass equilibrium $y_r = y_1^r Q_r$ with
$y_1 \in [0, z_s]$. -/
theorem omegaLimit_eq_ocEquil {a b Q c0 : ℕ → ℝ} {zs : ℝ} {c : ℝ → ℕ → ℝ}
    (hPos : ∀ r ≥ 1, 0 < a r ∧ 0 < b r)
    (hSub : ∃ C : ℝ, ∀ r ≥ 1, a r ≤ C * (r : ℝ) ∧ b r ≤ C * (r : ℝ))
    (hDB : OcSatisfiesDetailedBalance a b Q) (hzs : 0 < zs)
    (hRoot : Tendsto (fun r : ℕ ↦ (Q r) ^ (1 / (r : ℝ))) atTop (nhds (1 / zs)))
    (hρ : 0 < ocMass c0) (hSol : OcIsGlobalMildSolution a b c0 c)
    (hUniq : ∀ c' : ℝ → ℕ → ℝ, OcIsGlobalMildSolution a b c0 c' →
      ∀ t ≥ 0, ∀ r ≥ 1, c' t r = c t r)
    {tSeq : ℕ → ℝ} (ht0 : ∀ k, 0 ≤ tSeq k) (htTop : Tendsto tSeq atTop atTop)
    {y : ℕ → ℝ} (hy_lim : ∀ r ≥ 1, Tendsto (fun k ↦ c (tSeq k) r) atTop (nhds (y r))) :
    OcInXPlus y ∧ ocMass y ≤ ocMass c0 ∧ y 1 ∈ Icc 0 zs ∧
      ∀ r ≥ 1, y r = ocEquil Q (y 1) r := by
  have hRates : ∀ r ≥ 1, 0 ≤ a r ∧ 0 ≤ b (r + 1) :=
    fun r hr ↦ ⟨(hPos r hr).1.le, (hPos (r + 1) (by omega)).2.le⟩
  have hy_nn : ∀ r ≥ 1, 0 ≤ y r := fun r hr ↦
    ge_of_tendsto' (hy_lim r hr) fun k ↦
      (hSol.2.1 (tSeq k) (mem_timeDom_iff.mpr ⟨ht0 k, ENNReal.ofReal_lt_top⟩)).nonneg hr
  have hS_le : ∀ S : Finset OcOmega, ∑ r ∈ S, (r.1 : ℝ) * y r.1 ≤ ocMass c0 := fun S ↦ by
    have hlimS : Tendsto (fun k ↦ ∑ r ∈ S, (r.1 : ℝ) * c (tSeq k) r.1) atTop
        (nhds (∑ r ∈ S, (r.1 : ℝ) * y r.1)) := by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        exact ((hy_lim j.1 j.2).const_mul (j.1 : ℝ)).add ih
    refine le_of_tendsto' hlimS fun k ↦ ?_
    have hdom_k : tSeq k ∈ timeDom ⊤ := mem_timeDom_iff.mpr ⟨ht0 k, ENNReal.ofReal_lt_top⟩
    have hX := hSol.2.1 (tSeq k) hdom_k
    have hm := ocMass_eq_of_ocIsMildSolution hSol hRates hdom_k
    have hle := hX.summable.sum_le_tsum S fun r _ ↦
      mul_nonneg (Nat.cast_nonneg _) (hX.nonneg r.2)
    rwa [← ocMass_def, hm] at hle
  have hy_sum : Summable (fun r : OcOmega ↦ (r.1 : ℝ) * y r.1) :=
    summable_of_sum_le (fun r ↦ mul_nonneg (Nat.cast_nonneg _) (hy_nn r.1 r.2)) hS_le
  have hy_X : OcInXPlus y := ⟨hy_nn, hy_sum⟩
  have hy_mass : ocMass y ≤ ocMass c0 := hy_sum.tsum_le_of_sum_le hS_le
  obtain ⟨hH_nn, hH_anti, hH_diss⟩ :=
    ocRelEntropy_dissipation_of_unique hPos hSub hDB hzs hRoot hρ hSol hUniq
  obtain ⟨L, hL_pos, hLip⟩ := ocIsGlobalMildSolution_lipschitz hPos hSub hSol
  let H1 (t : ℝ) : ℝ := ocRelEntropy (c t) (ocEquil Q (zs / 2))
  have hH_lim : Tendsto H1 atTop (nhds (⨅ t : Ici (0 : ℝ), H1 t.1)) :=
    TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici hH_anti
      ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hH_nn t ht⟩
  have hflux_zero : ∀ n ≥ 1, a n * y 1 * y n = b (n + 1) * y (n + 1) := fun n hn ↦ by
    have hstep : ∀ j : ℕ, ∃ τ : ℝ, 0 ≤ τ ∧
        |c τ 1 - y 1| ≤ (L + 1) * (1 / ((j + 1 : ℕ) : ℝ)) ∧
        |c τ n - y n| ≤ (L + 1) * (1 / ((j + 1 : ℕ) : ℝ)) ∧
        |c τ (n + 1) - y (n + 1)| ≤ (L + 1) * (1 / ((j + 1 : ℕ) : ℝ)) ∧
        logDissKernel (a n * c τ 1 * c τ n) (b (n + 1) * c τ (n + 1)) ≤
          ENNReal.ofReal (1 / ((j + 1 : ℕ) : ℝ)) := fun j ↦ by
      set δ : ℝ := 1 / ((j + 1 : ℕ) : ℝ)
      have hδ : 0 < δ := by positivity
      have hdiff_lim : Tendsto (fun k ↦ H1 (tSeq k) - H1 (tSeq k + δ)) atTop (nhds 0) := by
        simpa [sub_self] using (hH_lim.comp htTop).sub
          (hH_lim.comp (tendsto_atTop_add_const_right atTop δ htTop))
      have hev1 := (tendsto_order.mp hdiff_lim).2 (δ ^ 2) (sq_pos_of_pos hδ)
      have hev_m : ∀ m ≥ 1, ∀ᶠ k in atTop, |c (tSeq k) m - y m| < δ := fun m hm ↦ by
        simpa [Real.dist_eq] using eventually_atTop.mpr (Metric.tendsto_atTop.mp (hy_lim m hm) δ hδ)
      obtain ⟨k, ⟨⟨hHk, hm1⟩, hmn⟩, hmn1⟩ :=
        (((hev1.and (hev_m 1 le_rfl)).and (hev_m n hn)).and (hev_m (n + 1) (by omega))).exists
      have hint_lt : ∫⁻ τ in Icc (tSeq k) (tSeq k + δ), ocDissipation a b (c τ) <
          ENNReal.ofReal (δ ^ 2) :=
        (hH_diss (tSeq k) (tSeq k + δ) (ht0 k) (by linarith)).trans_lt
          ((ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hδ)).mpr hHk)
      have hex_τ : ∃ τ ∈ Icc (tSeq k) (tSeq k + δ),
          logDissKernel (a n * c τ 1 * c τ n) (b (n + 1) * c τ (n + 1)) ≤
            ENNReal.ofReal δ := by
        by_contra! hall
        have hle_diss : ∀ τ ∈ Icc (tSeq k) (tSeq k + δ),
            ENNReal.ofReal δ ≤ ocDissipation a b (c τ) := fun τ hτ ↦
          (hall τ hτ).le.trans <| by
            rw [ocDissipation_def]
            exact le_tsum
              (fun m : OcOmega ↦ logDissKernel (a m.1 * c τ 1 * c τ m.1)
                (b (m.1 + 1) * c τ (m.1 + 1)))
              (⟨n, mem_OcOmega_iff.mpr hn⟩ : OcOmega)
        have hlow : ENNReal.ofReal (δ ^ 2) ≤
            ∫⁻ τ in Icc (tSeq k) (tSeq k + δ), ocDissipation a b (c τ) := by
          calc
            ENNReal.ofReal (δ ^ 2) = ENNReal.ofReal δ * ENNReal.ofReal δ := by
              rw [← ENNReal.ofReal_mul hδ.le, sq]
            _ = ENNReal.ofReal δ * volume (Icc (tSeq k) (tSeq k + δ)) := by
              rw [Real.volume_Icc, add_sub_cancel_left]
            _ = ∫⁻ _τ in Icc (tSeq k) (tSeq k + δ), ENNReal.ofReal δ :=
              (setLIntegral_const (Icc (tSeq k) (tSeq k + δ)) (ENNReal.ofReal δ)).symm
            _ ≤ ∫⁻ τ in Icc (tSeq k) (tSeq k + δ), ocDissipation a b (c τ) :=
              setLIntegral_mono' measurableSet_Icc hle_diss
        exact lt_irrefl _ (hint_lt.trans_le hlow)
      obtain ⟨τ, hτ_mem, hτ_diss⟩ := hex_τ
      have hlip_m : ∀ m ≥ 1, |c (tSeq k) m - y m| < δ → |c τ m - y m| ≤ (L + 1) * δ :=
        fun m hm hkm ↦ by
          have hsub : τ - tSeq k ≤ δ := by linarith [hτ_mem.2]
          have hl := (hLip m hm (tSeq k) (ht0 k) τ hτ_mem.1).trans
            (mul_le_mul_of_nonneg_left hsub hL_pos.le)
          have h1 : 1 * δ ≤ L * δ + δ := by nlinarith [hL_pos, hδ]
          linarith [abs_sub_le (c τ m) (c (tSeq k) m) (y m)]
      exact ⟨τ, (ht0 k).trans hτ_mem.1, hlip_m 1 le_rfl hm1, hlip_m n hn hmn,
        hlip_m (n + 1) (by omega) hmn1, hτ_diss⟩
    choose τSeq hτ0 hτ1 hτn hτn1 hτd using hstep
    have hinv0 : Tendsto (fun j : ℕ ↦ 1 / ((j + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun j ↦ by push_cast; rfl
    have hlim_coord : ∀ {z : ℝ} {f : ℕ → ℝ},
        (∀ j, |f j - z| ≤ (L + 1) * (1 / ((j + 1 : ℕ) : ℝ))) →
        Tendsto f atTop (nhds z) := fun {z f} hbd ↦ by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        (by simpa using hinv0.const_mul (L + 1))
      simpa [Real.norm_eq_abs] using hbd j
    let u (j : ℕ) := a n * c (τSeq j) 1 * c (τSeq j) n
    let v (j : ℕ) := b (n + 1) * c (τSeq j) (n + 1)
    have hu_lim : Tendsto u atTop (nhds (a n * y 1 * y n)) :=
      (tendsto_const_nhds.mul (hlim_coord hτ1)).mul (hlim_coord hτn)
    have hv_lim : Tendsto v atTop (nhds (b (n + 1) * y (n + 1))) :=
      tendsto_const_nhds.mul (hlim_coord hτn1)
    have hsq_bd : ∀ j, (u j - v j) ^ 2 ≤ (1 / ((j + 1 : ℕ) : ℝ)) * max (u j) (v j) := fun j ↦ by
      have hXc := hSol.2.1 (τSeq j) (mem_timeDom_iff.mpr ⟨hτ0 j, ENNReal.ofReal_lt_top⟩)
      have hu0 : 0 ≤ u j := mul_nonneg
        (mul_nonneg (hPos n hn).1.le (hXc.nonneg le_rfl)) (hXc.nonneg hn)
      have hv0 : 0 ≤ v j := mul_nonneg (hPos (n + 1) (by omega)).2.le (hXc.nonneg (by omega))
      have hδ0 : 0 ≤ (1 / ((j + 1 : ℕ) : ℝ)) := by positivity
      have henn := (sq_le_logDissKernel_max hu0 hv0).trans
        (mul_le_mul_left (hτd j) (ENNReal.ofReal (max (u j) (v j))))
      rw [← ENNReal.ofReal_mul hδ0] at henn
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hδ0 (le_max_of_le_left hu0))).mp henn
    have hsq_le0 : (a n * y 1 * y n - b (n + 1) * y (n + 1)) ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto ((hu_lim.sub hv_lim).pow 2)
        (by simpa using hinv0.mul (hu_lim.max hv_lim)) (Eventually.of_forall hsq_bd)
    nlinarith [sq_nonneg (a n * y 1 * y n - b (n + 1) * y (n + 1))]
  have hy_eq : ∀ r ≥ 1, y r = ocEquil Q (y 1) r := fun r hr ↦ by
    induction r, hr using Nat.le_induction with
    | base => simp [ocEquil_apply, hDB.2.1]
    | succ m hm ih =>
      have hf := hflux_zero m hm; have hdb := hDB.2.2 m hm
      have hb_pos := (hPos (m + 1) (by omega)).2; have hQm1 := hDB.1 (m + 1) (by omega)
      rw [ih, ocEquil_apply] at hf
      have h1 : b (m + 1) * y (m + 1) = b (m + 1) * ((y 1) ^ (m + 1) * Q (m + 1)) := by
        rw [← hf, hdb, pow_succ]; field_simp [hQm1.ne']
      exact (mul_left_cancel₀ hb_pos.ne' h1).trans (by rw [ocEquil_apply])
  have hy1_le_zs : y 1 ≤ zs := by
    by_contra! hgt
    have hy1_pos : 0 < y 1 := hzs.trans hgt
    set q := (1 / y 1 + 1 / zs) / 2
    have hq_pos : 0 < q := by dsimp [q]; positivity
    have hq_lt : q < 1 / zs := by dsimp [q]; linarith [one_div_lt_one_div_of_lt hzs hgt]
    have h1_lt : 1 < y 1 * q := by dsimp [q]; field_simp [hy1_pos.ne', hzs.ne']; linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hRoot).1 q hq_lt)
    let emb : ℕ → OcOmega := fun n ↦ ⟨n + 1, mem_OcOmega_iff.mpr (Nat.le_add_left 1 n)⟩
    have hemb : Function.Injective emb := fun _ _ h ↦ Nat.succ.inj (congrArg Subtype.val h)
    have ht_zero : Tendsto (fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ) * y (r + 1)) atTop (nhds 0) :=
      (hy_sum.comp_injective hemb).tendsto_atTop_zero
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp ht_zero (1 / 2) (by norm_num)
    set r := max N (M + 1) + 1
    have hr1 : 1 ≤ r := Nat.le_add_left 1 _
    have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hQr := (hN r (by omega)).le
    have hQpow : q ^ r ≤ Q r := by
      have hid : ((Q r) ^ (1 / (r : ℝ))) ^ r = Q r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hDB.1 r hr1).le, one_div_mul_cancel hrp.ne',
          Real.rpow_one]
      exact hid ▸ pow_le_pow_left₀ hq_pos.le hQr r
    have hge1 : 1 ≤ (r : ℝ) * y r := by
      rw [hy_eq r hr1, ocEquil_apply]
      have hmul : (y 1 * q) ^ r ≤ (y 1) ^ r * Q r := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hQpow (pow_nonneg hy1_pos.le r)
      calc (1 : ℝ) ≤ 1 * 1 := by norm_num
        _ ≤ (r : ℝ) * ((y 1) ^ r * Q r) :=
          mul_le_mul (by exact_mod_cast hr1) ((one_le_pow₀ h1_lt.le).trans hmul) zero_le_one hrp.le
    have hlt_half := hM (max N (M + 1)) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (zero_le_one.trans hge1)] at hlt_half
    linarith
  exact ⟨hy_X, hy_mass, ⟨hy_nn 1 le_rfl, hy1_le_zs⟩, hy_eq⟩

/-! ### Weak* Energy Continuity, Strict Antitonicity, and Full Equilibrium Convergence -/

private noncomputable def ocPhiTerm (Q : ℕ → ℝ) (zs z0 : ℝ) (x : ℕ → ℝ) (r : ℕ) : ℝ :=
  x r * (Real.log (x r) - 1) - x r * Real.log (zs ^ r * Q r) + ocEquil Q z0 r

private lemma abs_mul_log_sub_one_le {r : ℕ} (hr : 1 ≤ r) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    |u * (Real.log u - 1)| ≤
      3 / (r : ℝ) ^ 2 + (9 / Real.sqrt (r : ℝ)) * ((r : ℝ) * u) := by
  have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsq_r : 1 ≤ Real.sqrt (r : ℝ) := by simpa using Real.sqrt_le_sqrt hr1
  rcases hu0.eq_or_lt with rfl | hup
  · rw [zero_mul, abs_zero]; positivity
  · have hlog_neg : Real.log u < 0 := Real.log_neg hup hu1
    have habs : |u * (Real.log u - 1)| = u * (-Real.log u + 1) := by
      rw [abs_of_neg (mul_neg_of_pos_of_neg hup (by linarith))]; ring
    rw [habs]
    by_cases hsmall : u ≤ 1 / (r : ℝ) ^ 4
    · have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hup
      have hlog_su := Real.log_le_sub_one_of_pos (one_div_pos.mpr hsu)
      rw [one_div, Real.log_inv, Real.log_sqrt hu0] at hlog_su
      have h1 : u * (-Real.log u) ≤ 2 * Real.sqrt u := by
        have hm := mul_le_mul_of_nonneg_left
          (show -Real.log u ≤ 2 * (Real.sqrt u)⁻¹ by linarith) hu0
        have hid : u * (2 * (Real.sqrt u)⁻¹) = 2 * Real.sqrt u := by
          have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0
          calc u * (2 * (Real.sqrt u)⁻¹)
              = (Real.sqrt u * Real.sqrt u) * (2 * (Real.sqrt u)⁻¹) := by rw [hsq]
            _ = 2 * Real.sqrt u := by field_simp [hsu.ne']
        linarith
      have hsu_le : Real.sqrt u ≤ 1 / (r : ℝ) ^ 2 := by
        rw [show 1 / (r : ℝ) ^ 4 = (1 / (r : ℝ) ^ 2) ^ 2 by ring] at hsmall
        exact (Real.sqrt_le_sqrt hsmall).trans_eq (Real.sqrt_sq (by positivity))
      have hr2_le : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 4 := by
        nlinarith [sq_nonneg (r : ℝ), one_le_pow₀ hr1 (n := 2)]
      have hu_le : u ≤ 1 / (r : ℝ) ^ 2 :=
        hsmall.trans (one_div_le_one_div_of_le (by positivity) hr2_le)
      have hnn_rhs : 0 ≤ (9 / Real.sqrt (r : ℝ)) * ((r : ℝ) * u) := by positivity
      have h2_le : (2 : ℝ) * (1 / (r : ℝ) ^ 2) + 1 / (r : ℝ) ^ 2 = 3 / (r : ℝ) ^ 2 := by ring
      linarith [mul_le_mul_of_nonneg_left hsu_le zero_le_two]
    · have hgt : 1 / (r : ℝ) ^ 4 < u := lt_of_not_ge hsmall
      have hlog_gt := Real.log_lt_log (by positivity) hgt
      rw [one_div, Real.log_inv, Real.log_pow] at hlog_gt
      have hlog_r : Real.log (r : ℝ) ≤ 2 * Real.sqrt (r : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hrp)
        rw [Real.log_sqrt hrp.le] at h; linarith
      have h9 : -Real.log u + 1 ≤ 9 * Real.sqrt (r : ℝ) := by
        have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
        rw [h4] at hlog_gt; linarith
      have hm := mul_le_mul_of_nonneg_left h9 hu0
      have hid : u * (9 * Real.sqrt (r : ℝ)) = (9 / Real.sqrt (r : ℝ)) * ((r : ℝ) * u) := by
        have hsq : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := Real.mul_self_sqrt hrp.le
        calc u * (9 * Real.sqrt (r : ℝ))
            = (9 / Real.sqrt (r : ℝ)) * ((Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ)) * u) := by
              field_simp [(Real.sqrt_pos.mpr hrp).ne']
          _ = (9 / Real.sqrt (r : ℝ)) * ((r : ℝ) * u) := by rw [hsq]
      have hnn_lhs : (0 : ℝ) ≤ 3 / (r : ℝ) ^ 2 := by positivity
      linarith

private lemma tendsto_log_zs_Q_div {Q : ℕ → ℝ} {zs : ℝ} (hQp : ∀ r ≥ 1, 0 < Q r) (hzs : 0 < zs)
    (hRoot : Tendsto (fun r : ℕ ↦ (Q r) ^ (1 / (r : ℝ))) atTop (nhds (1 / zs))) :
    Tendsto (fun r : ℕ ↦ Real.log (zs ^ r * Q r) / (r : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun r : ℕ ↦ zs * (Q r) ^ (1 / (r : ℝ))) atTop (nhds 1) := by
    have hmul := hRoot.const_mul zs; rwa [mul_one_div_cancel hzs.ne'] at hmul
  have hlog : Tendsto (fun r : ℕ ↦ Real.log (zs * (Q r) ^ (1 / (r : ℝ)))) atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  refine hlog.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hid : (zs * (Q r) ^ (1 / (r : ℝ))) ^ r = zs ^ r * Q r := by
    rw [mul_pow, ← Real.rpow_natCast (Q r ^ (1 / (r : ℝ))) r, ← Real.rpow_mul (hQp r hr).le,
      one_div_mul_cancel hrp.ne', Real.rpow_one]
  rw [← hid, Real.log_pow, mul_div_cancel_left₀ _ hrp.ne']

private lemma summable_compl_finset_of_le {α : Type*} (S : Finset α) {f g : α → ℝ}
    (hg : Summable g) (hbd : ∀ a ∉ S, ‖f a‖ ≤ g a) : Summable f := by
  classical
  rw [← Finset.summable_compl_iff S]
  exact Summable.of_norm_bounded (hg.comp_injective Subtype.val_injective) fun a ↦ hbd a.1 a.2

private lemma ocRelEntropy_decomp {Q : ℕ → ℝ} {zs z0 : ℝ} (hQp : ∀ r ≥ 1, 0 < Q r)
    (hzs : 0 < zs) (hz0 : 0 < z0) (hz0_lt : z0 < zs)
    (hRoot : Tendsto (fun r : ℕ ↦ (Q r) ^ (1 / (r : ℝ))) atTop (nhds (1 / zs)))
    {x : ℕ → ℝ} (hx : OcInXPlus x) :
    Summable (fun r : OcOmega ↦ ocPhiTerm Q zs z0 x r.1) ∧
    ocRelEntropy x (ocEquil Q z0) =
      ocMass x * Real.log (zs / z0) + ∑' r : OcOmega, ocPhiTerm Q zs z0 x r.1 := by
  have hpt : ∀ r : OcOmega, ocEquil Q z0 r.1 * psi (x r.1 / ocEquil Q z0 r.1) =
      ((r.1 : ℝ) * x r.1) * Real.log (zs / z0) + ocPhiTerm Q zs z0 x r.1 := fun r ↦ by
    have hd : 0 < ocEquil Q z0 r.1 := mul_pos (pow_pos hz0 _) (hQp r.1 r.2)
    rw [mul_psi_div_eq (hx.nonneg r.2) hd]; dsimp [ocPhiTerm]
    rcases (hx.nonneg r.2).eq_or_lt with h0 | hxp
    · rw [← h0]; simp
    · have hzsQ : 0 < zs ^ r.1 * Q r.1 := mul_pos (pow_pos hzs _) (hQp r.1 r.2)
      change x r.1 * (Real.log (x r.1 / (z0 ^ r.1 * Q r.1)) - 1) + z0 ^ r.1 * Q r.1 = _
      have hd' : 0 < z0 ^ r.1 * Q r.1 := hd
      rw [Real.log_div hxp.ne' hd'.ne']
      have hlog : Real.log (zs ^ r.1 * Q r.1) - Real.log (z0 ^ r.1 * Q r.1) =
          (r.1 : ℝ) * Real.log (zs / z0) := by
        rw [← Real.log_div hzsQ.ne' hd'.ne', mul_div_mul_right _ _ (hQp r.1 r.2).ne',
          ← div_pow, Real.log_pow]
      linear_combination x r.1 * hlog
  have hd_X := ocInXPlus_ocEquil_of_lt hQp hzs hRoot hz0.le hz0_lt
  have hd_sum : Summable (fun r : OcOmega ↦ ocEquil Q z0 r.1) :=
    Summable.of_nonneg_of_le (fun r ↦ hd_X.nonneg r.2)
      (fun r ↦ le_mul_of_one_le_left (hd_X.nonneg r.2) (by exact_mod_cast r.2)) hd_X.summable
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (tendsto_log_zs_Q_div hQp hzs hRoot) 1 zero_lt_one
  have hs_logQ : Summable (fun r : OcOmega ↦ x r.1 * Real.log (zs ^ r.1 * Q r.1)) := by
    classical
    refine summable_compl_finset_of_le ((Finset.Icc 1 N₁).subtype (· ∈ OcOmega)) hx.summable
      fun r hrS ↦ ?_
    have hrN : N₁ ≤ r.1 := by
      by_contra hlt; exact hrS (Finset.mem_subtype.mpr (Finset.mem_Icc.mpr ⟨r.2, by omega⟩))
    have hb := hN₁ r.1 hrN; rw [Real.dist_eq, sub_zero] at hb
    have hrp : (0 : ℝ) < (r.1 : ℝ) := by exact_mod_cast r.2
    have heq : x r.1 * Real.log (zs ^ r.1 * Q r.1) =
        ((r.1 : ℝ) * x r.1) * (Real.log (zs ^ r.1 * Q r.1) / (r.1 : ℝ)) := by field_simp [hrp.ne']
    rw [Real.norm_eq_abs, heq, abs_mul, abs_of_nonneg (mul_nonneg hrp.le (hx.nonneg r.2))]
    exact mul_le_of_le_one_right (mul_nonneg hrp.le (hx.nonneg r.2)) hb.le
  set N₂ := max (⌈ocMass x⌉₊ + 1) 1
  have hs_xlog : Summable (fun r : OcOmega ↦ x r.1 * (Real.log (x r.1) - 1)) := by
    classical
    have hinv2 : Summable (fun r : OcOmega ↦ 3 / (r.1 : ℝ) ^ 2) :=
      (((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left 3).comp_injective
        Subtype.val_injective).congr fun r ↦ by simp [div_eq_mul_inv, mul_comm]
    refine summable_compl_finset_of_le ((Finset.Icc 1 N₂).subtype (· ∈ OcOmega))
      (hinv2.add (hx.summable.mul_left 9)) fun r hrS ↦ ?_
    have hrN : N₂ < r.1 := by
      by_contra hle; exact hrS (Finset.mem_subtype.mpr (Finset.mem_Icc.mpr ⟨r.2, not_lt.mp hle⟩))
    have hrp : (0 : ℝ) < (r.1 : ℝ) := by exact_mod_cast r.2
    have hrx : (r.1 : ℝ) * x r.1 ≤ ocMass x :=
      hx.summable.le_tsum r fun m _ ↦ mul_nonneg (Nat.cast_nonneg _) (hx.nonneg m.2)
    have hlt_r : ocMass x < (r.1 : ℝ) := (Nat.le_ceil (ocMass x)).trans_lt
      (by exact_mod_cast (by have : ⌈ocMass x⌉₊ + 1 < r.1 := lt_of_le_of_lt (le_max_left _ _) hrN
                             omega : ⌈ocMass x⌉₊ < r.1))
    have hx1 : x r.1 < 1 := by
      rw [← mul_lt_mul_iff_right₀ hrp]
      linarith [show x r.1 * (r.1 : ℝ) = (r.1 : ℝ) * x r.1 by ring]
    have hb := abs_mul_log_sub_one_le r.2 (hx.nonneg r.2) hx1
    have hsq : 9 / Real.sqrt (r.1 : ℝ) ≤ 9 :=
      div_le_self (by norm_num)
        (by simpa using Real.sqrt_le_sqrt (by exact_mod_cast r.2 : (1 : ℝ) ≤ r.1))
    rw [Real.norm_eq_abs]
    exact hb.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hsq (mul_nonneg hrp.le (hx.nonneg r.2))))
  have hs_phi : Summable (fun r : OcOmega ↦ ocPhiTerm Q zs z0 x r.1) :=
    (hs_xlog.sub hs_logQ).add hd_sum
  refine ⟨hs_phi, ?_⟩
  rw [ocRelEntropy_def, tsum_congr hpt, (hx.summable.mul_right _).tsum_add hs_phi,
    tsum_mul_right, ocMass_def]

/-- **Weak* energy continuity**: if $x^{(k)} \in X^+$ has constant mass $\rho > 0$,
$y \in X^+$ has $\mathrm{ocMass}(y) \le \rho$, and $x^{(k)}_r \to y_r$ for all $r \ge 1$, then
$H_1[x^{(k)} \mid \bar{c}^{z_0}] \to H_1[y \mid \bar{c}^{z_0}] +
(\rho - \mathrm{ocMass}(y)) \ln(z_s / z_0)$. -/
theorem tendsto_ocRelEntropy_weakStar {Q : ℕ → ℝ} {zs z0 ρ : ℝ}
    (hQp : ∀ r ≥ 1, 0 < Q r) (hzs : 0 < zs) (hz0 : 0 < z0) (hz0_lt : z0 < zs)
    (hRoot : Tendsto (fun r : ℕ ↦ (Q r) ^ (1 / (r : ℝ))) atTop (nhds (1 / zs)))
    {xSeq : ℕ → ℕ → ℝ} {y : ℕ → ℝ}
    (hxSeq : ∀ k, OcInXPlus (xSeq k) ∧ ocMass (xSeq k) = ρ)
    (hy : OcInXPlus y) (hy_mass : ocMass y ≤ ρ)
    (hpt : ∀ r ≥ 1, Tendsto (fun k ↦ xSeq k r) atTop (nhds (y r))) :
    Tendsto (fun k ↦ ocRelEntropy (xSeq k) (ocEquil Q z0)) atTop
      (nhds (ocRelEntropy y (ocEquil Q z0) + (ρ - ocMass y) * Real.log (zs / z0))) := by
  classical
  have hρ0 : 0 ≤ ρ := (ocMass_nonneg (hxSeq 0).1).trans_eq (hxSeq 0).2
  have hdec_k : ∀ k, ocRelEntropy (xSeq k) (ocEquil Q z0) =
      ρ * Real.log (zs / z0) + ∑' r : OcOmega, ocPhiTerm Q zs z0 (xSeq k) r.1 := fun k ↦ by
    rw [(ocRelEntropy_decomp hQp hzs hz0 hz0_lt hRoot (hxSeq k).1).2, (hxSeq k).2]
  have hdec_y := (ocRelEntropy_decomp hQp hzs hz0 hz0_lt hRoot hy).2
  suffices hphi_lim : Tendsto (fun k ↦ ∑' r : OcOmega, ocPhiTerm Q zs z0 (xSeq k) r.1) atTop
      (nhds (∑' r : OcOmega, ocPhiTerm Q zs z0 y r.1)) by
    have h := hphi_lim.const_add (ρ * Real.log (zs / z0))
    have htarget : ρ * Real.log (zs / z0) + (∑' r : OcOmega, ocPhiTerm Q zs z0 y r.1) =
        ocRelEntropy y (ocEquil Q z0) + (ρ - ocMass y) * Real.log (zs / z0) := by
      rw [hdec_y]; ring
    rw [htarget] at h
    exact h.congr fun k ↦ (hdec_k k).symm
  rw [Metric.tendsto_atTop]
  intro ε hε
  let gDom (r : OcOmega) : ℝ := 3 / (r.1 : ℝ) ^ 2 + ocEquil Q z0 r.1
  have hd_X := ocInXPlus_ocEquil_of_lt hQp hzs hRoot hz0.le hz0_lt
  have hinv_s : Summable (fun r : OcOmega ↦ 3 / (r.1 : ℝ) ^ 2) :=
    (((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left 3).comp_injective
      Subtype.val_injective).congr fun r ↦ by simp [div_eq_mul_inv, mul_comm]
  have hg_sum : Summable gDom :=
    hinv_s.add <| Summable.of_nonneg_of_le (fun r ↦ hd_X.nonneg r.2)
      (fun r ↦ le_mul_of_one_le_left (hd_X.nonneg r.2) (by exact_mod_cast r.2)) hd_X.summable
  let subN (N : ℕ) : Finset OcOmega := (Finset.Icc 1 N).subtype (· ∈ OcOmega)
  have hfin_conv : Tendsto (fun N : ℕ ↦ ∑ r ∈ subN N, gDom r) atTop (nhds (∑' r, gDom r)) :=
    hg_sum.hasSum.comp <| tendsto_atTop_finset_of_monotone
      (fun _ _ hAB _ hr ↦ Finset.mem_subtype.mpr <| Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp (Finset.mem_subtype.mp hr)).1,
          (Finset.mem_Icc.mp (Finset.mem_subtype.mp hr)).2.trans hAB⟩)
      (fun r ↦ ⟨r.1, Finset.mem_subtype.mpr (Finset.mem_Icc.mpr ⟨r.2, le_rfl⟩)⟩)
  have htail_g : Tendsto (fun N : ℕ ↦ ∑' r : {r : OcOmega // r ∉ subN N}, gDom r.1)
      atTop (nhds 0) := by
    have heq : (fun N : ℕ ↦ ∑' r : {r : OcOmega // r ∉ subN N}, gDom r.1) =
        fun N : ℕ ↦ (∑' r, gDom r) - ∑ r ∈ subN N, gDom r := funext fun N ↦
      eq_sub_of_add_eq' (hg_sum.sum_add_tsum_compl (s := subN N))
    rw [heq, ← sub_self (∑' r, gDom r)]
    exact tendsto_const_nhds.sub hfin_conv
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp htail_g (ε / 12) (by positivity)
  obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp (tendsto_log_zs_Q_div hQp hzs hRoot)
    (ε / (12 * (ρ + 1))) (by positivity)
  have hsq_lim : Tendsto (fun N : ℕ ↦ 9 / Real.sqrt (N : ℝ)) atTop (nhds 0) := by
    have h := tendsto_inv_atTop_zero.comp
      ((Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Real.sqrt_le_sqrt h)
        fun b ↦ ⟨max b 0 ^ 2, by rw [Real.sqrt_sq (le_max_right b 0)]; exact le_max_left b 0⟩).comp
        tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using h.const_mul 9
  obtain ⟨M₃, hM₃⟩ := Metric.tendsto_atTop.mp hsq_lim (ε / (12 * (ρ + 1))) (by positivity)
  set N := max (max M₁ M₂) (max M₃ (⌈ρ⌉₊ + 1))
  have htail_phi : ∀ x : ℕ → ℝ, OcInXPlus x → ocMass x ≤ ρ →
      |∑' r : {r : OcOmega // r ∉ subN N}, ocPhiTerm Q zs z0 x r.1.1| ≤ ε / 4 := fun x hx hxm ↦ by
    have hs_p : Summable (fun r : {r : OcOmega // r ∉ subN N} ↦ ocPhiTerm Q zs z0 x r.1.1) :=
      ((ocRelEntropy_decomp hQp hzs hz0 hz0_lt hRoot hx).1.comp_injective
        Subtype.val_injective).congr fun _ ↦ rfl
    set δ := ε / (12 * (ρ + 1))
    have hδ0 : 0 < δ := by positivity
    have hs_g' : Summable (fun r : {r : OcOmega // r ∉ subN N} ↦ gDom r.1) :=
      (hg_sum.comp_injective Subtype.val_injective).congr fun _ ↦ rfl
    have hs_m' : Summable (fun r : {r : OcOmega // r ∉ subN N} ↦ 2 * δ * ((r.1.1 : ℝ) * x r.1.1)) :=
      ((hx.summable.mul_left (2 * δ)).comp_injective Subtype.val_injective).congr fun _ ↦ rfl
    have hpt_le : ∀ r : {r : OcOmega // r ∉ subN N},
        |ocPhiTerm Q zs z0 x r.1.1| ≤ gDom r.1 + 2 * δ * ((r.1.1 : ℝ) * x r.1.1) := fun r ↦ by
      have hrN : N < r.1.1 := by
        by_contra hle
        exact r.2 (Finset.mem_subtype.mpr (Finset.mem_Icc.mpr ⟨r.1.2, not_lt.mp hle⟩))
      have hrp : (0 : ℝ) < (r.1.1 : ℝ) := by exact_mod_cast r.1.2
      have hrx : (r.1.1 : ℝ) * x r.1.1 ≤ ρ :=
        (hx.summable.le_tsum r.1 fun m _ ↦
          mul_nonneg (Nat.cast_nonneg _) (hx.nonneg m.2)).trans hxm
      have hlt_r : ρ < (r.1.1 : ℝ) := (Nat.le_ceil ρ).trans_lt (by
        exact_mod_cast (by have : ⌈ρ⌉₊ + 1 < r.1.1 :=
                             lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hrN
                           omega : ⌈ρ⌉₊ < r.1.1))
      have hx1 : x r.1.1 < 1 := by
        rw [← mul_lt_mul_iff_right₀ hrp]
        linarith [show x r.1.1 * (r.1.1 : ℝ) = (r.1.1 : ℝ) * x r.1.1 by ring]
      have hb1 := abs_mul_log_sub_one_le r.1.2 (hx.nonneg r.1.2) hx1
      have hsqN : 9 / Real.sqrt (r.1.1 : ℝ) ≤ δ := by
        have hm3 := hM₃ N ((le_max_left _ _).trans (le_max_right _ _))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm3
        exact (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (by exact_mod_cast hrN.le))).trans hm3.le
      have hlogN : |Real.log (zs ^ r.1.1 * Q r.1.1) / (r.1.1 : ℝ)| ≤ δ := by
        have hm2 := hM₂ r.1.1 (((le_max_right _ _).trans (le_max_left _ _)).trans hrN.le)
        rw [Real.dist_eq, sub_zero] at hm2; exact hm2.le
      have hb2 : |x r.1.1 * Real.log (zs ^ r.1.1 * Q r.1.1)| ≤ δ * ((r.1.1 : ℝ) * x r.1.1) := by
        have heq : x r.1.1 * Real.log (zs ^ r.1.1 * Q r.1.1) =
            (Real.log (zs ^ r.1.1 * Q r.1.1) / (r.1.1 : ℝ)) * ((r.1.1 : ℝ) * x r.1.1) := by
          field_simp [hrp.ne']
        rw [heq, abs_mul, abs_of_nonneg (mul_nonneg hrp.le (hx.nonneg r.1.2))]
        exact mul_le_mul_of_nonneg_right hlogN (mul_nonneg hrp.le (hx.nonneg r.1.2))
      have hd_nn : 0 ≤ ocEquil Q z0 r.1.1 := hd_X.nonneg r.1.2
      change |x r.1.1 * (Real.log (x r.1.1) - 1) - x r.1.1 * Real.log (zs ^ r.1.1 * Q r.1.1) +
        ocEquil Q z0 r.1.1| ≤
        3 / (r.1.1 : ℝ) ^ 2 + ocEquil Q z0 r.1.1 + 2 * δ * ((r.1.1 : ℝ) * x r.1.1)
      have htri1 := abs_add_le
        (x r.1.1 * (Real.log (x r.1.1) - 1) - x r.1.1 * Real.log (zs ^ r.1.1 * Q r.1.1))
        (ocEquil Q z0 r.1.1)
      have htri2 := abs_sub
        (x r.1.1 * (Real.log (x r.1.1) - 1)) (x r.1.1 * Real.log (zs ^ r.1.1 * Q r.1.1))
      rw [abs_of_nonneg hd_nn] at htri1
      have hsqM := mul_le_mul_of_nonneg_right hsqN (mul_nonneg hrp.le (hx.nonneg r.1.2))
      linarith
    have h1 : |∑' r : {r : OcOmega // r ∉ subN N}, ocPhiTerm Q zs z0 x r.1.1| ≤
        ∑' r : {r : OcOmega // r ∉ subN N}, |ocPhiTerm Q zs z0 x r.1.1| :=
      (Real.norm_eq_abs _).symm ▸ norm_tsum_le_tsum_norm hs_p.norm
    have h2 := hs_p.abs.tsum_le_tsum hpt_le (hs_g'.add hs_m')
    rw [hs_g'.tsum_add hs_m', tsum_mul_left] at h2
    have hg_le : (∑' r : {r : OcOmega // r ∉ subN N}, gDom r.1) ≤ ε / 12 := by
      have hm1 := hM₁ N ((le_max_left _ _).trans (le_max_left _ _))
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (tsum_nonneg fun r ↦ add_nonneg (by positivity) (hd_X.nonneg r.1.2))] at hm1
      exact hm1.le
    have hm_le : (∑' r : {r : OcOmega // r ∉ subN N}, ((r.1.1 : ℝ) * x r.1.1)) ≤ ρ :=
      (tsum_comp_le_tsum_of_inj hx.summable
        (fun r ↦ mul_nonneg (Nat.cast_nonneg _) (hx.nonneg r.2)) Subtype.val_injective).trans hxm
    have hδρ : 2 * δ * ρ ≤ 2 * (ε / 12) := by
      have : ρ / (ρ + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have heq : 2 * δ * ρ = 2 * (ε / 12) * (ρ / (ρ + 1)) := by
        dsimp [δ]; field_simp [(by positivity : ρ + 1 ≠ 0)]
      rw [heq]
      calc 2 * (ε / 12) * (ρ / (ρ + 1)) ≤ 2 * (ε / 12) * 1 :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 2 * (ε / 12) := mul_one _
    linarith [mul_le_mul_of_nonneg_left hm_le (show 0 ≤ 2 * δ by positivity)]
  have hcont_phi : ∀ r : OcOmega, Continuous fun u : ℝ ↦
      u * (Real.log u - 1) - u * Real.log (zs ^ r.1 * Q r.1) + ocEquil Q z0 r.1 := fun r ↦ by
    have h1 : (fun u : ℝ ↦ u * (Real.log u - 1)) = fun u : ℝ ↦ u * Real.log u - u :=
      funext fun u ↦ by ring
    exact (((Real.continuous_mul_log.sub continuous_id).congr fun u ↦ by
      dsimp; ring).sub (continuous_id.mul continuous_const)).add continuous_const
  have hhead : Tendsto (fun k ↦ ∑ r ∈ subN N, ocPhiTerm Q zs z0 (xSeq k) r.1) atTop
      (nhds (∑ r ∈ subN N, ocPhiTerm Q zs z0 y r.1)) := by
    induction (subN N) using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact ((hcont_phi j).continuousAt.tendsto.comp (hpt j.1 j.2)).add ih
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hhead (ε / 4) (by positivity)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hsp_k := ((ocRelEntropy_decomp hQp hzs hz0 hz0_lt hRoot (hxSeq k).1).1.sum_add_tsum_compl
    (s := subN N)).symm
  have hsp_y := ((ocRelEntropy_decomp hQp hzs hz0 hz0_lt hRoot hy).1.sum_add_tsum_compl
    (s := subN N)).symm
  have hhk := hK k hk; rw [Real.dist_eq] at hhk ⊢
  have htk := htail_phi (xSeq k) (hxSeq k).1 (hxSeq k).2.le
  have hty := htail_phi y hy hy_mass
  rw [hsp_k, hsp_y]
  set A₁ := ∑ r ∈ subN N, ocPhiTerm Q zs z0 (xSeq k) r.1
  set B₁ := ∑' r : {r : OcOmega // r ∉ subN N}, ocPhiTerm Q zs z0 (xSeq k) r.1.1
  set A₂ := ∑ r ∈ subN N, ocPhiTerm Q zs z0 y r.1
  set B₂ := ∑' r : {r : OcOmega // r ∉ subN N}, ocPhiTerm Q zs z0 y r.1.1
  have htri : |A₁ + B₁ - (A₂ + B₂)| ≤ |A₁ - A₂| + |B₁ - B₂| := by
    simpa [add_sub_add_comm] using abs_add_le (A₁ - A₂) (B₁ - B₂)
  change |A₁ + B₁ - (A₂ + B₂)| < ε
  linarith [abs_sub B₁ B₂]

/-- **Strict antitonicity of the asymptotic energy functional**
$z \mapsto H_1[\bar{c}^z \mid \bar{c}^{z_0}] + (\rho - \mathrm{ocMass}(\bar{c}^z)) \ln(z_s / z_0)$
on $\{z \in [0, z_s] \mid \bar{c}^z \in X^+\}$. -/
theorem strictAntiOn_ocAsymptoticEnergy {Q : ℕ → ℝ} {zs z0 ρ : ℝ}
    (hQp : ∀ r ≥ 1, 0 < Q r) (hzs : 0 < zs) (hz0 : 0 < z0) (hz0_lt : z0 < zs)
    (hRoot : Tendsto (fun r : ℕ ↦ (Q r) ^ (1 / (r : ℝ))) atTop (nhds (1 / zs))) :
    StrictAntiOn (fun z ↦ ocRelEntropy (ocEquil Q z) (ocEquil Q z0) +
        (ρ - ocMass (ocEquil Q z)) * Real.log (zs / z0))
      {z : ℝ | z ∈ Icc 0 zs ∧ OcInXPlus (ocEquil Q z)} := by
  rintro z₁ ⟨hz₁, hX₁⟩ z₂ ⟨hz₂, hX₂⟩ hlt
  obtain ⟨hs₁, hdec₁⟩ := ocRelEntropy_decomp hQp hzs hz0 hz0_lt hRoot hX₁
  obtain ⟨hs₂, hdec₂⟩ := ocRelEntropy_decomp hQp hzs hz0 hz0_lt hRoot hX₂
  have hterm_anti : ∀ r : OcOmega,
      ocPhiTerm Q zs z0 (ocEquil Q z₂) r.1 < ocPhiTerm Q zs z0 (ocEquil Q z₁) r.1 := fun r ↦ by
    have hQr := hQp r.1 r.2
    have hr1 : 1 ≤ r.1 := r.2
    let g (z : ℝ) : ℝ := z ^ r.1 * ((r.1 : ℝ) * Real.log (z / zs) - 1)
    have hphi_eq : ∀ {z : ℝ}, 0 < z → ocPhiTerm Q zs z0 (ocEquil Q z) r.1 =
        Q r.1 * g z + ocEquil Q z0 r.1 := fun {z} hz ↦ by
      have hzq : 0 < z ^ r.1 * Q r.1 := mul_pos (pow_pos hz _) hQr
      have hzsq : 0 < zs ^ r.1 * Q r.1 := mul_pos (pow_pos hzs _) hQr
      dsimp only [ocPhiTerm, g]; rw [ocEquil_apply]
      have hlog : Real.log (z ^ r.1 * Q r.1) - Real.log (zs ^ r.1 * Q r.1) =
          (r.1 : ℝ) * Real.log (z / zs) := by
        rw [← Real.log_div hzq.ne' hzsq.ne', mul_div_mul_right _ _ hQr.ne', ← div_pow,
          Real.log_pow]
      have hid : z ^ r.1 * Q r.1 * (Real.log (z ^ r.1 * Q r.1) - 1) -
          z ^ r.1 * Q r.1 * Real.log (zs ^ r.1 * Q r.1) =
          Q r.1 * (z ^ r.1 * (Real.log (z ^ r.1 * Q r.1) - Real.log (zs ^ r.1 * Q r.1) - 1)) := by
        ring
      rw [hid, hlog]
    have hz₂_pos : 0 < z₂ := hz₁.1.trans_lt hlt
    rcases hz₁.1.eq_or_lt with rfl | hz₁_pos
    · have h0 : ocPhiTerm Q zs z0 (ocEquil Q 0) r.1 = ocEquil Q z0 r.1 := by
        dsimp only [ocPhiTerm]; simp [zero_pow (by omega : r.1 ≠ 0)]
      rw [h0, hphi_eq hz₂_pos]
      have hlog_le : Real.log (z₂ / zs) ≤ 0 :=
        Real.log_nonpos (div_pos hz₂_pos hzs).le ((div_le_one hzs).mpr hz₂.2)
      have hg_neg : g z₂ < 0 := mul_neg_of_pos_of_neg (pow_pos hz₂_pos _)
        (by nlinarith [show (0 : ℝ) ≤ r.1 by positivity])
      linarith [mul_neg_of_pos_of_neg hQr hg_neg]
    · rw [hphi_eq hz₁_pos, hphi_eq hz₂_pos]
      have hg_deriv : ∀ z ∈ Icc z₁ z₂, HasDerivAt g
          (((r.1 : ℝ) ^ 2 * z ^ (r.1 - 1)) * Real.log (z / zs)) z := fun z hz ↦ by
        have hzp : 0 < z := hz₁_pos.trans_le hz.1
        have hd1 := hasDerivAt_pow r.1 z
        have hd2 : HasDerivAt (fun u : ℝ ↦ (r.1 : ℝ) * Real.log (u / zs) - 1)
            ((r.1 : ℝ) * ((z / zs)⁻¹ * (1 / zs))) z := by
          have hdiv := (hasDerivAt_id z).div_const zs
          have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (u / zs)) ((z / zs)⁻¹ * (1 / zs)) z := by
            simpa [Function.comp_def] using
              (Real.hasDerivAt_log (div_pos hzp hzs).ne').comp z hdiv
          exact (hlog.const_mul (r.1 : ℝ)).sub_const (1 : ℝ)
        have hm := hd1.mul hd2
        have hpow : z ^ r.1 * z⁻¹ = z ^ (r.1 - 1) := by
          conv_lhs => rw [show r.1 = (r.1 - 1) + 1 by omega, pow_succ]
          field_simp [hzp.ne']
        have hinv : (z / zs)⁻¹ * (1 / zs) = z⁻¹ := by field_simp [hzp.ne', hzs.ne']
        have hder : ((r.1 : ℝ) * z ^ (r.1 - 1)) * ((r.1 : ℝ) * Real.log (z / zs) - 1) +
            z ^ r.1 * ((r.1 : ℝ) * ((z / zs)⁻¹ * (1 / zs))) =
            ((r.1 : ℝ) ^ 2 * z ^ (r.1 - 1)) * Real.log (z / zs) := by
          rw [hinv]; linear_combination (r.1 : ℝ) * hpow
        exact hder ▸ hm
      have hanti := strictAntiOn_of_deriv_neg (convex_Icc z₁ z₂)
        (fun z hz ↦ (hg_deriv z hz).continuousAt.continuousWithinAt)
        fun z hz ↦ by
          rw [interior_Icc] at hz
          rw [(hg_deriv z ⟨hz.1.le, hz.2.le⟩).deriv]
          have hzp : 0 < z := hz₁_pos.trans hz.1
          have hzzs : z < zs := hz.2.trans_le hz₂.2
          have hrp : (0 : ℝ) < (r.1 : ℝ) := by exact_mod_cast hr1
          exact mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hrp) (pow_pos hzp _))
            (Real.log_neg (div_pos hzp hzs) ((div_lt_one hzs).mpr hzzs))
      linarith [mul_lt_mul_of_pos_left (hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt) hQr]
  have hdiff_pos : 0 < (∑' r : OcOmega, ocPhiTerm Q zs z0 (ocEquil Q z₁) r.1) -
      ∑' r : OcOmega, ocPhiTerm Q zs z0 (ocEquil Q z₂) r.1 := by
    rw [← hs₁.tsum_sub hs₂]
    exact (sub_pos.mpr (hterm_anti ⟨1, mem_OcOmega_iff.mpr le_rfl⟩)).trans_le <|
      (hs₁.sub hs₂).le_tsum ⟨1, mem_OcOmega_iff.mpr le_rfl⟩ fun r _ ↦
        sub_nonneg.mpr (hterm_anti r).le
  dsimp only
  rw [hdec₁, hdec₂]; linarith

/-- **Full-trajectory equilibrium convergence**: every unique global mild solution with positive
mass converges coordinatewise as $t \to \infty$ to a unique equilibrium $\bar{c}^{z_*}$ with
$z_* \in [0, z_s]$, $\bar{c}^{z_*} \in X^+$, and $\mathrm{ocMass}(\bar{c}^{z_*}) \le
\mathrm{ocMass}(c^0)$. -/
theorem exists_tendsto_ocEquil_of_unique {a b Q c0 : ℕ → ℝ} {zs : ℝ} {c : ℝ → ℕ → ℝ}
    (hPos : ∀ r ≥ 1, 0 < a r ∧ 0 < b r)
    (hSub : ∃ C : ℝ, ∀ r ≥ 1, a r ≤ C * (r : ℝ) ∧ b r ≤ C * (r : ℝ))
    (hDB : OcSatisfiesDetailedBalance a b Q) (hzs : 0 < zs)
    (hRoot : Tendsto (fun r : ℕ ↦ (Q r) ^ (1 / (r : ℝ))) atTop (nhds (1 / zs)))
    (hρ : 0 < ocMass c0) (hSol : OcIsGlobalMildSolution a b c0 c)
    (hUniq : ∀ c' : ℝ → ℕ → ℝ, OcIsGlobalMildSolution a b c0 c' →
      ∀ t ≥ 0, ∀ r ≥ 1, c' t r = c t r) :
    ∃ zStar ∈ Icc 0 zs, OcInXPlus (ocEquil Q zStar) ∧
      ocMass (ocEquil Q zStar) ≤ ocMass c0 ∧
      ∀ r ≥ 1, Tendsto (fun t ↦ c t r) atTop (nhds (ocEquil Q zStar r)) := by
  set ρ := ocMass c0; set z0 := zs / 2
  have hz0 : 0 < z0 := half_pos hzs; have hz0_lt : z0 < zs := half_lt_self hzs
  have hRates : ∀ r ≥ 1, 0 ≤ a r ∧ 0 ≤ b (r + 1) :=
    fun r hr ↦ ⟨(hPos r hr).1.le, (hPos (r + 1) (by omega)).2.le⟩
  obtain ⟨hH_nn, hH_anti, _⟩ :=
    ocRelEntropy_dissipation_of_unique hPos hSub hDB hzs hRoot hρ hSol hUniq
  let H1 (x : ℕ → ℝ) : ℝ := ocRelEntropy x (ocEquil Q z0)
  let Hinf : ℝ := ⨅ t : Ici (0 : ℝ), H1 (c t.1)
  have hH_lim : Tendsto (fun t ↦ H1 (c t)) atTop (nhds Hinf) :=
    TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici hH_anti
      ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hH_nn t ht⟩
  let F (z : ℝ) : ℝ := H1 (ocEquil Q z) + (ρ - ocMass (ocEquil Q z)) * Real.log (zs / z0)
  have hF_inj := (strictAntiOn_ocAsymptoticEnergy (ρ := ρ) hDB.1 hzs hz0 hz0_lt hRoot).injOn
  have hextract : ∀ sSeq : ℕ → ℝ, (∀ k, 0 ≤ sSeq k) → Tendsto sSeq atTop atTop →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ z ∈ Icc 0 zs, OcInXPlus (ocEquil Q z) ∧
        ocMass (ocEquil Q z) ≤ ρ ∧ F z = Hinf ∧
        ∀ r ≥ 1, Tendsto (fun j ↦ c (sSeq (ψ j)) r) atTop (nhds (ocEquil Q z r)) :=
    fun sSeq hs0 hsTop ↦ by
      let u (k : ℕ) (r : ℕ) : ℝ := if 1 ≤ r then c (sSeq k) r else 0
      have hu_mem : ∀ k, u k ∈ Set.pi Set.univ (fun _ : ℕ ↦ Icc (0 : ℝ) ρ) := fun k r _ ↦ by
        dsimp only [u]; split_ifs with hr
        · have hdom : sSeq k ∈ timeDom ⊤ := mem_timeDom_iff.mpr ⟨hs0 k, ENNReal.ofReal_lt_top⟩
          have hX := hSol.2.1 (sSeq k) hdom
          have hm := ocMass_eq_of_ocIsMildSolution hSol hRates hdom
          have h1 : (r : ℝ) * c (sSeq k) r ≤ ρ := by
            have hle := hX.summable.le_tsum ⟨r, mem_OcOmega_iff.mpr hr⟩ fun m _ ↦
              mul_nonneg (Nat.cast_nonneg _) (hX.nonneg m.2)
            rwa [← ocMass_def, hm] at hle
          exact ⟨hX.nonneg hr,
            (le_mul_of_one_le_left (hX.nonneg hr) (by exact_mod_cast hr)).trans h1⟩
        · exact ⟨le_rfl, hρ.le⟩
      obtain ⟨y, _, ψ, hψ, hy_pi⟩ :=
        (isCompact_univ_pi fun _ : ℕ ↦ isCompact_Icc (a := (0 : ℝ)) (b := ρ)).tendsto_subseq hu_mem
      have hy_lim : ∀ r ≥ 1, Tendsto (fun j ↦ c (sSeq (ψ j)) r) atTop (nhds (y r)) :=
        fun r hr ↦ (tendsto_pi_nhds.mp hy_pi r).congr fun j ↦ by
          change u (ψ j) r = c (sSeq (ψ j)) r
          dsimp only [u]; exact ite_eq_left_iff.mpr fun h ↦ absurd hr h
      have htψ_0 : ∀ j, 0 ≤ sSeq (ψ j) := fun j ↦ hs0 (ψ j)
      have htψ_top : Tendsto (fun j ↦ sSeq (ψ j)) atTop atTop := hsTop.comp hψ.tendsto_atTop
      obtain ⟨hy_X, hy_m, hz_Icc, hy_eq⟩ :=
        omegaLimit_eq_ocEquil hPos hSub hDB hzs hRoot hρ hSol hUniq htψ_0 htψ_top hy_lim
      have hX_z : OcInXPlus (ocEquil Q (y 1)) :=
        ⟨fun r hr ↦ hy_eq r hr ▸ hy_X.nonneg hr,
          hy_X.summable.congr fun r ↦ by rw [hy_eq r.1 r.2]⟩
      have hm_eq : ocMass y = ocMass (ocEquil Q (y 1)) := tsum_congr fun r ↦ by rw [hy_eq r.1 r.2]
      have hH_eq : H1 y = H1 (ocEquil Q (y 1)) := tsum_congr fun r ↦ by rw [hy_eq r.1 r.2]
      have hws := tendsto_ocRelEntropy_weakStar hDB.1 hzs hz0 hz0_lt hRoot
        (xSeq := fun j ↦ c (sSeq (ψ j)))
        (fun j ↦
          let hdom : sSeq (ψ j) ∈ timeDom ⊤ := mem_timeDom_iff.mpr ⟨htψ_0 j, ENNReal.ofReal_lt_top⟩
          ⟨hSol.2.1 _ hdom, ocMass_eq_of_ocIsMildSolution hSol hRates hdom⟩)
        hy_X hy_m hy_lim
      have hws' : Tendsto (fun j ↦ H1 (c (sSeq (ψ j)))) atTop (nhds (F (y 1))) := by
        simpa [H1, F, hH_eq, hm_eq] using hws
      have hFz : F (y 1) = Hinf := tendsto_nhds_unique hws' (hH_lim.comp htψ_top)
      exact ⟨ψ, hψ, y 1, hz_Icc, hX_z, hm_eq ▸ hy_m, hFz,
        fun r hr ↦ (hy_eq r hr).symm ▸ hy_lim r hr⟩
  obtain ⟨_, _, zStar, hzStar, hX_star, hm_star, hF_star, _⟩ :=
    hextract (fun k : ℕ ↦ (k : ℝ)) (fun _ ↦ Nat.cast_nonneg _) tendsto_natCast_atTop_atTop
  refine ⟨zStar, hzStar, hX_star, hm_star, fun r hr ↦ ?_⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  choose sSeq hs_ge hs_dist using fun k : ℕ ↦ hbad (k : ℝ)
  obtain ⟨ψ, _, z', hz', hX', _, hF', hlim'⟩ :=
    hextract sSeq (fun k ↦ (Nat.cast_nonneg k).trans (hs_ge k))
      (tendsto_atTop_mono hs_ge tendsto_natCast_atTop_atTop)
  rw [hF_inj ⟨hz', hX'⟩ ⟨hzStar, hX_star⟩ (hF'.trans hF_star.symm)] at hlim'
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp (hlim' r hr) ε hε
  exact lt_irrefl ε ((hs_dist (ψ J)).trans_lt (hJ J le_rfl))

end Papers.arxiv_2609_29891
