module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swati Gupta, Tianjiao Li, "When is a better
   LLM worth paying for? Stochastic Optimization with Switching Mixed-Fidelity Oracles",
   arXiv:2610.21139v1, https://arxiv.org/abs/2610.21139. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21139.BiasedSge
public import Papers.arxiv_2610_21139.BudgetedCost

/-!
# Genuine-Carrier Errata Counterexamples

Compiling, genuine-carrier counterexamples on `EuclideanSpace ℝ (Fin 1)` (satisfying all standing
paper assumptions) for the compiled source discrepancies documented in `README.md`
(`## Formalization Notes`) for Swati Gupta and Tianjiao Li, *When is a better LLM worth paying
for? Stochastic Optimization with Switching Mixed-Fidelity Oracles*, `arXiv:2610.21139v1`
(`main_arXiv.tex`), proved under standard Lean axioms.

## Main declarations

- `sge_general_recursion_false_without_alpha_one_zero`: Proposition 4 (`Eq. (A.5)`) strictly
  fails without `\alpha_1 = 0` on `X = Set.univ`, `f(x) = ‖x‖² / 2` (`μ = L = 1`), exact noiseless
  unbiased oracle, and `k = 3`, `α_1 = 100`.
- `biasedSge_both_rates_false_for_large_eta`: both the first and second inequalities of Theorem 1
  (`Eq. (3.2)`) strictly fail simultaneously without an upper bound on `\eta_0` on `X = Set.univ`,
  `f(x) = ‖x‖² / 2`, `k = 13`, `η_0 = 10000`.
- `biasedSge_contraction_false_for_large_eta`: Theorem 1's distance-contraction guarantee
  (`Eq. (3.3)`) also strictly fails without an upper bound on `\eta_0` on `X = Set.univ`,
  `f(x) = ‖x‖² / 2`, `k = 98 = T^{SGE}(1)`, `η_0 = 1000000`.
- `budgeted_cost_and_u_shape_false_without_pool_retention`: pool retention, literal Theorem 3
  (`Eq. (5.33)`), and literal Corollary 2 (`Eq. (5.39)`) all strictly fail on
  `noFalseEliminationEvent` in Proposition 2's regime (`ε = 1 / 8`, `K = 3`, `δ = 5 / 16`,
  `Rrep = 2`) with SGE stage costs (`c = (1/98, 100/98)`) at `B = 10` (`234 < 311` and
  `276.4 < 311`).
- `budgeted_u_shape_optimal_false_without_pool_retention`: Corollary 2's optimal-budget inequality
  strictly fails on `noFalseEliminationEvent` in Proposition 2's regime (`Rrep = 2`) with SGE
  stage costs (`c = (1/98, 100/98)`) at `B^* = √51` (`216 + 4 √204 < 311`).

## Formalization notes

See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2610_21139

open MeasureTheory Set

/-! ### 1. Proposition 4 counterexample (`\alpha_1 \neq 0`) -/

section PropTwoCounterexample

private noncomputable abbrev e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

private lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0, PiLp.norm_single]

private lemma norm_smul_e0_sq (c : ℝ) : ‖c • e0‖ ^ 2 = c ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, norm_e0, mul_one, sq_abs]

private lemma inner_smul_e0 (a b : ℝ) : inner ℝ (a • e0) (b • e0) = a * b := by
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_e0]
  ring

private lemma sge_quad_step_smul (α η τ : ℕ → ℝ) (t : ℕ) {cx cxp cz : ℝ}
    (hx : sgeX Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 α η τ (fun _ u ↦ u) e0 t =
      cx • e0)
    (hxp : sgeXPrev Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 α η τ
      (fun _ u ↦ u) e0 t = cxp • e0)
    (hz : sgeZ Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 α η τ (fun _ u ↦ u) e0 t =
      cz • e0) :
    let cz' := (1 / (α (t + 1) + η (t + 1))) *
      (α (t + 1) * cx + η (t + 1) * cz - (cx + α (t + 1) * (cx - cxp)))
    sgeZ Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 α η τ (fun _ u ↦ u) e0 (t + 1) =
        cz' • e0 ∧
      sgeX Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 α η τ (fun _ u ↦ u) e0 (t + 1) =
        ((1 / (1 + τ (t + 1))) * (cz' + τ (t + 1) * cx)) • e0 := by
  intro cz'
  have hz' : sgeZ Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 α η τ
      (fun _ u ↦ u) e0 (t + 1) = cz' • e0 := by
    rw [sgeZ_succ, proxQuadStep_def, euclidProj_eq_self _ _ _ (Set.mem_univ _), sgeTildeG_succ,
      hx, hxp, hz, one_mul]
    dsimp only [cz']
    module
  refine ⟨hz', ?_⟩
  rw [sgeX_succ, hz', hx]
  module

/-- Genuine-carrier counterexample showing Proposition 4 (`Eq. (A.5)`) fails without `\alpha_1 = 0`:
on `X = Set.univ ⊆ ℝ¹` with `f(x) = ‖x‖² / 2` (`μ = L = 1`), exact noiseless unbiased oracle
`G_t(u) = g(u) = ∇f(u) = u`, `x = 0`, `x₀ = e₀`, `k = 3`, `α_1 = 100`, `α_2 = 1 / 2`, `α_3 = 2 / 3`,
`θ_t = t`, `τ_t = (t - 1) / 3`, and `(η_1, η_2, η_3, η_4) = (24, 62, 40, 1)`, every stated
hypothesis of Proposition 4 holds while the right-hand side of `Eq. (A.5)` is strictly less than
the left-hand side. -/
theorem sge_general_recursion_false_without_alpha_one_zero :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x - 0‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let G : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ u ↦ u
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun u ↦ u
    let α : ℕ → ℝ := fun t ↦ if t = 1 then 100 else ((t : ℝ) - 1) / (t : ℝ)
    let θ : ℕ → ℝ := sgeTheta
    let τ : ℕ → ℝ := sgeTau
    let η : ℕ → ℝ :=
      fun t ↦ if t = 1 then 24 else if t = 2 then 62 else if t = 3 then 40 else 1
    let xSeq := sgeX X Set.univ_nonempty isClosed_univ convex_univ 1 α η τ G x₀
    let xpSeq := sgeXPrev X Set.univ_nonempty isClosed_univ convex_univ 1 α η τ G x₀
    let zSeq := sgeZ X Set.univ_nonempty isClosed_univ convex_univ 1 α η τ G x₀
    let b := fun u ↦ g u - gradient f u
    let δ := fun r u ↦ G r u - g u
    IsSmoothStronglyConvex 1 1 f ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ X ∧
      (∀ u, g u = gradient f u) ∧ (∀ r u, G r u = g u) ∧
      0 ≤ τ 1 ∧ (∀ t, 2 ≤ t → 0 < τ t) ∧
      (∀ t ∈ Finset.Icc 1 4, 0 ≤ θ t ∧ 0 < η t) ∧
      (∀ t ∈ Finset.Icc 2 3, 0 < α t) ∧
      (∀ t ∈ Finset.Icc 2 3,
        θ (t - 1) = α t * θ t ∧ η t ≤ α t * (η (t - 1) + 1 * α (t - 1))) ∧
      (∀ t ∈ Finset.Icc 3 3, 4 * 1 ≤ η t * τ (t - 1) / α t) ∧
      16 * (1 : ℝ) ^ 2 ≤ η 1 * η 2 / α 2 ∧
      2 * (1 : ℝ) ≤ η 3 * τ 3 ∧
      (θ 1 * η 1) / 2 * ‖x₀ - 0‖ ^ 2 - (θ 3 * 1) / 2 * ‖xSeq 3 - 0‖ ^ 2 -
        (∑ t ∈ Finset.Icc 1 3,
          θ t * inner ℝ (b (xSeq (t - 1)) +
            α t • (b (xSeq (t - 1)) - b (xpSeq (t - 1)))) (zSeq t - 0)) +
        (∑ t ∈ Finset.range 3,
          (2 * θ (t + 1) * (1 + α (t + 1) ^ 2) / η (t + 1) * ‖δ t (xSeq t)‖ ^ 2 +
            2 * θ (t + 2) * α (t + 2) ^ 2 / η (t + 2) * ‖δ (t + 1) (xSeq t)‖ ^ 2)) +
        (∑ t ∈ Finset.range 3,
          θ (t + 1) * inner ℝ (α (t + 1) • δ t (xpSeq t) -
            (1 + α (t + 1)) • δ t (xSeq t)) (zSeq t - 0)) <
      (∑ t ∈ Finset.Icc 1 3,
        θ t * (τ t * (f (xSeq t) - f (xSeq (t - 1))) -
          (inner ℝ (gradient f (xSeq t)) (0 - xSeq t) + 1 / 2 * ‖xSeq t - 0‖ ^ 2))) +
        (θ 3 / 2) * (η 3 / 2 + 1 * α 3) * ‖zSeq 3 - 0‖ ^ 2 := by
  intro X f x₀ G g α θ τ η xSeq xpSeq zSeq b δ
  have hf : IsSmoothStronglyConvex 1 1 f :=
    isSmoothStronglyConvex_half_mul_norm_sub_sq zero_lt_one 0
  have hgrad : ∀ u, gradient f u = u := fun u ↦ by
    dsimp only [f]; rw [gradient_half_mul_norm_sub_sq]; simp
  have hb0 : ∀ u, b u = 0 := fun u ↦ by dsimp only [b, g]; rw [hgrad, sub_self]
  have hδ0 : ∀ r u, δ r u = 0 := fun r u ↦ by dsimp only [δ, G, g]; exact sub_self u
  have hα1 : α 1 = 100 := by simp [α]
  have hα2 : α 2 = 1 / 2 := by dsimp only [α]; norm_num
  have hα3 : α 3 = 2 / 3 := by dsimp only [α]; norm_num
  have hτ1 : τ 1 = 0 := by dsimp only [τ]; rw [sgeTau_def]; norm_num
  have hτ2 : τ 2 = 1 / 3 := by dsimp only [τ]; rw [sgeTau_def]; norm_num
  have hτ3 : τ 3 = 2 / 3 := by dsimp only [τ]; rw [sgeTau_def]; norm_num
  have hη1 : η 1 = 24 := by simp [η]
  have hη2 : η 2 = 62 := by simp [η]
  have hη3 : η 3 = 40 := by simp [η]
  have hη4 : η 4 = 1 := by simp [η]
  refine ⟨hf, Set.mem_univ 0, fun u ↦ (hgrad u).symm, fun _ _ ↦ rfl, by rw [hτ1],
    fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_,
    by rw [hη1, hη2, hα2]; norm_num, by rw [hη3, hτ3]; norm_num, ?_⟩
  · dsimp only [τ]; rw [sgeTau_def]
    have ht' : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  · simp only [Finset.mem_Icc] at ht
    have hcase : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases hcase with rfl | rfl | rfl | rfl <;>
      simp [θ, sgeTheta_def, hη1, hη2, hη3, hη4]
  · simp only [Finset.mem_Icc] at ht
    have hcase : t = 2 ∨ t = 3 := by omega
    rcases hcase with rfl | rfl <;> norm_num [hα2, hα3]
  · simp only [Finset.mem_Icc] at ht
    have hcase : t = 2 ∨ t = 3 := by omega
    rcases hcase with rfl | rfl
    · simp only [show 2 - 1 = 1 by decide, θ, sgeTheta_def, hα1, hα2, hη1, hη2]; norm_num
    · simp only [show 3 - 1 = 2 by decide, θ, sgeTheta_def, hα2, hα3, hη2, hη3]; norm_num
  · simp only [Finset.mem_Icc] at ht
    have hteq : t = 3 := by omega
    subst hteq
    simp only [show 3 - 1 = 2 by decide, hη3, hτ2, hα3]; norm_num
  · have hx0 : xSeq 0 = (1 : ℝ) • e0 := by simp [xSeq, x₀, e0]
    have hxp0 : xpSeq 0 = (1 : ℝ) • e0 := by simp [xpSeq, x₀, e0]
    have hz0 : zSeq 0 = (1 : ℝ) • e0 := by simp [zSeq, x₀, e0]
    have hstep1 := sge_quad_step_smul α η τ 0 hx0 hxp0 hz0
    have hz1 : zSeq 1 = (123 / 124 : ℝ) • e0 := by
      convert hstep1.1 using 2; simp only [hα1, hη1]; norm_num
    have hx1 : xSeq 1 = (123 / 124 : ℝ) • e0 := by
      convert hstep1.2 using 2; simp only [hα1, hη1, hτ1]; norm_num
    have hxp1 : xpSeq 1 = (1 : ℝ) • e0 := by
      change sgeXPrev X Set.univ_nonempty isClosed_univ convex_univ 1 α η τ G x₀ 1 = (1 : ℝ) • e0
      rw [sgeXPrev_succ, sgeX_zero]; simp [x₀, e0]
    have hstep2 := sge_quad_step_smul α η τ 1 hx1 hxp1 hz1
    have hz2 : zSeq 2 = (1513 / 1550 : ℝ) • e0 := by
      convert hstep2.1 using 2; simp only [hα2, hη2]; norm_num
    have hx2 : xSeq 2 = (12153 / 12400 : ℝ) • e0 := by
      convert hstep2.2 using 2; simp only [hα2, hη2, hτ2]; norm_num
    have hxp2 : xpSeq 2 = (123 / 124 : ℝ) • e0 := by
      change sgeXPrev X Set.univ_nonempty isClosed_univ convex_univ 1 α η τ G x₀ 2 = _
      rw [sgeXPrev_succ]; exact hx1
    have hstep3 := sge_quad_step_smul α η τ 2 hx2 hxp2 hz2
    have hz3 : zSeq 3 = (1440621 / 1512800 : ℝ) • e0 := by
      convert hstep3.1 using 2; simp only [hα3, hη3]; norm_num
    have hx3 : xSeq 3 = (1457439 / 1512800 : ℝ) • e0 := by
      convert hstep3.2 using 2; simp only [hα3, hη3, hτ3]; norm_num
    have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
    have hbias_zero :
        ∑ t ∈ Finset.Icc 1 3,
          θ t * inner ℝ (b (xSeq (t - 1)) +
            α t • (b (xSeq (t - 1)) - b (xpSeq (t - 1)))) (zSeq t - 0) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by simp [hb0]
    have hvar_zero :
        ∑ t ∈ Finset.range 3,
          (2 * θ (t + 1) * (1 + α (t + 1) ^ 2) / η (t + 1) * ‖δ t (xSeq t)‖ ^ 2 +
            2 * θ (t + 2) * α (t + 2) ^ 2 / η (t + 2) * ‖δ (t + 1) (xSeq t)‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by simp [hδ0]
    have hmart_zero :
        ∑ t ∈ Finset.range 3,
          θ (t + 1) * inner ℝ (α (t + 1) • δ t (xpSeq t) -
            (1 + α (t + 1)) • δ t (xSeq t)) (zSeq t - 0) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by simp [hδ0]
    rw [hbias_zero, hvar_zero, hmart_zero, sub_zero, add_zero, add_zero, hIcc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, Nat.sub_self,
      show 2 - 1 = 1 by decide, show 3 - 1 = 2 by decide]
    have hf_val : ∀ c : ℝ, f (c • e0) = (1 / 2 : ℝ) * c ^ 2 := fun c ↦ by
      dsimp only [f]; rw [sub_zero, norm_smul_e0_sq]
    have hquad_val : ∀ c : ℝ,
        inner ℝ (gradient f (c • e0)) (0 - c • e0) + 1 / 2 * ‖c • e0 - 0‖ ^ 2 =
          -(1 / 2 : ℝ) * c ^ 2 := fun c ↦ by
      rw [hgrad, zero_sub, sub_zero, inner_neg_right, inner_smul_e0, norm_smul_e0_sq]; ring
    rw [hx0, hx1, hx2, hx3, hz3, hquad_val, hquad_val, hquad_val]
    simp only [hf_val, sub_zero, norm_smul_e0_sq, θ, sgeTheta_def, hτ1, hτ2, hτ3, hη1, hη3, hα3,
      show x₀ = e0 from rfl, norm_e0]
    norm_num

end PropTwoCounterexample

/-! ### 2. Theorem 1 counterexample (both inequalities of `Eq. (3.2)`) -/

section TheoremOneCounterexample

/-- Genuine-carrier counterexample showing that BOTH the first and second inequalities of
Theorem 1 (`Eq. (3.2)`) strictly fail simultaneously without an upper
bound on `η₀`, on `X = Set.univ ⊆ ℝ¹` with `f(x) = ‖x‖² / 2` (`μ = L = 1`, `xStar = 0`,
`∇f(0) = 0`), the exact noiseless unbiased gradient oracle (`cL = σ_*² = B = 0`), `m = 1`,
`‖x₀ - xStar‖ = 1`, `k = 13 ≥ 3`, and `η₀ = 10000 ≥ sgeEtaMin 1 1 0 1`. -/
theorem biasedSge_both_rates_false_for_large_eta :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 : ℝ) / 2 * ‖x - 0‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let so : StochasticOracle 1 Unit := exactGradientOracle Unit f 1
    let P := Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin 1 ↦ Measure.dirac ()
    IsSmoothStronglyConvex 1 1 f ∧ IsMinOn f X 0 ∧ gradient f 0 = 0 ∧
      IsMixedFidelityOracle (Measure.dirac ()) X f (f 0) so ∧
      sgeEtaMin 1 1 so.stateModulus 1 ≤ 10000 ∧
      (72 * (1 : ℝ) / ((13 : ℝ) * ((13 : ℝ) + 2)) +
        162 * so.stateModulus / ((1 : ℝ) * (13 : ℝ) * ((13 : ℝ) + 2)) +
        486 * so.stateModulus ^ 2 / (1 * (1 : ℝ) ^ 2 * (13 : ℝ) * ((13 : ℝ) + 2))) *
          ‖x₀ - 0‖ ^ 2 +
        (2 / (9 * (13 : ℝ) * ((13 : ℝ) + 2))) * (f x₀ - f 0) +
        (192 * so.residualVarSq) / (1 * (1 : ℝ) * ((13 : ℝ) + 2)) +
        216 * so.bias ^ 2 / 1 <
      ∫ ω, (f (sgeTrajX X Set.univ_nonempty isClosed_univ convex_univ 1 10000 so 1 x₀ 13 ω) -
        f 0) ∂P ∧
      (73 * (1 : ℝ) / ((13 : ℝ) * ((13 : ℝ) + 2)) +
        162 * so.stateModulus / ((1 : ℝ) * (13 : ℝ) * ((13 : ℝ) + 2)) +
        486 * so.stateModulus ^ 2 / (1 * (1 : ℝ) ^ 2 * (13 : ℝ) * ((13 : ℝ) + 2))) *
          ‖x₀ - 0‖ ^ 2 +
        (192 * so.residualVarSq) / (1 * (1 : ℝ) * ((13 : ℝ) + 2)) +
        216 * so.bias ^ 2 / 1 <
      ∫ ω, (f (sgeTrajX X Set.univ_nonempty isClosed_univ convex_univ 1 10000 so 1 x₀ 13 ω) -
        f 0) ∂P := by
  intro X f x₀ so P
  obtain ⟨hf, hmin, hgrad, hso, hη, hrate2⟩ := biasedSge_rate_false_for_large_eta
  refine ⟨hf, hmin, hgrad, hso, hη, ?_, hrate2⟩
  have hx₀ : ‖x₀ - 0‖ = 1 := by simp [x₀, PiLp.norm_single]
  have hgap : f x₀ - f 0 = 1 / 2 := by dsimp only [f]; rw [hx₀]; simp
  have hle :
      (72 * (1 : ℝ) / ((13 : ℝ) * ((13 : ℝ) + 2)) +
        162 * so.stateModulus / ((1 : ℝ) * (13 : ℝ) * ((13 : ℝ) + 2)) +
        486 * so.stateModulus ^ 2 / (1 * (1 : ℝ) ^ 2 * (13 : ℝ) * ((13 : ℝ) + 2))) *
          ‖x₀ - 0‖ ^ 2 +
        (2 / (9 * (13 : ℝ) * ((13 : ℝ) + 2))) * (f x₀ - f 0) +
        (192 * so.residualVarSq) / (1 * (1 : ℝ) * ((13 : ℝ) + 2)) +
        216 * so.bias ^ 2 / 1 ≤
      (73 * (1 : ℝ) / ((13 : ℝ) * ((13 : ℝ) + 2)) +
        162 * so.stateModulus / ((1 : ℝ) * (13 : ℝ) * ((13 : ℝ) + 2)) +
        486 * so.stateModulus ^ 2 / (1 * (1 : ℝ) ^ 2 * (13 : ℝ) * ((13 : ℝ) + 2))) *
          ‖x₀ - 0‖ ^ 2 +
        (192 * so.residualVarSq) / (1 * (1 : ℝ) * ((13 : ℝ) + 2)) +
        216 * so.bias ^ 2 / 1 := by
    rw [hgap, hx₀]; linarith
  exact hle.trans_lt hrate2

private lemma sge_quad_drift_le_contraction {x₀ : EuclideanSpace ℝ (Fin 1)} (hx₀ : ‖x₀‖ = 1)
    (G : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (hG : ∀ s x, G s x = x) :
    let xp := sgeXPrev Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 sgeAlpha
      (sgeEta 1 1000000) sgeTau G x₀
    let x := sgeX Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 sgeAlpha
      (sgeEta 1 1000000) sgeTau G x₀
    let z := sgeZ Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 sgeAlpha
      (sgeEta 1 1000000) sgeTau G x₀
    ∀ t ≤ 98, ‖xp t - x₀‖ ≤ 200 * (t : ℝ) / 1000000 ∧
      ‖x t - x₀‖ ≤ 200 * (t : ℝ) / 1000000 ∧ ‖z t - x₀‖ ≤ 200 * (t : ℝ) / 1000000 := by
  intro xp x z t
  induction t with
  | zero => intro _; simp [xp, x, z, sgeXPrev_zero, sgeX_zero, sgeZ_zero]
  | succ t ih =>
    intro ht
    obtain ⟨hxp, hx, hz⟩ := ih (by omega)
    have ht_le : (t : ℝ) ≤ 97 := by exact_mod_cast (by omega : t ≤ 97)
    set α := sgeAlpha (t + 1)
    set η := sgeEta 1 1000000 (t + 1)
    set τ := sgeTau (t + 1)
    have hα_nn : 0 ≤ α := sgeAlpha_nonneg (by omega)
    have hα_le : α ≤ 1 := by
      rw [show α = ((t + 1 : ℕ) - 1 : ℝ) / (t + 1 : ℕ) from sgeAlpha_def (t + 1),
        div_le_one (by positivity)]
      linarith
    have hη_lb : (1000000 : ℝ) / 98 ≤ η :=
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast ht)).trans
        (div_le_sgeEta (μ := 1) (η₀ := 1000000) zero_le_one (t + 1))
    have hαη_pos : 0 < α + η := by linarith
    have hτ_nn : 0 ≤ τ := sgeTau_nonneg (by omega)
    have hz_diff : z (t + 1) - z t =
        (1 / (α + η)) • (α • (x t - z t) - (x t + α • (x t - xp t))) := by
      have hz_s : z (t + 1) = (1 / (α + η)) • (α • x t + η • z t - (x t + α • (x t - xp t))) := by
        dsimp only [z, x, xp]
        rw [sgeZ_succ, proxQuadStep_def, euclidProj_eq_self _ _ _ (Set.mem_univ _),
          sgeTildeG_succ, hG, hG, one_mul]
      rw [hz_s, ← sub_eq_zero, ← smul_right_inj hαη_pos.ne', smul_zero, smul_sub, smul_sub,
        smul_smul, smul_smul, mul_one_div_cancel hαη_pos.ne', one_smul]
      module
    have hxz : ‖x t - z t‖ ≤ 400 * (t : ℝ) / 1000000 := by
      have := norm_sub_le (x t - x₀) (z t - x₀)
      rw [sub_sub_sub_cancel_right] at this
      linarith
    have hxxp : ‖x t - xp t‖ ≤ 400 * (t : ℝ) / 1000000 := by
      have := norm_sub_le (x t - x₀) (xp t - x₀)
      rw [sub_sub_sub_cancel_right] at this
      linarith
    have hxn : ‖x t‖ ≤ 1 + 200 * (t : ℝ) / 1000000 := by
      have := norm_add_le x₀ (x t - x₀)
      rw [add_sub_cancel, hx₀] at this
      linarith
    have hnum : ‖α • (x t - z t) - (x t + α • (x t - xp t))‖ ≤ 2 := by
      have h1 := norm_sub_le (α • (x t - z t)) (x t + α • (x t - xp t))
      have h2 := norm_add_le (x t) (α • (x t - xp t))
      rw [norm_smul, Real.norm_of_nonneg hα_nn] at h1 h2
      nlinarith [norm_nonneg (x t - z t), norm_nonneg (x t - xp t)]
    have hz_step : ‖z (t + 1) - z t‖ ≤ 200 / 1000000 := by
      rw [hz_diff, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hinv : 1 / (α + η) ≤ 98 / 1000000 := by
        rw [div_le_div_iff₀ hαη_pos (by norm_num : (0 : ℝ) < 1000000)]
        linarith
      nlinarith [norm_nonneg (α • (x t - z t) - (x t + α • (x t - xp t)))]
    have hz_next : ‖z (t + 1) - x₀‖ ≤ 200 * ((t + 1 : ℕ) : ℝ) / 1000000 := by
      have := norm_add_le (z t - x₀) (z (t + 1) - z t)
      rw [show (z t - x₀) + (z (t + 1) - z t) = z (t + 1) - x₀ by abel] at this
      push_cast
      linarith
    have hx_next : ‖x (t + 1) - x₀‖ ≤ 200 * ((t + 1 : ℕ) : ℝ) / 1000000 := by
      have hx_diff : x (t + 1) - x₀ = (1 / (1 + τ)) • ((z (t + 1) - x₀) + τ • (x t - x₀)) := by
        have hxs : x (t + 1) = (1 / (1 + τ)) • (z (t + 1) + τ • x t) := sgeX_succ ..
        rw [hxs, ← sub_eq_zero, ← smul_right_inj (show (1 + τ) ≠ 0 by linarith), smul_zero,
          smul_sub, smul_sub, smul_smul, smul_smul, mul_one_div_cancel (by linarith), one_smul]
        module
      rw [hx_diff, norm_smul, Real.norm_of_nonneg (by positivity)]
      have htri := norm_add_le (z (t + 1) - x₀) (τ • (x t - x₀))
      rw [norm_smul, Real.norm_of_nonneg hτ_nn] at htri
      have hmul := mul_le_mul_of_nonneg_left (htri.trans (show ‖z (t + 1) - x₀‖ +
          τ * ‖x t - x₀‖ ≤ (1 + τ) * (200 * ((t + 1 : ℕ) : ℝ) / 1000000) by
        have : 200 * (t : ℝ) / 1000000 ≤ 200 * ((t + 1 : ℕ) : ℝ) / 1000000 := by
          push_cast; linarith
        nlinarith)) (by positivity : 0 ≤ 1 / (1 + τ))
      rwa [← mul_assoc, one_div_mul_cancel (by linarith : (1 + τ) ≠ 0), one_mul] at hmul
    exact ⟨by dsimp only [xp]; rw [sgeXPrev_succ]; push_cast; linarith, hx_next, hz_next⟩

/-- Genuine-carrier counterexample showing that Theorem 1's distance-contraction guarantee
(Theorem 1, `Eq. (3.3)`) also strictly fails without an upper bound on `η₀`,
on `X = Set.univ ⊆ ℝ¹` with `f(x) = ‖x‖² / 2` (`μ = L = 1`, `xStar = 0`, `∇f(0) = 0`), the exact
noiseless unbiased gradient oracle (`cL = σ_*² = B = 0`), `m = 1`, `x₀ = e₀` (`‖x₀ - 0‖ = 1`),
`k = 98 = T^{SGE}(1)` (`3 ≤ k`), and `η₀ = 1000000 ≥ sgeEtaMin 1 1 0 1`. -/
theorem biasedSge_contraction_false_for_large_eta :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 : ℝ) / 2 * ‖x - 0‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let so : StochasticOracle 1 Unit := exactGradientOracle Unit f 1
    let P := Measure.infinitePi fun _ : ℕ ↦ Measure.dirac ()
    IsSmoothStronglyConvex 1 1 f ∧ IsMinOn f X 0 ∧ gradient f 0 = 0 ∧
      IsMixedFidelityOracle (Measure.dirac ()) X f (f 0) so ∧
      x₀ ≠ 0 ∧ ‖x₀ - 0‖ = 1 ∧ (3 : ℕ) ≤ 98 ∧
      sgeComplexity 1 1 so.stateModulus so.residualVarSq ‖x₀ - 0‖ ≤ (98 : ℝ) ∧
      sgeEtaMin 1 1 so.stateModulus 1 ≤ 1000000 ∧
      (1 / 4) * ‖x₀ - 0‖ ^ 2 + 432 * so.bias ^ 2 / 1 ^ 2 <
        ∫ ω, ‖sgeSingleX X Set.univ_nonempty isClosed_univ convex_univ 1 1000000 so x₀ 98 ω -
          0‖ ^ 2 ∂P ∧
      (1 / 4) * ‖x₀ - 0‖ ^ 2 + 432 * so.bias ^ 2 / 1 ^ 2 <
        (2 / 1) * ∫ ω, (f (sgeSingleX X Set.univ_nonempty isClosed_univ convex_univ 1 1000000
          so x₀ 98 ω) - f 0) ∂P := by
  intro X f x₀ so P
  have hf : IsSmoothStronglyConvex 1 1 f :=
    isSmoothStronglyConvex_half_mul_norm_sub_sq zero_lt_one 0
  have hmin : IsMinOn f X 0 := fun y _ ↦ by dsimp only [f]; simp
  have hgrad : gradient f 0 = 0 := by rw [gradient_half_mul_norm_sub_sq]; simp
  have hso : IsMixedFidelityOracle (Measure.dirac ()) X f (f 0) so :=
    isMixedFidelityOracle_exactGradientOracle _ X hf.hasLipschitzGrad.continuous_grad.measurable
      _ zero_le_one
  have hx₀ : ‖x₀‖ = 1 := by simp [x₀, PiLp.norm_single]
  have hx₀_sub : ‖x₀ - 0‖ = 1 := by simpa only [sub_zero] using hx₀
  have hne : x₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx₀
    norm_num at hx₀
  have hcomp : sgeComplexity 1 1 so.stateModulus so.residualVarSq ‖x₀ - 0‖ ≤ (98 : ℝ) := by
    dsimp only [so]
    rw [hx₀_sub, exactGradientOracle_def]
    change max (max (98 * Real.sqrt (1 / 1)) (max (144 * Real.sqrt (0 / 1)) (102 * 0 / 1)))
      (sgeFineCoeff 1 0 / 1 ^ 2) ≤ 98
    rw [sgeFineCoeff_def]
    norm_num
  have hη : sgeEtaMin 1 1 so.stateModulus 1 ≤ 1000000 := by
    dsimp only [so]
    rw [sgeEtaMin_def, exactGradientOracle_def]
    norm_num
  have hpt_dist : ∀ ω : ℕ → Unit, (3 / 4 : ℝ) ^ 2 ≤
      ‖sgeSingleX X Set.univ_nonempty isClosed_univ convex_univ 1 1000000 so x₀ 98 ω - 0‖ ^ 2 := by
    intro ω
    have hG : ∀ s x, so.query x (ω s) = x := fun s x ↦ by
      dsimp only [so, f]
      rw [exactGradientOracle_def]
      dsimp only
      rw [gradient_half_mul_norm_sub_sq]
      simp
    set y := sgeSingleX X Set.univ_nonempty isClosed_univ convex_univ 1 1000000 so x₀ 98 ω
    have hdrift : ‖y - x₀‖ ≤ 200 * (98 : ℝ) / 1000000 := by
      have h := (sge_quad_drift_le_contraction hx₀ (fun s x ↦ so.query x (ω s)) hG 98 le_rfl).2.1
      simpa only [y, X, sgeSingleX_def, Nat.cast_ofNat] using h
    have hnorm : (3 / 4 : ℝ) ≤ ‖y‖ := by
      have htri := norm_add_le y (x₀ - y)
      rw [add_sub_cancel, hx₀, norm_sub_rev] at htri
      norm_num at hdrift
      linarith
    rw [sub_zero]
    exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mpr hnorm
  have hω_const : ∀ ω : ℕ → Unit,
      sgeSingleX X Set.univ_nonempty isClosed_univ convex_univ 1 1000000 so x₀ 98 ω =
        sgeSingleX X Set.univ_nonempty isClosed_univ convex_univ 1 1000000 so x₀ 98
          (fun _ ↦ ()) := fun ω ↦ by
    congr 1
  have hint_dist : (3 / 4 : ℝ) ^ 2 ≤
      ∫ ω, ‖sgeSingleX X Set.univ_nonempty isClosed_univ convex_univ 1 1000000 so x₀ 98 ω -
        0‖ ^ 2 ∂P := by
    have heq : (fun ω : ℕ → Unit ↦
        ‖sgeSingleX X Set.univ_nonempty isClosed_univ convex_univ 1 1000000 so x₀ 98 ω - 0‖ ^ 2) =
        fun _ ↦ ‖sgeSingleX X Set.univ_nonempty isClosed_univ convex_univ 1 1000000 so x₀ 98
          (fun _ ↦ ()) - 0‖ ^ 2 := funext fun ω ↦ by rw [hω_const ω]
    rw [heq, integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact hpt_dist (fun _ ↦ ())
  have hint_gap : (3 / 4 : ℝ) ^ 2 ≤
      (2 / 1) * ∫ ω, (f (sgeSingleX X Set.univ_nonempty isClosed_univ convex_univ 1 1000000
        so x₀ 98 ω) - f 0) ∂P := by
    have heq : (fun ω : ℕ → Unit ↦
        f (sgeSingleX X Set.univ_nonempty isClosed_univ convex_univ 1 1000000 so x₀ 98 ω) - f 0) =
        fun _ ↦ (1 / 2 : ℝ) * ‖sgeSingleX X Set.univ_nonempty isClosed_univ convex_univ 1 1000000
          so x₀ 98 (fun _ ↦ ()) - 0‖ ^ 2 := funext fun ω ↦ by
      rw [hω_const ω]
      dsimp only [f]
      simp
    rw [heq, integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith [hpt_dist (fun _ ↦ ())]
  have hrhs_lt : (1 / 4) * ‖x₀ - 0‖ ^ 2 + 432 * so.bias ^ 2 / 1 ^ 2 < (3 / 4 : ℝ) ^ 2 := by
    dsimp only [so]
    rw [hx₀_sub, exactGradientOracle_def]
    norm_num
  exact ⟨hf, hmin, hgrad, hso, hne, hx₀_sub, by decide, hcomp, hη,
    hrhs_lt.trans_le hint_dist, hrhs_lt.trans_le hint_gap⟩

end TheoremOneCounterexample

/-! ### 3. Theorem 3 and Corollary 2 counterexamples (false pool retention when `B > 0`) -/

section BudgetedCostCounterexample

private noncomputable abbrev ceF : EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun x ↦ (1 / 2 : ℝ) * ‖x - 0‖ ^ 2

private noncomputable abbrev ceBias : Fin 2 → ℝ :=
  fun lam ↦ if lam = 0 then (3 / 5 : ℝ) else 0

private abbrev ceAdm : ℝ → ℝ → Prop := fun R b ↦ b ≤ R

private abbrev ceCost : Fin 2 → ℕ → ℝ := fun lam _ ↦ if lam = 0 then (1 : ℝ) else 100

private abbrev ceContract :
    Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ → Unit → EuclideanSpace ℝ (Fin 1) :=
  fun _ _ _ _ ↦ 0

private noncomputable abbrev cePGReduce :
    Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ → Unit → EuclideanSpace ℝ (Fin 1) :=
  fun lam _ R _ ↦ if lam = 0 ∧ ¬ (ceBias 0 ≤ R) then e0 else 0

private abbrev ceOmega : Fin 5 → Fin 2 → BlockTrialSpace Unit Unit :=
  fun _ _ ↦ (fun _ ↦ (), ())

private lemma ceF_props :
    IsSmoothStronglyConvex 1 1 ceF ∧ IsMinOn ceF Set.univ 0 ∧ gradient ceF 0 = 0 := by
  refine ⟨isSmoothStronglyConvex_half_mul_norm_sub_sq zero_lt_one 0,
    fun y _ ↦ by simp, ?_⟩
  rw [gradient_half_mul_norm_sub_sq]; simp

private lemma projGradMapCanonical_ceF (x : EuclideanSpace ℝ (Fin 1)) :
    projGradMapCanonical Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 ceF x = x := by
  rw [projGradMapCanonical_eq_two_mul_smul Set.univ_nonempty isClosed_univ convex_univ one_ne_zero,
    projGradStep_def, euclidProj_eq_self _ _ _ (Set.mem_univ _), gradient_half_mul_norm_sub_sq]
  simp only [sub_zero, one_smul, mul_one, sub_sub_cancel, smul_smul]
  norm_num

private lemma ceContract_valid :
    IsDistanceContractionSubroutine (Measure.dirac ()) Set.univ 0 ceBias ceAdm
      (fun _ lam ↦ ceCost lam 0) ceContract :=
  isDistanceContractionSubroutine_of_pointwise_affine
    (fun lam _ _ ↦ by fin_cases lam <;> simp [ceCost])
    (fun _ _ ↦ measurable_const)
    (fun _ _ _ _ _ ↦ Set.mem_univ _)
    (fun _ R _ _ ↦ ⟨0, 0, le_rfl, by simp only [zero_mul, add_zero]; positivity,
      fun _ _ ↦ by simp [ceContract],
      fun _ _ ↦ by simp [ceContract]⟩)

private lemma cePGReduce_valid :
    IsPGReductionSubroutine (Measure.dirac ()) Set.univ Set.univ_nonempty isClosed_univ convex_univ
      1 1 ceF 0 ceBias ceAdm (fun _ lam ↦ ceCost lam 0) cePGReduce :=
  isPGReductionSubroutine_of_pointwise_affine Set.univ_nonempty isClosed_univ convex_univ
    ceF_props.1
    (fun lam _ _ ↦ by fin_cases lam <;> simp [ceCost])
    (fun _ _ ↦ measurable_const)
    (fun _ _ _ _ _ ↦ Set.mem_univ _)
    (fun lam R hR hadm ↦
      ⟨0, 0, le_rfl, by simp only [zero_mul, add_zero]; positivity,
        fun _ _ ↦ by simp [cePGReduce, projGradMapCanonical_ceF],
        fun y _ ↦ by
          have hzero : ∀ ω : Unit, cePGReduce lam y R ω = 0 := fun _ ↦
            ite_eq_right_iff.mpr fun ⟨h0, hn⟩ ↦ absurd (h0 ▸ hadm) hn
          simp [hzero, projGradMapCanonical_ceF]⟩)

private lemma stageRadius_one_zero : stageRadius 1 0 = 1 := by
  rw [stageRadius_def]; norm_num

private lemma stageRadius_one_one : stageRadius 1 1 = 1 / Real.sqrt 2 := by
  rw [stageRadius_def]; norm_num

private lemma stageRadius_one_two : stageRadius 1 2 = 1 / 2 := by
  rw [stageRadius_def, Real.sqrt_sq zero_le_two]

private lemma three_fifths_le_stageRadius_one_one : (3 / 5 : ℝ) ≤ stageRadius 1 1 := by
  rw [stageRadius_one_one, le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
  have hsq : ((3 / 5 : ℝ) * Real.sqrt 2) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

private lemma pgAdm_zero :
    pgAdmissibleOracles (Finset.univ : Finset (Fin 2)) ceBias ceAdm 1 0 = Finset.univ := by
  ext lam
  simp only [mem_pgAdmissibleOracles, Finset.mem_univ, true_and, iff_true, ceAdm,
    stageRadius_one_zero]
  fin_cases lam
  · simp only [ceBias]; norm_num
  · simp only [ceBias]; norm_num

private lemma pgAdm_one :
    pgAdmissibleOracles (Finset.univ : Finset (Fin 2)) ceBias ceAdm 1 1 = Finset.univ := by
  ext lam
  simp only [mem_pgAdmissibleOracles, Finset.mem_univ, true_and, iff_true, ceAdm]
  fin_cases lam
  · simpa [ceBias] using three_fifths_le_stageRadius_one_one
  · simpa [ceBias] using (stageRadius_pos zero_lt_one 1).le

private lemma pgAdm_two :
    pgAdmissibleOracles (Finset.univ : Finset (Fin 2)) ceBias ceAdm 1 2 = {1} := by
  ext lam
  simp only [mem_pgAdmissibleOracles, Finset.mem_univ, true_and, Finset.mem_singleton, ceAdm,
    stageRadius_one_two]
  fin_cases lam
  · simp only [ceBias]; norm_num
  · simp only [ceBias]; norm_num

private lemma ce_prop3_regime :
    Nat.ceil (Real.logb 2 ((1 : ℝ) ^ 2 / (1 / 8))) = 3 ∧
      Nat.ceil (Real.logb 4 (((3 + 2 : ℕ) : ℝ) / (5 / 16))) ≤ 2 := by
  have hlog2 : Real.logb 2 ((1 : ℝ) ^ 2 / (1 / 8)) = (3 : ℕ) := by
    rw [show (1 : ℝ) ^ 2 / (1 / 8) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hlog4 : Real.logb 4 (((3 + 2 : ℕ) : ℝ) / (5 / 16)) = (2 : ℕ) := by
    rw [show ((3 + 2 : ℕ) : ℝ) / (5 / 16) = (4 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hlog2, hlog4, Nat.ceil_natCast, Nat.ceil_natCast]
  exact ⟨rfl, le_rfl⟩

private lemma ceBench_vals :
    pgBenchStageCost (Finset.univ : Finset (Fin 2)) ceBias ceAdm ceCost 1 0 = 1 ∧
      pgBenchStageCost (Finset.univ : Finset (Fin 2)) ceBias ceAdm ceCost 1 1 = 1 ∧
      pgBenchStageCost (Finset.univ : Finset (Fin 2)) ceBias ceAdm ceCost 1 2 = 100 ∧
      pgBenchTotalCost (Finset.univ : Finset (Fin 2)) ceBias ceAdm ceCost 1 3 = 102 ∧
      badOracleIdentCost (Finset.univ : Finset (Fin 2)) ceBias ceAdm ceCost ceCost 1 3 = 1 := by
  have h0 : pgBenchStageCost (Finset.univ : Finset (Fin 2)) ceBias ceAdm ceCost 1 0 = 1 := by
    rw [pgBenchStageCost_eq_inf' (by rw [pgAdm_zero]; exact Finset.univ_nonempty)]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun lam _ ↦ by fin_cases lam <;> simp [ceCost])
    exact (Finset.inf'_le _ (by rw [pgAdm_zero]; exact Finset.mem_univ 0)).trans_eq
      (by simp [ceCost])
  have h1 : pgBenchStageCost (Finset.univ : Finset (Fin 2)) ceBias ceAdm ceCost 1 1 = 1 := by
    rw [pgBenchStageCost_eq_inf' (by rw [pgAdm_one]; exact Finset.univ_nonempty)]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun lam _ ↦ by fin_cases lam <;> simp [ceCost])
    exact (Finset.inf'_le _ (by rw [pgAdm_one]; exact Finset.mem_univ 0)).trans_eq
      (by simp [ceCost])
  have h2 : pgBenchStageCost (Finset.univ : Finset (Fin 2)) ceBias ceAdm ceCost 1 2 = 100 := by
    rw [pgBenchStageCost_eq_inf' (by rw [pgAdm_two]; exact Finset.singleton_nonempty 1)]
    simp [pgAdm_two, ceCost]
  have htot : pgBenchTotalCost (Finset.univ : Finset (Fin 2)) ceBias ceAdm ceCost 1 3 = 102 := by
    rw [pgBenchTotalCost_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      h0, h1, h2]
    norm_num
  have hnot0 : (0 : Fin 2) ∉ pgAdmissibleOracles (Finset.univ : Finset (Fin 2)) ceBias ceAdm 1 2 :=
    by rw [pgAdm_two]; decide
  have hk0 : firstPGInadmStage (Finset.univ : Finset (Fin 2)) ceBias ceAdm 1 3 0 < 3 :=
    lt_of_le_of_lt (firstPGInadmStage_le_of_not_mem (by decide : 2 < 3) hnot0) (by decide)
  have hk1 : firstPGInadmStage (Finset.univ : Finset (Fin 2)) ceBias ceAdm 1 3 1 = 3 := by
    refine firstPGInadmStage_eq_of_forall_mem fun k hk ↦ ?_
    interval_cases k
    · rw [pgAdm_zero]; exact Finset.mem_univ 1
    · rw [pgAdm_one]; exact Finset.mem_univ 1
    · rw [pgAdm_two]; exact Finset.mem_singleton_self 1
  have hfilt : (Finset.univ : Finset (Fin 2)).filter
      (fun lam ↦ firstPGInadmStage (Finset.univ : Finset (Fin 2)) ceBias ceAdm 1 3 lam < 3) =
      {0} := by
    ext lam
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases lam
    · exact ⟨fun _ ↦ rfl, fun _ ↦ hk0⟩
    · simp [hk1]
  have hs0_le : badOracleSingleIdentCost (Finset.univ : Finset (Fin 2)) ceBias ceAdm ceCost ceCost
      1 3 (pgBenchStageCost (Finset.univ : Finset (Fin 2)) ceBias ceAdm ceCost 1) 0 ≤ 1 := by
    rw [badOracleSingleIdentCost_def]
    dsimp only
    split_ifs with hne
    · exact Finset.sup'_le hne _ fun _ _ ↦ by simp [ceCost]
    · norm_num
  have hs0_ge : 1 ≤ badOracleSingleIdentCost (Finset.univ : Finset (Fin 2)) ceBias ceAdm ceCost
      ceCost 1 3 (pgBenchStageCost (Finset.univ : Finset (Fin 2)) ceBias ceAdm ceCost 1) 0 := by
    have hge := pgCost_le_badOracleSingleIdentCost (stageCost := ceCost) (pgCost := ceCost)
      (bench := pgBenchStageCost (Finset.univ : Finset (Fin 2)) ceBias ceAdm ceCost 1)
      (by decide : 2 < 3) hnot0 (by rw [h2]; simp [ceCost])
    simpa [ceCost] using hge
  have hbad : badOracleIdentCost (Finset.univ : Finset (Fin 2)) ceBias ceAdm ceCost ceCost 1 3 =
      1 := by
    rw [badOracleIdentCost_def, badOracleIdentCostWith_def, hfilt, Finset.sum_singleton]
    exact le_antisymm hs0_le hs0_ge
  exact ⟨h0, h1, h2, htot, hbad⟩

private lemma selectBlockOracle_univ_zero :
    selectBlockOracle (Finset.univ : Finset (Fin 2)) ceCost 0 Finset.univ_nonempty = 0 := by
  have hle := selectBlockOracle_le (Finset.univ : Finset (Fin 2)) ceCost 0 Finset.univ_nonempty
    (Finset.mem_univ 0)
  generalize selectBlockOracle (Finset.univ : Finset (Fin 2)) ceCost 0 Finset.univ_nonempty = lam
    at hle
  fin_cases lam
  · rfl
  · simp [ceCost] at hle

private lemma selectBlockOracle_singleton_one (s : ℕ) :
    selectBlockOracle ({1} : Finset (Fin 2)) ceCost s (Finset.singleton_nonempty 1) = 1 :=
  Finset.mem_singleton.mp (selectBlockOracle_mem ({1} : Finset (Fin 2)) ceCost s _)

private lemma planBlock_univ_zero {B : ℝ} (hB : 3 ≤ B) :
    planBlockEndpoint (Finset.univ : Finset (Fin 2)) ceCost B 3 0 0 = 3 ∧
      planBlockStopReason (Finset.univ : Finset (Fin 2)) ceCost B 3 0 0 = .finalTarget := by
  cases hr : planBlockStopReason (Finset.univ : Finset (Fin 2)) ceCost B 3 0 0
  · exfalso
    have hlt := planBlockStopReason_budget_lt (Finset.univ : Finset (Fin 2)) ceCost B
      (by decide : 0 < 3) 0 hr
    have hle := planBlockEndpoint_le (Finset.univ : Finset (Fin 2)) ceCost B (by decide : 0 < 3) 0
    have hsum :
        ∑ k ∈ Finset.Ico 0 (planBlockEndpoint (Finset.univ : Finset (Fin 2)) ceCost B 3 0 0),
          ceCost 0 k ≤ 3 := by
      simp only [ceCost, ↓reduceIte, Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul,
        mul_one]
      exact_mod_cast hle
    linarith
  · exfalso
    obtain ⟨_, ν, _, hlt⟩ := planBlockStopReason_economicSwitch (Finset.univ : Finset (Fin 2))
      ceCost B (by decide : 0 < 3) 0 hr
    fin_cases ν <;> simp [ceCost] at hlt
  · exact ⟨planBlockStopReason_finalTarget (Finset.univ : Finset (Fin 2)) ceCost B
      (by decide : 0 < 3) 0 hr, rfl⟩

private lemma certifiedLevel_e0_zero_three :
    certifiedLevel Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 1 ceF 1 0 3 e0 = 0 := by
  by_contra hne
  have hpos : 0 < certifiedLevel Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 1 ceF 1
      0 3 e0 := Nat.pos_of_ne_zero hne
  have hsq := norm_sub_opt_sq_le_stageRadiusSq_of_lt_certifiedLevel Set.univ_nonempty isClosed_univ
    convex_univ ceF_props.1 (Set.mem_univ 0) ceF_props.2.1 zero_lt_one hpos
  rw [sub_zero, norm_e0, one_pow, stageRadiusSq_def, one_pow] at hsq
  have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ certifiedLevel Set.univ Set.univ_nonempty isClosed_univ
      convex_univ 1 1 ceF 1 0 3 e0 := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
      _ ≤ _ := pow_le_pow_right₀ one_le_two hpos
  have hdiv : (1 : ℝ) / (2 : ℝ) ^ certifiedLevel Set.univ Set.univ_nonempty isClosed_univ
      convex_univ 1 1 ceF 1 0 3 e0 ≤ 1 / 2 :=
    one_div_le_one_div_of_le zero_lt_two h2pow
  linarith

private lemma certifiedLevel_zero_succ (s : ℕ) :
    certifiedLevel Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 1 ceF 1 s (s + 1) 0 =
      s + 1 :=
  (certifiedLevel_eq_right_iff Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 1 ceF 1
    (Nat.lt_succ_self s) 0).mpr (by
      rw [projGradMapCanonical_ceF, norm_zero, show s + 1 - 1 = s by omega]
      have := stageRadius_pos zero_lt_one s; positivity)

private lemma ce_budgetedRun_trace {B : ℝ} (hB_lo : 3 ≤ B) (hB_hi : B < 100) :
    let br0 : BlockRecord (Fin 2) := ⟨0, 3, 0, Finset.univ, 2, false, .finalTarget⟩
    let br1 : BlockRecord (Fin 2) := ⟨0, 1, 1, {1}, 1, true, .budget⟩
    let br2 : BlockRecord (Fin 2) := ⟨1, 2, 1, {1}, 1, true, .budget⟩
    let br3 : BlockRecord (Fin 2) := ⟨2, 3, 1, {1}, 1, true, .budget⟩
    let run := budgetedRun Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 1 ceF
      ceContract cePGReduce ceCost B 1 3 2 0 Finset.univ ceOmega
    run 0 (by decide) = ⟨0, 0, Finset.univ, []⟩ ∧
      run 1 (by decide) = ⟨0, 0, {1}, [br0]⟩ ∧
      run 2 (by decide) = ⟨1, 0, {1}, [br0, br1]⟩ ∧
      run 3 (by decide) = ⟨2, 0, {1}, [br0, br1, br2]⟩ ∧
      run 4 (by decide) = ⟨3, 0, {1}, [br0, br1, br2, br3]⟩ ∧
      run 5 (by decide) = ⟨3, 0, {1}, [br0, br1, br2, br3]⟩ ∧
      ceOmega ∈ noFalseEliminationEvent Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 1
        ceF ceContract cePGReduce ceCost B 1 3 2 ceBias ceAdm ceAdm 0 Finset.univ 5 := by
  intro br0 br1 br2 br3 run
  have hst0 : run 0 (by decide) = ⟨0, 0, Finset.univ, []⟩ := by
    dsimp only [run]; rw [budgetedRun_zero]
  have hbr0_block : ∀ r : Fin 2, blockRun ceContract cePGReduce 1 0 3 0 0 (ceOmega 0 r) = e0 := by
    intro r
    rw [blockRun_def]
    simp only [show 3 - 1 = 2 by decide, cePGReduce, stageRadius_one_two, ceBias, ↓reduceIte,
      true_and]
    rw [ite_eq_left_iff]; intro h; exfalso; norm_num at h
  have hout0 : seqBlockOutcome Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 1 ceF
      ceContract cePGReduce 1 0 3 0 0 2 (ceOmega 0) = ⟨0, 0, 2, false⟩ := by
    rw [seqBlockOutcome_two]
    simp [hbr0_block, certifiedLevel_e0_zero_three]
  have hplan0 := planBlock_univ_zero hB_lo
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have hst1 : run 1 (by decide) = ⟨0, 0, {1}, [br0]⟩ := by
    dsimp only [run]; rw [budgetedRun_succ]
    have hst0' := hst0; dsimp only [run] at hst0'
    rw [hst0', budgetedStep_of_active _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨by decide, Finset.univ_nonempty⟩]
    simp only [selectBlockOracle_univ_zero, hplan0.1, hplan0.2, hout0, Bool.false_eq_true,
      ↓reduceIte, herase0, List.nil_append, br0]
  have hstep1_succ : ∀ (s : ℕ) (hs : s < 3) (blks : List (BlockRecord (Fin 2)))
      (ωb : Fin 2 → BlockTrialSpace Unit Unit),
      budgetedStep Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 1 ceF ceContract
        cePGReduce ceCost B 1 3 2 ⟨s, 0, {1}, blks⟩ ωb =
        ⟨s + 1, 0, {1}, blks ++ [⟨s, s + 1, 1, {1}, 1, true, .budget⟩]⟩ := by
    intro s hs blks ωb
    rw [budgetedStep_of_active _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hs, Finset.singleton_nonempty 1⟩]
    have hpl := planBlock_eq_succ_of_lt_stageCost ({1} : Finset (Fin 2)) ceCost 3 s
      (lam := (1 : Fin 2)) (by simpa [ceCost] using hB_hi)
    have hbr_s : ∀ r : Fin 2, blockRun ceContract cePGReduce 1 s (s + 1) 1 0 (ωb r) = 0 := by
      intro r; rw [blockRun_def]; simp [cePGReduce]
    have hout_s : seqBlockOutcome Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 1 ceF
        ceContract cePGReduce 1 s (s + 1) 1 0 2 ωb = ⟨s + 1, 0, 1, true⟩ := by
      rw [seqBlockOutcome_two]
      simp [hbr_s, certifiedLevel_zero_succ]
    simp only [selectBlockOracle_singleton_one, hpl.1, hpl.2, hout_s, ↓reduceIte]
  have hst2 : run 2 (by decide) = ⟨1, 0, {1}, [br0, br1]⟩ := by
    dsimp only [run]; rw [budgetedRun_succ]
    have hst1' := hst1; dsimp only [run] at hst1'
    rw [hst1', hstep1_succ 0 (by decide)]; rfl
  have hst3 : run 3 (by decide) = ⟨2, 0, {1}, [br0, br1, br2]⟩ := by
    dsimp only [run]; rw [budgetedRun_succ]
    have hst2' := hst2; dsimp only [run] at hst2'
    rw [hst2', hstep1_succ 1 (by decide)]; rfl
  have hst4 : run 4 (by decide) = ⟨3, 0, {1}, [br0, br1, br2, br3]⟩ := by
    dsimp only [run]; rw [budgetedRun_succ]
    have hst3' := hst3; dsimp only [run] at hst3'
    rw [hst3', hstep1_succ 2 (by decide)]; rfl
  have hst5 : run 5 (by decide) = ⟨3, 0, {1}, [br0, br1, br2, br3]⟩ := by
    dsimp only [run]; rw [budgetedRun_succ]
    have hst4' := hst4; dsimp only [run] at hst4'
    rw [hst4', budgetedStep_of_inactive _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simp)]
  have hgood : ceOmega ∈ noFalseEliminationEvent Set.univ Set.univ_nonempty isClosed_univ
      convex_univ 1 1 ceF ceContract cePGReduce ceCost B 1 3 2 ceBias ceAdm ceAdm 0 Finset.univ 5 :=
    (mem_noFalseEliminationEvent_iff ..).mpr fun b ↦ by
      fin_cases b
      · dsimp only
        rw [show budgetedRun Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 1 ceF
            ceContract cePGReduce ceCost B 1 3 2 0 Finset.univ ceOmega 0 (by decide) =
            ⟨0, 0, Finset.univ, []⟩ from hst0]
        intro _ hadm _
        simp only [selectBlockOracle_univ_zero, hplan0.1, isBlockAdmissible_iff,
          show 3 - 1 = 2 by decide, ceAdm, stageRadius_one_two, ceBias, ↓reduceIte] at hadm
        norm_num at hadm
      · dsimp only
        rw [show budgetedRun Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 1 ceF
            ceContract cePGReduce ceCost B 1 3 2 0 Finset.univ ceOmega 1 (by decide) =
            ⟨0, 0, {1}, [br0]⟩ from hst1]
        intro _ _ hfail
        have hpl := (planBlock_eq_succ_of_lt_stageCost ({1} : Finset (Fin 2)) ceCost 3 0
          (lam := (1 : Fin 2)) (by simpa [ceCost] using hB_hi)).1
        have h0 := (seqBlockFail_iff ..).mp hfail 0
        simp only [selectBlockOracle_singleton_one, hpl, blockRun_def, cePGReduce,
          Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, false_and, ↓reduceIte,
          certifiedLevel_zero_succ] at h0
        exact lt_irrefl 1 h0
      · dsimp only
        rw [show budgetedRun Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 1 ceF
            ceContract cePGReduce ceCost B 1 3 2 0 Finset.univ ceOmega 2 (by decide) =
            ⟨1, 0, {1}, [br0, br1]⟩ from hst2]
        intro _ _ hfail
        have hpl := (planBlock_eq_succ_of_lt_stageCost ({1} : Finset (Fin 2)) ceCost 3 1
          (lam := (1 : Fin 2)) (by simpa [ceCost] using hB_hi)).1
        have h0 := (seqBlockFail_iff ..).mp hfail 0
        simp only [selectBlockOracle_singleton_one, hpl, blockRun_def, cePGReduce,
          Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, false_and, ↓reduceIte,
          certifiedLevel_zero_succ] at h0
        exact lt_irrefl 2 h0
      · dsimp only
        rw [show budgetedRun Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 1 ceF
            ceContract cePGReduce ceCost B 1 3 2 0 Finset.univ ceOmega 3 (by decide) =
            ⟨2, 0, {1}, [br0, br1, br2]⟩ from hst3]
        intro _ _ hfail
        have hpl := (planBlock_eq_succ_of_lt_stageCost ({1} : Finset (Fin 2)) ceCost 3 2
          (lam := (1 : Fin 2)) (by simpa [ceCost] using hB_hi)).1
        have h0 := (seqBlockFail_iff ..).mp hfail 0
        simp only [selectBlockOracle_singleton_one, hpl, blockRun_def, cePGReduce,
          Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, false_and, ↓reduceIte,
          certifiedLevel_zero_succ] at h0
        exact lt_irrefl 3 h0
      · dsimp only
        rw [show budgetedRun Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 1 ceF
            ceContract cePGReduce ceCost B 1 3 2 0 Finset.univ ceOmega 4 (by decide) =
            ⟨3, 0, {1}, [br0, br1, br2, br3]⟩ from hst4]
        intro hact
        exact absurd hact.1 (lt_irrefl 3)
  exact ⟨hst0, hst1, hst2, hst3, hst4, hst5, hgood⟩

private lemma ce_blocks_accounting :
    let br0 : BlockRecord (Fin 2) := ⟨0, 3, 0, Finset.univ, 2, false, .finalTarget⟩
    let br1 : BlockRecord (Fin 2) := ⟨0, 1, 1, {1}, 1, true, .budget⟩
    let br2 : BlockRecord (Fin 2) := ⟨1, 2, 1, {1}, 1, true, .budget⟩
    let br3 : BlockRecord (Fin 2) := ⟨2, 3, 1, {1}, 1, true, .budget⟩
    let blks := [br0, br1, br2, br3]
    budgetedTotalCost ceCost ceCost 1 blks = 311 ∧
      numFailedBlocks blks = 1 ∧
      numEconSwitchSuccessBlocks blks = 0 := by
  intro br0 br1 br2 br3 blks
  refine ⟨?_, by rw [numFailedBlocks_def]; simp [blks, br0, br1, br2, br3],
    by rw [numEconSwitchSuccessBlocks_def]; simp [blks, br0, br1, br2, br3]⟩
  simp only [budgetedTotalCost_def, blockTotalCost_def, blockTrainingCost_def,
    blockContractionCost_def, blockPGCost_def, blks, br0, br1, br2, br3, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_one, Nat.cast_ofNat, one_mul,
    show 3 - 1 = 2 by decide, show 1 - 1 = 0 by decide, show 2 - 1 = 1 by decide,
    Finset.Ico_self, Finset.sum_empty, show Finset.Ico 0 2 = ({0, 1} : Finset ℕ) by decide,
    Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true, Finset.sum_singleton,
    ceCost, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
  norm_num

private noncomputable abbrev cePerQueryCost : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then (1 / 98 : ℝ) else 100 / 98

private lemma cePerQueryCost_pos (lam : Fin 2) : 0 < cePerQueryCost lam := by
  fin_cases lam <;> norm_num [cePerQueryCost]

private lemma ceCost_eq_sgeStageCost (lam : Fin 2) (k : ℕ) :
    ceCost lam k = sgeStageCost (cePerQueryCost lam) 1 1 0 0 (stageRadius 1 k) := by
  have hc_nn : 0 ≤ cePerQueryCost lam := (cePerQueryCost_pos lam).le
  rw [sgeStageCost_eq_twoPieceCost hc_nn one_ne_zero 1 1 0 0 k]
  change ceCost lam k = max (cePerQueryCost lam *
    max (98 * Real.sqrt (1 / 1)) (max (144 * Real.sqrt (0 / 1)) (102 * 0 / 1)))
    (cePerQueryCost lam * (3072 * 0 / (1 ^ 2 * 1 ^ 2)) * (2 : ℝ) ^ k)
  fin_cases lam <;> norm_num [ceCost, cePerQueryCost]

/-- Genuine-carrier counterexample showing that pool retention (`main_arXiv.tex:1730`), literal
Theorem 3 (`Eq. (5.33)`), and literal Corollary 2 (`Eq. (5.39)`) all strictly fail on
`noFalseEliminationEvent` in Proposition 2's regime when `B > 0`: on `X = Set.univ ⊆ ℝ¹` with
`f(x) = ‖x‖² / 2` (`μ = L = 1`, `xStar = 0`), two oracles with biases `(3 / 5, 0)`, two-piece SGE
stage costs `(1, 100)` realized by per-query prices `(1 / 98, 100 / 98)`, `R₀ = 1`, `ε = 1 / 8`
(`K = ⌈log₂(R₀² / ε)⌉ = 3`), `δ = 5 / 16 ∈ (0, 1)` (`Rrep = 2 ≥ ⌈log₄((K + ℓ) / δ)⌉ = 2`),
`ζ = 1`, `c_cert = 1`, and `B = 10` (`0 < B ≤ C_sw^PG = 102`, `C_bad^PG = 1`), all standing and
Proposition 2 assumptions hold, Algorithm 3 terminates at `level = 3` on `noFalseEliminationEvent`,
pool retention fails at stage `k = 1`, the Theorem 3 RHS equals `234 < 311`, and the Corollary 2
RHS equals `276.4 < 311`. -/
theorem budgeted_cost_and_u_shape_false_without_pool_retention :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x - 0‖ ^ 2
    let pool₀ : Finset (Fin 2) := Finset.univ
    let bias : Fin 2 → ℝ := fun lam ↦ if lam = 0 then (3 / 5 : ℝ) else 0
    let admC : ℝ → ℝ → Prop := fun R b ↦ b ≤ R
    let admPG : ℝ → ℝ → Prop := fun R b ↦ b ≤ R
    let A_c : Fin 2 → ℝ := fun lam ↦ if lam = 0 then (1 : ℝ) else 100
    let B_c : Fin 2 → ℝ := fun _ ↦ 0
    let stageCost : Fin 2 → ℕ → ℝ := fun lam _ ↦ if lam = 0 then (1 : ℝ) else 100
    let pgCost : Fin 2 → ℕ → ℝ := stageCost
    let contract : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ → Unit → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ _ _ ↦ 0
    let pgReduce : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ → Unit → EuclideanSpace ℝ (Fin 1) :=
      fun lam _ R _ ↦ if lam = 0 ∧ ¬ (bias 0 ≤ R) then EuclideanSpace.single 0 1 else 0
    let ω : Fin 5 → Fin 2 → BlockTrialSpace Unit Unit := fun _ _ ↦ (fun _ ↦ (), ())
    let st := budgetedRun X Set.univ_nonempty isClosed_univ convex_univ 1 1 f contract pgReduce
      stageCost 10 1 3 2 0 pool₀ ω 5 le_rfl
    let C_sw := pgBenchTotalCost pool₀ bias admPG stageCost 1 3
    let C_bad := badOracleIdentCost pool₀ bias admPG stageCost pgCost 1 3
    IsSmoothStronglyConvex 1 1 f ∧ IsMinOn f X 0 ∧ gradient f 0 = 0 ∧
      IsDistanceContractionSubroutine (Measure.dirac ()) X 0 bias admC
        (fun _ lam ↦ stageCost lam 0) contract ∧
      IsPGReductionSubroutine (Measure.dirac ()) X Set.univ_nonempty isClosed_univ convex_univ
        1 1 f 0 bias admPG (fun _ lam ↦ pgCost lam 0) pgReduce ∧
      (∀ R b, 0 < R → admPG R b → admC R b) ∧
      (∀ R₁ R₂ b, 0 < R₁ → R₁ ≤ R₂ → admC R₁ b → admC R₂ b) ∧
      (∀ k < 3, (pgAdmissibleOracles pool₀ bias admPG 1 k).Nonempty) ∧
      (1 : Fin 2) ∈ globalAdmissibleOracles pool₀ bias admPG 1 3 ∧
      (∀ lam ∈ pool₀, ∀ k < 3, stageCost lam k = twoPieceCost (A_c lam) (B_c lam) k) ∧
      (∃ c : Fin 2 → ℝ, (∀ lam, 0 < c lam) ∧
        ∀ lam k, stageCost lam k = sgeStageCost (c lam) 1 1 0 0 (stageRadius 1 k)) ∧
      (∀ lam ∈ pool₀, ∀ k < 3, 0 ≤ stageCost lam k) ∧
      (∀ lam ∈ pool₀, ∀ k < 3, 0 ≤ pgCost lam k) ∧
      (∀ lam ∈ pool₀, ∀ k < 3, pgCost lam k ≤ 1 * stageCost lam k) ∧
      (0 : ℝ) < 1 / 8 ∧ Nat.ceil (Real.logb 2 ((1 : ℝ) ^ 2 / (1 / 8))) = 3 ∧
      (0 : ℝ) < 5 / 16 ∧ (5 / 16 : ℝ) < 1 ∧
      Nat.ceil (Real.logb 4 (((3 + pool₀.card : ℕ) : ℝ) / (5 / 16))) ≤ 2 ∧
      (0 : ℝ) < 10 ∧ (10 : ℝ) ≤ C_sw ∧ C_bad = 1 ∧
      ω ∈ noFalseEliminationEvent X Set.univ_nonempty isClosed_univ convex_univ 1 1 f contract
        pgReduce stageCost 10 1 3 2 bias admC admPG 0 pool₀ 5 ∧
      st.level = 3 ∧
      (∃ br ∈ st.blocks, br.startLevel ≤ 1 ∧ 1 < br.endLevel ∧
        (0 : Fin 2) ∈ pgAdmissibleOracles pool₀ bias admPG 1 1 ∧ (0 : Fin 2) ∉ br.poolBefore) ∧
      ((2 : ℝ) * (1 * C_sw + C_bad + (numFailedBlocks st.blocks : ℝ) * min 10 C_sw) +
        (2 : ℝ) * 1 * (min (3 : ℝ) ((Nat.ceil (C_sw / 10) : ℝ) +
          (numEconSwitchSuccessBlocks st.blocks : ℝ) + 1) + (numFailedBlocks st.blocks : ℝ)) <
        budgetedTotalCost stageCost pgCost 1 st.blocks) ∧
      (budgetedBIndependentCost 2 1 1 C_sw C_bad pool₀.card +
        (2 : ℝ) * ((pool₀.card : ℝ) * 10 + 1 * C_sw / 10) <
        budgetedTotalCost stageCost pgCost 1 st.blocks) := by
  intro X f pool₀ bias admC admPG A_c B_c stageCost pgCost contract pgReduce ω st C_sw C_bad
  have hbench := ceBench_vals
  have hreg := ce_prop3_regime
  have htrace := ce_budgetedRun_trace (B := 10) (by norm_num) (by norm_num)
  have hacc := ce_blocks_accounting
  have hst : st = ⟨3, 0, {1},
      [⟨0, 3, 0, Finset.univ, 2, false, .finalTarget⟩,
       ⟨0, 1, 1, {1}, 1, true, .budget⟩,
       ⟨1, 2, 1, {1}, 1, true, .budget⟩,
       ⟨2, 3, 1, {1}, 1, true, .budget⟩]⟩ := htrace.2.2.2.2.2.1
  have hCsw : C_sw = 102 := hbench.2.2.2.1
  have hCbad : C_bad = 1 := hbench.2.2.2.2
  have hcard : pool₀.card = 2 := by decide
  have hchoose : (2 : ℕ).choose 2 = 1 := by decide
  refine ⟨ceF_props.1, ceF_props.2.1, ceF_props.2.2, ceContract_valid, cePGReduce_valid,
    fun _ _ _ h ↦ h, fun _ _ _ _ hle h ↦ h.trans hle, ?_, ?_, ?_,
    ⟨cePerQueryCost, cePerQueryCost_pos, ceCost_eq_sgeStageCost⟩, ?_, ?_, ?_,
    by norm_num, hreg.1, by norm_num, by norm_num, by rw [hcard]; exact hreg.2,
    by norm_num, by rw [hCsw]; norm_num, hCbad, htrace.2.2.2.2.2.2, by rw [hst], ?_, ?_, ?_⟩
  · intro k hk
    interval_cases k
    · change (pgAdmissibleOracles Finset.univ ceBias ceAdm 1 0).Nonempty
      rw [pgAdm_zero]; exact Finset.univ_nonempty
    · change (pgAdmissibleOracles Finset.univ ceBias ceAdm 1 1).Nonempty
      rw [pgAdm_one]; exact Finset.univ_nonempty
    · change (pgAdmissibleOracles Finset.univ ceBias ceAdm 1 2).Nonempty
      rw [pgAdm_two]; exact Finset.singleton_nonempty 1
  · rw [mem_globalAdmissibleOracles]
    refine ⟨Finset.mem_univ 1, fun k _ ↦ ?_⟩
    simp [admPG, bias, (stageRadius_pos zero_lt_one k).le]
  · intro lam _ k _
    change stageCost lam k = max (A_c lam) (B_c lam * (2 : ℝ) ^ k)
    fin_cases lam <;> simp [stageCost, A_c, B_c]
  · intro lam _ k _; fin_cases lam <;> simp [stageCost]
  · intro lam _ k _; fin_cases lam <;> simp [pgCost, stageCost]
  · intro lam _ k _; simp [pgCost]
  · refine ⟨⟨1, 2, 1, {1}, 1, true, .budget⟩, by rw [hst]; simp, le_rfl, by decide, ?_, by simp⟩
    change (0 : Fin 2) ∈ pgAdmissibleOracles Finset.univ ceBias ceAdm 1 1
    rw [pgAdm_one]; exact Finset.mem_univ 0
  · rw [hst, hCsw, hCbad, show budgetedTotalCost stageCost pgCost 1 _ = 311 from hacc.1,
      hacc.2.1, hacc.2.2, min_eq_left (by norm_num : (10 : ℝ) ≤ 102)]
    have hmin2 : min (3 : ℝ) ((Nat.ceil ((102 : ℝ) / 10) : ℝ) + ((0 : ℕ) : ℝ) + 1) ≤ 3 :=
      min_le_left _ _
    linarith
  · rw [hst, hCsw, hCbad, hcard, budgetedBIndependentCost_def, hchoose,
      show budgetedTotalCost stageCost pgCost 1 _ = 311 from hacc.1]
    norm_num

/-- Genuine-carrier counterexample showing that Corollary 2's optimal-budget bound
(Corollary 2) at `B^* = budgetedOptimalBudget 1 C_sw^PG ℓ = √51` (`0 < B^* ≤ 102`)
also strictly fails on `noFalseEliminationEvent` in Proposition 2's regime (`ε = 1 / 8`, `K = 3`,
`δ = 5 / 16 ∈ (0, 1)`, `Rrep = 2 ≥ ⌈log₄((K + ℓ) / δ)⌉ = 2`, `C_bad^PG = 1`) with SGE stage costs
realized by per-query prices `(1 / 98, 100 / 98)` without pool retention
(`216 + 4 √204 < 311`). -/
theorem budgeted_u_shape_optimal_false_without_pool_retention :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x - 0‖ ^ 2
    let pool₀ : Finset (Fin 2) := Finset.univ
    let bias : Fin 2 → ℝ := fun lam ↦ if lam = 0 then (3 / 5 : ℝ) else 0
    let admC : ℝ → ℝ → Prop := fun R b ↦ b ≤ R
    let admPG : ℝ → ℝ → Prop := fun R b ↦ b ≤ R
    let A_c : Fin 2 → ℝ := fun lam ↦ if lam = 0 then (1 : ℝ) else 100
    let B_c : Fin 2 → ℝ := fun _ ↦ 0
    let stageCost : Fin 2 → ℕ → ℝ := fun lam _ ↦ if lam = 0 then (1 : ℝ) else 100
    let pgCost : Fin 2 → ℕ → ℝ := stageCost
    let contract : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ → Unit → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ _ _ ↦ 0
    let pgReduce : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ → Unit → EuclideanSpace ℝ (Fin 1) :=
      fun lam _ R _ ↦ if lam = 0 ∧ ¬ (bias 0 ≤ R) then EuclideanSpace.single 0 1 else 0
    let ω : Fin 5 → Fin 2 → BlockTrialSpace Unit Unit := fun _ _ ↦ (fun _ ↦ (), ())
    let C_sw := pgBenchTotalCost pool₀ bias admPG stageCost 1 3
    let C_bad := badOracleIdentCost pool₀ bias admPG stageCost pgCost 1 3
    let Bstar := budgetedOptimalBudget 1 C_sw pool₀.card
    let st := budgetedRun X Set.univ_nonempty isClosed_univ convex_univ 1 1 f contract pgReduce
      stageCost Bstar 1 3 2 0 pool₀ ω 5 le_rfl
    IsSmoothStronglyConvex 1 1 f ∧ IsMinOn f X 0 ∧ gradient f 0 = 0 ∧
      IsDistanceContractionSubroutine (Measure.dirac ()) X 0 bias admC
        (fun _ lam ↦ stageCost lam 0) contract ∧
      IsPGReductionSubroutine (Measure.dirac ()) X Set.univ_nonempty isClosed_univ convex_univ
        1 1 f 0 bias admPG (fun _ lam ↦ pgCost lam 0) pgReduce ∧
      (∀ R b, 0 < R → admPG R b → admC R b) ∧
      (∀ R₁ R₂ b, 0 < R₁ → R₁ ≤ R₂ → admC R₁ b → admC R₂ b) ∧
      (∀ k < 3, (pgAdmissibleOracles pool₀ bias admPG 1 k).Nonempty) ∧
      (1 : Fin 2) ∈ globalAdmissibleOracles pool₀ bias admPG 1 3 ∧
      (∀ lam ∈ pool₀, ∀ k < 3, stageCost lam k = twoPieceCost (A_c lam) (B_c lam) k) ∧
      (∃ c : Fin 2 → ℝ, (∀ lam, 0 < c lam) ∧
        ∀ lam k, stageCost lam k = sgeStageCost (c lam) 1 1 0 0 (stageRadius 1 k)) ∧
      (∀ lam k, 0 ≤ stageCost lam k) ∧
      (∀ lam k, 0 ≤ pgCost lam k) ∧
      (∀ lam k, pgCost lam k ≤ 1 * stageCost lam k) ∧
      (0 : ℝ) < 1 / 8 ∧ Nat.ceil (Real.logb 2 ((1 : ℝ) ^ 2 / (1 / 8))) = 3 ∧
      (0 : ℝ) < 5 / 16 ∧ (5 / 16 : ℝ) < 1 ∧
      Nat.ceil (Real.logb 4 (((3 + pool₀.card : ℕ) : ℝ) / (5 / 16))) ≤ 2 ∧
      Bstar = Real.sqrt 51 ∧ 0 < Bstar ∧ Bstar ≤ C_sw ∧ C_bad = 1 ∧
      ω ∈ noFalseEliminationEvent X Set.univ_nonempty isClosed_univ convex_univ 1 1 f contract
        pgReduce stageCost Bstar 1 3 2 bias admC admPG 0 pool₀ 5 ∧
      st.level = 3 ∧
      budgetedBIndependentCost 2 1 1 C_sw C_bad pool₀.card +
        2 * (2 : ℝ) * Real.sqrt ((pool₀.card : ℝ) * 1 * C_sw) <
        budgetedTotalCost stageCost pgCost 1 st.blocks := by
  intro X f pool₀ bias admC admPG A_c B_c stageCost pgCost contract pgReduce ω C_sw C_bad Bstar st
  have hbench := ceBench_vals
  have hreg := ce_prop3_regime
  have hCsw : C_sw = 102 := hbench.2.2.2.1
  have hCbad : C_bad = 1 := hbench.2.2.2.2
  have hcard : pool₀.card = 2 := by decide
  have hchoose : (2 : ℕ).choose 2 = 1 := by decide
  have hBstar : Bstar = Real.sqrt 51 := by
    dsimp only [Bstar]; rw [budgetedOptimalBudget_def, hCsw, hcard]; norm_num
  have hB_lo : 3 ≤ Bstar := by
    rw [hBstar]; exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hB_hi : Bstar < 100 := by
    rw [hBstar, Real.sqrt_lt' (by norm_num)]; norm_num
  have htrace := ce_budgetedRun_trace hB_lo hB_hi
  have hacc := ce_blocks_accounting
  have hst : st = ⟨3, 0, {1},
      [⟨0, 3, 0, Finset.univ, 2, false, .finalTarget⟩,
       ⟨0, 1, 1, {1}, 1, true, .budget⟩,
       ⟨1, 2, 1, {1}, 1, true, .budget⟩,
       ⟨2, 3, 1, {1}, 1, true, .budget⟩]⟩ := htrace.2.2.2.2.2.1
  refine ⟨ceF_props.1, ceF_props.2.1, ceF_props.2.2, ceContract_valid, cePGReduce_valid,
    fun _ _ _ h ↦ h, fun _ _ _ _ hle h ↦ h.trans hle, ?_, ?_, ?_,
    ⟨cePerQueryCost, cePerQueryCost_pos, ceCost_eq_sgeStageCost⟩, ?_, ?_, ?_,
    by norm_num, hreg.1, by norm_num, by norm_num, by rw [hcard]; exact hreg.2,
    hBstar, by linarith, by rw [hCsw]; linarith, hCbad, htrace.2.2.2.2.2.2, by rw [hst], ?_⟩
  · intro k hk
    interval_cases k
    · change (pgAdmissibleOracles Finset.univ ceBias ceAdm 1 0).Nonempty
      rw [pgAdm_zero]; exact Finset.univ_nonempty
    · change (pgAdmissibleOracles Finset.univ ceBias ceAdm 1 1).Nonempty
      rw [pgAdm_one]; exact Finset.univ_nonempty
    · change (pgAdmissibleOracles Finset.univ ceBias ceAdm 1 2).Nonempty
      rw [pgAdm_two]; exact Finset.singleton_nonempty 1
  · rw [mem_globalAdmissibleOracles]
    refine ⟨Finset.mem_univ 1, fun k _ ↦ ?_⟩
    simp [admPG, bias, (stageRadius_pos zero_lt_one k).le]
  · intro lam _ k _
    change stageCost lam k = max (A_c lam) (B_c lam * (2 : ℝ) ^ k)
    fin_cases lam <;> simp [stageCost, A_c, B_c]
  · intro lam _; fin_cases lam <;> simp [stageCost]
  · intro lam _; fin_cases lam <;> simp [pgCost, stageCost]
  · intro lam _; simp [pgCost]
  · rw [hst, hCsw, hCbad, hcard, budgetedBIndependentCost_def, hchoose,
      show budgetedTotalCost stageCost pgCost 1 _ = 311 from hacc.1]
    have hsqrt : Real.sqrt ((2 : ℕ) * 1 * 102 : ℝ) < 15 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    norm_num at hsqrt ⊢
    linarith

end BudgetedCostCounterexample

end Papers.arxiv_2610_21139
