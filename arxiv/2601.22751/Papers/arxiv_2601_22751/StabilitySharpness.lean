module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnankan Landry Regis N'guessan, Bum Jun
   Kim, "Discovering Scaling Exponents with Physics-Informed Müntz-Szász Networks",
   arXiv:2601.22751 (v1), https://arxiv.org/abs/2601.22751. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2601_22751.Defs
public import Papers.arxiv_2601_22751.Stability
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fintype

/-!
# Sharpness Counterexamples for Müntz-Szász Exponent Discovery Stability

This module formalizes four genuine-carrier counterexamples accompanying Theorem 4.5 and
Appendix D of Gnankan Landry Regis N'guessan and Bum Jun Kim, *Discovering Scaling Exponents with
Physics-Informed Müntz-Szász Networks* (`arXiv:2601.22751v1`), under standard Lean axioms:
1. Deterministic worst-case bounded noise (`deterministic_noise_no_sqrtN_decay`) on a four-node
   well-spread grid with Rolle uniqueness up to permutation;
2. Three-exponent (`K* = 3`) equally spaced curvature scaling (`O(Δ^4)` upper bound and disproof
   of the uniform `Ω(c_min^2 * Δ^2)` lower bound in Appendix D);
3. Two-node `IsTwoIntervalWellSpread` joint `(μHat, cHat)` underdetermination even at zero noise
   (`twoNode_joint_zero_loss_nonunique`, `not_exists_joint_stability_two_interval_wellSpread`);
4. Two-exponent (`K* = 2`) full `(μ, c)` Hessian and Schur-complement `O(Δ^4)` scaling
   (`two_exponent_jointHessian_delta_fourth_upper_bound`,
   `two_exponent_schurComplement_delta_fourth_upper_bound`,
   `not_exists_two_exponent_schurComplement_delta_sq_lower_bound`), showing why Appendix D cannot
   drop $H_{\mu c}$ when minimizing jointly over $(\mu, c)$ rather than fixing $c = c^*$.

## Main declarations

* `eq_zero_of_sum_rpow_eq_zero_on_roots`, `msnAnsatz_existsUnique_perm_of_eq_on_roots`,
  `msnEmpiricalLoss_globalMin_existsUnique_perm`: Rolle power-sum uniqueness on `2 K*` nodes.
* `fourNodeWellSpreadGrid`, `isTwoIntervalWellSpread_fourNodeWellSpreadGrid`, `detNoiseShift`,
  `detNoiseExponents`, `detWorstCaseNoise`, `deterministic_noise_no_sqrtN_decay`,
  `not_exists_deterministic_noise_sqrtN_bound_on_Ioc`,
  `not_exists_deterministic_noise_sqrtN_bound`: worst-case bounded-noise counterexample.
* `threeExpEquispaced`, `threeCoeffOnes`, `secondDiffVec`,
  `three_exponent_logPowerGram_delta_fourth_upper_bound`,
  `three_exponent_hessian_delta_fourth_upper_bound`,
  `not_exists_three_exponent_delta_sq_lower_bound_of_wellSpread`,
  `not_exists_three_exponent_delta_sq_lower_bound`: $K^* = 3$ $O(\Delta^4)$ curvature bound.
* `twoNodeWellSpreadGrid`, `twoNodeJointExponents`, `twoNodeJointCoeffs`,
  `twoNode_joint_zero_loss_nonunique`, `not_exists_joint_stability_two_interval_wellSpread`:
  joint $(\hat{\mu}, \hat{c})$ non-identifiability inside every $r_0$-ball on 2-node
  well-spread grids at $\sigma = 0$.
* `gaussNewtonCrossBlock`, `gaussNewtonJointHessian`, `gaussNewtonSchurComplement`,
  `two_exponent_jointHessian_delta_fourth_upper_bound`,
  `two_exponent_schurComplement_delta_fourth_upper_bound`,
  `not_exists_two_exponent_schurComplement_delta_sq_lower_bound`: $K^* = 2$ $O(\Delta^4)$
  joint-Hessian and Schur-complement curvature bound.

## Source correspondence

* `msn_pinn_arxiv.tex`, Theorem 4.5 (lines 575–586), Remark 4.6
  (lines 589–592), and Appendix D (lines 880–931).

## Formalization Notes

See `README.md#formalization-notes` for details of the four source discrepancies witnessed by the
counterexamples below.
-/

public section

namespace Papers.arxiv_2601_22751

open Filter Topology
open scoped BigOperators

/-! ### 1. Generalized Rolle Uniqueness for Power Sums on Finite Positive Roots -/

section PowerSumRolle

private lemma msnAnsatz_eq_sum_fiberwise {K : ℕ} (μ c : Fin K → ℝ) {S : Finset ℝ}
    (hS : ∀ k : Fin K, μ k ∈ S) (x : ℝ) :
    msnAnsatz μ c x = ∑ γ ∈ S, (∑ k : Fin K with μ k = γ, c k) * x ^ γ := by
  rw [msnAnsatz_apply, ← Finset.sum_fiberwise_of_maps_to (g := μ) (fun k _ ↦ hS k)]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]

private lemma eq_zero_of_sum_rpow_eq_zero_on_roots_aux :
    ∀ (n : ℕ) (T : Finset ℝ) (a : ℝ → ℝ) (r : Fin n → ℝ),
      T.card = n → (∀ l, 0 < r l) → StrictMono r →
      (∀ l, ∑ γ ∈ T, a γ * (r l) ^ γ = 0) → ∀ γ ∈ T, a γ = 0 := by
  intro n; induction n with
  | zero =>
    intro T _ _ hcard _ _ _ γ hγ
    exact False.elim (Finset.notMem_empty γ (Finset.card_eq_zero.mp hcard ▸ hγ))
  | succ n ih =>
    intro T a r hcard hrPos hrMono hzero γ hγ
    obtain ⟨γ₀, hγ₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    let g : ℝ → ℝ := fun x ↦ a γ₀ + ∑ β ∈ T.erase γ₀, a β * x ^ (β - γ₀)
    let g' : ℝ → ℝ := fun x ↦ ∑ β ∈ T.erase γ₀, a β * (β - γ₀) * x ^ (β - γ₀ - 1)
    have hgx_eq : ∀ {x : ℝ}, 0 < x →
        g x = (∑ β ∈ T, a β * x ^ β) * x ^ (-γ₀) := fun {x} hx ↦ by
      dsimp only [g]
      rw [← Finset.add_sum_erase T (fun β ↦ a β * x ^ β) hγ₀, add_mul, Finset.sum_mul]
      congr 1
      · rw [mul_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, mul_one]
      · exact Finset.sum_congr rfl fun β _ ↦ by
          rw [mul_assoc, ← Real.rpow_add hx, ← sub_eq_add_neg]
    have hg_root : ∀ l : Fin (n + 1), g (r l) = 0 := fun l ↦ by
      rw [hgx_eq (hrPos l), hzero l, zero_mul]
    have hg_deriv : ∀ {x : ℝ}, 0 < x → HasDerivAt g (g' x) x := fun {x} hx ↦ by
      have hsum : HasDerivAt (fun t : ℝ ↦ ∑ β ∈ T.erase γ₀, a β * t ^ (β - γ₀)) (g' x) x :=
        HasDerivAt.fun_sum fun β _ ↦ by
          simpa [mul_assoc] using (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (a β)
      simpa [g] using hsum.const_add (a γ₀)
    have hrolle : ∀ k : Fin n, ∃ s ∈ Set.Ioo (r k.castSucc) (r k.succ), g' s = 0 := fun k ↦
      exists_hasDerivAt_eq_zero (hrMono (Fin.castSucc_lt_succ : k.castSucc < k.succ))
        (fun x hx ↦
          (hg_deriv (lt_of_lt_of_le (hrPos k.castSucc) hx.1)).continuousAt.continuousWithinAt)
        (by rw [hg_root k.castSucc, hg_root k.succ])
        (fun x hx ↦ hg_deriv (lt_trans (hrPos k.castSucc) hx.1))
    choose s hs_mem hs_zero using hrolle
    have hsPos : ∀ k : Fin n, 0 < s k := fun k ↦ lt_trans (hrPos k.castSucc) (hs_mem k).1
    have hsMono : StrictMono s := fun k₁ k₂ hlt ↦
      ((hs_mem k₁).2.trans_le (hrMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt))).trans
        (hs_mem k₂).1
    have hs_pow : ∀ k : Fin n,
        ∑ β ∈ T.erase γ₀, (a β * (β - γ₀)) * (s k) ^ β = 0 := fun k ↦ by
      have hmul := congrArg (· * (s k) ^ (γ₀ + 1)) (hs_zero k)
      rw [zero_mul, Finset.sum_mul] at hmul; rw [← hmul]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [mul_assoc (a β * (β - γ₀)), ← Real.rpow_add (hsPos k),
        show β - γ₀ - 1 + (γ₀ + 1) = β by ring, mul_assoc]
    have h_erase_zero : ∀ β ∈ T.erase γ₀, a β = 0 := fun β hβ ↦
      (mul_eq_zero.mp (ih (T.erase γ₀) (fun δ ↦ a δ * (δ - γ₀)) s
        (by rw [Finset.card_erase_of_mem hγ₀, hcard]; rfl)
        hsPos hsMono hs_pow β hβ)).resolve_right
        (sub_ne_zero.mpr (Finset.ne_of_mem_erase hβ))
    rcases eq_or_ne γ γ₀ with rfl | hne_γ
    · have h0 := hzero ⟨0, Nat.succ_pos n⟩
      rw [← Finset.add_sum_erase T (fun β ↦ a β * (r ⟨0, Nat.succ_pos n⟩) ^ β) hγ₀,
        Finset.sum_eq_zero fun β hβ ↦ by rw [h_erase_zero β hβ, zero_mul], add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right
        (Real.rpow_pos_of_pos (hrPos ⟨0, Nat.succ_pos n⟩) _).ne'
    · exact h_erase_zero γ (Finset.mem_erase.mpr ⟨hne_γ, hγ⟩)

/-- If a finite real power-law sum with at most `n` distinct exponents vanishes at `n` strictly
increasing positive roots, then all of its coefficients vanish. -/
theorem eq_zero_of_sum_rpow_eq_zero_on_roots {n : ℕ} {T : Finset ℝ} {a : ℝ → ℝ}
    {r : Fin n → ℝ} (hcard : T.card ≤ n) (hrPos : ∀ l, 0 < r l) (hrMono : StrictMono r)
    (hzero : ∀ l, ∑ γ ∈ T, a γ * (r l) ^ γ = 0) :
    ∀ γ ∈ T, a γ = 0 :=
  eq_zero_of_sum_rpow_eq_zero_on_roots_aux T.card T a (fun l ↦ r ⟨l.1, lt_of_lt_of_le l.2 hcard⟩)
    rfl (fun _ ↦ hrPos _) (fun _ _ hlt ↦ hrMono (Fin.lt_def.mpr hlt)) fun _ ↦ hzero _

/-- Any two `KStar`-term MSN ansatzes with injective true exponents `α` and nonzero coefficients
`cStar` that agree at `2 * KStar` strictly increasing positive nodes determine a unique
permutation `π ∈ Equiv.Perm (Fin KStar)` satisfying `μTilde ∘ π = α` and `cTilde ∘ π = cStar`. -/
theorem msnAnsatz_existsUnique_perm_of_eq_on_roots {KStar : ℕ}
    {α cStar μTilde cTilde : Fin KStar → ℝ} (hα : Function.Injective α)
    (hc : ∀ k, cStar k ≠ 0) {r : Fin (2 * KStar) → ℝ} (hrPos : ∀ l, 0 < r l)
    (hrMono : StrictMono r)
    (heq : ∀ l, msnAnsatz α cStar (r l) = msnAnsatz μTilde cTilde (r l)) :
    ∃! π : Equiv.Perm (Fin KStar), μTilde ∘ π = α ∧ cTilde ∘ π = cStar := by
  let S : Finset ℝ := Finset.univ.image α ∪ Finset.univ.image μTilde
  have hαS : ∀ k : Fin KStar, α k ∈ S := fun k ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem α (Finset.mem_univ k))
  have hμS : ∀ j : Fin KStar, μTilde j ∈ S := fun j ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem μTilde (Finset.mem_univ j))
  have hcard : S.card ≤ 2 * KStar := by
    calc S.card ≤ (Finset.univ.image α).card + (Finset.univ.image μTilde).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin KStar)).card + (Finset.univ : Finset (Fin KStar)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * KStar := by simp [two_mul]
  let a : ℝ → ℝ := fun γ ↦
    (∑ k : Fin KStar with α k = γ, cStar k) - ∑ j : Fin KStar with μTilde j = γ, cTilde j
  have hzero : ∀ l : Fin (2 * KStar), ∑ γ ∈ S, a γ * (r l) ^ γ = 0 := fun l ↦ by
    simp only [a, sub_mul, Finset.sum_sub_distrib, ← msnAnsatz_eq_sum_fiberwise α cStar hαS,
      ← msnAnsatz_eq_sum_fiberwise μTilde cTilde hμS, heq l, sub_self]
  have ha_zero := eq_zero_of_sum_rpow_eq_zero_on_roots hcard hrPos hrMono hzero
  have hfiber : ∀ k : Fin KStar, (∑ j : Fin KStar with μTilde j = α k, cTilde j) = cStar k :=
    fun k ↦ by
      have hfilter : Finset.filter (fun k' : Fin KStar ↦ α k' = α k) Finset.univ = {k} := by
        ext k'; simp [hα.eq_iff]
      simpa [hfilter] using (sub_eq_zero.mp (ha_zero (α k) (hαS k))).symm
  have hexists : ∀ k : Fin KStar, ∃ j : Fin KStar, μTilde j = α k := fun k ↦ by
    by_contra! hnone
    exact hc k <| hfiber k ▸
      Finset.sum_eq_zero fun j hj ↦ False.elim (hnone j (Finset.mem_filter.mp hj).2)
  choose idx hidx using hexists
  have hidx_inj : Function.Injective idx := fun k₁ k₂ h ↦ hα (by rw [← hidx k₁, ← hidx k₂, h])
  let π : Equiv.Perm (Fin KStar) :=
    Equiv.ofBijective idx ⟨hidx_inj, Finite.surjective_of_injective hidx_inj⟩
  have hμπ : μTilde ∘ π = α := funext hidx
  have hμ_inj : Function.Injective μTilde := fun j₁ j₂ hj ↦ π.symm.injective <| hα <| by
    rw [← congr_fun hμπ (π.symm j₁), ← congr_fun hμπ (π.symm j₂)]; simpa using hj
  have hcπ : cTilde ∘ π = cStar := funext fun k ↦ by
    have hfilter : Finset.filter (fun j : Fin KStar ↦ μTilde j = α k) Finset.univ = {π k} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ← hidx k]
      exact hμ_inj.eq_iff
    simpa [hfilter] using hfiber k
  refine ⟨π, ⟨hμπ, hcπ⟩, fun π' ⟨hμπ', _⟩ ↦ Equiv.ext fun k ↦ hμ_inj ?_⟩
  change (μTilde ∘ π') k = (μTilde ∘ π) k; rw [hμπ', hμπ]

/-- On any nonempty sampling grid containing `2 * KStar` strictly increasing positive nodes, exact
data `y i = msnAnsatz α cStar (x i)` with injective `α` and nonzero `cStar` makes `(α, cStar)` a
zero-loss global minimizer, and every global minimizer `(μHat, cHat)` of `msnEmpiricalLoss x y`
agrees with `(α, cStar)` up to a unique permutation of `Fin KStar`. -/
theorem msnEmpiricalLoss_globalMin_existsUnique_perm {N KStar : ℕ} (hN : 0 < N)
    {x : Fin N → ℝ} {α cStar : Fin KStar → ℝ} (hα : Function.Injective α)
    (hc : ∀ k, cStar k ≠ 0) {r : Fin (2 * KStar) → ℝ} (hrPos : ∀ l, 0 < r l)
    (hrMono : StrictMono r) (hrRange : ∀ l, ∃ i : Fin N, x i = r l) :
    let y : Fin N → ℝ := fun i ↦ msnAnsatz α cStar (x i)
    msnEmpiricalLoss x y α cStar = 0 ∧
      ∀ {μHat cHat : Fin KStar → ℝ},
        (∀ μ c : Fin KStar → ℝ, msnEmpiricalLoss x y μHat cHat ≤ msnEmpiricalLoss x y μ c) →
        msnEmpiricalLoss x y μHat cHat = 0 ∧
          ∃! π : Equiv.Perm (Fin KStar), μHat ∘ π = α ∧ cHat ∘ π = cStar := by
  intro y
  have hloss_zero : msnEmpiricalLoss x y α cStar = 0 := by simp [msnEmpiricalLoss_eq_sum, y]
  refine ⟨hloss_zero, fun {μHat cHat} hmin ↦ ?_⟩
  have hzero_hat : msnEmpiricalLoss x y μHat cHat = 0 :=
    le_antisymm (hloss_zero ▸ hmin α cStar) (msnEmpiricalLoss_nonneg x y μHat cHat)
  have hsum_zero : ∑ i : Fin N, (y i - msnAnsatz μHat cHat (x i)) ^ 2 = 0 :=
    ((div_eq_zero_iff.mp (msnEmpiricalLoss_eq_sum x y μHat cHat ▸ hzero_hat)).resolve_right
      (by simp [hN.ne']))
  have heq_roots : ∀ l : Fin (2 * KStar),
      msnAnsatz α cStar (r l) = msnAnsatz μHat cHat (r l) := fun l ↦ by
    obtain ⟨i, hi⟩ := hrRange l
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      hsum_zero i (Finset.mem_univ i)
    simpa [y, hi] using sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact ⟨hzero_hat, msnAnsatz_existsUnique_perm_of_eq_on_roots hα hc hrPos hrMono heq_roots⟩

end PowerSumRolle

/-! ### 2. Deterministic Worst-Case Bounded Noise Counterexample to $1 / \sqrt{N}$ Decay -/

section DeterministicNoiseCounterexample

/-- Four-node cycling grid on $[1/4, 3/8] \cup [5/8, 3/4] \subset (0, 1)$, placing points at
$1/4, 3/8, 5/8, 3/4$ modulo $4$. -/
@[nolint defsWithUnderscore]
noncomputable def fourNodeWellSpreadGrid (N : ℕ) (i : Fin N) : ℝ :=
  if i.1 % 4 = 0 then 1 / 4 else if i.1 % 4 = 1 then 3 / 8
  else if i.1 % 4 = 2 then 5 / 8 else 3 / 4

/-- Definitional expansion of `fourNodeWellSpreadGrid`. -/
theorem fourNodeWellSpreadGrid_def (N : ℕ) :
    fourNodeWellSpreadGrid N = fun i : Fin N ↦
      if i.1 % 4 = 0 then 1 / 4 else if i.1 % 4 = 1 then 3 / 8
      else if i.1 % 4 = 2 then 5 / 8 else 3 / 4 := by rfl

@[simp]
theorem fourNodeWellSpreadGrid_apply (N : ℕ) (i : Fin N) :
    fourNodeWellSpreadGrid N i =
      if i.1 % 4 = 0 then 1 / 4 else if i.1 % 4 = 1 then 3 / 8
      else if i.1 % 4 = 2 then 5 / 8 else 3 / 4 := by rfl

/-- Every node of `fourNodeWellSpreadGrid N` lies in $[1/4, 3/4]$. -/
theorem fourNodeWellSpreadGrid_mem_Icc (N : ℕ) (i : Fin N) :
    fourNodeWellSpreadGrid N i ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  rw [fourNodeWellSpreadGrid_apply]; split_ifs <;> constructor <;> norm_num

private def modFourSubgrid {N : ℕ} (r : Fin 4) (j : Fin (N / 4)) : Fin N :=
  ⟨4 * j.1 + r.1, by have := j.2; have := r.2; omega⟩

private lemma modFourSubgrid_injective {N : ℕ} (r : Fin 4) :
    Function.Injective (modFourSubgrid (N := N) r) := fun _ _ h ↦
  Fin.ext (by have := congrArg Fin.val h; dsimp [modFourSubgrid] at this; omega)

private lemma modFourSubgrid_disjoint {N : ℕ} {r₁ r₂ : Fin 4} (hne : r₁ ≠ r₂) :
    Disjoint (Finset.univ.image (modFourSubgrid (N := N) r₁))
      (Finset.univ.image (modFourSubgrid (N := N) r₂)) := by
  rw [Finset.disjoint_left]; rintro _ hi₁ hi₂
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hi₁; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hi₂
  have hval := congrArg Fin.val hEq; dsimp [modFourSubgrid] at hval
  exact hne (Fin.ext (by have := r₁.2; have := r₂.2; omega))

/-- For every $N \ge 4$, `fourNodeWellSpreadGrid N` is two-interval well-spread on
$[1/4, 3/8] \cup [5/8, 3/4]$ with proportion $\rho = 1/4$. -/
theorem isTwoIntervalWellSpread_fourNodeWellSpreadGrid {N : ℕ} (hN : 4 ≤ N) :
    IsTwoIntervalWellSpread (1 / 4) (3 / 8) (5 / 8) (3 / 4) (1 / 4)
      (fourNodeWellSpreadGrid N) := by
  let S₁ : Finset (Fin N) :=
    Finset.univ.image (modFourSubgrid 0) ∪ Finset.univ.image (modFourSubgrid 1)
  let S₂ : Finset (Fin N) :=
    Finset.univ.image (modFourSubgrid 2) ∪ Finset.univ.image (modFourSubgrid 3)
  have hcast : (N : ℝ) ≤ 4 * ((2 * (N / 4) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : N ≤ 4 * (2 * (N / 4)))
  have hcard₁ : (1 / 4 : ℝ) * (N : ℝ) ≤ (S₁.card : ℝ) := by
    rw [Finset.card_union_of_disjoint (modFourSubgrid_disjoint (by decide)),
      Finset.card_image_of_injective _ (modFourSubgrid_injective 0),
      Finset.card_image_of_injective _ (modFourSubgrid_injective 1), Finset.card_fin, ← two_mul]
    linarith
  have hcard₂ : (1 / 4 : ℝ) * (N : ℝ) ≤ (S₂.card : ℝ) := by
    rw [Finset.card_union_of_disjoint (modFourSubgrid_disjoint (by decide)),
      Finset.card_image_of_injective _ (modFourSubgrid_injective 2),
      Finset.card_image_of_injective _ (modFourSubgrid_injective 3), Finset.card_fin, ← two_mul]
    linarith
  rw [isTwoIntervalWellSpread_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fourNodeWellSpreadGrid_mem_Icc N, ⟨S₁, fun i hi ↦ ?_, hcard₁⟩, ⟨S₂, fun i hi ↦ ?_, hcard₂⟩⟩
  · rcases Finset.mem_union.mp hi with h | h <;> obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    · simp [modFourSubgrid, fourNodeWellSpreadGrid_apply, Nat.mul_mod_right]; norm_num
    · simp [modFourSubgrid, fourNodeWellSpreadGrid_apply]; norm_num
  · rcases Finset.mem_union.mp hi with h | h <;> obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h <;>
      simp [modFourSubgrid, fourNodeWellSpreadGrid_apply] <;> norm_num

/-- Positive adversarial exponent shift $\delta(\sigma) = \min(\sigma / \log 4, 1 / 2)$. -/
@[nolint defsWithUnderscore]
noncomputable def detNoiseShift (σ : ℝ) : ℝ := min (σ / Real.log 4) (1 / 2)

/-- Definitional expansion of `detNoiseShift`. -/
theorem detNoiseShift_def (σ : ℝ) :
    detNoiseShift σ = min (σ / Real.log 4) (1 / 2) := by rfl

/-- Reference two-exponent vector `(1, 2)` with unit separation $\Delta = 1$. -/
@[nolint defsWithUnderscore]
def twoExpTarget : Fin 2 → ℝ := ![1, 2]

/-- Reference unit coefficient vector `(1, 1)` with $c_{\min} = 1$. -/
@[nolint defsWithUnderscore]
def twoCoeffTarget : Fin 2 → ℝ := ![1, 1]

/-- Adversarially shifted two-exponent vector `(1 + δ(σ), 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def detNoiseExponents (σ : ℝ) : Fin 2 → ℝ := ![1 + detNoiseShift σ, 2]

/-- Deterministic worst-case bounded perturbation
`msnAnsatz (detNoiseExponents σ) twoCoeffTarget - msnAnsatz twoExpTarget twoCoeffTarget`
along sampling nodes `x`. -/
@[nolint defsWithUnderscore]
noncomputable def detWorstCaseNoise (σ : ℝ) {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  msnAnsatz (detNoiseExponents σ) twoCoeffTarget (x i) -
    msnAnsatz twoExpTarget twoCoeffTarget (x i)

private lemma detNoiseShift_pos {σ : ℝ} (hσ : 0 < σ) : 0 < detNoiseShift σ :=
  lt_min (div_pos hσ (Real.log_pos (by norm_num))) (by norm_num)

private lemma abs_rpow_one_add_sub_le {t δ : ℝ} (ht₁ : 1 / 4 ≤ t) (ht₂ : t ≤ 1)
    (hδ : 0 ≤ δ) : |t ^ (1 + δ) - t| ≤ δ * Real.log 4 := by
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht₁
  have hpow_le : t ^ δ ≤ 1 := Real.rpow_le_one ht_pos.le ht₂ hδ
  have hrew : t ^ (1 + δ) - t = -(t * (1 - t ^ δ)) := by
    rw [Real.rpow_add ht_pos, Real.rpow_one]; ring
  have h1 : |t ^ (1 + δ) - t| = t * (1 - t ^ δ) := by
    rw [hrew, abs_neg, abs_of_nonneg (mul_nonneg ht_pos.le (sub_nonneg.mpr hpow_le))]
  have h2 : t * (1 - t ^ δ) ≤ 1 - (1 / 4 : ℝ) ^ δ :=
    (mul_le_mul_of_nonneg_right ht₂ (sub_nonneg.mpr hpow_le)).trans <|
      by rw [one_mul]; exact sub_le_sub_left (Real.rpow_le_rpow (by norm_num) ht₁ hδ) 1
  have h3 : 1 - (1 / 4 : ℝ) ^ δ ≤ δ * Real.log 4 := by
    rw [show (1 / 4 : ℝ) ^ δ = Real.exp (-(δ * Real.log 4)) by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 4), one_div, Real.log_inv]; ring_nf]
    linarith [Real.add_one_le_exp (-(δ * Real.log 4))]
  exact h1.trans_le (h2.trans h3)

/-- Deterministic worst-case bounded-noise counterexample to Theorem 4.5's $O(\sigma / (c_{\min}
\Delta^2 \sqrt{N}))$ decay rate: for every noise level $\sigma > 0$ and sample size $N \ge 4$,
`fourNodeWellSpreadGrid N` admits deterministic bounded noise $|\epsilon_i| \le \sigma$ such that
EVERY global minimizer $(\hat{\mu}, \hat{c})$ of `msnEmpiricalLoss` is unique up to permutation
and incurs constant exponent error `detNoiseShift σ > 0` independent of $N$. -/
theorem deterministic_noise_no_sqrtN_decay {σ : ℝ} (hσ : 0 < σ) {N : ℕ} (hN : 4 ≤ N) :
    let x : Fin N → ℝ := fourNodeWellSpreadGrid N
    let α : Fin 2 → ℝ := twoExpTarget
    let cStar : Fin 2 → ℝ := twoCoeffTarget
    let ε : Fin N → ℝ := detWorstCaseNoise σ x
    let y : Fin N → ℝ := fun i ↦ msnAnsatz α cStar (x i) + ε i
    IsTwoIntervalWellSpread (1 / 4) (3 / 8) (5 / 8) (3 / 4) (1 / 4) x ∧
      ExponentsInBox 1 2 α ∧ minExponentSeparation (le_refl 2) α = 1 ∧
      minAbsCoeff cStar = 1 ∧ (∀ i : Fin N, |ε i| ≤ σ) ∧
      ExponentsInBox 1 2 (detNoiseExponents σ) ∧
      msnEmpiricalLoss x y (detNoiseExponents σ) cStar = 0 ∧
      ∀ {μHat cHat : Fin 2 → ℝ},
        (∀ μ c : Fin 2 → ℝ, msnEmpiricalLoss x y μHat cHat ≤ msnEmpiricalLoss x y μ c) →
        msnEmpiricalLoss x y μHat cHat = 0 ∧
          (∃! π : Equiv.Perm (Fin 2),
            μHat ∘ π = detNoiseExponents σ ∧ cHat ∘ π = cStar) ∧
          permMaxExponentError μHat α = detNoiseShift σ := by
  intro x α cStar ε y
  have hxSpread := isTwoIntervalWellSpread_fourNodeWellSpreadGrid hN
  have hαBox : ExponentsInBox 1 2 α := by
    rw [exponentsInBox_iff]; intro k; fin_cases k <;> simp [α, twoExpTarget]
  have hΔ : minExponentSeparation (le_refl 2) α = 1 := by
    rw [minExponentSeparation_fin_two]; simp [α, twoExpTarget]; norm_num
  have hcMin : minAbsCoeff cStar = 1 := by
    refine le_antisymm (by simpa [cStar, twoCoeffTarget] using minAbsCoeff_le cStar 0) ?_
    rw [minAbsCoeff_def, Finset.le_inf'_iff]; intro k _
    fin_cases k <;> simp [cStar, twoCoeffTarget]
  have hδPos : 0 < detNoiseShift σ := detNoiseShift_pos hσ
  have hδHalf : detNoiseShift σ ≤ 1 / 2 := min_le_right _ _
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hεBound : ∀ i : Fin N, |ε i| ≤ σ := fun i ↦ by
    have hxi := fourNodeWellSpreadGrid_mem_Icc N i
    rw [show ε i = (x i) ^ (1 + detNoiseShift σ) - x i by
      simp [ε, detWorstCaseNoise, detNoiseExponents, twoExpTarget, twoCoeffTarget,
        msnAnsatz_apply, Fin.sum_univ_two]]
    exact (abs_rpow_one_add_sub_le hxi.1 (le_trans hxi.2 (by norm_num)) hδPos.le).trans <|
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hlog4.le).trans_eq
        (div_mul_cancel₀ σ hlog4.ne')
  have hshiftBox : ExponentsInBox 1 2 (detNoiseExponents σ) := by
    rw [exponentsInBox_iff]; intro k
    fin_cases k <;> simp [detNoiseExponents]; constructor <;> linarith
  have hy_eq : y = fun i ↦ msnAnsatz (detNoiseExponents σ) cStar (x i) := by
    ext i; simp only [y, ε, detWorstCaseNoise, α, cStar]; ring
  have hshift_inj : Function.Injective (detNoiseExponents σ) := fun j k hjk ↦ by
    fin_cases j <;> fin_cases k <;> simp [detNoiseExponents] at hjk ⊢ <;> linarith
  have hc_ne : ∀ k : Fin 2, cStar k ≠ 0 := fun k ↦ by fin_cases k <;> simp [cStar, twoCoeffTarget]
  let r : Fin (2 * 2) → ℝ := ![1 / 4, 3 / 8, 5 / 8, 3 / 4]
  have hrMono : StrictMono r := fun l₁ l₂ hlt ↦ by
    fin_cases l₁ <;> fin_cases l₂ <;> simp [r] at hlt ⊢ <;> norm_num
  have hrRange : ∀ l : Fin 4, ∃ i : Fin N, x i = r l := fun l ↦ by
    fin_cases l <;> [exact ⟨⟨0, by omega⟩, by simp [x, r]⟩; exact ⟨⟨1, by omega⟩, by simp [x, r]⟩;
      exact ⟨⟨2, by omega⟩, by simp [x, r]⟩; exact ⟨⟨3, by omega⟩, by simp [x, r]⟩]
  obtain ⟨hloss0, huniq_all⟩ := msnEmpiricalLoss_globalMin_existsUnique_perm (by omega)
    hshift_inj hc_ne (fun l ↦ by fin_cases l <;> simp [r]) hrMono hrRange
  rw [← hy_eq] at hloss0 huniq_all
  refine ⟨hxSpread, hαBox, hΔ, hcMin, hεBound, hshiftBox, hloss0, fun {μHat cHat} hmin ↦ ?_⟩
  obtain ⟨hhat_zero, huniq⟩ := huniq_all hmin
  refine ⟨hhat_zero, huniq, ?_⟩
  obtain ⟨π, hμπ, _⟩ := huniq.exists
  have hμ_inv : ∀ k : Fin 2, μHat k = detNoiseExponents σ (π.symm k) := fun k ↦ by
    simpa using congr_fun hμπ (π.symm k)
  have hperm_eq : permMaxExponentError μHat α = permMaxExponentError (detNoiseExponents σ) α := by
    simp only [permMaxExponentError_def]
    refine le_antisymm ?_ ?_ <;> (rw [Finset.le_inf'_iff]; intro τ _)
    · refine le_trans (Finset.inf'_le _ (Finset.mem_univ (τ * π.symm))) ?_
      rw [Finset.sup'_le_iff]; intro k _
      simpa only [hμ_inv k, Equiv.Perm.mul_apply] using
        Finset.le_sup' (fun j : Fin 2 ↦ |detNoiseExponents σ j - α (τ j)|)
          (Finset.mem_univ (π.symm k))
    · refine le_trans (Finset.inf'_le _ (Finset.mem_univ (τ * π))) ?_
      rw [Finset.sup'_le_iff]; intro k _
      have hπk : μHat (π k) = detNoiseExponents σ k := congr_fun hμπ k
      simpa only [hπk, Equiv.Perm.mul_apply] using
        Finset.le_sup' (fun j : Fin 2 ↦ |μHat j - α (τ j)|) (Finset.mem_univ (π k))
  rw [hperm_eq]
  refine le_antisymm (permMaxExponentError_le_of_forall fun k ↦ by
    fin_cases k <;> simp [detNoiseExponents, α, twoExpTarget, abs_of_pos hδPos, hδPos.le]) ?_
  rw [permMaxExponentError_def, Finset.le_inf'_iff]; intro τ _
  refine le_trans ?_ (Finset.le_sup' (fun k : Fin 2 ↦ |detNoiseExponents σ k - α (τ k)|)
    (Finset.mem_univ 0))
  have hfin2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := fun j ↦ by fin_cases j <;> simp
  rcases hfin2 (τ 0) with hj | hj <;> rw [hj]
  · simpa [detNoiseExponents, α, twoExpTarget] using le_abs_self (detNoiseShift σ)
  · simpa [detNoiseExponents, α, twoExpTarget] using
      (by linarith : detNoiseShift σ ≤ -(1 + detNoiseShift σ - 2)).trans (neg_le_abs _)

/-- Negation of the uniform $O(\sigma / (c_{\min} \Delta^2 \sqrt{N}))$ bound under purely
deterministic bounded noise $|\epsilon_i| \le \sigma$, even on arbitrarily small noise regimes
$\sigma \in (0, \sigma_0]$. -/
theorem not_exists_deterministic_noise_sqrtN_bound_on_Ioc {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    ¬ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {x : Fin N → ℝ},
        IsTwoIntervalWellSpread (1 / 4) (3 / 8) (5 / 8) (3 / 4) (1 / 4) x →
      ∀ {α cStar : Fin 2 → ℝ},
        ExponentsInBox 1 2 α → 0 < minExponentSeparation (le_refl 2) α →
        0 < minAbsCoeff cStar →
      ∀ {σ : ℝ}, σ ∈ Set.Ioc 0 σ₀ → ∀ {ε : Fin N → ℝ}, (∀ i, |ε i| ≤ σ) →
      ∀ {μHat cHat : Fin 2 → ℝ},
        (∀ μ c : Fin 2 → ℝ,
          msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i) μHat cHat ≤
            msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i) μ c) →
        permMaxExponentError μHat α ≤
          C * σ / (minAbsCoeff cStar * minExponentSeparation (le_refl 2) α ^ 2 *
            Real.sqrt N) := by
  rintro ⟨C, N₀, hbound⟩
  let σ : ℝ := min σ₀ 1
  have hσ_pos : 0 < σ := lt_min hσ₀ zero_lt_one
  have hδ_pos : 0 < detNoiseShift σ := detNoiseShift_pos hσ_pos
  let M : ℝ := max C 1 * σ / detNoiseShift σ
  let N : ℕ := max (max N₀ 4) (Nat.ceil (M ^ 2) + 1)
  have hN_gt : M ^ 2 < (N : ℝ) := by
    have h2 : (Nat.ceil (M ^ 2) : ℝ) + 1 ≤ N := by exact_mod_cast le_max_right (max N₀ 4) _
    linarith [Nat.le_ceil (M ^ 2)]
  have hM_nonneg : 0 ≤ M :=
    div_nonneg (mul_nonneg (le_trans zero_le_one (le_max_right C 1)) hσ_pos.le) hδ_pos.le
  have hsqrt_gt : M < Real.sqrt N := by
    have hsq : M ^ 2 < (Real.sqrt N) ^ 2 := by rwa [Real.sq_sqrt (Nat.cast_nonneg N)]
    nlinarith [Real.sqrt_nonneg N]
  obtain ⟨hxSpread, hαBox, hΔ, hcMin, hεBound, _, hloss0, hmin_prop⟩ :=
    deterministic_noise_no_sqrtN_decay hσ_pos (le_trans (le_max_right _ _) (le_max_left _ _))
  have hmin : ∀ μ c : Fin 2 → ℝ,
      msnEmpiricalLoss (fourNodeWellSpreadGrid N)
        (fun i ↦ msnAnsatz twoExpTarget twoCoeffTarget (fourNodeWellSpreadGrid N i) +
          detWorstCaseNoise σ (fourNodeWellSpreadGrid N) i)
        (detNoiseExponents σ) twoCoeffTarget ≤
      msnEmpiricalLoss (fourNodeWellSpreadGrid N)
        (fun i ↦ msnAnsatz twoExpTarget twoCoeffTarget (fourNodeWellSpreadGrid N i) +
          detWorstCaseNoise σ (fourNodeWellSpreadGrid N) i)
        μ c := fun μ c ↦ by rw [hloss0]; exact msnEmpiricalLoss_nonneg _ _ μ c
  obtain ⟨_, _, herr⟩ := hmin_prop hmin
  have hcontra := hbound (le_trans (le_max_left _ _) (le_max_left _ _)) hxSpread hαBox
    (by linarith) (by linarith) ⟨hσ_pos, min_le_left _ _⟩ hεBound hmin
  rw [herr, hcMin, hΔ, one_pow, mul_one, one_mul] at hcontra
  have hnum_pos : 0 < max C 1 * σ :=
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right C 1)) hσ_pos
  have hupper : C * σ / Real.sqrt N < detNoiseShift σ :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 1) hσ_pos.le)
      (lt_of_le_of_lt hM_nonneg hsqrt_gt).le).trans_lt <|
      (div_lt_div_of_pos_left hnum_pos (div_pos hnum_pos hδ_pos) hsqrt_gt).trans_eq <| by
        have hne : max C 1 * σ ≠ 0 := hnum_pos.ne'; field_simp
  linarith

/-- Unconditional negation of the uniform $O(\sigma / (c_{\min} \Delta^2 \sqrt{N}))$ bound under
purely deterministic bounded noise $|\epsilon_i| \le \sigma$. -/
theorem not_exists_deterministic_noise_sqrtN_bound :
    ¬ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {x : Fin N → ℝ},
        IsTwoIntervalWellSpread (1 / 4) (3 / 8) (5 / 8) (3 / 4) (1 / 4) x →
      ∀ {α cStar : Fin 2 → ℝ},
        ExponentsInBox 1 2 α → 0 < minExponentSeparation (le_refl 2) α →
        0 < minAbsCoeff cStar →
      ∀ {σ : ℝ}, 0 < σ → ∀ {ε : Fin N → ℝ}, (∀ i, |ε i| ≤ σ) →
      ∀ {μHat cHat : Fin 2 → ℝ},
        (∀ μ c : Fin 2 → ℝ,
          msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i) μHat cHat ≤
            msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i) μ c) →
        permMaxExponentError μHat α ≤
          C * σ / (minAbsCoeff cStar * minExponentSeparation (le_refl 2) α ^ 2 *
            Real.sqrt N) := by
  rintro ⟨C, N₀, hbound⟩
  exact not_exists_deterministic_noise_sqrtN_bound_on_Ioc zero_lt_one ⟨C, N₀,
    fun {N} hN {x} hx {α cStar} hαBox hΔ hcMin {σ} hσ {ε} hε {μHat cHat} hmin ↦
      hbound hN hx hαBox hΔ hcMin hσ.1 hε hmin⟩

end DeterministicNoiseCounterexample

/-! ### 3. Three-Exponent ($K^* = 3$) Curvature Scaling $O(\Delta^4)$ vs. $\Omega(\Delta^2)$ -/

section ThreeExponentCurvatureCounterexample

/-- Equally spaced three-exponent family $(\mu_0 - \Delta, \mu_0, \mu_0 + \Delta)$. -/
@[nolint defsWithUnderscore]
def threeExpEquispaced (μ₀ Δ : ℝ) : Fin 3 → ℝ := ![μ₀ - Δ, μ₀, μ₀ + Δ]

/-- Definitional expansion of `threeExpEquispaced`. -/
theorem threeExpEquispaced_def (μ₀ Δ : ℝ) :
    threeExpEquispaced μ₀ Δ = ![μ₀ - Δ, μ₀, μ₀ + Δ] := by rfl

/-- Unit three-term coefficient vector `(1, 1, 1)`. -/
@[nolint defsWithUnderscore]
def threeCoeffOnes : Fin 3 → ℝ := ![1, 1, 1]

/-- Second-difference test vector `(1, -2, 1)` annihilating constant and linear exponent
shifts. -/
@[nolint defsWithUnderscore]
def secondDiffVec : Fin 3 → ℝ := ![1, -2, 1]

/-- Squared Euclidean norm $\|v\|_2^2 = 6$ of `secondDiffVec`. -/
@[simp]
theorem sum_sq_secondDiffVec : ∑ k : Fin 3, secondDiffVec k ^ 2 = 6 := by
  simp [secondDiffVec, Fin.sum_univ_three]; norm_num

/-- Minimum coefficient magnitude $c_{\min} = 1$ of `threeCoeffOnes`. -/
@[simp]
theorem minAbsCoeff_threeCoeffOnes : minAbsCoeff threeCoeffOnes = 1 := by
  refine le_antisymm (by simpa [threeCoeffOnes] using minAbsCoeff_le threeCoeffOnes 0) ?_
  rw [minAbsCoeff_def, Finset.le_inf'_iff]; intro k _; fin_cases k <;> simp [threeCoeffOnes]

/-- Box membership of `threeExpEquispaced ((μMin + μMax) / 2) Δ` in $[\mu_{\min}, \mu_{\max}]$
for $0 \le \Delta \le (\mu_{\max} - \mu_{\min}) / 2$. -/
theorem exponentsInBox_threeExpEquispaced {μMin μMax Δ : ℝ} (hΔ₀ : 0 ≤ Δ)
    (hΔ₁ : Δ ≤ (μMax - μMin) / 2) :
    ExponentsInBox μMin μMax (threeExpEquispaced ((μMin + μMax) / 2) Δ) := by
  rw [exponentsInBox_iff]; intro k
  fin_cases k <;> simp [threeExpEquispaced] <;> constructor <;> linarith

/-- Exact minimum pairwise separation $\Delta$ of `threeExpEquispaced μ₀ Δ` for $\Delta \ge 0$. -/
theorem minExponentSeparation_threeExpEquispaced (μ₀ : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    minExponentSeparation (by decide) (threeExpEquispaced μ₀ Δ) = Δ := by
  have hle := minExponentSeparation_le (by decide) (threeExpEquispaced μ₀ Δ)
    (j := 0) (k := 1) (by decide)
  refine le_antisymm (by simpa [threeExpEquispaced, abs_of_nonneg hΔ] using hle) ?_
  rw [minExponentSeparation_def]; refine Finset.le_inf' _ _ ?_
  rintro ⟨j, k⟩ hp; dsimp only
  have hne : j ≠ k := (Finset.mem_offDiag.mp hp).2.2
  have h2 : Δ ≤ 2 * Δ := by linarith
  have h2nonneg : 0 ≤ 2 * Δ := by linarith
  fin_cases j <;> fin_cases k
  · exact absurd rfl hne
  · simpa [threeExpEquispaced, abs_neg] using le_abs_self Δ
  · simpa [threeExpEquispaced, show μ₀ - Δ - (μ₀ + Δ) = -(2 * Δ) by ring, abs_neg,
      abs_of_nonneg h2nonneg] using h2
  · simpa [threeExpEquispaced] using le_abs_self Δ
  · exact absurd rfl hne
  · simpa [threeExpEquispaced, abs_neg] using le_abs_self Δ
  · simpa [threeExpEquispaced, show μ₀ + Δ - (μ₀ - Δ) = 2 * Δ by ring,
      abs_of_nonneg h2nonneg] using h2
  · simpa [threeExpEquispaced] using le_abs_self Δ
  · exact absurd rfl hne

private lemma sum_secondDiffVec_mul_logPowerBasisVec (μ₀ Δ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∑ k : Fin 3, secondDiffVec k * logPowerBasisVec (threeExpEquispaced μ₀ Δ) t k =
      (t ^ μ₀ * Real.log t) * (t ^ (Δ / 2) - t ^ (-Δ / 2)) ^ 2 := by
  rw [Fin.sum_univ_three]
  simp only [secondDiffVec, logPowerBasisVec_apply, threeExpEquispaced, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hsq1 : (t ^ (Δ / 2)) ^ 2 = t ^ Δ := by rw [sq, ← Real.rpow_add ht, add_halves]
  have hsq2 : (t ^ (-Δ / 2)) ^ 2 = t ^ (-Δ) := by rw [sq, ← Real.rpow_add ht]; congr 1; ring
  have hcross : t ^ (Δ / 2) * t ^ (-Δ / 2) = 1 := by
    rw [← Real.rpow_add ht, show Δ / 2 + -Δ / 2 = 0 by ring, Real.rpow_zero]
  rw [show t ^ (μ₀ - Δ) = t ^ μ₀ * t ^ (-Δ) by rw [sub_eq_add_neg, Real.rpow_add ht],
    Real.rpow_add ht μ₀ Δ]
  calc 1 * (t ^ μ₀ * t ^ (-Δ) * Real.log t) + (-2) * (t ^ μ₀ * Real.log t) +
        1 * (t ^ μ₀ * t ^ Δ * Real.log t)
      = (t ^ μ₀ * Real.log t) * (t ^ Δ - 2 * 1 + t ^ (-Δ)) := by ring
    _ = (t ^ μ₀ * Real.log t) * ((t ^ (Δ / 2)) ^ 2 - 2 * (t ^ (Δ / 2) * t ^ (-Δ / 2)) +
          (t ^ (-Δ / 2)) ^ 2) := by rw [hsq1, hsq2, hcross]
    _ = (t ^ μ₀ * Real.log t) * (t ^ (Δ / 2) - t ^ (-Δ / 2)) ^ 2 := by ring

private lemma exp_sub_one_le_mul_exp (w : ℝ) : Real.exp w - 1 ≤ w * Real.exp w := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-w)) (Real.exp_pos w).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h; linarith

private lemma abs_secondDiff_logPower_le {μ₀ a t Δ : ℝ} (hμ₀ : 0 ≤ μ₀) (ha : 0 < a)
    (ht : t ∈ Set.Icc a 1) (hΔ₀ : 0 ≤ Δ) (hΔ₁ : Δ ≤ 1) :
    |∑ k : Fin 3, secondDiffVec k * logPowerBasisVec (threeExpEquispaced μ₀ Δ) t k| ≤
      ((-Real.log a) ^ 3 / a ^ 2) * Δ ^ 2 := by
  have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
  rw [sum_secondDiffVec_mul_logPowerBasisVec μ₀ Δ ht_pos, abs_mul,
    abs_of_nonneg (sq_nonneg (t ^ (Δ / 2) - t ^ (-Δ / 2)))]
  have hlog_nonpos : Real.log t ≤ 0 := Real.log_nonpos ht_pos.le ht.2
  have hlog_le : -Real.log t ≤ -Real.log a := neg_le_neg (Real.log_le_log ha ht.1)
  have hlog_a_nonneg : 0 ≤ -Real.log a :=
    neg_nonneg.mpr (Real.log_nonpos ha.le (le_trans ht.1 ht.2))
  have hpref : |t ^ μ₀ * Real.log t| ≤ -Real.log a := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_pos_of_pos ht_pos _).le, abs_of_nonpos hlog_nonpos]
    exact (mul_le_mul (Real.rpow_le_one ht_pos.le ht.2 hμ₀) hlog_le (neg_nonneg.mpr hlog_nonpos)
      zero_le_one).trans_eq (one_mul _)
  let u : ℝ := (Δ / 2) * (-Real.log t)
  have hu_nonneg : 0 ≤ u := mul_nonneg (by positivity) (neg_nonneg.mpr hlog_nonpos)
  have hu_le : u ≤ -Real.log a :=
    (mul_le_mul (by linarith) hlog_le (neg_nonneg.mpr hlog_nonpos) zero_le_one).trans_eq
      (one_mul _)
  have hdiff_eq : t ^ (-Δ / 2) - t ^ (Δ / 2) = Real.exp (-u) * (Real.exp (2 * u) - 1) := by
    rw [Real.rpow_def_of_pos ht_pos, Real.rpow_def_of_pos ht_pos, mul_sub, ← Real.exp_add,
      show Real.log t * (-Δ / 2) = -u + 2 * u by dsimp [u]; ring,
      show Real.log t * (Δ / 2) = -u by dsimp [u]; ring, mul_one]
  have hdiff_nonneg : 0 ≤ t ^ (-Δ / 2) - t ^ (Δ / 2) := by
    rw [hdiff_eq]
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.one_le_exp (by linarith)))
  have hdiff_le : t ^ (-Δ / 2) - t ^ (Δ / 2) ≤ (Δ * (-Real.log a)) * a⁻¹ := by
    have h2 : Real.exp (-u) * (Real.exp (2 * u) - 1) ≤ (2 * u) * Real.exp u :=
      (mul_le_mul_of_nonneg_left (exp_sub_one_le_mul_exp (2 * u)) (Real.exp_pos (-u)).le).trans_eq
        (by calc Real.exp (-u) * ((2 * u) * Real.exp (2 * u))
            = (2 * u) * (Real.exp (-u) * Real.exp (2 * u)) := by ring
          _ = (2 * u) * Real.exp (-u + 2 * u) := by rw [← Real.exp_add]
          _ = (2 * u) * Real.exp u := by ring_nf)
    have hexp_u : Real.exp u ≤ a⁻¹ :=
      (Real.exp_le_exp.mpr hu_le).trans_eq (by rw [Real.exp_neg, Real.exp_log ha])
    have h2u_le : 2 * u ≤ Δ * (-Real.log a) := by
      rw [show 2 * u = Δ * (-Real.log t) by dsimp [u]; ring]
      exact mul_le_mul_of_nonneg_left hlog_le hΔ₀
    exact (hdiff_eq ▸ h2).trans <|
      mul_le_mul h2u_le hexp_u (Real.exp_pos u).le (mul_nonneg hΔ₀ hlog_a_nonneg)
  have hsq_le : (t ^ (Δ / 2) - t ^ (-Δ / 2)) ^ 2 ≤ ((-Real.log a) ^ 2 / a ^ 2) * Δ ^ 2 := by
    rw [show (t ^ (Δ / 2) - t ^ (-Δ / 2)) ^ 2 = (t ^ (-Δ / 2) - t ^ (Δ / 2)) ^ 2 by ring]
    refine (pow_le_pow_left₀ hdiff_nonneg hdiff_le 2).trans_eq ?_
    rw [mul_pow, mul_pow, inv_pow]; ring
  exact (mul_le_mul hpref hsq_le (sq_nonneg _) hlog_a_nonneg).trans_eq (by ring)

/-- Explicit $O(\Delta^4)$ quadratic-form upper bound on `logPowerGramMatrix` for three equally
spaced exponents `threeExpEquispaced μ₀ Δ` ($\mu_0 \ge 0$, $0 \le \Delta \le 1$) along
`secondDiffVec` over ANY grid `x : Fin N → ℝ` supported in $[a, 1]$ ($0 < a \le 1$). -/
theorem three_exponent_logPowerGram_delta_fourth_upper_bound {μ₀ a Δ : ℝ} (hμ₀ : 0 ≤ μ₀)
    (ha : 0 < a) (hΔ₀ : 0 ≤ Δ) (hΔ₁ : Δ ≤ 1) {N : ℕ} {x : Fin N → ℝ}
    (hx : ∀ i : Fin N, x i ∈ Set.Icc a 1) :
    ∑ j : Fin 3, ∑ k : Fin 3,
        secondDiffVec j * logPowerGramMatrix x (threeExpEquispaced μ₀ Δ) j k * secondDiffVec k ≤
      ((-Real.log a) ^ 6 / a ^ 4) * Δ ^ 4 := by
  rw [logPowerGramMatrix_quadForm]
  have hsum : (∑ i : Fin N,
      (∑ k : Fin 3,
        secondDiffVec k * logPowerBasisVec (threeExpEquispaced μ₀ Δ) (x i) k) ^ 2) ≤
      (N : ℝ) * (((-Real.log a) ^ 6 / a ^ 4) * Δ ^ 4) := by
    have hle : (∑ i : Fin N,
        (∑ k : Fin 3,
          secondDiffVec k * logPowerBasisVec (threeExpEquispaced μ₀ Δ) (x i) k) ^ 2) ≤
        ∑ _ : Fin N, ((-Real.log a) ^ 6 / a ^ 4) * Δ ^ 4 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsq := pow_le_pow_left₀ (abs_nonneg _)
        (abs_secondDiff_logPower_le hμ₀ ha (hx i) hΔ₀ hΔ₁) 2
      rw [sq_abs] at hsq; exact hsq.trans_eq (by ring)
    exact hle.trans_eq (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero, div_zero]; positivity
  · exact (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr (by simpa [mul_comm] using hsum)

/-- Explicit $O(\Delta^4)$ quadratic-form upper bound on `gaussNewtonExponentHessian` for three
equally spaced exponents `threeExpEquispaced μ₀ Δ` with unit coefficients `threeCoeffOnes` along
`secondDiffVec` over ANY grid `x : Fin N → ℝ` supported in $[a, 1]$ ($0 < a \le 1$). -/
theorem three_exponent_hessian_delta_fourth_upper_bound {μ₀ a Δ : ℝ} (hμ₀ : 0 ≤ μ₀)
    (ha : 0 < a) (hΔ₀ : 0 ≤ Δ) (hΔ₁ : Δ ≤ 1) {N : ℕ} {x : Fin N → ℝ}
    (hx : ∀ i : Fin N, x i ∈ Set.Icc a 1) :
    ∑ j : Fin 3, ∑ k : Fin 3,
        secondDiffVec j *
          gaussNewtonExponentHessian x (threeExpEquispaced μ₀ Δ) threeCoeffOnes j k *
          secondDiffVec k ≤
      (2 * (-Real.log a) ^ 6 / a ^ 4) * Δ ^ 4 := by
  have hquad :
      ∑ j : Fin 3, ∑ k : Fin 3,
          secondDiffVec j *
            gaussNewtonExponentHessian x (threeExpEquispaced μ₀ Δ) threeCoeffOnes j k *
            secondDiffVec k =
        2 * ∑ j : Fin 3, ∑ k : Fin 3,
          secondDiffVec j * logPowerGramMatrix x (threeExpEquispaced μ₀ Δ) j k *
            secondDiffVec k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hj : threeCoeffOnes j = 1 := by fin_cases j <;> rfl
    have hk : threeCoeffOnes k = 1 := by fin_cases k <;> rfl
    rw [gaussNewtonExponentHessian_apply, hj, hk]; ring
  rw [hquad]
  exact (mul_le_mul_of_nonneg_left
    (three_exponent_logPowerGram_delta_fourth_upper_bound hμ₀ ha hΔ₀ hΔ₁ hx)
    zero_le_two).trans_eq (by ring)

/-- For ANY fixed two-interval well-spread sampling grid `x : Fin N → ℝ` (`N > 0`) and ANY
non-degenerate exponent box `0 < μMin < μMax`, no constant $C > 0$ can satisfy the uniform
$\Omega(c_{\min}^2 \Delta^2 \|v\|_2^2)$ quadratic lower bound for $K^* = 3$ on either
`logPowerGramMatrix` or `gaussNewtonExponentHessian`. -/
theorem not_exists_three_exponent_delta_sq_lower_bound_of_wellSpread
    {μMin μMax a₁ b₁ a₂ b₂ ρ : ℝ} (hμMin : 0 < μMin) (hμ : μMin < μMax) {N : ℕ}
    {x : Fin N → ℝ} (hx : IsTwoIntervalWellSpread a₁ b₁ a₂ b₂ ρ x) :
    (¬ ∃ C > 0, ∀ {α : Fin 3 → ℝ}, ExponentsInBox μMin μMax α →
      ∀ v : Fin 3 → ℝ,
        C * minExponentSeparation (by decide) α ^ 2 * (∑ k : Fin 3, v k ^ 2) ≤
          ∑ j : Fin 3, ∑ k : Fin 3, v j * logPowerGramMatrix x α j k * v k) ∧
    (¬ ∃ C > 0, ∀ {α : Fin 3 → ℝ}, ExponentsInBox μMin μMax α →
      ∀ {cStar : Fin 3 → ℝ}, (∀ k, cStar k ≠ 0) →
      ∀ v : Fin 3 → ℝ,
        C * minAbsCoeff cStar ^ 2 * minExponentSeparation (by decide) α ^ 2 *
            (∑ k : Fin 3, v k ^ 2) ≤
          ∑ j : Fin 3, ∑ k : Fin 3, v j * gaussNewtonExponentHessian x α cStar j k * v k) := by
  rw [isTwoIntervalWellSpread_def] at hx
  rcases hx with ⟨ha₁, _, _, _, hb₂, _, hxBox, _, _⟩
  have hx_Icc : ∀ i : Fin N, x i ∈ Set.Icc a₁ 1 := fun i ↦
    ⟨(hxBox i).1, le_trans (hxBox i).2 hb₂.le⟩
  let μ₀ : ℝ := (μMin + μMax) / 2
  have hμ₀ : 0 ≤ μ₀ := by dsimp [μ₀]; linarith
  let M : ℝ := (-Real.log a₁) ^ 6 / a₁ ^ 4
  have hM_nonneg : 0 ≤ M := by positivity
  have hchoose : ∀ C > 0, ∃ Δ : ℝ, 0 < Δ ∧ Δ ≤ 1 ∧ Δ ≤ (μMax - μMin) / 2 ∧
      (2 * M) * Δ ^ 4 < 6 * C * Δ ^ 2 := fun C hC ↦ by
    let w : ℝ := min (min 1 ((μMax - μMin) / 2)) ((3 * C) / (2 * M + 1))
    have hw_pos : 0 < w := lt_min (lt_min zero_lt_one (by linarith)) (by positivity)
    have hw_one : w ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have hw_sq_le : w ^ 2 ≤ w := by nlinarith
    have h2M_lt : 2 * M * w ^ 2 < 6 * C := calc
      2 * M * w ^ 2 ≤ 2 * M * w := mul_le_mul_of_nonneg_left hw_sq_le (by positivity)
      _ ≤ 2 * M * ((3 * C) / (2 * M + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ < (2 * M + 1) * ((3 * C) / (2 * M + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = 3 * C := mul_div_cancel₀ (3 * C) (by positivity : (2 * M + 1 : ℝ) ≠ 0)
      _ < 6 * C := by linarith
    refine ⟨w, hw_pos, le_trans (min_le_left _ _) (min_le_left _ _),
      le_trans (min_le_left _ _) (min_le_right _ _), ?_⟩
    rw [show 2 * M * w ^ 4 = (2 * M * w ^ 2) * w ^ 2 by ring]
    exact mul_lt_mul_of_pos_right h2M_lt (sq_pos_of_pos hw_pos)
  refine ⟨?_, ?_⟩
  · rintro ⟨C, hC, hbound⟩
    obtain ⟨Δ, hΔ_pos, hΔ_one, hΔ_half, hlt⟩ := hchoose C hC
    have hlb := hbound (exponentsInBox_threeExpEquispaced hΔ_pos.le hΔ_half) secondDiffVec
    have hub := three_exponent_logPowerGram_delta_fourth_upper_bound
      hμ₀ ha₁ hΔ_pos.le hΔ_one hx_Icc
    rw [minExponentSeparation_threeExpEquispaced μ₀ hΔ_pos.le, sum_sq_secondDiffVec] at hlb
    have hM_le : M * Δ ^ 4 ≤ (2 * M) * Δ ^ 4 := by nlinarith [pow_nonneg hΔ_pos.le 4]
    dsimp [μ₀, M] at hlb hub hlt hM_le; linarith
  · rintro ⟨C, hC, hbound⟩
    obtain ⟨Δ, hΔ_pos, hΔ_one, hΔ_half, hlt⟩ := hchoose C hC
    have hlb := hbound (exponentsInBox_threeExpEquispaced hΔ_pos.le hΔ_half)
      (cStar := threeCoeffOnes) (fun k ↦ by fin_cases k <;> simp [threeCoeffOnes]) secondDiffVec
    have hub := three_exponent_hessian_delta_fourth_upper_bound hμ₀ ha₁ hΔ_pos.le hΔ_one hx_Icc
    rw [minExponentSeparation_threeExpEquispaced μ₀ hΔ_pos.le, minAbsCoeff_threeCoeffOnes,
      one_pow, mul_one, sum_sq_secondDiffVec] at hlb
    rw [show 2 * (-Real.log a₁) ^ 6 / a₁ ^ 4 * Δ ^ 4 = 2 * M * Δ ^ 4 by dsimp [M]; ring] at hub
    dsimp [μ₀] at hlb hub hlt; linarith

/-- Global negation of the Appendix D curvature lower bound $\lambda_{\min}(H_{\mu\mu}) \ge C
c_{\min}^2 \Delta^2$ for $K^* = 3$ uniformly over `IsTwoIntervalWellSpread` grids for EVERY
admissible box and sampling configuration `(μMin, μMax, a₁, b₁, a₂, b₂, ρ)` with
`0 < μMin < μMax`, `0 < a₁ ≤ b₁ < a₂ ≤ b₂ < 1`, and `0 < ρ ≤ 1 / 2`. -/
theorem not_exists_three_exponent_delta_sq_lower_bound {μMin μMax a₁ b₁ a₂ b₂ ρ : ℝ}
    (hμMin : 0 < μMin) (hμ : μMin < μMax) (ha₁ : 0 < a₁) (hab₁ : a₁ ≤ b₁)
    (hb₁a₂ : b₁ < a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ < 1) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1 / 2) :
    (¬ ∃ C > 0, ∀ {N : ℕ}, 0 < N → ∀ {x : Fin N → ℝ},
      IsTwoIntervalWellSpread a₁ b₁ a₂ b₂ ρ x →
      ∀ {α : Fin 3 → ℝ}, ExponentsInBox μMin μMax α →
      ∀ v : Fin 3 → ℝ,
        C * minExponentSeparation (by decide) α ^ 2 * (∑ k : Fin 3, v k ^ 2) ≤
          ∑ j : Fin 3, ∑ k : Fin 3, v j * logPowerGramMatrix x α j k * v k) ∧
    (¬ ∃ C > 0, ∀ {N : ℕ}, 0 < N → ∀ {x : Fin N → ℝ},
      IsTwoIntervalWellSpread a₁ b₁ a₂ b₂ ρ x →
      ∀ {α : Fin 3 → ℝ}, ExponentsInBox μMin μMax α →
      ∀ {cStar : Fin 3 → ℝ}, (∀ k, cStar k ≠ 0) →
      ∀ v : Fin 3 → ℝ,
        C * minAbsCoeff cStar ^ 2 * minExponentSeparation (by decide) α ^ 2 *
            (∑ k : Fin 3, v k ^ 2) ≤
          ∑ j : Fin 3, ∑ k : Fin 3, v j * gaussNewtonExponentHessian x α cStar j k * v k) := by
  let x : Fin 2 → ℝ := ![a₁, a₂]
  have hxSpread : IsTwoIntervalWellSpread a₁ b₁ a₂ b₂ ρ x := by
    rw [isTwoIntervalWellSpread_def]
    refine ⟨ha₁, hab₁, hb₁a₂, hab₂, hb₂, hρ₀, fun i ↦ ?_, ⟨{0}, fun i hi ↦ ?_, ?_⟩,
      ⟨{1}, fun i hi ↦ ?_, ?_⟩⟩
    · fin_cases i
      · exact ⟨le_rfl, le_trans hab₁ (le_trans hb₁a₂.le hab₂)⟩
      · exact ⟨le_trans hab₁ hb₁a₂.le, hab₂⟩
    · rw [Finset.mem_singleton.mp hi]; exact ⟨le_rfl, hab₁⟩
    · simp only [Finset.card_singleton, Nat.cast_one, Nat.cast_ofNat]; linarith
    · rw [Finset.mem_singleton.mp hi]; exact ⟨le_rfl, hab₂⟩
    · simp only [Finset.card_singleton, Nat.cast_one, Nat.cast_ofNat]; linarith
  obtain ⟨hgram, hhess⟩ :=
    not_exists_three_exponent_delta_sq_lower_bound_of_wellSpread hμMin hμ hxSpread
  exact ⟨fun ⟨C, hC, hbound⟩ ↦
      hgram ⟨C, hC, fun {α} hα v ↦ hbound (by norm_num : 0 < 2) hxSpread hα v⟩,
    fun ⟨C, hC, hbound⟩ ↦
      hhess ⟨C, hC, fun {α} hα {cStar} hc v ↦ hbound (by norm_num : 0 < 2) hxSpread hα hc v⟩⟩

end ThreeExponentCurvatureCounterexample

open scoped Matrix

/-! ### 4. Two-Node Joint $(\mu, c)$ Underdetermination Under `IsTwoIntervalWellSpread` -/

section TwoNodeJointCounterexample

/-- Two-node sampling grid `![1/4, 3/4]` satisfying `IsTwoIntervalWellSpread` with
`ρ = 1/2`. -/
@[nolint defsWithUnderscore]
noncomputable def twoNodeWellSpreadGrid : Fin 2 → ℝ := ![1 / 4, 3 / 4]

/-- Exact `twoExpTarget = ![1, 2]` perturbed by `η` in the first exponent: `![1 + η, 2]`. -/
@[nolint defsWithUnderscore]
def twoNodeJointExponents (η : ℝ) : Fin 2 → ℝ := ![1 + η, 2]

/-- Matching coefficients solving the $2 \times 2$ interpolation system on `![1/4, 3/4]` for
`twoNodeJointExponents η` against `msnAnsatz ![1, 2] ![1, 1]`:
$D = (1/4)^{1+\eta} (3/4)^2 - (1/4)^2 (3/4)^{1+\eta}$,
$\hat{c}_0 = \bigl(y_0 (3/4)^2 - y_1 (1/4)^2\bigr) / D$,
$\hat{c}_1 = \bigl((1/4)^{1+\eta} y_1 - (3/4)^{1+\eta} y_0\bigr) / D$. -/
@[nolint defsWithUnderscore]
noncomputable def twoNodeJointCoeffs (η : ℝ) : Fin 2 → ℝ :=
  let det : ℝ := (1 / 4 : ℝ) ^ (1 + η) * (3 / 4 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (1 + η)
  let y₀ : ℝ := (1 / 4 : ℝ) + (1 / 4 : ℝ) ^ 2
  let y₁ : ℝ := (3 / 4 : ℝ) + (3 / 4 : ℝ) ^ 2
  ![(y₀ * (3 / 4 : ℝ) ^ 2 - y₁ * (1 / 4 : ℝ) ^ 2) / det,
    ((1 / 4 : ℝ) ^ (1 + η) * y₁ - (3 / 4 : ℝ) ^ (1 + η) * y₀) / det]

/-- `twoNodeWellSpreadGrid` satisfies `IsTwoIntervalWellSpread (1/4) (1/4) (3/4) (3/4) (1/2)`. -/
theorem isTwoIntervalWellSpread_twoNodeWellSpreadGrid :
    IsTwoIntervalWellSpread (1 / 4) (1 / 4) (3 / 4) (3 / 4) (1 / 2) twoNodeWellSpreadGrid := by
  rw [isTwoIntervalWellSpread_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun i ↦ ?_, ⟨{0}, fun i hi ↦ ?_, ?_⟩, ⟨{1}, fun i hi ↦ ?_, ?_⟩⟩
  · fin_cases i <;> simp [twoNodeWellSpreadGrid] <;> norm_num
  · rw [Finset.mem_singleton.mp hi]; simp [twoNodeWellSpreadGrid]
  · simp
  · rw [Finset.mem_singleton.mp hi]; simp [twoNodeWellSpreadGrid]
  · simp

private lemma twoNodeDet_pos {η : ℝ} (hη : η < 1) :
    0 < (1 / 4 : ℝ) ^ (1 + η) * (3 / 4 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (1 + η) := by
  have hlt : (1 / 3 : ℝ) < (1 / 3 : ℝ) ^ η := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hη
  have hdiv : (1 / 4 : ℝ) ^ η / (3 / 4 : ℝ) ^ η = (1 / 3 : ℝ) ^ η := by
    rw [← Real.div_rpow (by norm_num) (by norm_num)]; norm_num
  have h1 : (1 / 4 : ℝ) ^ (1 + η) * (3 / 4 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (1 + η) =
      (1 / 4 : ℝ) * ((3 / 4 : ℝ) ^ 2) * (3 / 4 : ℝ) ^ η *
        ((1 / 4 : ℝ) ^ η / (3 / 4 : ℝ) ^ η - 1 / 3) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 4), Real.rpow_one,
      Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 4), Real.rpow_one]
    have h3ne : (3 / 4 : ℝ) ^ η ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) η).ne'
    field_simp [h3ne]
  rw [h1, hdiv]
  have h3p : 0 < (3 / 4 : ℝ) ^ η := Real.rpow_pos_of_pos (by norm_num) η
  nlinarith [hlt]

private lemma cramer_two_eq₀ (a₀₀ a₀₁ a₁₀ a₁₁ y₀ y₁ : ℝ)
    (hD_ne : a₀₀ * a₁₁ - a₀₁ * a₁₀ ≠ 0) :
    let D := a₀₀ * a₁₁ - a₀₁ * a₁₀
    y₀ = ((y₀ * a₁₁ - y₁ * a₀₁) / D) * a₀₀ + ((a₀₀ * y₁ - a₁₀ * y₀) / D) * a₀₁ := by
  intro D
  have h : (y₀ * a₁₁ - y₁ * a₀₁) * a₀₀ + (a₀₀ * y₁ - a₁₀ * y₀) * a₀₁ = y₀ * D := by
    dsimp [D]; ring
  calc
    y₀ = (y₀ * D) / D := (mul_div_cancel_right₀ y₀ hD_ne).symm
    _ = ((y₀ * a₁₁ - y₁ * a₀₁) * a₀₀ + (a₀₀ * y₁ - a₁₀ * y₀) * a₀₁) / D := by rw [h]
    _ = ((y₀ * a₁₁ - y₁ * a₀₁) / D) * a₀₀ + ((a₀₀ * y₁ - a₁₀ * y₀) / D) * a₀₁ := by ring

private lemma cramer_two_eq₁ (a₀₀ a₀₁ a₁₀ a₁₁ y₀ y₁ : ℝ)
    (hD_ne : a₀₀ * a₁₁ - a₀₁ * a₁₀ ≠ 0) :
    let D := a₀₀ * a₁₁ - a₀₁ * a₁₀
    y₁ = ((y₀ * a₁₁ - y₁ * a₀₁) / D) * a₁₀ + ((a₀₀ * y₁ - a₁₀ * y₀) / D) * a₁₁ := by
  intro D
  have h : (y₀ * a₁₁ - y₁ * a₀₁) * a₁₀ + (a₀₀ * y₁ - a₁₀ * y₀) * a₁₁ = y₁ * D := by
    dsimp [D]; ring
  calc
    y₁ = (y₁ * D) / D := (mul_div_cancel_right₀ y₁ hD_ne).symm
    _ = ((y₀ * a₁₁ - y₁ * a₀₁) * a₁₀ + (a₀₀ * y₁ - a₁₀ * y₀) * a₁₁) / D := by rw [h]
    _ = ((y₀ * a₁₁ - y₁ * a₀₁) / D) * a₁₀ + ((a₀₀ * y₁ - a₁₀ * y₀) / D) * a₁₁ := by ring

/-- On `twoNodeWellSpreadGrid`, for any perturbation `η ∈ (0, 1 / 2]` (hence arbitrarily close
to `0`), `(twoNodeJointExponents η, twoNodeJointCoeffs η)` lies in `[1, 2]`, achieves zero
empirical MSE at zero noise `σ = 0`, and has nonzero permutation-invariant exponent error `η`. -/
theorem twoNode_joint_zero_loss_nonunique {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 2) :
    let x := twoNodeWellSpreadGrid
    let α := twoExpTarget
    let cStar := twoCoeffTarget
    let y : Fin 2 → ℝ := fun i ↦ msnAnsatz α cStar (x i)
    let μHat := twoNodeJointExponents η
    let cHat := twoNodeJointCoeffs η
    IsTwoIntervalWellSpread (1 / 4) (1 / 4) (3 / 4) (3 / 4) (1 / 2) x ∧
      ExponentsInBox 1 2 μHat ∧
      ‖WithLp.toLp 2 (μHat - α)‖ = η ∧
      msnEmpiricalLoss x y μHat cHat = 0 ∧
      permMaxExponentError μHat α = η := by
  intro x α cStar y μHat cHat
  have hx := isTwoIntervalWellSpread_twoNodeWellSpreadGrid
  have hBox : ExponentsInBox 1 2 μHat := by
    rw [exponentsInBox_iff]; intro k
    fin_cases k
    · simp [μHat, twoNodeJointExponents]; constructor <;> linarith
    · simp [μHat, twoNodeJointExponents]
  have hnorm : ‖WithLp.toLp 2 (μHat - α)‖ = η := by
    rw [PiLp.norm_eq_of_L2]
    have hsum : ∑ k : Fin 2, ‖(WithLp.toLp 2 (μHat - α)) k‖ ^ 2 = η ^ 2 := by
      rw [Fin.sum_univ_two]
      simp only [Pi.sub_apply, μHat, α, twoNodeJointExponents, twoExpTarget,
        Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left, sub_self, norm_zero,
        Real.norm_eq_abs, sq_abs]
      ring
    rw [hsum, Real.sqrt_sq hη₀.le]
  let D : ℝ := (1 / 4 : ℝ) ^ (1 + η) * (3 / 4 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (1 + η)
  have hD_ne : D ≠ 0 := (twoNodeDet_pos (by linarith)).ne'
  let y₀ : ℝ := (1 / 4 : ℝ) + (1 / 4 : ℝ) ^ 2
  let y₁ : ℝ := (3 / 4 : ℝ) + (3 / 4 : ℝ) ^ 2
  have hc0 : cHat 0 = (y₀ * (3 / 4 : ℝ) ^ 2 - y₁ * (1 / 4 : ℝ) ^ 2) / D := rfl
  have hc1 : cHat 1 = ((1 / 4 : ℝ) ^ (1 + η) * y₁ - (3 / 4 : ℝ) ^ (1 + η) * y₀) / D := rfl
  have hfit0 : y 0 = msnAnsatz μHat cHat (x 0) := by
    have hy0 : y 0 = y₀ := by
      simp [y, y₀, α, cStar, twoExpTarget, twoCoeffTarget, x, twoNodeWellSpreadGrid,
        msnAnsatz_apply, Fin.sum_univ_two]
    have hx0 : x 0 = 1 / 4 := rfl
    have hμ0 : μHat 0 = 1 + η := rfl
    have hμ1 : μHat 1 = 2 := rfl
    rw [hy0, msnAnsatz_apply, Fin.sum_univ_two, hx0, hμ0, hμ1, hc0, hc1, Real.rpow_two]
    exact cramer_two_eq₀ ((1 / 4 : ℝ) ^ (1 + η)) ((1 / 4 : ℝ) ^ 2) ((3 / 4 : ℝ) ^ (1 + η))
      ((3 / 4 : ℝ) ^ 2) y₀ y₁ hD_ne
  have hfit1 : y 1 = msnAnsatz μHat cHat (x 1) := by
    have hy1 : y 1 = y₁ := by
      simp [y, y₁, α, cStar, twoExpTarget, twoCoeffTarget, x, twoNodeWellSpreadGrid,
        msnAnsatz_apply, Fin.sum_univ_two]
    have hx1 : x 1 = 3 / 4 := rfl
    have hμ0 : μHat 0 = 1 + η := rfl
    have hμ1 : μHat 1 = 2 := rfl
    rw [hy1, msnAnsatz_apply, Fin.sum_univ_two, hx1, hμ0, hμ1, hc0, hc1, Real.rpow_two]
    exact cramer_two_eq₁ ((1 / 4 : ℝ) ^ (1 + η)) ((1 / 4 : ℝ) ^ 2) ((3 / 4 : ℝ) ^ (1 + η))
      ((3 / 4 : ℝ) ^ 2) y₀ y₁ hD_ne
  have hfit : ∀ i : Fin 2, y i = msnAnsatz μHat cHat (x i) := fun i ↦ by
    fin_cases i <;> [exact hfit0; exact hfit1]
  have hloss : msnEmpiricalLoss x y μHat cHat = 0 := by
    simp [msnEmpiricalLoss_eq_sum, hfit]
  have herr : permMaxExponentError μHat α = η := by
    refine le_antisymm (permMaxExponentError_le_of_forall fun k ↦ by
      fin_cases k <;> simp [μHat, α, twoNodeJointExponents, twoExpTarget, abs_of_pos hη₀, hη₀.le])
      ?_
    rw [permMaxExponentError_def, Finset.le_inf'_iff]; intro τ _
    refine le_trans ?_ (Finset.le_sup' (fun k : Fin 2 ↦ |μHat k - α (τ k)|) (Finset.mem_univ 0))
    have hfin2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := fun j ↦ by fin_cases j <;> simp
    rcases hfin2 (τ 0) with hj | hj <;> rw [hj]
    · simpa [μHat, α, twoNodeJointExponents, twoExpTarget] using le_abs_self η
    · simpa [μHat, α, twoNodeJointExponents, twoExpTarget] using
        (by linarith : η ≤ -(1 + η - 2)).trans (neg_le_abs _)
  exact ⟨hx, hBox, hnorm, hloss, herr⟩

/-- No local joint-$(\hat{\mu}, \hat{c})$ stability bound of the form
$\mathrm{err} \le C \sigma / (\dots)$ can hold uniformly over `IsTwoIntervalWellSpread` grids at
noise level `σ = 0`: on `twoNodeWellSpreadGrid`, every `r₀`-neighborhood of `α` contains a
joint minimizer `(μHat, cHat)` with `msnEmpiricalLoss = 0` yet positive exponent error. -/
theorem not_exists_joint_stability_two_interval_wellSpread :
    ¬ ∃ (r₀ C : ℝ), 0 < r₀ ∧ 0 ≤ C ∧
      ∀ {N : ℕ}, 0 < N → ∀ {x : Fin N → ℝ},
        IsTwoIntervalWellSpread (1 / 4) (1 / 4) (3 / 4) (3 / 4) (1 / 2) x →
      ∀ (μHat cHat : Fin 2 → ℝ),
        ExponentsInBox 1 2 μHat →
        ‖WithLp.toLp 2 (μHat - twoExpTarget)‖ ≤ r₀ →
        msnEmpiricalLoss x (fun i ↦ msnAnsatz twoExpTarget twoCoeffTarget (x i)) μHat cHat ≤
          msnEmpiricalLoss x (fun i ↦ msnAnsatz twoExpTarget twoCoeffTarget (x i))
            twoExpTarget twoCoeffTarget →
        permMaxExponentError μHat twoExpTarget ≤ C * 0 := by
  rintro ⟨r₀, C, hr₀, _, hbound⟩
  let η : ℝ := min r₀ (1 / 2)
  have hη₀ : 0 < η := lt_min hr₀ (by norm_num)
  have hη₁ : η ≤ 1 / 2 := min_le_right _ _
  have hη_r : η ≤ r₀ := min_le_left _ _
  obtain ⟨hx, hBox, hnorm, hloss, herr⟩ := twoNode_joint_zero_loss_nonunique hη₀ hη₁
  have hzero_le :
      msnEmpiricalLoss twoNodeWellSpreadGrid
          (fun i ↦ msnAnsatz twoExpTarget twoCoeffTarget (twoNodeWellSpreadGrid i))
          (twoNodeJointExponents η) (twoNodeJointCoeffs η) ≤
        msnEmpiricalLoss twoNodeWellSpreadGrid
          (fun i ↦ msnAnsatz twoExpTarget twoCoeffTarget (twoNodeWellSpreadGrid i))
          twoExpTarget twoCoeffTarget := by
    rw [hloss]; exact msnEmpiricalLoss_nonneg _ _ _ _
  have hcontra := hbound (by decide : 0 < 2) hx (twoNodeJointExponents η)
    (twoNodeJointCoeffs η) hBox (hnorm.trans_le hη_r) hzero_le
  rw [mul_zero, herr] at hcontra; linarith

end TwoNodeJointCounterexample

/-! ### 5. Two-Exponent Joint Hessian and Schur-Complement $O(\Delta^4)$ Scaling -/

section TwoExponentSchurComplementCounterexample

/-- Off-diagonal Gauss-Newton exponent-coefficient Hessian block
$(H_{\mu c})_{jk} = \frac{2}{N} \sum_{i=1}^N c_j^* \phi_j(x_i) x_i^{\alpha_k}$. -/
@[nolint defsWithUnderscore]
noncomputable def gaussNewtonCrossBlock {N K : ℕ} (x : Fin N → ℝ) (α cStar : Fin K → ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun j k ↦
    (2 / (N : ℝ)) * ∑ i : Fin N, cStar j * logPowerBasisVec α (x i) j * x i ^ α k

@[simp]
theorem gaussNewtonCrossBlock_apply {N K : ℕ} (x : Fin N → ℝ) (α cStar : Fin K → ℝ)
    (j k : Fin K) :
    gaussNewtonCrossBlock x α cStar j k =
      (2 / (N : ℝ)) * ∑ i : Fin N, cStar j * logPowerBasisVec α (x i) j * x i ^ α k := by
  rfl

/-- Full block Gauss-Newton Hessian in `(μ, c)` evaluated at `(α, cStar)`:
$\begin{pmatrix} H_{\mu\mu} & H_{\mu c} \\ H_{c\mu} & H_{cc} \end{pmatrix}$ where
$H_{cc} = 2 G$ (`(2 : ℝ) • powerGramMatrix x α`). -/
@[nolint defsWithUnderscore]
noncomputable def gaussNewtonJointHessian {N K : ℕ} (x : Fin N → ℝ) (α cStar : Fin K → ℝ) :
    Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ :=
  Matrix.fromBlocks (gaussNewtonExponentHessian x α cStar)
    (gaussNewtonCrossBlock x α cStar)
    ((gaussNewtonCrossBlock x α cStar)ᴴ)
    ((2 : ℝ) • powerGramMatrix x α)

/-- Schur complement $S_{\mu\mu} = H_{\mu\mu} - H_{\mu c} H_{cc}^{-1} H_{c\mu}$ of the
coefficient block $H_{cc} = 2 G$ inside `gaussNewtonJointHessian`. -/
@[nolint defsWithUnderscore]
noncomputable def gaussNewtonSchurComplement {N K : ℕ} (x : Fin N → ℝ)
    (α cStar : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  gaussNewtonExponentHessian x α cStar -
    gaussNewtonCrossBlock x α cStar * ((2 : ℝ) • powerGramMatrix x α)⁻¹ *
      (gaussNewtonCrossBlock x α cStar)ᴴ

private lemma double_sum_eq_dot_prod {K N : ℕ} (f g : Fin N → Fin K → ℝ) (c : ℝ) :
    (∑ x_1 : Fin K, ∑ x_2 : Fin K, ∑ i : Fin N, c * (f i x_2 * g i x_1)) =
      c * ∑ i : Fin N, (∑ x_2 : Fin K, f i x_2) * (∑ x_1 : Fin K, g i x_1) := by
  have h1 : (∑ x_1 : Fin K, ∑ x_2 : Fin K, ∑ i : Fin N, c * (f i x_2 * g i x_1)) =
      ∑ x_1 : Fin K, ∑ i : Fin N, ∑ x_2 : Fin K, c * (f i x_2 * g i x_1) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]

/-- Exact quadratic form of `gaussNewtonJointHessian`:
$(v, w)^\top H (v, w) = \frac{2}{N} \sum_{i=1}^N \left(\sum_k \bigl(c_k^* \phi_k(x_i) v_k +
x_i^{\alpha_k} w_k\bigr)\right)^2$. -/
theorem gaussNewtonJointHessian_quadForm {N K : ℕ} {x : Fin N → ℝ} (hx : ∀ i, 0 < x i)
    (α cStar v w : Fin K → ℝ) :
    Matrix.vecMul (star (Sum.elim v w)) (gaussNewtonJointHessian x α cStar) ⬝ᵥ Sum.elim v w =
      (2 / (N : ℝ)) * ∑ i : Fin N,
        (∑ k : Fin K, (cStar k * logPowerBasisVec α (x i) k * v k + x i ^ α k * w k)) ^ 2 := by
  let f : Fin N → Fin K → ℝ := fun i k ↦ cStar k * logPowerBasisVec α (x i) k * v k
  let g : Fin N → Fin K → ℝ := fun i k ↦ x i ^ α k * w k
  let A (i : Fin N) : ℝ := ∑ k : Fin K, f i k
  let B (i : Fin N) : ℝ := ∑ k : Fin K, g i k
  have hQuad : ∀ i : Fin N,
      (∑ k : Fin K, (cStar k * logPowerBasisVec α (x i) k * v k + x i ^ α k * w k)) ^ 2 =
        A i * A i + B i * A i + (A i * B i + B i * B i) := fun i ↦ by
    rw [Finset.sum_add_distrib]; dsimp [A, B, f, g]; ring
  have hRHS :
      (2 / (N : ℝ)) * ∑ i : Fin N,
          (∑ k : Fin K, (cStar k * logPowerBasisVec α (x i) k * v k + x i ^ α k * w k)) ^ 2 =
        ((2 / (N : ℝ)) * ∑ i : Fin N, A i * A i + (2 / (N : ℝ)) * ∑ i : Fin N, B i * A i) +
          ((2 / (N : ℝ)) * ∑ i : Fin N, A i * B i + (2 / (N : ℝ)) * ∑ i : Fin N, B i * B i) := by
    simp_rw [hQuad, Finset.sum_add_distrib, mul_add]
  rw [hRHS]
  simp only [star_trivial, gaussNewtonJointHessian, Matrix.vecMul_fromBlocks, dotProduct,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · simp only [Matrix.vecMul, dotProduct, gaussNewtonExponentHessian_apply,
        logPowerGramMatrix_apply, Function.comp_apply, Sum.elim_inl]
      have heq : (∑ x_1 : Fin K, (∑ x_2 : Fin K, v x_2 * (2 * cStar x_2 *
            ((∑ i : Fin N, logPowerBasisVec α (x i) x_2 * logPowerBasisVec α (x i) x_1) /
              (N : ℝ)) * cStar x_1)) * v x_1) =
          ∑ x_1 : Fin K, ∑ x_2 : Fin K, ∑ i : Fin N, (2 / (N : ℝ)) * (f i x_2 * f i x_1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp [f]; ring
      rw [heq, double_sum_eq_dot_prod f f (2 / (N : ℝ))]
    · simp only [Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, star_trivial,
        gaussNewtonCrossBlock_apply, Function.comp_apply, Sum.elim_inr]
      have heq : (∑ x_1 : Fin K, (∑ x_2 : Fin K, w x_2 * ((2 / (N : ℝ)) *
            ∑ i : Fin N, cStar x_1 * logPowerBasisVec α (x i) x_1 * x i ^ α x_2)) * v x_1) =
          ∑ x_1 : Fin K, ∑ x_2 : Fin K, ∑ i : Fin N, (2 / (N : ℝ)) * (g i x_2 * f i x_1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp [f, g]; ring
      rw [heq, double_sum_eq_dot_prod g f (2 / (N : ℝ))]
  · congr 1
    · simp only [Matrix.vecMul, dotProduct, gaussNewtonCrossBlock_apply, Function.comp_apply,
        Sum.elim_inl]
      have heq : (∑ x_1 : Fin K, (∑ x_2 : Fin K, v x_2 * ((2 / (N : ℝ)) *
            ∑ i : Fin N, cStar x_2 * logPowerBasisVec α (x i) x_2 * x i ^ α x_1)) * w x_1) =
          ∑ x_1 : Fin K, ∑ x_2 : Fin K, ∑ i : Fin N, (2 / (N : ℝ)) * (f i x_2 * g i x_1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp [f, g]; ring
      rw [heq, double_sum_eq_dot_prod f g (2 / (N : ℝ))]
    · simp only [Matrix.vecMul, dotProduct, Matrix.smul_apply, smul_eq_mul,
        powerGramMatrix_apply, Function.comp_apply, Sum.elim_inr]
      have heq : (∑ x_1 : Fin K, (∑ x_2 : Fin K, w x_2 *
            (2 * ((∑ i : Fin N, x i ^ (α x_2 + α x_1)) / (N : ℝ)))) * w x_1) =
          ∑ x_1 : Fin K, ∑ x_2 : Fin K, ∑ i : Fin N, (2 / (N : ℝ)) * (g i x_2 * g i x_1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.rpow_add (hx i)]; dsimp [g]; ring
      rw [heq, double_sum_eq_dot_prod g g (2 / (N : ℝ))]

/-- Variational upper bound for the Schur complement quadratic form: whenever $H_{cc} = 2 G$ is
positive definite, $v^\top S_{\mu\mu} v \le (v, w)^\top H (v, w)$ for EVERY $w : \mathrm{Fin}\,
K \to \mathbb{R}$. -/
theorem gaussNewtonSchurComplement_quadForm_le {N K : ℕ} {x : Fin N → ℝ} {α : Fin K → ℝ}
    (hG : (powerGramMatrix x α).PosDef) (cStar v w : Fin K → ℝ) :
    Matrix.vecMul (star v) (gaussNewtonSchurComplement x α cStar) ⬝ᵥ v ≤
      Matrix.vecMul (star (Sum.elim v w)) (gaussNewtonJointHessian x α cStar) ⬝ᵥ Sum.elim v w := by
  have hHcc_pd : ((2 : ℝ) • powerGramMatrix x α).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec] at hG ⊢
    refine ⟨hG.1.smul (by simp : IsSelfAdjoint (2 : ℝ)), fun u hu ↦ ?_⟩
    simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using mul_pos zero_lt_two (hG.2 hu)
  let instInv : Invertible ((2 : ℝ) • powerGramMatrix x α) :=
    Matrix.invertibleOfIsUnitDet _ hHcc_pd.det_pos.ne'.isUnit
  have hschur := @Matrix.schur_complement_eq₂₂ _ _ _ _ _ _ _ _
    (gaussNewtonExponentHessian x α cStar) (gaussNewtonCrossBlock x α cStar)
    ((2 : ℝ) • powerGramMatrix x α) v w instInv hHcc_pd.isHermitian
  have hD_nonneg : 0 ≤
      Matrix.vecMul (star ((((2 : ℝ) • powerGramMatrix x α)⁻¹ *
          (gaussNewtonCrossBlock x α cStar)ᴴ).mulVec v + w))
        ((2 : ℝ) • powerGramMatrix x α) ⬝ᵥ
          ((((2 : ℝ) • powerGramMatrix x α)⁻¹ *
            (gaussNewtonCrossBlock x α cStar)ᴴ).mulVec v + w) := by
    rw [← Matrix.dotProduct_mulVec]
    exact hHcc_pd.posSemidef.dotProduct_mulVec_nonneg _
  change Matrix.vecMul (star v) (gaussNewtonSchurComplement x α cStar) ⬝ᵥ v ≤
    Matrix.vecMul (star (Sum.elim v w))
      (Matrix.fromBlocks (gaussNewtonExponentHessian x α cStar) (gaussNewtonCrossBlock x α cStar)
        (gaussNewtonCrossBlock x α cStar)ᴴ ((2 : ℝ) • powerGramMatrix x α)) ⬝ᵥ Sum.elim v w
  rw [hschur]
  exact le_add_of_nonneg_left hD_nonneg

/-- Two-exponent test family `(1, 1 + Δ)`. -/
@[nolint defsWithUnderscore]
def twoExpJointBase (Δ : ℝ) : Fin 2 → ℝ := ![1, 1 + Δ]

/-- Reference unit coefficients `![1, 1]` for `Fin 2`. -/
@[nolint defsWithUnderscore]
def twoCoeffOnes : Fin 2 → ℝ := ![1, 1]

/-- Exponent test vector `v = ![1/2, 1/2]` (`∑ v_k^2 = 1/2`) paired with canceling coefficient
compensation `w = ![1/Δ, -1/Δ]`. -/
@[nolint defsWithUnderscore]
noncomputable def twoJointHalfVec : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Compensating coefficient perturbation `![1/Δ, -1/Δ]`. -/
@[nolint defsWithUnderscore]
noncomputable def twoJointCompVec (Δ : ℝ) : Fin 2 → ℝ := ![1 / Δ, -(1 / Δ)]

/-- Squared Euclidean norm $\|v\|_2^2 = 1 / 2$ of `twoJointHalfVec`. -/
theorem sum_sq_twoJointHalfVec : ∑ k : Fin 2, twoJointHalfVec k ^ 2 = 1 / 2 := by
  simp [twoJointHalfVec, Fin.sum_univ_two]; norm_num

@[simp]
theorem minAbsCoeff_twoCoeffOnes : minAbsCoeff twoCoeffOnes = 1 := by
  refine le_antisymm (by simpa [twoCoeffOnes] using minAbsCoeff_le twoCoeffOnes 0) ?_
  rw [minAbsCoeff_def, Finset.le_inf'_iff]; intro k _; fin_cases k <;> simp [twoCoeffOnes]

theorem minExponentSeparation_twoExpJointBase {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    minExponentSeparation (le_refl 2) (twoExpJointBase Δ) = Δ := by
  rw [minExponentSeparation_fin_two]; simp [twoExpJointBase, abs_of_nonneg hΔ]

private lemma antitoneOn_Ici_of_hasDerivAt_nonpos {f f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hneg : ∀ x : ℝ, 0 < x → f' x ≤ 0) {s : ℝ}
    (hs : 0 ≤ s) : f s ≤ f 0 := by
  have hmono : MonotoneOn (fun x ↦ -f x) (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt.neg)
      (fun x _ ↦ (hf x).neg.hasDerivWithinAt)
      (fun x hx ↦ neg_nonneg.mpr (hneg x (by simpa [interior_Ici] using hx)))
  have hle := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hs hs
  linarith

private lemma monotoneOn_Ici_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hpos : ∀ x : ℝ, 0 < x → 0 ≤ f' x) {s : ℝ}
    (hs : 0 ≤ s) : f 0 ≤ f s := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf x).hasDerivWithinAt)
      (fun x hx ↦ hpos x (by simpa [interior_Ici] using hx))
  exact hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hs hs

private lemma abs_exp_combo_le_cube {s : ℝ} (hs : 0 ≤ s) :
    |(-(1 / 2 : ℝ)) * s * (Real.exp (-s) + 1) - (Real.exp (-s) - 1)| ≤ (1 / 12 : ℝ) * s ^ 3 := by
  let h : ℝ → ℝ := fun u ↦ -(1 / 2 : ℝ) * u * (Real.exp (-u) + 1) - (Real.exp (-u) - 1)
  let h' : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * (Real.exp (-u) - 1 + u * Real.exp (-u))
  let h'' : ℝ → ℝ := fun u ↦ -(1 / 2 : ℝ) * u * Real.exp (-u)
  have hexp_neg (u : ℝ) : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u :=
    ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).congr_deriv (by ring)
  have hh : ∀ u : ℝ, HasDerivAt h (h' u) u := fun u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * t) (-(1 / 2 : ℝ)) u := by
      simpa using (hasDerivAt_id u).const_mul (-(1 / 2 : ℝ))
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t) + 1) (-Real.exp (-u)) u :=
      (hexp_neg u).add_const 1
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t) - 1) (-Real.exp (-u)) u :=
      (hexp_neg u).sub_const 1
    exact ((h1.mul h2).sub h3).congr_deriv (by dsimp [h']; ring)
  have hh' : ∀ u : ℝ, HasDerivAt h' (h'' u) u := fun u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t) - 1) (-Real.exp (-u)) u :=
      (hexp_neg u).sub_const 1
    have h2 : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-t))
        (1 * Real.exp (-u) + u * (-Real.exp (-u))) u :=
      (hasDerivAt_id u).mul (hexp_neg u)
    exact ((h1.add h2).const_mul (1 / 2 : ℝ)).congr_deriv (by dsimp [h'']; ring)
  have hh'_le : ∀ u : ℝ, 0 ≤ u → h' u ≤ 0 := fun u hu ↦ by
    simpa [h'] using antitoneOn_Ici_of_hasDerivAt_nonpos hh'
      (fun t ht ↦ by dsimp [h'']; nlinarith [Real.exp_pos (-t)]) hu
  have hh_nonpos : h s ≤ 0 := by
    have := antitoneOn_Ici_of_hasDerivAt_nonpos hh (fun t ht ↦ hh'_le t ht.le) hs
    simpa [h] using this
  let f : ℝ → ℝ := fun u ↦ (1 / 12 : ℝ) * u ^ 3 + h u
  let f' : ℝ → ℝ := fun u ↦ (1 / 4 : ℝ) * u ^ 2 + h' u
  let f'' : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u * (1 - Real.exp (-u))
  have hf : ∀ u : ℝ, HasDerivAt f (f' u) u := fun u ↦
    (((hasDerivAt_pow 3 u).const_mul (1 / 12 : ℝ)).add (hh u)).congr_deriv
      (by dsimp [f']; ring)
  have hf' : ∀ u : ℝ, HasDerivAt f' (f'' u) u := fun u ↦
    (((hasDerivAt_pow 2 u).const_mul (1 / 4 : ℝ)).add (hh' u)).congr_deriv
      (by dsimp [f'', h'']; ring)
  have hf'_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ f' u := fun u hu ↦ by
    have := monotoneOn_Ici_of_hasDerivAt_nonneg hf' (fun t ht ↦ by
      have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      dsimp [f'']; nlinarith) hu
    simpa [f', h'] using this
  have hf_nonneg : 0 ≤ f s := by
    have := monotoneOn_Ici_of_hasDerivAt_nonneg hf (fun t ht ↦ hf'_nonneg t ht.le) hs
    simpa [f, h] using this
  rw [abs_of_nonpos hh_nonpos]
  dsimp [f] at hf_nonneg
  linarith

private lemma abs_joint_two_linear_le {a t Δ : ℝ} (ha : 0 < a) (ht : t ∈ Set.Icc a 1)
    (hΔ₀ : 0 < Δ) :
    |∑ k : Fin 2, (twoCoeffOnes k * logPowerBasisVec (twoExpJointBase Δ) t k *
        twoJointHalfVec k + t ^ (twoExpJointBase Δ k) * twoJointCompVec Δ k)| ≤
      ((-Real.log a) ^ 3 / 12) * Δ ^ 2 := by
  have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
  have hlog_nonpos : Real.log t ≤ 0 := Real.log_nonpos ht_pos.le ht.2
  have hlog_abs : -Real.log t ≤ -Real.log a := neg_le_neg (Real.log_le_log ha ht.1)
  let s : ℝ := Δ * (-Real.log t)
  have hs_nonneg : 0 ≤ s := mul_nonneg hΔ₀.le (neg_nonneg.mpr hlog_nonpos)
  have htD : t ^ (1 + Δ) = t * Real.exp (-s) := by
    rw [Real.rpow_add ht_pos, Real.rpow_one, Real.rpow_def_of_pos ht_pos]
    congr 1; dsimp [s]; ring
  have hrew :
      (∑ k : Fin 2, (twoCoeffOnes k * logPowerBasisVec (twoExpJointBase Δ) t k *
          twoJointHalfVec k + t ^ (twoExpJointBase Δ k) * twoJointCompVec Δ k)) =
        (t / Δ) * (-(1 / 2 : ℝ) * s * (Real.exp (-s) + 1) - (Real.exp (-s) - 1)) := by
    rw [Fin.sum_univ_two]
    simp only [twoCoeffOnes, logPowerBasisVec_apply, twoExpJointBase, twoJointHalfVec,
      twoJointCompVec, Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_one, htD]
    have hΔne : Δ ≠ 0 := hΔ₀.ne'
    dsimp [s]; field_simp [hΔne]; ring
  rw [hrew, abs_mul, abs_of_nonneg (div_nonneg ht_pos.le hΔ₀.le)]
  have hs_le : s ≤ Δ * (-Real.log a) := mul_le_mul_of_nonneg_left hlog_abs hΔ₀.le
  have hcube : s ^ 3 ≤ Δ ^ 3 * (-Real.log a) ^ 3 :=
    (pow_le_pow_left₀ hs_nonneg hs_le 3).trans_eq (by ring)
  have hbound : |-(1 / 2 : ℝ) * s * (Real.exp (-s) + 1) - (Real.exp (-s) - 1)| ≤
      (1 / 12 : ℝ) * (Δ ^ 3 * (-Real.log a) ^ 3) :=
    (abs_exp_combo_le_cube hs_nonneg).trans (mul_le_mul_of_nonneg_left hcube (by norm_num))
  calc
    (t / Δ) * |-(1 / 2 : ℝ) * s * (Real.exp (-s) + 1) - (Real.exp (-s) - 1)|
        ≤ (1 / Δ) * ((1 / 12 : ℝ) * (Δ ^ 3 * (-Real.log a) ^ 3)) :=
      mul_le_mul (div_le_div_of_nonneg_right ht.2 hΔ₀.le) hbound (abs_nonneg _)
        (div_nonneg zero_le_one hΔ₀.le)
    _ = ((-Real.log a) ^ 3 / 12) * Δ ^ 2 := by
      have hΔne : Δ ≠ 0 := hΔ₀.ne'
      field_simp [hΔne]

/-- Explicit $O(\Delta^4)$ quadratic-form upper bound on the full `(μ, c)` Gauss-Newton block
Hessian `gaussNewtonJointHessian` for `α = ![1, 1 + Δ]` and `cStar = ![1, 1]` along the coupled
direction `(v, w) = (![1/2, 1/2], ![1/Δ, -1/Δ])` (satisfying `∑ v_k^2 = 1/2 > 0`). -/
theorem two_exponent_jointHessian_delta_fourth_upper_bound {a Δ : ℝ} (ha : 0 < a) (hΔ₀ : 0 < Δ)
    {N : ℕ} {x : Fin N → ℝ} (hx : ∀ i : Fin N, x i ∈ Set.Icc a 1) :
    Matrix.vecMul (star (Sum.elim twoJointHalfVec (twoJointCompVec Δ)))
          (gaussNewtonJointHessian x (twoExpJointBase Δ) twoCoeffOnes) ⬝ᵥ
        Sum.elim twoJointHalfVec (twoJointCompVec Δ) ≤
      ((-Real.log a) ^ 6 / 72) * Δ ^ 4 := by
  have hxPos : ∀ i : Fin N, 0 < x i := fun i ↦ lt_of_lt_of_le ha (hx i).1
  rw [gaussNewtonJointHessian_quadForm hxPos]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Fin.sum_univ_zero, Nat.cast_zero, div_zero, mul_zero]
    rw [show (-Real.log a) ^ 6 = ((-Real.log a) ^ 3) ^ 2 by ring]; positivity
  · have hsum :
        (∑ i : Fin N, (∑ k : Fin 2, (twoCoeffOnes k *
            logPowerBasisVec (twoExpJointBase Δ) (x i) k * twoJointHalfVec k +
            x i ^ (twoExpJointBase Δ k) * twoJointCompVec Δ k)) ^ 2) ≤
          ∑ _i : Fin N, ((-Real.log a) ^ 6 / 144) * Δ ^ 4 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_joint_two_linear_le ha (hx i) hΔ₀) 2
      rw [sq_abs] at hsq
      exact hsq.trans_eq (by ring)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    calc
      (2 / (N : ℝ)) * ∑ i : Fin N, (∑ k : Fin 2, (twoCoeffOnes k *
            logPowerBasisVec (twoExpJointBase Δ) (x i) k * twoJointHalfVec k +
            x i ^ (twoExpJointBase Δ k) * twoJointCompVec Δ k)) ^ 2
          ≤ (2 / (N : ℝ)) * ((N : ℝ) * (((-Real.log a) ^ 6 / 144) * Δ ^ 4)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ((-Real.log a) ^ 6 / 72) * Δ ^ 4 := by
        field_simp [hNpos.ne']; ring

/-- Explicit $O(\Delta^4)$ quadratic-form upper bound on the Schur complement
$S_{\mu\mu} = H_{\mu\mu} - H_{\mu c} H_{cc}^{-1} H_{c\mu}$ for `α = ![1, 1 + Δ]` and
`cStar = ![1, 1]` along `v = ![1/2, 1/2]` (`∑ v_k^2 = 1/2`) over any grid supported in
$[a, 1] \subset (0, 1]$ with at least two distinct nodes. -/
theorem two_exponent_schurComplement_delta_fourth_upper_bound {a Δ : ℝ} (ha : 0 < a)
    (hΔ₀ : 0 < Δ) {N : ℕ} {x : Fin N → ℝ}
    (hx : ∀ i : Fin N, x i ∈ Set.Icc a 1) (hpt : ∃ i₁ i₂ : Fin N, x i₁ ≠ x i₂) :
    Matrix.vecMul (star twoJointHalfVec)
          (gaussNewtonSchurComplement x (twoExpJointBase Δ) twoCoeffOnes) ⬝ᵥ twoJointHalfVec ≤
      ((-Real.log a) ^ 6 / 72) * Δ ^ 4 := by
  have hxPos : ∀ i : Fin N, 0 < x i := fun i ↦ lt_of_lt_of_le ha (hx i).1
  have hαNe : twoExpJointBase Δ 0 ≠ twoExpJointBase Δ 1 := by
    simp [twoExpJointBase]; linarith
  have hG : (powerGramMatrix x (twoExpJointBase Δ)).PosDef :=
    posDef_powerGramMatrix_two hxPos hαNe hpt
  exact (gaussNewtonSchurComplement_quadForm_le hG twoCoeffOnes twoJointHalfVec
    (twoJointCompVec Δ)).trans
    (two_exponent_jointHessian_delta_fourth_upper_bound ha hΔ₀ hx)

/-- Global negation of Appendix D's $\Omega(c_{\min}^2 \Delta^2)$ curvature lower bound for the
$K^* = 2$ joint Schur complement $S_{\mu\mu} = H_{\mu\mu} - H_{\mu c} H_{cc}^{-1} H_{c\mu}$
on well-spread grids with $N \ge 4$ distinct nodes and `[1, 2]` exponents: Appendix D's omission
of $H_{\mu c}$ loses an extra factor of $\Delta^2$ even when $K^* = 2$ and the full block Hessian
and $H_{cc}$ are nonsingular. -/
theorem not_exists_two_exponent_schurComplement_delta_sq_lower_bound :
    ¬ ∃ C > 0, ∀ {N : ℕ}, 0 < N → ∀ {x : Fin N → ℝ},
      IsTwoIntervalWellSpread (1 / 4) (3 / 8) (5 / 8) (3 / 4) (1 / 4) x →
      ∀ {α cStar : Fin 2 → ℝ}, ExponentsInBox 1 2 α → α 0 ≠ α 1 → (∀ k, cStar k ≠ 0) →
      ∀ v : Fin 2 → ℝ,
        C * minAbsCoeff cStar ^ 2 * minExponentSeparation (le_refl 2) α ^ 2 *
            (∑ k : Fin 2, v k ^ 2) ≤
          Matrix.vecMul (star v) (gaussNewtonSchurComplement x α cStar) ⬝ᵥ v := by
  rintro ⟨C, hC, hbound⟩
  let x := fourNodeWellSpreadGrid 4
  have hxSpread := isTwoIntervalWellSpread_fourNodeWellSpreadGrid (by decide : 4 ≤ 4)
  have hxIcc : ∀ i : Fin 4, x i ∈ Set.Icc (1 / 4 : ℝ) 1 := fun i ↦
    ⟨(fourNodeWellSpreadGrid_mem_Icc 4 i).1,
      le_trans (fourNodeWellSpreadGrid_mem_Icc 4 i).2 (by norm_num)⟩
  have hpt : ∃ i₁ i₂ : Fin 4, x i₁ ≠ x i₂ :=
    ⟨0, 1, by simp [x, fourNodeWellSpreadGrid_apply]; norm_num⟩
  let M : ℝ := (-Real.log (1 / 4 : ℝ)) ^ 6 / 72
  let Δ : ℝ := min 1 ((C / 4) / (M + 1))
  have hlog : 0 < -Real.log (1 / 4 : ℝ) := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  have hM_nonneg : 0 ≤ M := by positivity
  have hΔ_pos : 0 < Δ := lt_min zero_lt_one (by positivity)
  have hΔ_sq_lt : M * Δ ^ 4 < (C / 2) * Δ ^ 2 := by
    have hΔ_sq : Δ ^ 2 ≤ Δ := by
      have h1 : Δ ≤ 1 := min_le_left _ _
      nlinarith [hΔ_pos]
    have h1 : M * Δ ^ 2 < C / 2 := calc
      M * Δ ^ 2 ≤ M * Δ := mul_le_mul_of_nonneg_left hΔ_sq hM_nonneg
      _ ≤ M * ((C / 4) / (M + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM_nonneg
      _ < (M + 1) * ((C / 4) / (M + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = C / 4 := mul_div_cancel₀ (C / 4) (by positivity)
      _ < C / 2 := by linarith
    rw [show M * Δ ^ 4 = (M * Δ ^ 2) * Δ ^ 2 by ring]
    exact mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hΔ_pos)
  have hΔ_le_one : Δ ≤ 1 := min_le_left _ _
  have hBox : ExponentsInBox 1 2 (twoExpJointBase Δ) := by
    rw [exponentsInBox_iff]; intro k
    fin_cases k
    · simp [twoExpJointBase]
    · simp [twoExpJointBase]; constructor <;> linarith
  have hαNe : twoExpJointBase Δ 0 ≠ twoExpJointBase Δ 1 := by
    simp [twoExpJointBase]; linarith
  have hc : ∀ k : Fin 2, twoCoeffOnes k ≠ 0 := fun k ↦ by fin_cases k <;> simp [twoCoeffOnes]
  have hlb := hbound (by decide : 0 < 4) hxSpread hBox hαNe hc twoJointHalfVec
  rw [minAbsCoeff_twoCoeffOnes, one_pow, mul_one,
    minExponentSeparation_twoExpJointBase hΔ_pos.le, sum_sq_twoJointHalfVec] at hlb
  have hub := two_exponent_schurComplement_delta_fourth_upper_bound (a := 1 / 4) (by norm_num)
    hΔ_pos hxIcc hpt
  dsimp [M] at hlb hub hΔ_sq_lt
  linarith

end TwoExponentSchurComplementCounterexample

end Papers.arxiv_2601_22751
