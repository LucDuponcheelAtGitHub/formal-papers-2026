module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine El Gantouh, Jun Zheng, Guchuan Zhu,
   Dingshi Li, "A Spectral-based ISS small-gain theorem for boundary control systems with
   infinite couplings", arXiv:2604.11031v1, https://arxiv.org/abs/2604.11031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.AutomaticContinuity
public import PaperLib.Analysis.OperatorSemigroup.Extrapolation
public import PaperLib.Analysis.Semigroups.Spectral
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Papers.arxiv_2604_11031.PositiveSemigroup

import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Generation

/-!
# Positive Operator Calculus, Dini Convergence, and Arendt Generation

This module formalizes Dini's weak-to-norm theorem, positive bounded operator spectral-radius
calculus (monotonicity, positive Neumann-series invertibility, partial-sum boundedness criterion,
and anti-diagonal block Schur identity), and Arendt's positive-semigroup generation theorem with
the uniform resolvent lower-bound sharpness counterexample for `Papers/arxiv_2604_11031`.

## Main declarations

* `Papers.arxiv_2604_11031.tendsto_zero_of_antitone_nat_tendsto_weak_zero`,
  `Papers.arxiv_2604_11031.tendsto_norm_zero_of_antitone_nat_tendsto_weak_zero`,
  `Papers.arxiv_2604_11031.tendsto_zero_of_antitone_tendsto_weak_zero`,
  `Papers.arxiv_2604_11031.tendsto_norm_zero_of_antitone_tendsto_weak_zero`
* `Papers.arxiv_2604_11031.abs_apply_le_apply_abs`,
  `Papers.arxiv_2604_11031.opNorm_le_of_nonneg`,
  `Papers.arxiv_2604_11031.opNorm_mono_of_nonneg`,
  `Papers.arxiv_2604_11031.gelfandRadius_mono_of_nonneg`,
  `Papers.arxiv_2604_11031.invOneSub`,
  `Papers.arxiv_2604_11031.isUnit_one_sub_and_inv_nonneg_of_gelfandRadius_lt_one`,
  `Papers.arxiv_2604_11031.norm_invOneSub_mono_of_nonneg`,
  `Papers.arxiv_2604_11031.norm_invOneSub_le_of_norm_lt_one`,
  `Papers.arxiv_2604_11031.gelfandRadius_lt_one_of_partialSums_bdd`,
  `Papers.arxiv_2604_11031.blockAntiDiag`,
  `Papers.arxiv_2604_11031.gelfandRadius_blockAntiDiag_sq`,
  `Papers.arxiv_2604_11031.gelfandRadius_blockAntiDiag_lt_one_iff`
* `Papers.arxiv_2604_11031.arendt_positive_semigroup_of_resolvent_lower_bound`,
  `Papers.arxiv_2604_11031.arendt_positive_semigroup_of_isResolventPositive_lower_bound`,
  `Papers.arxiv_2604_11031.exists_resolvent_lower_bound_of_spectralBound_lt`,
  `Papers.arxiv_2604_11031.not_exists_uniform_resolvent_lower_bound_of_nontrivial`

## Source correspondence

* `Yassine_ISS.tex`, Section 3, Assumption `(A1)` (eq. `(3.4)`, lines
  484–487, 532, 581–585, 804–806, 1106–1120): Arendt's generation theorem from a cone resolvent
  lower bound at $\lambda_0 > s(A)$, Dini's weak-to-norm theorem, positive Neumann-series calculus,
  and the $2 \times 2$ anti-diagonal Schur spectral-radius equivalence.
* Assumption `(A1)` (eq. `(3.4)`, lines 484–487 of `arXiv:2604.11031v1`) writes the cone
  resolvent lower bound with quantifier $\forall \lambda \ge \lambda_0$ for a single constant
  $c > 0$. As proved in `not_exists_uniform_resolvent_lower_bound_of_nontrivial`, on any nontrivial
  Banach lattice $\|R(\lambda, A) x\| = O(1 / \lambda) \to 0$ as $\lambda \to +\infty$, so a
  $\lambda$-independent constant $c > 0$ cannot hold simultaneously for all $\lambda \ge \lambda_0$.
  Arendt's theorem (`[Arendt 1987, Thm. 2.5]`) requires the lower bound at a single
  $\lambda_0 > s(A)$ (`arendt_positive_semigroup_of_isResolventPositive_lower_bound`), which then
  propagates with a $\lambda$-dependent constant $c_\lambda > 0$ to every $\lambda > s(A)$
  (`exists_resolvent_lower_bound_of_spectralBound_lt`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2604_11031

open TauCeti TauCeti.Semigroups

private lemma ereal_le_of_forall_lt_coe {a b : EReal}
    (h : ∀ r : ℝ, b < (r : EReal) → a ≤ (r : EReal)) : a ≤ b := by
  induction b with
  | top => exact le_top
  | bot =>
    rw [le_bot_iff, EReal.eq_bot_iff_forall_lt]
    exact fun r ↦ (h (r - 1) (EReal.bot_lt_coe (r - 1))).trans_lt
      (EReal.coe_lt_coe_iff.mpr (sub_one_lt r))
  | coe x =>
    induction a with
    | bot => exact bot_le
    | top =>
      exact False.elim ((EReal.coe_lt_top (x + 1)).not_ge
        (h (x + 1) (EReal.coe_lt_coe_iff.mpr (lt_add_one x))))
    | coe y =>
      rw [EReal.coe_le_coe_iff]
      exact le_of_forall_pos_le_add fun ε hε ↦
        EReal.coe_le_coe_iff.mp (h (x + ε) (EReal.coe_lt_coe_iff.mpr (by linarith)))

private lemma pow_apply_nonneg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [PartialOrder X] {T : X →L[ℝ] X} (hT : ∀ x : X, 0 ≤ x → 0 ≤ T x) :
    ∀ (k : ℕ) {x : X}, 0 ≤ x → 0 ≤ (T ^ k) x := by
  intro k
  induction k with
  | zero => intro x hx; simpa [ContinuousLinearMap.one_def] using hx
  | succ k ih =>
    intro x hx
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact hT _ (ih hx)

/-! ### 3. Dini's Weak-to-Norm Theorem on Banach Lattices -/

section DiniWeakToNorm

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

/-- **Dini's weak-to-norm theorem (`ℕ`-indexed sequences)**: in a normed Riesz space `Y`, any
antitone nonnegative sequence `u : ℕ → Y` that converges weakly to `0` converges to `0` in norm. -/
theorem tendsto_zero_of_antitone_nat_tendsto_weak_zero {u : ℕ → Y}
    (hnonneg : ∀ n : ℕ, 0 ≤ u n) (hanti : Antitone u)
    (hweak : ∀ y' : StrongDual ℝ Y, Tendsto (fun n : ℕ ↦ y' (u n)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  have h0_mem : (0 : Y) ∈ closure (convexHull ℝ (Set.range u)) := by
    by_contra hnot
    obtain ⟨φ, t, hφ_lt, ht⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (Set.range u)).closure isClosed_closure hnot
    rw [map_zero] at ht
    obtain ⟨n, hn⟩ := ((hweak φ).eventually (Ioi_mem_nhds ht)).exists
    have hlt : φ (u n) < t :=
      hφ_lt (u n) (subset_closure (subset_convexHull ℝ (Set.range u) ⟨n, rfl⟩))
    linarith
  let C : Set Y := {z : Y | ∃ (s : Finset ℕ) (w : ℕ → ℝ),
    (∀ i ∈ s, 0 ≤ w i) ∧ ∑ i ∈ s, w i = 1 ∧ ∑ i ∈ s, w i • u i = z}
  have hC_sub : convexHull ℝ (Set.range u) ⊆ C := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨n, rfl⟩
      exact ⟨{n}, fun _ ↦ 1, fun _ _ ↦ zero_le_one, by simp, by simp⟩
    · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      rcases hz₁ with ⟨s₁, w₁, hw₁_nn, hw₁_sum, rfl⟩
      rcases hz₂ with ⟨s₂, w₂, hw₂_nn, hw₂_sum, rfl⟩
      classical
      refine ⟨s₁ ∪ s₂,
        fun i ↦ a * (if i ∈ s₁ then w₁ i else 0) + b * (if i ∈ s₂ then w₂ i else 0),
        fun i _ ↦ ?_, ?_, ?_⟩
      · refine add_nonneg (mul_nonneg ha ?_) (mul_nonneg hb ?_)
        · split_ifs with h <;> [exact hw₁_nn i h; exact le_rfl]
        · split_ifs with h <;> [exact hw₂_nn i h; exact le_rfl]
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hs₁ : ∑ i ∈ s₁ ∪ s₂, (if i ∈ s₁ then w₁ i else 0) = ∑ i ∈ s₁, w₁ i := by
          rw [← Finset.sum_subset Finset.subset_union_left]
          · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
          · intro i _ hi; simp [hi]
        have hs₂ : ∑ i ∈ s₁ ∪ s₂, (if i ∈ s₂ then w₂ i else 0) = ∑ i ∈ s₂, w₂ i := by
          rw [← Finset.sum_subset Finset.subset_union_right]
          · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
          · intro i _ hi; simp [hi]
        rw [hs₁, hs₂, hw₁_sum, hw₂_sum, mul_one, mul_one, hab]
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
        have hv₁ : ∑ i ∈ s₁ ∪ s₂, (if i ∈ s₁ then w₁ i else 0) • u i = ∑ i ∈ s₁, w₁ i • u i := by
          rw [← Finset.sum_subset Finset.subset_union_left]
          · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
          · intro i _ hi; simp [hi]
        have hv₂ : ∑ i ∈ s₁ ∪ s₂, (if i ∈ s₂ then w₂ i else 0) • u i = ∑ i ∈ s₂, w₂ i • u i := by
          rw [← Finset.sum_subset Finset.subset_union_right]
          · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
          · intro i _ hi; simp [hi]
        rw [hv₁, hv₂]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨z, hz_conv, hz_dist⟩ := Metric.mem_closure_iff.mp h0_mem ε hε
  obtain ⟨s, w, hw, hsum, rfl⟩ := hC_sub hz_conv
  rw [dist_zero_left] at hz_dist
  have hs_ne : s.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hsum
  let N : ℕ := s.sup' hs_ne id
  have huN_le : u N ≤ ∑ i ∈ s, w i • u i := by
    have hsmul : ∑ i ∈ s, w i • u N ≤ ∑ i ∈ s, w i • u i :=
      Finset.sum_le_sum fun i hi ↦
        smul_le_smul_of_nonneg_left (hanti (Finset.le_sup' (f := id) hi)) (hw i hi)
    rwa [← Finset.sum_smul, hsum, one_smul] at hsmul
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  rw [dist_zero_right]
  exact (norm_le_norm_of_nonneg_of_le (hnonneg n) ((hanti hn).trans huN_le)).trans_lt hz_dist

/-- Norm-to-zero form of `tendsto_zero_of_antitone_nat_tendsto_weak_zero`. -/
theorem tendsto_norm_zero_of_antitone_nat_tendsto_weak_zero {u : ℕ → Y}
    (hnonneg : ∀ n : ℕ, 0 ≤ u n) (hanti : Antitone u)
    (hweak : ∀ y' : StrongDual ℝ Y, Tendsto (fun n : ℕ ↦ y' (u n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ‖u n‖) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mp
    (tendsto_zero_of_antitone_nat_tendsto_weak_zero hnonneg hanti hweak)

/-- **Dini's weak-to-norm theorem (`ℝ`-indexed families)**: in a normed Riesz space `Y`, if
`f : ℝ → Y` is nonnegative and antitone on `[lam₀, ∞)` and converges weakly to `0` as
`lam → +∞`, then `f lam → 0` in norm as `lam → +∞`. -/
theorem tendsto_zero_of_antitone_tendsto_weak_zero {f : ℝ → Y} {lam₀ : ℝ}
    (hnonneg : ∀ lam : ℝ, lam₀ ≤ lam → 0 ≤ f lam)
    (hanti : AntitoneOn f (Ici lam₀))
    (hweak : ∀ y' : StrongDual ℝ Y, Tendsto (fun lam : ℝ ↦ y' (f lam)) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  let u : ℕ → Y := fun n ↦ f (lam₀ + (n : ℝ))
  have hu_nn : ∀ n : ℕ, 0 ≤ u n := fun n ↦ hnonneg _ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hu_anti : Antitone u := fun m n hmn ↦
    hanti (show lam₀ ≤ lam₀ + (m : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) m])
      (show lam₀ ≤ lam₀ + (n : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by linarith [Nat.cast_le (α := ℝ).mpr hmn])
  have hu_norm := tendsto_norm_zero_of_antitone_nat_tendsto_weak_zero hu_nn hu_anti
    fun y' ↦ (hweak y').comp (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu_norm.eventually (gt_mem_nhds hε))
  refine eventually_atTop.mpr ⟨lam₀ + (N : ℝ), fun lam hlam ↦ ?_⟩
  rw [dist_zero_right]
  have hlam₀ : lam₀ ≤ lam := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hle : f lam ≤ u N :=
    hanti (show lam₀ ≤ lam₀ + (N : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) N]) hlam₀ hlam
  exact (norm_le_norm_of_nonneg_of_le (hnonneg lam hlam₀) hle).trans_lt (hN N le_rfl)

/-- Norm-to-zero form of **Dini's weak-to-norm theorem** for `ℝ`-indexed antitone families. -/
theorem tendsto_norm_zero_of_antitone_tendsto_weak_zero {f : ℝ → Y} {lam₀ : ℝ}
    (hnonneg : ∀ lam : ℝ, lam₀ ≤ lam → 0 ≤ f lam)
    (hanti : AntitoneOn f (Ici lam₀))
    (hweak : ∀ y' : StrongDual ℝ Y, Tendsto (fun lam : ℝ ↦ y' (f lam)) atTop (𝓝 0)) :
    Tendsto (fun lam : ℝ ↦ ‖f lam‖) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mp
    (tendsto_zero_of_antitone_tendsto_weak_zero hnonneg hanti hweak)

end DiniWeakToNorm

/-! ### 4. Positive Bounded Operator Spectral Radius Calculus & Block Schur Identity -/

section PositiveOperatorCalculus

/-- Pointwise modulus inequality `|T x| ≤ T |x|` for a positive continuous linear operator. -/
theorem abs_apply_le_apply_abs {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    (T : E →L[ℝ] F) (hT : ∀ x : E, 0 ≤ x → 0 ≤ T x) (x : E) :
    |T x| ≤ T |x| := by
  have hmono : Monotone T := fun a b hab ↦ by
    rw [← sub_nonneg] at hab ⊢; simpa only [map_sub] using hT (b - a) hab
  exact sup_le (hmono (le_abs_self x)) (map_neg T x ▸ hmono (neg_le_abs x))

/-- Operator-norm bound from nonnegative cone estimates: if `0 ≤ T` and `‖T x‖ ≤ C * ‖x‖` for all
`0 ≤ x` (`0 ≤ C`), then `‖T‖ ≤ C`. -/
theorem opNorm_le_of_nonneg {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]
    (T : E →L[ℝ] F) (hT : ∀ x : E, 0 ≤ x → 0 ≤ T x) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : E, 0 ≤ x → ‖T x‖ ≤ C * ‖x‖) :
    ‖T‖ ≤ C := by
  rw [ContinuousLinearMap.opNorm_eq_sSup_nonneg_closedBall T (fun x hx ↦ hT x hx)]
  refine csSup_le (ContinuousLinearMap.nonempty_norm_image_nonneg_closedBall T) ?_
  rintro _ ⟨x, hx, hx1, rfl⟩
  exact (hbound x hx).trans (mul_le_of_le_one_right hC hx1)

/-- Monotonicity of operator norms for positive operators: `0 ≤ S ≤ T → ‖S‖ ≤ ‖T‖`. -/
theorem opNorm_mono_of_nonneg {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]
    {S T : E →L[ℝ] F} (hS : ∀ x : E, 0 ≤ x → 0 ≤ S x) (hST : ∀ x : E, 0 ≤ x → S x ≤ T x) :
    ‖S‖ ≤ ‖T‖ :=
  opNorm_le_of_nonneg S hS (norm_nonneg T) fun x hx ↦
    (norm_le_norm_of_nonneg_of_le (hS x hx) (hST x hx)).trans (T.le_opNorm x)

section BanachLatticeEndo

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

omit [PosSMulMono ℝ Y] [HasSolidNorm Y] in
private lemma pow_mono_of_nonneg {S T : Y →L[ℝ] Y}
    (hS : ∀ y : Y, 0 ≤ y → 0 ≤ S y) (hST : ∀ y : Y, 0 ≤ y → S y ≤ T y) :
    ∀ (k : ℕ) {y : Y}, 0 ≤ y → 0 ≤ (S ^ k) y ∧ (S ^ k) y ≤ (T ^ k) y := by
  have hT_mono : Monotone T := fun a b hab ↦ by
    rw [← sub_nonneg] at hab ⊢
    simpa only [map_sub] using (hS _ hab).trans (hST _ hab)
  intro k
  induction k with
  | zero => intro y hy; exact ⟨hy, le_rfl⟩
  | succ k ih =>
    intro y hy
    obtain ⟨hSk_nn, hSk_le⟩ := ih hy
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact ⟨hS _ hSk_nn, (hST _ hSk_nn).trans (hT_mono hSk_le)⟩

/-- **Monotonicity of `gelfandRadius` for positive operators**: `0 ≤ S ≤ T` implies
`gelfandRadius S ≤ gelfandRadius T`. -/
theorem gelfandRadius_mono_of_nonneg {S T : Y →L[ℝ] Y}
    (hS : ∀ y : Y, 0 ≤ y → 0 ≤ S y) (hST : ∀ y : Y, 0 ≤ y → S y ≤ T y) :
    gelfandRadius S ≤ gelfandRadius T := by
  refine gelfandRadius_le_of_norm_pow_le 1 fun n ↦ ?_
  rw [one_mul]
  exact opNorm_mono_of_nonneg
    (fun y hy ↦ (pow_mono_of_nonneg hS hST n hy).1)
    (fun y hy ↦ (pow_mono_of_nonneg hS hST n hy).2)

section CompleteEndo

variable [CompleteSpace Y]

omit [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] in
private lemma summable_pow_of_gelfandRadius_lt_one {T : Y →L[ℝ] Y} (hr : gelfandRadius T < 1) :
    Summable (fun k : ℕ ↦ T ^ k) := by
  set r : ℝ := (gelfandRadius T + 1) / 2
  have hr_gt : gelfandRadius T < r := by dsimp [r]; linarith
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T hr_gt
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one
    (le_trans (gelfandRadius_nonneg T) hr_gt.le) (by dsimp [r]; linarith)).mul_left C) hC

/-- Neumann-series inverse `∑' k : ℕ, T ^ k` of `ContinuousLinearMap.id ℝ Y - T` when
`gelfandRadius T < 1`. -/
noncomputable def invOneSub (T : Y →L[ℝ] Y) : Y →L[ℝ] Y := ∑' k : ℕ, T ^ k

omit [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [CompleteSpace Y] in
/-- Definitional equation for `invOneSub`. -/
theorem invOneSub_def (T : Y →L[ℝ] Y) : invOneSub T = ∑' k : ℕ, T ^ k := by rfl

omit [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] in
/-- `HasSum` characterization of `invOneSub T` when `gelfandRadius T < 1`. -/
theorem hasSum_pow_invOneSub {T : Y →L[ℝ] Y} (hr : gelfandRadius T < 1) :
    HasSum (fun k : ℕ ↦ T ^ k) (invOneSub T) :=
  (summable_pow_of_gelfandRadius_lt_one hr).hasSum

omit [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] in
/-- Right-inverse identity `(id - T) ∘L invOneSub T = id` when `gelfandRadius T < 1`. -/
theorem id_sub_comp_invOneSub {T : Y →L[ℝ] Y} (hr : gelfandRadius T < 1) :
    (ContinuousLinearMap.id ℝ Y - T).comp (invOneSub T) = ContinuousLinearMap.id ℝ Y := by
  have htend_lhs : Tendsto (fun N : ℕ ↦ (1 - T) * ∑ k ∈ Finset.range N, T ^ k)
      atTop (𝓝 ((1 - T) * invOneSub T)) :=
    tendsto_const_nhds.mul (hasSum_pow_invOneSub hr).tendsto_sum_nat
  have htend_rhs : Tendsto (fun N : ℕ ↦ (1 : Y →L[ℝ] Y) - T ^ N) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (summable_pow_of_gelfandRadius_lt_one hr).tendsto_atTop_zero
  have htele : ∀ N : ℕ, (1 - T) * (∑ k ∈ Finset.range N, T ^ k) = 1 - T ^ N := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']; abel
  exact tendsto_nhds_unique htend_lhs (htend_rhs.congr fun N ↦ (htele N).symm)

omit [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] in
/-- Left-inverse identity `invOneSub T ∘L (id - T) = id` when `gelfandRadius T < 1`. -/
theorem invOneSub_comp_id_sub {T : Y →L[ℝ] Y} (hr : gelfandRadius T < 1) :
    (invOneSub T).comp (ContinuousLinearMap.id ℝ Y - T) = ContinuousLinearMap.id ℝ Y := by
  have htend_lhs : Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, T ^ k) * (1 - T))
      atTop (𝓝 (invOneSub T * (1 - T))) :=
    (hasSum_pow_invOneSub hr).tendsto_sum_nat.mul tendsto_const_nhds
  have htend_rhs : Tendsto (fun N : ℕ ↦ (1 : Y →L[ℝ] Y) - T ^ N) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (summable_pow_of_gelfandRadius_lt_one hr).tendsto_atTop_zero
  have htele : ∀ N : ℕ, (∑ k ∈ Finset.range N, T ^ k) * (1 - T) = 1 - T ^ N := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]; abel
  exact tendsto_nhds_unique htend_lhs (htend_rhs.congr fun N ↦ (htele N).symm)

omit [PosSMulMono ℝ Y] in
/-- Positivity of `invOneSub T` when `0 ≤ T` and `gelfandRadius T < 1`. -/
theorem invOneSub_nonneg_of_gelfandRadius_lt_one {T : Y →L[ℝ] Y}
    (hT : ∀ y : Y, 0 ≤ y → 0 ≤ T y) (hr : gelfandRadius T < 1) :
    ∀ y : Y, 0 ≤ y → 0 ≤ invOneSub T y := by
  intro y hy
  refine isClosed_nonneg.mem_of_tendsto
    (((ContinuousLinearMap.apply ℝ Y y).continuous.tendsto _).comp
      (hasSum_pow_invOneSub hr).tendsto_sum_nat) (Eventually.of_forall fun N ↦ ?_)
  change 0 ≤ (∑ k ∈ Finset.range N, T ^ k) y
  rw [sum_apply]
  exact Finset.sum_nonneg fun k _ ↦ pow_apply_nonneg hT k hy

omit [PosSMulMono ℝ Y] in
/-- Partial sums of `T ^ k` are dominated on the positive cone by `invOneSub T`. -/
theorem sum_pow_le_invOneSub_of_gelfandRadius_lt_one {T : Y →L[ℝ] Y}
    (hT : ∀ y : Y, 0 ≤ y → 0 ≤ T y) (hr : gelfandRadius T < 1) (N : ℕ) {y : Y} (hy : 0 ≤ y) :
    (∑ k ∈ Finset.range N, T ^ k) y ≤ invOneSub T y := by
  have htend : Tendsto
      (fun M : ℕ ↦ (∑ k ∈ Finset.range (M + N), T ^ k) y - (∑ k ∈ Finset.range N, T ^ k) y)
      atTop (𝓝 (invOneSub T y - (∑ k ∈ Finset.range N, T ^ k) y)) :=
    (((ContinuousLinearMap.apply ℝ Y y).continuous.tendsto _).comp
      ((hasSum_pow_invOneSub hr).tendsto_sum_nat.comp (tendsto_add_atTop_nat N))).sub
      tendsto_const_nhds
  refine sub_nonneg.mp (isClosed_nonneg.mem_of_tendsto htend (Eventually.of_forall fun M ↦ ?_))
  change 0 ≤ (∑ k ∈ Finset.range (M + N), T ^ k) y - (∑ k ∈ Finset.range N, T ^ k) y
  rw [add_comm M N, Finset.sum_range_add, add_apply, add_sub_cancel_left, sum_apply]
  exact Finset.sum_nonneg fun k _ ↦ pow_apply_nonneg hT (N + k) hy

omit [PosSMulMono ℝ Y] in
/-- **Positive Neumann-series invertibility**: if `0 ≤ T` and `gelfandRadius T < 1`, then
`ContinuousLinearMap.id ℝ Y - T` is a unit in `Y →L[ℝ] Y` with nonnegative inverse `invOneSub T`. -/
theorem isUnit_one_sub_and_inv_nonneg_of_gelfandRadius_lt_one {T : Y →L[ℝ] Y}
    (hT : ∀ y : Y, 0 ≤ y → 0 ≤ T y) (hr : gelfandRadius T < 1) :
    IsUnit (ContinuousLinearMap.id ℝ Y - T) ∧
      (ContinuousLinearMap.id ℝ Y - T).comp (invOneSub T) = ContinuousLinearMap.id ℝ Y ∧
      (invOneSub T).comp (ContinuousLinearMap.id ℝ Y - T) = ContinuousLinearMap.id ℝ Y ∧
      ∀ y : Y, 0 ≤ y → 0 ≤ invOneSub T y :=
  ⟨⟨⟨1 - T, invOneSub T, id_sub_comp_invOneSub hr, invOneSub_comp_id_sub hr⟩, rfl⟩,
    id_sub_comp_invOneSub hr, invOneSub_comp_id_sub hr,
    invOneSub_nonneg_of_gelfandRadius_lt_one hT hr⟩

/-- Monotonicity of `invOneSub` and its operator norm: if `0 ≤ S ≤ T` and `gelfandRadius T < 1`,
then `0 ≤ invOneSub S ≤ invOneSub T` and `‖invOneSub S‖ ≤ ‖invOneSub T‖`. -/
theorem norm_invOneSub_mono_of_nonneg {S T : Y →L[ℝ] Y}
    (hS : ∀ y : Y, 0 ≤ y → 0 ≤ S y) (hST : ∀ y : Y, 0 ≤ y → S y ≤ T y)
    (hr : gelfandRadius T < 1) :
    (∀ y : Y, 0 ≤ y → invOneSub S y ≤ invOneSub T y) ∧ ‖invOneSub S‖ ≤ ‖invOneSub T‖ := by
  have hrS : gelfandRadius S < 1 := (gelfandRadius_mono_of_nonneg hS hST).trans_lt hr
  have hle : ∀ y : Y, 0 ≤ y → invOneSub S y ≤ invOneSub T y := by
    intro y hy
    have htend : Tendsto
        (fun N : ℕ ↦ (∑ k ∈ Finset.range N, T ^ k) y - (∑ k ∈ Finset.range N, S ^ k) y)
        atTop (𝓝 (invOneSub T y - invOneSub S y)) :=
      (((ContinuousLinearMap.apply ℝ Y y).continuous.tendsto _).comp
        (hasSum_pow_invOneSub hr).tendsto_sum_nat).sub
      (((ContinuousLinearMap.apply ℝ Y y).continuous.tendsto _).comp
        (hasSum_pow_invOneSub hrS).tendsto_sum_nat)
    refine sub_nonneg.mp (isClosed_nonneg.mem_of_tendsto htend (Eventually.of_forall fun N ↦ ?_))
    change 0 ≤ (∑ k ∈ Finset.range N, T ^ k) y - (∑ k ∈ Finset.range N, S ^ k) y
    rw [sum_apply, sum_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (pow_mono_of_nonneg hS hST k hy).2
  exact ⟨hle, opNorm_mono_of_nonneg (invOneSub_nonneg_of_gelfandRadius_lt_one hS hrS) hle⟩

omit [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] in
/-- Sharp Neumann-series norm bound `‖invOneSub T‖ ≤ (1 - ‖T‖)⁻¹` whenever `‖T‖ < 1`. -/
theorem norm_invOneSub_le_of_norm_lt_one {T : Y →L[ℝ] Y} (hT : ‖T‖ < 1) :
    ‖invOneSub T‖ ≤ (1 - ‖T‖)⁻¹ := by
  have hr : gelfandRadius T < 1 := (gelfandRadius_le_norm T).trans_lt hT
  refine le_of_tendsto (hasSum_pow_invOneSub hr).tendsto_sum_nat.norm
    (Eventually.of_forall fun N ↦ ?_)
  calc ‖∑ k ∈ Finset.range N, T ^ k‖
      ≤ ∑ k ∈ Finset.range N, ‖T ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range N, ‖T‖ ^ k := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rcases k with _ | k
        · simp only [pow_zero]; exact ContinuousLinearMap.norm_id_le
        · exact norm_pow_le' T (Nat.succ_pos k)
    _ ≤ (1 - ‖T‖)⁻¹ := by
        rw [← tsum_geometric_of_lt_one (norm_nonneg T) hT]
        exact (summable_geometric_of_lt_one (norm_nonneg T) hT).sum_le_tsum (Finset.range N)
          fun k _ ↦ pow_nonneg (norm_nonneg T) k

/-- **Positive operator partial-sum criterion for `gelfandRadius T < 1`**: if `0 ≤ T` on a Banach
lattice `Y` and the partial sums `∑ k ∈ range N, T ^ k` are uniformly norm-bounded, then
`gelfandRadius T < 1`. -/
theorem gelfandRadius_lt_one_of_partialSums_bdd {T : Y →L[ℝ] Y}
    (hT : ∀ y : Y, 0 ≤ y → 0 ≤ T y)
    (hbdd : ∃ M : ℝ, ∀ N : ℕ, ‖∑ k ∈ Finset.range N, T ^ k‖ ≤ M) :
    gelfandRadius T < 1 := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM : ∀ N : ℕ, ‖∑ k ∈ Finset.range N, T ^ k‖ ≤ M :=
    fun N ↦ (hM₀ N).trans (le_max_left _ _)
  have hr_le_one : gelfandRadius T ≤ 1 := by
    refine gelfandRadius_le_of_bound zero_le_one (C := M) fun n ↦ ?_
    rw [one_pow, mul_one]
    refine opNorm_le_of_nonneg (T ^ n) (fun y hy ↦ pow_apply_nonneg hT n hy) hM_pos.le
      fun y hy ↦ ?_
    have hle_sum : (T ^ n) y ≤ (∑ k ∈ Finset.range (n + 1), T ^ k) y := by
      rw [Finset.sum_range_succ, add_apply]
      refine le_add_of_nonneg_left ?_
      rw [sum_apply]
      exact Finset.sum_nonneg fun k _ ↦ pow_apply_nonneg hT k hy
    exact (norm_le_norm_of_nonneg_of_le (pow_apply_nonneg hT n hy) hle_sum).trans
      (((∑ k ∈ Finset.range (n + 1), T ^ k).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right (hM (n + 1)) (norm_nonneg y)))
  have hinv_le_M : ∀ {α : ℝ}, 0 < α → α < 1 → ‖invOneSub (α • T)‖ ≤ M := by
    intro α hα0 hα1
    have hrα : gelfandRadius (α • T) < 1 := by
      rw [gelfandRadius_smul, Real.norm_eq_abs, abs_of_pos hα0]; nlinarith [gelfandRadius_nonneg T]
    let S : ℕ → Y →L[ℝ] Y := fun n ↦ ∑ j ∈ Finset.range n, T ^ j
    have habel : ∀ N : ℕ, ∑ k ∈ Finset.range N, (α • T) ^ k =
        (∑ k ∈ Finset.range N, ((1 - α) * α ^ k) • S (k + 1)) + α ^ N • S N := fun N ↦ by
      induction N with
      | zero => simp [S]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
        have hSN : S (N + 1) = S N + T ^ N := Finset.sum_range_succ _ N
        have hcoef : ((1 - α) * α ^ N) • S (N + 1) + α ^ (N + 1) • S (N + 1) =
            α ^ N • S (N + 1) := by
          rw [← add_smul]; congr 1; ring
        have hre : (∑ k ∈ Finset.range N, ((1 - α) * α ^ k) • S (k + 1) + α ^ N • S N) +
              (α • T) ^ N =
            (∑ k ∈ Finset.range N, ((1 - α) * α ^ k) • S (k + 1)) +
              (α ^ N • S N + α ^ N • T ^ N) := by
          rw [smul_pow]; abel
        rw [hre, ← smul_add, ← hSN, add_assoc, hcoef]
    have hgeom : ∀ N : ℕ, (∑ k ∈ Finset.range N, (1 - α) * α ^ k) + α ^ N = 1 := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]; linarith [show (1 - α) * α ^ N + α ^ (N + 1) = α ^ N by ring]
    refine le_of_tendsto (hasSum_pow_invOneSub hrα).tendsto_sum_nat.norm
      (Eventually.of_forall fun N ↦ ?_)
    rw [habel N]
    calc ‖(∑ k ∈ Finset.range N, ((1 - α) * α ^ k) • S (k + 1)) + α ^ N • S N‖
        ≤ (∑ k ∈ Finset.range N, ‖((1 - α) * α ^ k) • S (k + 1)‖) + ‖α ^ N • S N‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_sum_le _ _) _)
      _ ≤ (∑ k ∈ Finset.range N, ((1 - α) * α ^ k) * M) + α ^ N * M := by
          refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) ?_
          · rw [norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (by linarith) (pow_nonneg hα0.le k))]
            exact mul_le_mul_of_nonneg_left (hM (k + 1))
              (mul_nonneg (by linarith) (pow_nonneg hα0.le k))
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hα0.le N)]
            exact mul_le_mul_of_nonneg_left (hM N) (pow_nonneg hα0.le N)
      _ = M := by rw [← Finset.sum_mul, ← add_mul, hgeom N, one_mul]
  set δ : ℝ := min (1 / 2) (1 / (4 * M * (‖T‖ + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_small : 2 * δ * M * ‖T‖ < 1 := by
    have hle : δ ≤ 1 / (4 * M * (‖T‖ + 1)) := min_le_right _ _
    have h1 : 2 * δ * M * ‖T‖ ≤ 2 * (1 / (4 * M * (‖T‖ + 1))) * M * (‖T‖ + 1) := by
      have : 0 ≤ 2 * M := by positivity
      calc 2 * δ * M * ‖T‖ ≤ 2 * δ * M * (‖T‖ + 1) := by gcongr; linarith [norm_nonneg T]
        _ ≤ 2 * (1 / (4 * M * (‖T‖ + 1))) * M * (‖T‖ + 1) := by gcongr
    have hne1 : M ≠ 0 := hM_pos.ne'
    have hne2 : ‖T‖ + 1 ≠ 0 := by positivity
    have h2 : 2 * (1 / (4 * M * (‖T‖ + 1))) * M * (‖T‖ + 1) = 1 / 2 := by
      field_simp [hne1, hne2]; ring
    linarith
  set α : ℝ := 1 - δ
  set β : ℝ := 1 + δ
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα1 : α < 1 := by dsimp [α]; linarith
  have hβ1 : 1 < β := by dsimp [β]; linarith
  have hβα : β - α = 2 * δ := by dsimp [α, β]; ring
  let Rα : Y →L[ℝ] Y := invOneSub (α • T)
  have hrα : gelfandRadius (α • T) < 1 := by
    rw [gelfandRadius_smul, Real.norm_eq_abs, abs_of_pos hα0]; nlinarith [gelfandRadius_nonneg T]
  have hRα_nn : ∀ y : Y, 0 ≤ y → 0 ≤ Rα y :=
    invOneSub_nonneg_of_gelfandRadius_lt_one (fun y hy ↦ smul_nonneg hα0.le (hT y hy)) hrα
  let B : Y →L[ℝ] Y := (β - α) • (Rα * T)
  have hB_nn : ∀ y : Y, 0 ≤ y → 0 ≤ B y := fun y hy ↦ by
    dsimp [B]; rw [smul_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact smul_nonneg (by linarith) (hRα_nn _ (hT y hy))
  have hB_norm : ‖B‖ < 1 := by
    dsimp [B]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < β - α), hβα]
    calc 2 * δ * ‖Rα * T‖
        ≤ 2 * δ * (‖Rα‖ * ‖T‖) := mul_le_mul_of_nonneg_left (norm_mul_le Rα T) (by positivity)
      _ ≤ 2 * δ * (M * ‖T‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hinv_le_M hα0 hα1) (norm_nonneg T)) (by positivity)
      _ = 2 * δ * M * ‖T‖ := by ring
      _ < 1 := hδ_small
  let U : Y →L[ℝ] Y := invOneSub B
  have hrB : gelfandRadius B < 1 := (gelfandRadius_le_norm B).trans_lt hB_norm
  have hU_nn : ∀ y : Y, 0 ≤ y → 0 ≤ U y := invOneSub_nonneg_of_gelfandRadius_lt_one hB_nn hrB
  let Rβ : Y →L[ℝ] Y := U * Rα
  have hRβ_nn : ∀ y : Y, 0 ≤ y → 0 ≤ Rβ y := fun y hy ↦ hU_nn _ (hRα_nn y hy)
  have hleft_β : Rβ * (1 - β • T) = 1 := by
    have h1 : Rα * (1 - α • T) = 1 := invOneSub_comp_id_sub hrα
    have h2 : U * (1 - B) = 1 := invOneSub_comp_id_sub hrB
    have hsub : 1 - β • T = (1 - α • T) - (β - α) • T := by
      ext y; simp only [sub_apply, smul_apply, sub_smul]; abel
    have hsplit : Rα * (1 - β • T) = 1 - B := by rw [hsub, mul_sub, h1, mul_smul_comm]
    rw [show Rβ = U * Rα from rfl, mul_assoc, hsplit, h2]
  have hβT_nn : ∀ y : Y, 0 ≤ y → 0 ≤ (β • T) y :=
    fun y hy ↦ smul_nonneg (by linarith) (hT y hy)
  have htele : ∀ N : ℕ, (1 - β • T) * (∑ k ∈ Finset.range N, (β • T) ^ k) =
      1 - (β • T) ^ N := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']; abel
  have hrβ_le_one : gelfandRadius (β • T) ≤ 1 := by
    refine gelfandRadius_le_of_bound zero_le_one (C := ‖Rβ‖) fun n ↦ ?_
    rw [one_pow, mul_one]
    refine opNorm_le_of_nonneg ((β • T) ^ n) (fun y hy ↦ pow_apply_nonneg hβT_nn n hy)
      (norm_nonneg Rβ) fun y hy ↦ ?_
    have hsum_eq : ∑ k ∈ Finset.range (n + 1), (β • T) ^ k =
        Rβ - Rβ * (β • T) ^ (n + 1) := by
      calc ∑ k ∈ Finset.range (n + 1), (β • T) ^ k
          = (1 : Y →L[ℝ] Y) * ∑ k ∈ Finset.range (n + 1), (β • T) ^ k := (one_mul _).symm
        _ = (Rβ * (1 - β • T)) * ∑ k ∈ Finset.range (n + 1), (β • T) ^ k :=
            congrArg (· * _) hleft_β.symm
        _ = Rβ * ((1 - β • T) * ∑ k ∈ Finset.range (n + 1), (β • T) ^ k) := mul_assoc _ _ _
        _ = Rβ - Rβ * (β • T) ^ (n + 1) := by rw [htele, mul_sub, mul_one]
    have hle_sum : ((β • T) ^ n) y ≤ (∑ k ∈ Finset.range (n + 1), (β • T) ^ k) y := by
      rw [Finset.sum_range_succ, add_apply]
      refine le_add_of_nonneg_left ?_
      rw [sum_apply]
      exact Finset.sum_nonneg fun k _ ↦ pow_apply_nonneg hβT_nn k hy
    have hsum_le_Rβ : (∑ k ∈ Finset.range (n + 1), (β • T) ^ k) y ≤ Rβ y := by
      rw [hsum_eq, sub_apply, sub_le_self_iff, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply]
      exact hRβ_nn _ (pow_apply_nonneg hβT_nn (n + 1) hy)
    exact (norm_le_norm_of_nonneg_of_le (pow_apply_nonneg hβT_nn n hy)
      (hle_sum.trans hsum_le_Rβ)).trans (Rβ.le_opNorm y)
  rw [gelfandRadius_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < β)] at hrβ_le_one
  nlinarith [gelfandRadius_nonneg T]

end CompleteEndo

end BanachLatticeEndo

/-! ### 4b. Anti-Diagonal Block Operator & Schur Spectral-Radius Identity -/

section BlockAntiDiag

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Anti-diagonal $2 \times 2$ block operator $\begin{pmatrix} 0 & B_1 \\ B_2 & 0 \end{pmatrix}$
on `WithLp 1 (E × F)`. -/
def blockAntiDiag (B₁ : F →L[ℝ] E) (B₂ : E →L[ℝ] F) :
    WithLp 1 (E × F) →L[ℝ] WithLp 1 (E × F) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 1 (B₁ z.snd, B₂ z.fst)
      map_add' := fun z w ↦ WithLp.ofLp_injective 1
        (Prod.ext (map_add B₁ z.snd w.snd) (map_add B₂ z.fst w.fst))
      map_smul' := fun c z ↦ WithLp.ofLp_injective 1
        (Prod.ext (map_smul B₁ c z.snd) (map_smul B₂ c z.fst)) }
    (max ‖B₁‖ ‖B₂‖)
    (fun z ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.prod_norm_eq_of_L1]
      calc ‖B₁ z.snd‖ + ‖B₂ z.fst‖
          ≤ ‖B₁‖ * ‖z.snd‖ + ‖B₂‖ * ‖z.fst‖ := add_le_add (B₁.le_opNorm _) (B₂.le_opNorm _)
        _ ≤ max ‖B₁‖ ‖B₂‖ * ‖z.snd‖ + max ‖B₁‖ ‖B₂‖ * ‖z.fst‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
        _ = max ‖B₁‖ ‖B₂‖ * (‖z.fst‖ + ‖z.snd‖) := by ring)

/-- Evaluation formula for `blockAntiDiag`. -/
theorem blockAntiDiag_apply (B₁ : F →L[ℝ] E) (B₂ : E →L[ℝ] F) (z : WithLp 1 (E × F)) :
    blockAntiDiag B₁ B₂ z = WithLp.toLp 1 (B₁ z.snd, B₂ z.fst) := by rfl

/-- First coordinate of `blockAntiDiag B₁ B₂ z`. -/
@[simp, grind =]
theorem blockAntiDiag_apply_fst (B₁ : F →L[ℝ] E) (B₂ : E →L[ℝ] F) (z : WithLp 1 (E × F)) :
    (blockAntiDiag B₁ B₂ z).fst = B₁ z.snd := by rfl

/-- Second coordinate of `blockAntiDiag B₁ B₂ z`. -/
@[simp, grind =]
theorem blockAntiDiag_apply_snd (B₁ : F →L[ℝ] E) (B₂ : E →L[ℝ] F) (z : WithLp 1 (E × F)) :
    (blockAntiDiag B₁ B₂ z).snd = B₂ z.fst := by rfl

/-- Exact `L¹` operator norm `‖blockAntiDiag B₁ B₂‖ = max ‖B₁‖ ‖B₂‖`. -/
@[simp]
theorem norm_blockAntiDiag (B₁ : F →L[ℝ] E) (B₂ : E →L[ℝ] F) :
    ‖blockAntiDiag B₁ B₂‖ = max ‖B₁‖ ‖B₂‖ := by
  refine le_antisymm
    (LinearMap.mkContinuous_norm_le _ (le_max_of_le_left (norm_nonneg B₁)) _) (max_le ?_ ?_)
  · refine B₁.opNorm_le_bound (norm_nonneg _) fun y ↦ ?_
    simpa only [blockAntiDiag_apply, norm_toLp_one_prod, WithLp.toLp_fst, WithLp.toLp_snd,
      map_zero, norm_zero, add_zero, zero_add] using
      (blockAntiDiag B₁ B₂).le_opNorm (WithLp.toLp 1 (0, y))
  · refine B₂.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
    simpa only [blockAntiDiag_apply, norm_toLp_one_prod, WithLp.toLp_fst, WithLp.toLp_snd,
      map_zero, norm_zero, add_zero, zero_add] using
      (blockAntiDiag B₁ B₂).le_opNorm (WithLp.toLp 1 (x, 0))

/-- Positivity of `blockAntiDiag B₁ B₂` from positivity of `B₁` and `B₂`. -/
theorem blockAntiDiag_nonneg [Lattice E] [Lattice F] {B₁ : F →L[ℝ] E} {B₂ : E →L[ℝ] F}
    (hB₁ : ∀ y : F, 0 ≤ y → 0 ≤ B₁ y) (hB₂ : ∀ x : E, 0 ≤ x → 0 ≤ B₂ x)
    {z : WithLp 1 (E × F)} (hz : 0 ≤ z) :
    0 ≤ blockAntiDiag B₁ B₂ z := by
  have hz' : 0 ≤ z.fst ∧ 0 ≤ z.snd := hz
  exact ⟨hB₁ z.snd hz'.2, hB₂ z.fst hz'.1⟩

private lemma gelfandRadius_comp_le (B₁ : F →L[ℝ] E) (B₂ : E →L[ℝ] F) :
    gelfandRadius (B₂.comp B₁) ≤ gelfandRadius (B₁.comp B₂) := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  have hr_pos : 0 < r := (gelfandRadius_nonneg _).trans_lt hr
  obtain ⟨D, hD_pos, hD⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (B₁.comp B₂) hr
  have hpow_comm : ∀ k : ℕ, (B₂.comp B₁) ^ (k + 1) = B₂.comp (((B₁.comp B₂) ^ k).comp B₁) := by
    intro k
    induction k with
    | zero => ext y; simp [ContinuousLinearMap.one_def]
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ih]
      ext y
      change B₂ (B₁ (B₂ (((B₁.comp B₂) ^ k) (B₁ y)))) =
        B₂ ((((B₁.comp B₂) ^ (k + 1)) (B₁ y)))
      rw [pow_succ', ContinuousLinearMap.mul_def]
      rfl
  refine gelfandRadius_le_of_bound hr_pos.le
    (C := max ‖(1 : F →L[ℝ] F)‖ (‖B₂‖ * ‖B₁‖ * D / r)) fun n ↦ ?_
  rcases n with _ | k
  · simp only [pow_zero, mul_one]; exact le_max_left _ _
  · rw [hpow_comm k]
    calc ‖B₂.comp (((B₁.comp B₂) ^ k).comp B₁)‖
        ≤ ‖B₂‖ * (‖(B₁.comp B₂) ^ k‖ * ‖B₁‖) :=
          (B₂.opNorm_comp_le _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg B₂))
      _ ≤ ‖B₂‖ * ((D * r ^ k) * ‖B₁‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hD k) (norm_nonneg B₁))
            (norm_nonneg B₂)
      _ = (‖B₂‖ * ‖B₁‖ * D / r) * r ^ (k + 1) := by
          rw [pow_succ]; field_simp [hr_pos.ne']
      _ ≤ max ‖(1 : F →L[ℝ] F)‖ (‖B₂‖ * ‖B₁‖ * D / r) * r ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr_pos.le _)

/-- Commutativity of `gelfandRadius` for operator compositions:
`gelfandRadius (B₁.comp B₂) = gelfandRadius (B₂.comp B₁)`. -/
theorem gelfandRadius_comp_comm (B₁ : F →L[ℝ] E) (B₂ : E →L[ℝ] F) :
    gelfandRadius (B₁.comp B₂) = gelfandRadius (B₂.comp B₁) :=
  le_antisymm (gelfandRadius_comp_le B₂ B₁) (gelfandRadius_comp_le B₁ B₂)

/-- **Anti-diagonal Schur spectral-radius identity**:
`(gelfandRadius (blockAntiDiag B₁ B₂)) ^ 2 = gelfandRadius (B₁.comp B₂)`. -/
theorem gelfandRadius_blockAntiDiag_sq (B₁ : F →L[ℝ] E) (B₂ : E →L[ℝ] F) :
    (gelfandRadius (blockAntiDiag B₁ B₂)) ^ 2 = gelfandRadius (B₁.comp B₂) := by
  let M := blockAntiDiag B₁ B₂
  have hsq : ∀ z : WithLp 1 (E × F),
      (M ^ 2) z = WithLp.toLp 1 ((B₁.comp B₂) z.fst, (B₂.comp B₁) z.snd) := fun z ↦ by
    rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact WithLp.ofLp_injective 1 (Prod.ext rfl rfl)
  have hpow : ∀ (k : ℕ) (z : WithLp 1 (E × F)),
      ((M ^ 2) ^ k) z =
        WithLp.toLp 1 (((B₁.comp B₂) ^ k) z.fst, ((B₂.comp B₁) ^ k) z.snd) := by
    intro k
    induction k with
    | zero => intro z; exact WithLp.ofLp_injective 1 (Prod.ext rfl rfl)
    | succ k ih =>
      intro z
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih z, hsq,
        WithLp.toLp_fst, WithLp.toLp_snd, pow_succ', pow_succ',
        ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
      exact WithLp.ofLp_injective 1 (Prod.ext rfl rfl)
  have hnorm_pow : ∀ k : ℕ, ‖(M ^ 2) ^ k‖ = max ‖(B₁.comp B₂) ^ k‖ ‖(B₂.comp B₁) ^ k‖ := by
    intro k
    refine le_antisymm ?_ (max_le ?_ ?_)
    · refine ((M ^ 2) ^ k).opNorm_le_bound (le_max_of_le_left (norm_nonneg _)) fun z ↦ ?_
      rw [hpow k z, norm_toLp_one_prod, WithLp.prod_norm_eq_of_L1]
      calc ‖((B₁.comp B₂) ^ k) z.fst‖ + ‖((B₂.comp B₁) ^ k) z.snd‖
          ≤ ‖(B₁.comp B₂) ^ k‖ * ‖z.fst‖ + ‖(B₂.comp B₁) ^ k‖ * ‖z.snd‖ :=
            add_le_add (((B₁.comp B₂) ^ k).le_opNorm _) (((B₂.comp B₁) ^ k).le_opNorm _)
        _ ≤ max ‖(B₁.comp B₂) ^ k‖ ‖(B₂.comp B₁) ^ k‖ * (‖z.fst‖ + ‖z.snd‖) := by
            rw [mul_add]
            exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    · refine ((B₁.comp B₂) ^ k).opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
      have h := (((M ^ 2) ^ k).le_opNorm (WithLp.toLp 1 (x, 0)))
      rwa [hpow k, norm_toLp_one_prod, norm_toLp_one_prod, WithLp.toLp_fst, WithLp.toLp_snd,
        map_zero, norm_zero, add_zero, add_zero] at h
    · refine ((B₂.comp B₁) ^ k).opNorm_le_bound (norm_nonneg _) fun y ↦ ?_
      have h := (((M ^ 2) ^ k).le_opNorm (WithLp.toLp 1 (0, y)))
      rwa [hpow k, norm_toLp_one_prod, norm_toLp_one_prod, WithLp.toLp_fst, WithLp.toLp_snd,
        map_zero, norm_zero, zero_add, zero_add] at h
  rw [← gelfandRadius_pow_of_ne_zero M two_ne_zero]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    obtain ⟨C₁, _, hC₁⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (B₁.comp B₂) hr
    obtain ⟨C₂, _, hC₂⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (B₂.comp B₁)
      (gelfandRadius_comp_comm B₁ B₂ ▸ hr)
    refine gelfandRadius_le_of_bound ((gelfandRadius_nonneg _).trans hr.le)
      (C := max C₁ C₂) fun k ↦ ?_
    rw [hnorm_pow k]
    exact max_le
      ((hC₁ k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (pow_nonneg ((gelfandRadius_nonneg _).trans hr.le) _)))
      ((hC₂ k).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (pow_nonneg ((gelfandRadius_nonneg _).trans hr.le) _)))
  · refine gelfandRadius_le_of_norm_pow_le 1 fun k ↦ ?_
    rw [one_mul, hnorm_pow k]
    exact le_max_left _ _

/-- Equivalence `gelfandRadius (blockAntiDiag B₁ B₂) < 1 ↔ gelfandRadius (B₁.comp B₂) < 1`. -/
theorem gelfandRadius_blockAntiDiag_lt_one_iff (B₁ : F →L[ℝ] E) (B₂ : E →L[ℝ] F) :
    gelfandRadius (blockAntiDiag B₁ B₂) < 1 ↔ gelfandRadius (B₁.comp B₂) < 1 := by
  rw [← gelfandRadius_blockAntiDiag_sq]
  have h0 := gelfandRadius_nonneg (blockAntiDiag B₁ B₂)
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

end BlockAntiDiag

end PositiveOperatorCalculus

/-! ### 5. Arendt's Generation Theorem & Uniform Lower-Bound Sharpness Counterexample -/

section ArendtGeneration

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

omit [CompleteSpace X] in
private lemma norm_resolvent_pow_le_of_lower_bound {A : X →ₗ.[ℝ] X} {lam₀ lam c : ℝ}
    (hlam₀_res : lam₀ ∈ A.resolventSet)
    (hpos₀ : ∀ x : X, 0 ≤ x → 0 ≤ A.resolvent lam₀ x)
    (hc : 0 < c)
    (hlow : ∀ x : X, 0 ≤ x → c * ‖x‖ ≤ ‖A.resolvent lam₀ x‖)
    (hlt : lam₀ < lam)
    (hlam_res : lam ∈ A.resolventSet)
    (hpos_lam : ∀ x : X, 0 ≤ x → 0 ≤ A.resolvent lam x) (n : ℕ) :
    ‖A.resolvent lam ^ n‖ ≤ max 1 (‖A.resolvent lam₀‖ / c) / (lam - lam₀) ^ n := by
  have hsub_pos : 0 < lam - lam₀ := sub_pos.mpr hlt
  have hdom : ∀ (k : ℕ) {x : X}, 0 ≤ x →
      ((lam - lam₀) ^ k) • A.resolvent lam₀ ((A.resolvent lam ^ k) x) ≤ A.resolvent lam₀ x := by
    intro k
    induction k with
    | zero => intro x _; simp [ContinuousLinearMap.one_def]
    | succ k ih =>
      intro x hx
      let y : X := (A.resolvent lam ^ k) x
      have hy : 0 ≤ y := pow_apply_nonneg hpos_lam k hx
      have hpow_y : (A.resolvent lam ^ (k + 1)) x = A.resolvent lam y := by
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      have hstep : (lam - lam₀) • A.resolvent lam₀ (A.resolvent lam y) ≤ A.resolvent lam₀ y := by
        rw [← LinearPMap.resolvent_sub_resolvent_apply hlam₀_res hlam_res y, sub_le_self_iff]
        exact hpos_lam y hy
      calc ((lam - lam₀) ^ (k + 1)) • A.resolvent lam₀ ((A.resolvent lam ^ (k + 1)) x)
          = ((lam - lam₀) ^ k) • ((lam - lam₀) • A.resolvent lam₀ (A.resolvent lam y)) := by
            rw [hpow_y, pow_succ, mul_smul]
        _ ≤ ((lam - lam₀) ^ k) • A.resolvent lam₀ y :=
            smul_le_smul_of_nonneg_left hstep (pow_nonneg hsub_pos.le k)
        _ ≤ A.resolvent lam₀ x := ih hx
  refine opNorm_le_of_nonneg (A.resolvent lam ^ n) (fun x hx ↦ pow_apply_nonneg hpos_lam n hx)
    (by positivity [le_max_left 1 (‖A.resolvent lam₀‖ / c)]) fun x hx ↦ ?_
  have hy_nn : 0 ≤ (A.resolvent lam ^ n) x := pow_apply_nonneg hpos_lam n hx
  have h1 : (lam - lam₀) ^ n * (c * ‖(A.resolvent lam ^ n) x‖) ≤
      ‖A.resolvent lam₀‖ * ‖x‖ := by
    calc (lam - lam₀) ^ n * (c * ‖(A.resolvent lam ^ n) x‖)
        ≤ (lam - lam₀) ^ n * ‖A.resolvent lam₀ ((A.resolvent lam ^ n) x)‖ :=
          mul_le_mul_of_nonneg_left (hlow _ hy_nn) (pow_nonneg hsub_pos.le n)
      _ = ‖((lam - lam₀) ^ n) • A.resolvent lam₀ ((A.resolvent lam ^ n) x)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hsub_pos n)]
      _ ≤ ‖A.resolvent lam₀ x‖ :=
          norm_le_norm_of_nonneg_of_le
            (smul_nonneg (pow_nonneg hsub_pos.le n) (hpos₀ _ hy_nn)) (hdom n hx)
      _ ≤ ‖A.resolvent lam₀‖ * ‖x‖ := (A.resolvent lam₀).le_opNorm x
  have h2 : ‖(A.resolvent lam ^ n) x‖ ≤
      ((‖A.resolvent lam₀‖ / c) / (lam - lam₀) ^ n) * ‖x‖ := by
    rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc (pow_pos hsub_pos n))]
    linarith
  exact h2.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg hsub_pos.le n)) (norm_nonneg x))

/-- **Arendt's generation theorem from a single-point cone resolvent lower bound (ray form)**:
if `A` is densely defined on a Banach lattice `X`, `[lam₀, ∞) ⊆ A.resolventSet` with
`A.resolvent lam ≥ 0` for all `lam ≥ lam₀`, and `c * ‖x‖ ≤ ‖A.resolvent lam₀ x‖` for all `0 ≤ x`
(`c > 0`), then `A` generates a unique `C₀`-semigroup `T`, which is positive and satisfies
`T.growthBound = spectralBound A` and `HasSpectrumDeterminedGrowth T`. -/
theorem arendt_positive_semigroup_of_resolvent_lower_bound {A : X →ₗ.[ℝ] X} {lam₀ c : ℝ}
    (hdense : Dense (A.domain : Set X))
    (hray : ∀ lam : ℝ, lam₀ ≤ lam →
      lam ∈ A.resolventSet ∧ ∀ x : X, 0 ≤ x → 0 ≤ A.resolvent lam x)
    (hc : 0 < c)
    (hlow : ∀ x : X, 0 ≤ x → c * ‖x‖ ≤ ‖A.resolvent lam₀ x‖) :
    ∃ T : StronglyContinuousSemigroup X,
      T.generator = A ∧ T.IsPositive ∧ T.growthBound = spectralBound A ∧
      HasSpectrumDeterminedGrowth T ∧
      ∀ S : StronglyContinuousSemigroup X, S.generator = A → S = T := by
  set M₀ : ℝ := max 1 (‖A.resolvent lam₀‖ / c)
  obtain ⟨T, hT_gen, hb₀⟩ := TauCeti.Semigroups.hilleYosida_generation
    (X := X) (A := A) (M := M₀) (omega := lam₀) (le_max_left _ _)
    (fun lam hlt ↦ (hray lam hlt.le).1)
    (fun n _ lam hlt ↦ norm_resolvent_pow_le_of_lower_bound (hray lam₀ le_rfl).1
      (hray lam₀ le_rfl).2 hc hlow hlt (hray lam hlt.le).1 (hray lam hlt.le).2 n)
    hdense
  have hT_pos : T.IsPositive := T.isPositive_of_resolvent_nonneg isClosed_nonneg hb₀
    fun μ hμ x hx ↦ by rw [hT_gen]; exact (hray μ hμ.le).2 x hx
  have hA_pos : IsResolventPositive A := hT_gen ▸ isResolventPositive_generator_of_isPositive hT_pos
  have hT_growth : T.growthBound = spectralBound A := by
    refine le_antisymm ?_ (hT_gen ▸ T.spectralBound_generator_le_growthBound)
    refine ereal_le_of_forall_lt_coe fun μ hμ ↦ ?_
    rcases le_or_gt lam₀ μ with hle | hlt_μ
    · exact (T.growthBound_le_of_hasGrowthBound hb₀).trans (EReal.coe_le_coe_iff.mpr hle)
    · have hray_μ : ∀ lam : ℝ, μ ≤ lam →
          lam ∈ A.resolventSet ∧ ∀ x : X, 0 ≤ x → 0 ≤ A.resolvent lam x :=
        fun lam hle ↦ hA_pos.mem_resolventSet_and_resolvent_nonneg
          (hμ.trans_le (EReal.coe_le_coe_iff.mpr hle))
      have hlow_μ : ∀ x : X, 0 ≤ x → c * ‖x‖ ≤ ‖A.resolvent μ x‖ := fun x hx ↦ by
        obtain ⟨h0_lam₀, hle_μ⟩ := hA_pos.resolvent_antitone hμ hlt_μ.le hx
        exact (hlow x hx).trans (norm_le_norm_of_nonneg_of_le h0_lam₀ hle_μ)
      obtain ⟨S, hS_gen, hb_μ⟩ := TauCeti.Semigroups.hilleYosida_generation
        (X := X) (A := A) (M := max 1 (‖A.resolvent μ‖ / c)) (omega := μ) (le_max_left _ _)
        (fun lam hlt ↦ (hray_μ lam hlt.le).1)
        (fun n _ lam hlt ↦ norm_resolvent_pow_le_of_lower_bound (hray_μ μ le_rfl).1
          (hray_μ μ le_rfl).2 hc hlow_μ hlt (hray_μ lam hlt.le).1 (hray_μ lam hlt.le).2 n)
        hdense
      have hST : S = T := StronglyContinuousSemigroup.eq_of_generator_eq (hS_gen.trans hT_gen.symm)
      exact T.growthBound_le_of_hasGrowthBound (hST ▸ hb_μ)
  refine ⟨T, hT_gen, hT_pos, hT_growth, ?_, fun S hS ↦
    StronglyContinuousSemigroup.eq_of_generator_eq (hS.trans hT_gen.symm)⟩
  rw [hasSpectrumDeterminedGrowth_iff, hT_growth, ← hT_gen,
    spectralBound_eq_complexSpectralBound_of_isPositive hT_pos]

/-- **Arendt's generation theorem (`IsResolventPositive` form)**: if `A` is densely defined and
resolvent positive on a Banach lattice `X`, and satisfies `c * ‖x‖ ≤ ‖A.resolvent lam₀ x‖` on
`X_+` (`c > 0`) at a single point `lam₀` with `spectralBound A < lam₀`, then `A` generates a
unique `C₀`-semigroup `T`, which is positive and has spectrum-determined growth. -/
theorem arendt_positive_semigroup_of_isResolventPositive_lower_bound {A : X →ₗ.[ℝ] X}
    {lam₀ c : ℝ} (hdense : Dense (A.domain : Set X)) (hpos : IsResolventPositive A)
    (hlam₀ : spectralBound A < (lam₀ : EReal)) (hc : 0 < c)
    (hlow : ∀ x : X, 0 ≤ x → c * ‖x‖ ≤ ‖A.resolvent lam₀ x‖) :
    ∃ T : StronglyContinuousSemigroup X,
      T.generator = A ∧ T.IsPositive ∧ T.growthBound = spectralBound A ∧
      HasSpectrumDeterminedGrowth T ∧
      ∀ S : StronglyContinuousSemigroup X, S.generator = A → S = T :=
  arendt_positive_semigroup_of_resolvent_lower_bound hdense
    (fun _ hle ↦ hpos.mem_resolventSet_and_resolvent_nonneg
      (hlam₀.trans_le (EReal.coe_le_coe_iff.mpr hle)))
    hc hlow

/-- **Propagation of point-dependent cone resolvent lower bounds across `(spectralBound A, ∞)`**:
a cone lower bound at `lam₀ > spectralBound A` yields a positive lower bound `c_lam > 0` at every
`lam > spectralBound A`. -/
theorem exists_resolvent_lower_bound_of_spectralBound_lt {A : X →ₗ.[ℝ] X} {lam₀ c lam : ℝ}
    (hpos : IsResolventPositive A) (hlam₀ : spectralBound A < (lam₀ : EReal))
    (hc : 0 < c) (hlow : ∀ x : X, 0 ≤ x → c * ‖x‖ ≤ ‖A.resolvent lam₀ x‖)
    (hlam : spectralBound A < (lam : EReal)) :
    ∃ c_lam : ℝ, 0 < c_lam ∧ ∀ x : X, 0 ≤ x → c_lam * ‖x‖ ≤ ‖A.resolvent lam x‖ := by
  rcases le_or_gt lam lam₀ with hle | hgt
  · refine ⟨c, hc, fun x hx ↦ ?_⟩
    obtain ⟨h0_lam₀, hanti⟩ := hpos.resolvent_antitone hlam hle hx
    exact (hlow x hx).trans (norm_le_norm_of_nonneg_of_le h0_lam₀ hanti)
  · have hlam₀_res := (hpos.mem_resolventSet_and_resolvent_nonneg hlam₀).1
    have hlam_res := (hpos.mem_resolventSet_and_resolvent_nonneg hlam).1
    have hsub_pos : 0 < lam - lam₀ := sub_pos.mpr hgt
    set denom : ℝ := 1 + (lam - lam₀) * ‖A.resolvent lam₀‖
    have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
    refine ⟨c / denom, div_pos hc hdenom_pos, fun x hx ↦ ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
    have hid : A.resolvent lam₀ x =
        A.resolvent lam x + (lam - lam₀) • A.resolvent lam₀ (A.resolvent lam x) :=
      eq_add_of_sub_eq' (LinearPMap.resolvent_sub_resolvent_apply hlam₀_res hlam_res x)
    calc c * ‖x‖
        ≤ ‖A.resolvent lam₀ x‖ := hlow x hx
      _ ≤ ‖A.resolvent lam x‖ + ‖(lam - lam₀) • A.resolvent lam₀ (A.resolvent lam x)‖ := by
          rw [hid]; exact norm_add_le _ _
      _ ≤ ‖A.resolvent lam x‖ + (lam - lam₀) * (‖A.resolvent lam₀‖ * ‖A.resolvent lam x‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsub_pos]
          exact add_le_add_right
            (mul_le_mul_of_nonneg_left ((A.resolvent lam₀).le_opNorm _) hsub_pos.le) _
      _ = ‖A.resolvent lam x‖ * denom := by dsimp [denom]; ring

omit [PosSMulMono ℝ X] in
/-- **Sharpness counterexample (impossibility of a `lam`-uniform cone resolvent lower bound)**:
on any nontrivial Banach lattice `X`, for *every* `C₀`-semigroup `T` and *every* `lam₀ : ℝ`,
there is no single constant `c > 0` satisfying `c * ‖x‖ ≤ ‖T.generator.resolvent lam x‖` for all
`lam ≥ lam₀` and `0 ≤ x`, because `‖R(lam, A)‖ = O(1 / lam) → 0` as `lam → +∞`. -/
theorem not_exists_uniform_resolvent_lower_bound_of_nontrivial [Nontrivial X]
    (T : StronglyContinuousSemigroup X) (lam₀ : ℝ) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ lam : ℝ, lam₀ ≤ lam →
      ∀ x : X, 0 ≤ x → c * ‖x‖ ≤ ‖T.generator.resolvent lam x‖ := by
  rintro ⟨c, hc, hlow⟩
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  let x : X := |x₀|
  have hx_nn : 0 ≤ x := abs_nonneg x₀
  have hx_pos : 0 < ‖x‖ := by rw [norm_abs_eq_norm]; exact norm_pos_iff.mpr hx₀
  obtain ⟨ω, M, hb⟩ := T.existsGrowthBound
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  set lam : ℝ := max lam₀ (ω + 2 * M / c) + 1
  have hlam₀ : lam₀ ≤ lam := by dsimp [lam]; linarith [le_max_left lam₀ (ω + 2 * M / c)]
  have hlam_gt : ω + 2 * M / c < lam := by
    dsimp [lam]; linarith [le_max_right lam₀ (ω + 2 * M / c)]
  have hω_lt : ω < lam := by linarith [div_pos (mul_pos two_pos hM_pos) hc]
  have hlower : c * ‖x‖ ≤ ‖T.generator.resolvent lam x‖ := hlow lam hlam₀ x hx_nn
  have hupper : ‖T.generator.resolvent lam x‖ ≤ (M / (lam - ω)) * ‖x‖ :=
    ((T.generator.resolvent lam).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (T.norm_generator_resolvent_le hb hω_lt) hx_pos.le)
  have hc_le : c ≤ M / (lam - ω) := le_of_mul_le_mul_right (hlower.trans hupper) hx_pos
  have hprod_le : c * (lam - ω) ≤ M := (le_div_iff₀ (sub_pos.mpr hω_lt)).mp hc_le
  have hprod_gt : 2 * M < c * (lam - ω) := by
    have hmul : 2 * M / c * c < (lam - ω) * c := by
      have h1 : 2 * M / c < lam - ω := by linarith
      exact mul_lt_mul_of_pos_right h1 hc
    rw [div_mul_cancel₀ _ hc.ne'] at hmul
    linarith [mul_comm c (lam - ω)]
  linarith

omit [PosSMulMono ℝ X] in
/-- **Direct refutation of literal Assumption `(A1)` (eq. `(3.4)`)**: on any nontrivial
Banach lattice `X`, no densely defined resolvent positive operator `A` can satisfy a
`lam`-uniform cone resolvent lower bound `c * ‖x‖ ≤ ‖A.resolvent lam x‖` for all `lam ≥ lam₀`
and `0 ≤ x` with `lam₀ > s(A)` and `c > 0`. -/
theorem not_exists_uniform_resolvent_lower_bound_of_isResolventPositive [Nontrivial X]
    [PosSMulMono ℝ X] {A : X →ₗ.[ℝ] X}
    (hdense : Dense (A.domain : Set X)) (hpos : IsResolventPositive A) :
    ¬ ∃ lam₀ c : ℝ, spectralBound A < (lam₀ : EReal) ∧ 0 < c ∧
      ∀ lam : ℝ, lam₀ ≤ lam → ∀ x : X, 0 ≤ x → c * ‖x‖ ≤ ‖A.resolvent lam x‖ := by
  rintro ⟨lam₀, c, hlam₀, hc, hlow⟩
  obtain ⟨T, hgen, -, -, -, -⟩ :=
    arendt_positive_semigroup_of_isResolventPositive_lower_bound
      hdense hpos hlam₀ hc (hlow lam₀ le_rfl)
  refine not_exists_uniform_resolvent_lower_bound_of_nontrivial T lam₀ ⟨c, hc, ?_⟩
  intro lam hlam x hx
  rw [hgen]
  exact hlow lam hlam x hx

end ArendtGeneration

end Papers.arxiv_2604_11031

end
