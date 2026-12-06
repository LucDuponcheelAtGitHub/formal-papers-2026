module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesc Molina, Albert Guillen i Fabregas,
   "Mismatch Capacity under Stochastic Decoding", arXiv:2604.17964 (v1),
   https://arxiv.org/abs/2604.17964. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_17964.CapacityAndExpectation
public import Papers.arxiv_2604_17964.DMCRates
public import PaperLib.Probability.Concentration.Hoeffding

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Product-Space Block Padding, Concentration, and i.i.d. Achievability for DMCs

Formalizes the `(m * k + r)` block-padding equivalence `blockPadEquiv` and `padBlockPMF` (which
cancels the remainder coordinates `n % k` identically inside `tiltedMismatchInfoDensity`),
product-distribution factorization of `tiltedMismatchDenom` and `tiltedMismatchInfoDensity`,
finite-alphabet `PMF.pi` Hoeffding and Chebyshev concentration bounds, fixed-`k` i.i.d. GMI
achievability (`gmiCapacity_le_mismatchCapacity`), and slowly growing `k_n = o(n)` i.i.d.
achievability (Section 4.C, Observation 1) from Molina and Guillén i Fàbregas
(`arXiv:2604.17964v1`).

## Main declarations

- `Papers.arxiv_2604_17964.blockPadIdxEquiv`,
  `Papers.arxiv_2604_17964.blockPadEquiv`, `Papers.arxiv_2604_17964.padBlockPMF`.
- `Papers.arxiv_2604_17964.tiltedMismatchDenom_padBlockPMF`,
  `Papers.arxiv_2604_17964.tiltedMismatchInfoDensity_padBlockPMF`,
  `Papers.arxiv_2604_17964.probLe_padBlockPMF`.
- `Papers.arxiv_2604_17964.tiltedMismatchInfoDensity_pi`,
  `Papers.arxiv_2604_17964.pmf_pi_hoeffding_le`,
  `Papers.arxiv_2604_17964.pmf_pi_chebyshev_le`.
- `Papers.arxiv_2604_17964.gmiRate_le_mismatchCapacity`,
  `Papers.arxiv_2604_17964.gmiCapacity_le_mismatchCapacity`,
  `Papers.arxiv_2604_17964.IsBlockIIDAchievableRate`,
  `Papers.arxiv_2604_17964.isStochAchievableRate_of_iid_o_n`.

## Source correspondence

In `TIT_vsub.tex`:
- Theorem 4 (Eq. (93)): `gmiRate_le_mismatchCapacity`,
  `gmiCapacity_le_mismatchCapacity`.
- Section 4.C Observation 1 (`k_n = o(n)` i.i.d. scaling): `IsBlockIIDAchievableRate`,
  `isStochAchievableRate_of_iid_o_n`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_17964

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

/-! ### Block-padding equivalences and remainder cancellation -/

section BlockPadding

variable {α X Y : Type*}

private lemma div_mul_add_mod_eq (k n : ℕ) : (n / k) * k + n % k = n := by
  rw [mul_comm]; exact Nat.div_add_mod n k

/-- Index bijection `((Fin (n / k) × Fin k) ⊕ Fin (n % k)) ≃ Fin n`. -/
@[nolint defsWithUnderscore]
def blockPadIdxEquiv (k n : ℕ) : (Fin (n / k) × Fin k) ⊕ Fin (n % k) ≃ Fin n :=
  ((finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).trans
    (finCongr (div_mul_add_mod_eq k n))

/-- Vector bijection `((Fin (n / k) → Fin k → α) × (Fin (n % k) → α)) ≃ (Fin n → α)`. -/
@[nolint defsWithUnderscore]
def blockPadEquiv (k n : ℕ) (α : Type*) :
    ((Fin (n / k) → Fin k → α) × (Fin (n % k) → α)) ≃ (Fin n → α) where
  toFun uv t := Sum.elim (fun ij ↦ uv.1 ij.1 ij.2) uv.2 ((blockPadIdxEquiv k n).symm t)
  invFun w :=
    (fun i j ↦ w (blockPadIdxEquiv k n (.inl (i, j))),
     fun r ↦ w (blockPadIdxEquiv k n (.inr r)))
  left_inv uv := by ext <;> simp
  right_inv w := by
    ext t
    rcases h : (blockPadIdxEquiv k n).symm t with ij | r
    · simp [(blockPadIdxEquiv k n).symm_apply_eq.mp h]
    · simp [(blockPadIdxEquiv k n).symm_apply_eq.mp h]

/-- Evaluation of `blockPadEquiv` at an `.inl` block coordinate. -/
@[simp] theorem blockPadEquiv_inl (k n : ℕ) (α : Type*)
    (u : Fin (n / k) → Fin k → α) (v : Fin (n % k) → α) (i : Fin (n / k)) (j : Fin k) :
    blockPadEquiv k n α (u, v) (blockPadIdxEquiv k n (.inl (i, j))) = u i j := by
  simp [blockPadEquiv]

/-- Evaluation of `blockPadEquiv` at an `.inr` remainder coordinate. -/
@[simp] theorem blockPadEquiv_inr (k n : ℕ) (α : Type*)
    (u : Fin (n / k) → Fin k → α) (v : Fin (n % k) → α) (r : Fin (n % k)) :
    blockPadEquiv k n α (u, v) (blockPadIdxEquiv k n (.inr r)) = v r := by
  simp [blockPadEquiv]

/-- Splitting a product over `Fin n` into `n / k` blocks of length `k` and a length-`n % k`
remainder. -/
theorem prod_blockPadEquiv {M : Type*} [CommMonoid M] (k n : ℕ) (f : Fin n → M) :
    (∏ t : Fin n, f t) =
      (∏ i : Fin (n / k), ∏ j : Fin k, f (blockPadIdxEquiv k n (.inl (i, j)))) *
        ∏ r : Fin (n % k), f (blockPadIdxEquiv k n (.inr r)) := by
  rw [← (blockPadIdxEquiv k n).prod_comp, Fintype.prod_sum_type, Fintype.prod_prod_type]

/-- `dmcExtend n W` factorizes across `blockPadEquiv k n`. -/
theorem dmcExtend_blockPadEquiv (k n : ℕ) (W : DiscreteChannel X Y)
    (x_blk : Fin (n / k) → Fin k → X) (x_rem : Fin (n % k) → X)
    (y_blk : Fin (n / k) → Fin k → Y) (y_rem : Fin (n % k) → Y) :
    dmcExtend n W (blockPadEquiv k n X (x_blk, x_rem)) (blockPadEquiv k n Y (y_blk, y_rem)) =
      dmcExtend (n / k) (dmcExtend k W) x_blk y_blk * dmcExtend (n % k) W x_rem y_rem := by
  simp only [dmcExtend_apply, PMF.pi_apply]
  rw [prod_blockPadEquiv k n]
  simp

/-- `prodMetric n q` factorizes across `blockPadEquiv k n`. -/
theorem prodMetric_blockPadEquiv (k n : ℕ) (q : StochasticMetric X Y)
    (x_blk : Fin (n / k) → Fin k → X) (x_rem : Fin (n % k) → X)
    (y_blk : Fin (n / k) → Fin k → Y) (y_rem : Fin (n % k) → Y) :
    prodMetric n q (blockPadEquiv k n X (x_blk, x_rem)) (blockPadEquiv k n Y (y_blk, y_rem)) =
      prodMetric (n / k) (prodMetric k q) x_blk y_blk * prodMetric (n % k) q x_rem y_rem := by
  simp only [prodMetric_apply]
  rw [prod_blockPadEquiv k n]
  simp

/-- `n`-letter input PMF obtained by distributing `P_blk` on `n / k` blocks of length `k` and
fixing the remaining `n % k` coordinates deterministically to `x₀`. -/
@[nolint defsWithUnderscore]
def padBlockPMF (k n : ℕ) (x₀ : X) (P_blk : PMF (Fin (n / k) → Fin k → X)) :
    PMF (Fin n → X) :=
  (P_blk.prod (PMF.pure (fun _ : Fin (n % k) ↦ x₀))).map (blockPadEquiv k n X)

/-- Definitional unfolding of `padBlockPMF`. -/
theorem padBlockPMF_def (k n : ℕ) (x₀ : X) (P_blk : PMF (Fin (n / k) → Fin k → X)) :
    padBlockPMF k n x₀ P_blk =
      (P_blk.prod (PMF.pure (fun _ : Fin (n % k) ↦ x₀))).map (blockPadEquiv k n X) := by
  rfl

/-- Pointwise evaluation of `padBlockPMF` on the canonical padded input
`blockPadEquiv k n X (x_blk, fun _ ↦ x₀)`. -/
@[simp] theorem padBlockPMF_apply_self (k n : ℕ) (x₀ : X)
    (P_blk : PMF (Fin (n / k) → Fin k → X)) (x_blk : Fin (n / k) → Fin k → X) :
    padBlockPMF k n x₀ P_blk (blockPadEquiv k n X (x_blk, fun _ : Fin (n % k) ↦ x₀)) =
      P_blk x_blk := by
  classical
  rw [padBlockPMF_def, PMF.map_apply, tsum_eq_single (x_blk, fun _ : Fin (n % k) ↦ x₀)]
  · simp [PMF.prod_apply, PMF.pure_apply]
  · rintro ⟨a, b⟩ hab
    simp only [Equiv.apply_eq_iff_eq]
    rw [ite_eq_right_iff]
    intro heq
    exact False.elim (hab heq.symm)

/-- Pointwise vanishing of `padBlockPMF` when the remainder coordinates differ from `x₀`. -/
theorem padBlockPMF_apply_of_ne (k n : ℕ) (x₀ : X)
    (P_blk : PMF (Fin (n / k) → Fin k → X)) (x_blk : Fin (n / k) → Fin k → X)
    {x_rem : Fin (n % k) → X} (hx : x_rem ≠ fun _ : Fin (n % k) ↦ x₀) :
    padBlockPMF k n x₀ P_blk (blockPadEquiv k n X (x_blk, x_rem)) = 0 := by
  classical
  rw [padBlockPMF_def, PMF.map_apply, tsum_eq_single (x_blk, x_rem)]
  · simp [PMF.prod_apply, PMF.pure_apply, hx]
  · rintro ⟨a, b⟩ hab
    simp only [Equiv.apply_eq_iff_eq]
    rw [ite_eq_right_iff]
    intro heq
    exact False.elim (hab heq.symm)

/-- Pointwise evaluation of `padBlockPMF` on `blockPadEquiv k n X (x_blk, x_rem)`. -/
@[simp] theorem padBlockPMF_apply [DecidableEq X] (k n : ℕ) (x₀ : X)
    (P_blk : PMF (Fin (n / k) → Fin k → X))
    (x_blk : Fin (n / k) → Fin k → X) (x_rem : Fin (n % k) → X) :
    padBlockPMF k n x₀ P_blk (blockPadEquiv k n X (x_blk, x_rem)) =
      if x_rem = fun _ : Fin (n % k) ↦ x₀ then P_blk x_blk else 0 := by
  by_cases h : x_rem = fun _ : Fin (n % k) ↦ x₀
  · subst h; simp
  · simp [padBlockPMF_apply_of_ne k n x₀ P_blk x_blk h, h]

private lemma ennreal_finset_prod_rpow {ι : Type*} (t : Finset ι) (f : ι → ℝ≥0) (s : ℝ) :
    ((∏ i ∈ t, (f i : ℝ≥0∞))) ^ s = ∏ i ∈ t, (f i : ℝ≥0∞) ^ s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t' hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      ENNReal.mul_rpow_of_ne_top ENNReal.coe_ne_top
        (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.coe_ne_top), ih]

/-- `tiltedMismatchDenom` under `padBlockPMF` factors out the remainder term
`(prodMetric (n % k) q (fun _ ↦ x₀) y_rem) ^ s`. -/
theorem tiltedMismatchDenom_padBlockPMF (k n : ℕ) (x₀ : X)
    (P_blk : PMF (Fin (n / k) → Fin k → X)) (q : StochasticMetric X Y) (s : ℝ)
    (y_blk : Fin (n / k) → Fin k → Y) (y_rem : Fin (n % k) → Y) :
    tiltedMismatchDenom (padBlockPMF k n x₀ P_blk) (prodMetric n q) s
        (blockPadEquiv k n Y (y_blk, y_rem)) =
      tiltedMismatchDenom P_blk (prodMetric (n / k) (prodMetric k q)) s y_blk *
        (prodMetric (n % k) q (fun _ : Fin (n % k) ↦ x₀) y_rem : ℝ≥0∞) ^ s := by
  rw [tiltedMismatchDenom_def, ← (blockPadEquiv k n X).tsum_eq, tsum_prod']
  have hrow : ∀ x_blk : Fin (n / k) → Fin k → X,
      (∑' x_rem : Fin (n % k) → X,
        padBlockPMF k n x₀ P_blk (blockPadEquiv k n X (x_blk, x_rem)) *
          (prodMetric n q (blockPadEquiv k n X (x_blk, x_rem))
            (blockPadEquiv k n Y (y_blk, y_rem)) : ℝ≥0∞) ^ s) =
      (P_blk x_blk * (prodMetric (n / k) (prodMetric k q) x_blk y_blk : ℝ≥0∞) ^ s) *
        (prodMetric (n % k) q (fun _ : Fin (n % k) ↦ x₀) y_rem : ℝ≥0∞) ^ s := fun x_blk ↦ by
    rw [tsum_eq_single (fun _ : Fin (n % k) ↦ x₀)]
    · rw [padBlockPMF_apply_self, prodMetric_blockPadEquiv, ENNReal.coe_mul,
        ENNReal.mul_rpow_of_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top, mul_assoc]
    · intro x_rem hx_rem
      rw [padBlockPMF_apply_of_ne k n x₀ P_blk x_blk hx_rem, zero_mul]
  simp_rw [hrow, ENNReal.tsum_mul_right, ← tiltedMismatchDenom_def]

private lemma prodMetric_pos_of_dmcExtend_ne_zero' (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y)
    {m : ℕ} {x : Fin m → X} {y : Fin m → Y} (hw : dmcExtend m W x y ≠ 0) :
    0 < prodMetric m q x y := by
  rw [dmcExtend_apply, PMF.pi_apply, Finset.prod_ne_zero_iff] at hw
  rw [prodMetric_apply]
  exact Finset.prod_pos fun i hi ↦ hq_pos (x i) (y i) (hw i hi)

/-- On the joint support, `tiltedMismatchInfoDensity` under `padBlockPMF` cancels the padded
remainder `n % k` identically. -/
theorem tiltedMismatchInfoDensity_padBlockPMF (k n : ℕ) (x₀ : X)
    (P_blk : PMF (Fin (n / k) → Fin k → X)) (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) {s : ℝ}
    (x_blk : Fin (n / k) → Fin k → X) (y_blk : Fin (n / k) → Fin k → Y)
    (y_rem : Fin (n % k) → Y)
    (hw_rem : dmcExtend (n % k) W (fun _ : Fin (n % k) ↦ x₀) y_rem ≠ 0) :
    tiltedMismatchInfoDensity (padBlockPMF k n x₀ P_blk) (prodMetric n q) s
        (blockPadEquiv k n X (x_blk, fun _ : Fin (n % k) ↦ x₀))
        (blockPadEquiv k n Y (y_blk, y_rem)) =
      tiltedMismatchInfoDensity P_blk (prodMetric (n / k) (prodMetric k q)) s x_blk y_blk := by
  have hq_rem_pos : 0 < prodMetric (n % k) q (fun _ ↦ x₀) y_rem :=
    prodMetric_pos_of_dmcExtend_ne_zero' W q hq_pos hw_rem
  have hc0 : (prodMetric (n % k) q (fun _ ↦ x₀) y_rem : ℝ≥0∞) ^ s ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.coe_pos.mpr hq_rem_pos) ENNReal.coe_ne_top).ne'
  have hctop : (prodMetric (n % k) q (fun _ ↦ x₀) y_rem : ℝ≥0∞) ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero (ENNReal.coe_ne_zero.mpr hq_rem_pos.ne') ENNReal.coe_ne_top
  rw [tiltedMismatchInfoDensity_def, tiltedMismatchInfoDensity_def,
    prodMetric_blockPadEquiv, ENNReal.coe_mul,
    ENNReal.mul_rpow_of_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top,
    tiltedMismatchDenom_padBlockPMF,
    ENNReal.mul_div_mul_right _ _ hc0 hctop]

/-- Tail probability of normalized tilted mismatched density under `padBlockPMF` reduces identically
to the tail probability over the `n / k` blocks of length `k`. -/
theorem probLe_padBlockPMF (k n : ℕ) (x₀ : X)
    (P_blk : PMF (Fin (n / k) → Fin k → X)) (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y)
    (s : ℝ) (α : ℝ) :
    probLe (channelJointPMF (padBlockPMF k n x₀ P_blk) (dmcExtend n W))
        (fun z ↦ ((n : ℝ)⁻¹ : EReal) *
          tiltedMismatchInfoDensity (padBlockPMF k n x₀ P_blk) (prodMetric n q) s z.1 z.2)
        α =
      probLe (channelJointPMF P_blk (dmcExtend (n / k) (dmcExtend k W)))
        (fun z ↦ ((n : ℝ)⁻¹ : EReal) *
          tiltedMismatchInfoDensity P_blk (prodMetric (n / k) (prodMetric k q)) s z.1 z.2)
        α := by
  classical
  rw [probLe_def, probLe_def, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  congr 1
  let e : ((Fin (n / k) → Fin k → X) × (Fin (n % k) → X)) ×
      ((Fin (n / k) → Fin k → Y) × (Fin (n % k) → Y)) ≃ (Fin n → X) × (Fin n → Y) :=
    (blockPadEquiv k n X).prodCongr (blockPadEquiv k n Y)
  rw [← e.tsum_eq, tsum_prod', tsum_prod']
  have houter : ∀ x_blk : Fin (n / k) → Fin k → X,
      (∑' x_rem : Fin (n % k) → X, ∑' z_y : (Fin (n / k) → Fin k → Y) × (Fin (n % k) → Y),
        {z | ((n : ℝ)⁻¹ : EReal) *
            tiltedMismatchInfoDensity (padBlockPMF k n x₀ P_blk) (prodMetric n q) s z.1 z.2 ≤
            (α : EReal)}.indicator
          (⇑(channelJointPMF (padBlockPMF k n x₀ P_blk) (dmcExtend n W)))
          (e ((x_blk, x_rem), z_y))) =
      ∑' y_blk : Fin (n / k) → Fin k → Y,
        {z | ((n : ℝ)⁻¹ : EReal) *
            tiltedMismatchInfoDensity P_blk (prodMetric (n / k) (prodMetric k q)) s z.1 z.2 ≤
            (α : EReal)}.indicator
          (⇑(channelJointPMF P_blk (dmcExtend (n / k) (dmcExtend k W)))) (x_blk, y_blk) := by
    intro x_blk
    rw [tsum_eq_single (fun _ : Fin (n % k) ↦ x₀)]
    · rw [tsum_prod']
      refine tsum_congr fun y_blk ↦ ?_
      have hy_rem : ∀ y_rem : Fin (n % k) → Y,
          {z | ((n : ℝ)⁻¹ : EReal) *
              tiltedMismatchInfoDensity (padBlockPMF k n x₀ P_blk) (prodMetric n q) s
                z.1 z.2 ≤ (α : EReal)}.indicator
            (⇑(channelJointPMF (padBlockPMF k n x₀ P_blk) (dmcExtend n W)))
            (e ((x_blk, fun _ ↦ x₀), (y_blk, y_rem))) =
          {z | ((n : ℝ)⁻¹ : EReal) *
              tiltedMismatchInfoDensity P_blk (prodMetric (n / k) (prodMetric k q)) s z.1 z.2 ≤
              (α : EReal)}.indicator
            (⇑(channelJointPMF P_blk (dmcExtend (n / k) (dmcExtend k W)))) (x_blk, y_blk) *
            dmcExtend (n % k) W (fun _ ↦ x₀) y_rem := fun y_rem ↦ by
        by_cases hw_rem : dmcExtend (n % k) W (fun _ ↦ x₀) y_rem = 0
        · have h0 : channelJointPMF (padBlockPMF k n x₀ P_blk) (dmcExtend n W)
              (e ((x_blk, fun _ ↦ x₀), (y_blk, y_rem))) = 0 := by
            simp only [e, Equiv.prodCongr_apply, Prod.map_apply]
            rw [channelJointPMF_apply, dmcExtend_blockPadEquiv, hw_rem, mul_zero, mul_zero]
          rw [Set.indicator_apply, h0, hw_rem, mul_zero]
          split_ifs <;> rfl
        · have heq_dens : ((n : ℝ)⁻¹ : EReal) *
              tiltedMismatchInfoDensity (padBlockPMF k n x₀ P_blk) (prodMetric n q) s
                (e ((x_blk, fun _ ↦ x₀), (y_blk, y_rem))).1
                (e ((x_blk, fun _ ↦ x₀), (y_blk, y_rem))).2 =
              ((n : ℝ)⁻¹ : EReal) *
                tiltedMismatchInfoDensity P_blk (prodMetric (n / k) (prodMetric k q)) s
                  x_blk y_blk := by
            exact congrArg (((n : ℝ)⁻¹ : EReal) * ·)
              (tiltedMismatchInfoDensity_padBlockPMF k n x₀ P_blk W q hq_pos x_blk y_blk y_rem
                hw_rem)
          have hjoint_eq :
              channelJointPMF (padBlockPMF k n x₀ P_blk) (dmcExtend n W)
                (e ((x_blk, fun _ ↦ x₀), (y_blk, y_rem))) =
              channelJointPMF P_blk (dmcExtend (n / k) (dmcExtend k W)) (x_blk, y_blk) *
                dmcExtend (n % k) W (fun _ ↦ x₀) y_rem := by
            simp only [e, Equiv.prodCongr_apply, Prod.map_apply]
            rw [channelJointPMF_apply, padBlockPMF_apply_self, dmcExtend_blockPadEquiv,
              channelJointPMF_apply, mul_assoc]
          by_cases hmem : ((n : ℝ)⁻¹ : EReal) *
              tiltedMismatchInfoDensity P_blk (prodMetric (n / k) (prodMetric k q)) s
                x_blk y_blk ≤ (α : EReal)
          · have hmem' : ((n : ℝ)⁻¹ : EReal) *
                tiltedMismatchInfoDensity (padBlockPMF k n x₀ P_blk) (prodMetric n q) s
                  (e ((x_blk, fun _ ↦ x₀), (y_blk, y_rem))).1
                  (e ((x_blk, fun _ ↦ x₀), (y_blk, y_rem))).2 ≤ (α : EReal) :=
              heq_dens ▸ hmem
            rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem, hjoint_eq]
          · have hmem' : ¬ ((n : ℝ)⁻¹ : EReal) *
                tiltedMismatchInfoDensity (padBlockPMF k n x₀ P_blk) (prodMetric n q) s
                  (e ((x_blk, fun _ ↦ x₀), (y_blk, y_rem))).1
                  (e ((x_blk, fun _ ↦ x₀), (y_blk, y_rem))).2 ≤ (α : EReal) :=
              heq_dens ▸ hmem
            rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem, zero_mul]
      simp_rw [hy_rem, ENNReal.tsum_mul_left,
        (dmcExtend (n % k) W (fun _ : Fin (n % k) ↦ x₀)).tsum_coe, mul_one]
    · intro x_rem hx_rem
      refine tsum_eq_zero_iff.mpr fun z_y ↦ ?_
      have h0 : channelJointPMF (padBlockPMF k n x₀ P_blk) (dmcExtend n W)
          (e ((x_blk, x_rem), z_y)) = 0 := by
        simp only [e, Equiv.prodCongr_apply, Prod.map_apply]
        rw [channelJointPMF_apply, padBlockPMF_apply_of_ne k n x₀ P_blk x_blk hx_rem, zero_mul]
      rw [Set.indicator_apply, h0]; split_ifs <;> rfl
  rw [tsum_prod']
  exact tsum_congr houter

end BlockPadding

/-! ### Product-distribution density factorization and `PMF.pi` concentration -/

section ProductConcentration

variable {α X Y : Type*}

private lemma ennreal_prod_div_eq {ι : Type*} (t : Finset ι) (a b : ι → ℝ≥0∞)
    (hb0 : ∀ i ∈ t, b i ≠ 0) (hbtop : ∀ i ∈ t, b i ≠ ⊤) :
    (∏ i ∈ t, a i) / ∏ i ∈ t, b i = ∏ i ∈ t, a i / b i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    have hbi0 := hb0 i (Finset.mem_insert_self i s)
    have hbitop := hbtop i (Finset.mem_insert_self i s)
    have hbs0 : ∏ j ∈ s, b j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hb0 j (Finset.mem_insert_of_mem hj)
    have hbstop : ∏ j ∈ s, b j ≠ ⊤ :=
      ENNReal.prod_ne_top fun j hj ↦ hbtop j (Finset.mem_insert_of_mem hj)
    have hprod_div : (a i * ∏ j ∈ s, a j) / (b i * ∏ j ∈ s, b j) =
        (a i / b i) * ((∏ j ∈ s, a j) / ∏ j ∈ s, b j) := by
      simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hbi0) (Or.inl hbitop)]
      ring
    rw [hprod_div, ih (fun j hj ↦ hb0 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hbtop j (Finset.mem_insert_of_mem hj))]

private lemma tiltedMismatchDenom_pi [Finite α] {β : Type*} {m : ℕ} (P : PMF α)
    (q : StochasticMetric α β) (s : ℝ) (y : Fin m → β) :
    tiltedMismatchDenom (PMF.pi (fun _ : Fin m ↦ P)) (prodMetric m q) s y =
      ∏ i : Fin m, tiltedMismatchDenom P q s (y i) := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [tiltedMismatchDenom_def]
  have hpt : ∀ x : Fin m → α,
      PMF.pi (fun _ : Fin m ↦ P) x * (prodMetric m q x y : ℝ≥0∞) ^ s =
        ∏ i : Fin m, (P (x i) * (q (x i) (y i) : ℝ≥0∞) ^ s) := fun x ↦ by
    rw [PMF.pi_apply, prodMetric_apply, ENNReal.ofNNReal_finsetProd,
      ennreal_finset_prod_rpow Finset.univ (fun i ↦ q (x i) (y i)) s, ← Finset.prod_mul_distrib]
  simp_rw [hpt, tsum_fintype, tiltedMismatchDenom_def, tsum_fintype]
  exact (Fintype.prod_sum fun (i : Fin m) (x_i : α) ↦ P x_i * (q x_i (y i) : ℝ≥0∞) ^ s).symm

/-- On the joint support, `tiltedMismatchInfoDensity` of an `m`-fold i.i.d. distribution
`P_k^{⊗ m}` equals the sum of blockwise `gmiIntegrand` values. -/
theorem tiltedMismatchInfoDensity_pi [Fintype X] {k : ℕ} (P_k : PMF (Fin k → X))
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) {s : ℝ} (hs : 0 < s) (m : ℕ)
    {x : Fin m → Fin k → X} {y : Fin m → Fin k → Y}
    (hjoint : PMF.pi (fun _ : Fin m ↦ P_k) x * dmcExtend m (dmcExtend k W) x y ≠ 0) :
    tiltedMismatchInfoDensity (PMF.pi fun _ : Fin m ↦ P_k) (prodMetric m (prodMetric k q)) s x y =
      ((∑ i : Fin m, gmiIntegrand P_k (dmcExtend k W) (prodMetric k q) s (x i) (y i) : ℝ) :
        EReal) := by
  have hx0 : ∀ i : Fin m, P_k (x i) ≠ 0 := by
    have hpx := left_ne_zero_of_mul hjoint
    rw [PMF.pi_apply, Finset.prod_ne_zero_iff] at hpx
    exact fun i ↦ hpx i (Finset.mem_univ i)
  have hw0 : ∀ i : Fin m, dmcExtend k W (x i) (y i) ≠ 0 := by
    have hwx := right_ne_zero_of_mul hjoint
    rw [dmcExtend_apply, PMF.pi_apply, Finset.prod_ne_zero_iff] at hwx
    exact fun i ↦ hwx i (Finset.mem_univ i)
  have hden_eq : ∀ i : Fin m, tiltedMismatchDenom P_k (prodMetric k q) s (y i) =
      ENNReal.ofReal (∑ x' : Fin k → X, (P_k x').toReal * (prodMetric k q x' (y i) : ℝ) ^ s) :=
    fun i ↦ by
      rw [tiltedMismatchDenom_def, tsum_fintype,
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (Real.rpow_nonneg (NNReal.coe_nonneg _) s)]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (P_k.apply_ne_top x'),
        ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hs.le, ENNReal.ofReal_coe_nnreal]
  have hden_pos : ∀ i : Fin m,
      0 < ∑ x' : Fin k → X, (P_k x').toReal * (prodMetric k q x' (y i) : ℝ) ^ s := fun i ↦
    lt_of_lt_of_le
      (mul_pos (ENNReal.toReal_pos (hx0 i) (P_k.apply_ne_top (x i)))
        (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr
          (prodMetric_pos_of_dmcExtend_ne_zero' W q hq_pos (hw0 i))) s))
      (Finset.single_le_sum (f := fun x' ↦ (P_k x').toReal * (prodMetric k q x' (y i) : ℝ) ^ s)
        (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) s))
        (Finset.mem_univ (x i)))
  have hterm : ∀ i : Fin m,
      ((prodMetric k q (x i) (y i) : ℝ≥0∞) ^ s /
        tiltedMismatchDenom P_k (prodMetric k q) s (y i)) =
      ENNReal.ofReal (((prodMetric k q (x i) (y i) : ℝ) ^ s) /
        ∑ x' : Fin k → X, (P_k x').toReal * (prodMetric k q x' (y i) : ℝ) ^ s) := fun i ↦ by
    rw [hden_eq i, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hs.le,
      ENNReal.ofReal_div_of_pos (hden_pos i)]
  have hden_ne0 : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      tiltedMismatchDenom P_k (prodMetric k q) s (y i) ≠ 0 := fun i _ ↦ by
    rw [hden_eq i]; exact ENNReal.ofReal_ne_zero_iff.mpr (hden_pos i)
  have hden_netop : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      tiltedMismatchDenom P_k (prodMetric k q) s (y i) ≠ ⊤ := fun i _ ↦ by
    rw [hden_eq i]; exact ENNReal.ofReal_ne_top
  have hprod_eq : (prodMetric m (prodMetric k q) x y : ℝ≥0∞) ^ s /
        tiltedMismatchDenom (PMF.pi fun _ : Fin m ↦ P_k) (prodMetric m (prodMetric k q)) s y =
      ∏ i : Fin m, ((prodMetric k q (x i) (y i) : ℝ≥0∞) ^ s /
        tiltedMismatchDenom P_k (prodMetric k q) s (y i)) := by
    rw [tiltedMismatchDenom_pi, prodMetric_apply, ENNReal.ofNNReal_finsetProd,
      ennreal_finset_prod_rpow Finset.univ (fun i ↦ prodMetric k q (x i) (y i)) s]
    exact ennreal_prod_div_eq Finset.univ _ _ hden_ne0 hden_netop
  have hofReal_prod : ∏ i : Fin m, ((prodMetric k q (x i) (y i) : ℝ≥0∞) ^ s /
        tiltedMismatchDenom P_k (prodMetric k q) s (y i)) =
      ENNReal.ofReal (∏ i : Fin m, ((prodMetric k q (x i) (y i) : ℝ) ^ s) /
        ∑ x' : Fin k → X, (P_k x').toReal * (prodMetric k q x' (y i) : ℝ) ^ s) := by
    simp_rw [hterm]
    exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ div_nonneg
      (Real.rpow_nonneg (NNReal.coe_nonneg _) s)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_nonneg (NNReal.coe_nonneg _) s))).symm
  have hpos_i : ∀ i : Fin m, 0 < ((prodMetric k q (x i) (y i) : ℝ) ^ s) /
      ∑ x' : Fin k → X, (P_k x').toReal * (prodMetric k q x' (y i) : ℝ) ^ s := fun i ↦
    div_pos (Real.rpow_pos_of_pos
      (NNReal.coe_pos.mpr (prodMetric_pos_of_dmcExtend_ne_zero' W q hq_pos (hw0 i))) s)
      (hden_pos i)
  rw [tiltedMismatchInfoDensity_def, hprod_eq, hofReal_prod,
    ENNReal.log_ofReal_of_pos (Finset.prod_pos fun i _ ↦ hpos_i i),
    Real.log_prod fun i _ ↦ (hpos_i i).ne']
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gmiIntegrand_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (mul_ne_zero (hx0 i) (hw0 i))]

/-- `Measure.pi` of `PMF.toMeasure` equals `(PMF.pi ...).toMeasure` on countable discrete
spaces. -/
theorem toMeasure_pmfPi [Countable α] {m : ℕ} [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Fin m → PMF α) :
    (PMF.pi ν).toMeasure = Measure.pi (fun i ↦ (ν i).toMeasure) := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), PMF.pi_apply,
    Measure.pi_singleton]
  exact Finset.prod_congr rfl fun i _ ↦
    (PMF.toMeasure_apply_singleton (ν i) (x i) (measurableSet_singleton (x i))).symm

/-- Hoeffding lower-tail concentration for bounded empirical means under `PMF.pi` on a finite
alphabet. -/
theorem pmf_pi_hoeffding_le [Finite α] (ν : PMF α) (f : α → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ a, ν a ≠ 0 → |f a| ≤ B) {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ((PMF.pi fun _ : Fin m ↦ ν).toOuterMeasure
        {ω : Fin m → α | (m : ℝ)⁻¹ * ∑ i : Fin m, f (ω i) ≤
          (∑' a : α, (ν a).toReal * f a) - ε}).toReal ≤
      Real.exp (-2 * (m : ℝ) * ε ^ 2 / (2 * (B + 1)) ^ 2) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let P_m : Measure (Fin m → α) := Measure.pi (fun _ : Fin m ↦ ν.toMeasure)
  let Z : Fin m → (Fin m → α) → ℝ := fun i ω ↦ f (ω i)
  have h_indep : iIndepFun Z P_m :=
    iIndepFun_pi (X := fun _ ↦ f) fun _ ↦ (Measurable.of_discrete (f := f)).aemeasurable
  have h_meas : ∀ i, AEMeasurable (Z i) P_m :=
    fun i ↦ ((Measurable.of_discrete (f := f)).comp (measurable_pi_apply i)).aemeasurable
  have h_ae : ∀ i : Fin m, ∀ᵐ ω ∂P_m, Z i ω ∈ Set.Icc (-(B + 1)) (B + 1) := fun i ↦ by
    have hnull : P_m {ω | ν (ω i) = 0} = 0 := by
      have hmeas_s : MeasurableSet {ω : Fin m → α | ν (ω i) = 0} := .of_discrete
      dsimp only [P_m]
      rw [← toMeasure_pmfPi (fun _ : Fin m ↦ ν), PMF.toMeasure_apply _ hmeas_s, tsum_fintype]
      refine Finset.sum_eq_zero fun ω _ ↦ ?_
      by_cases h0 : ν (ω i) = 0
      · rw [Set.indicator_of_mem h0, PMF.pi_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i) h0
      · rw [Set.indicator_of_notMem h0]
    refine ae_iff.mpr (measure_mono_null (fun ω hω ↦ ?_) hnull)
    change ¬ Z i ω ∈ Set.Icc (-(B + 1)) (B + 1) at hω
    simp only [Z, Set.mem_Icc, not_and_or, not_le] at hω
    change ν (ω i) = 0
    by_contra hne
    have hbd := abs_le.mp (hB (ω i) hne)
    rcases hω with hlt | hgt <;> linarith
  have h_int : ∀ i : Fin m, ∫ ω, Z i ω ∂P_m = ∑' a : α, (ν a).toReal * f a := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ ν.toMeasure) i
    change ∫ ω, f (ω i) ∂P_m = _
    rw [← integral_map hmp.measurable.aemeasurable
      (Measurable.of_discrete (f := f)).aestronglyMeasurable, hmp.map_eq,
      integral_fintype Integrable.of_finite, tsum_fintype]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
      smul_eq_mul]
  have hhoeff := hoeffding_empiricalMean_le_neg_le h_indep h_meas h_ae
    (by linarith : -(B + 1) ≤ B + 1) hε.le
  have hset : {ω : Fin m → α | (m : ℝ)⁻¹ * ∑ i : Fin m, f (ω i) ≤
        (∑' a : α, (ν a).toReal * f a) - ε} =
      {ω : Fin m → α | (m : ℝ)⁻¹ * ∑ i : Fin m, (Z i ω - ∫ ω', Z i ω' ∂P_m) ≤ -ε} := by
    ext ω
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    simp only [Set.mem_ofPred_eq, Z, h_int, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hm_ne]
    constructor <;> intro h <;> linarith
  have hm_real : ((PMF.pi fun _ : Fin m ↦ ν).toOuterMeasure
        {ω : Fin m → α | (m : ℝ)⁻¹ * ∑ i : Fin m, f (ω i) ≤
          (∑' a : α, (ν a).toReal * f a) - ε}).toReal =
      P_m.real {ω : Fin m → α | (m : ℝ)⁻¹ * ∑ i : Fin m, f (ω i) ≤
        (∑' a : α, (ν a).toReal * f a) - ε} := by
    dsimp only [P_m]
    rw [Measure.real, ← toMeasure_pmfPi (fun _ : Fin m ↦ ν),
      PMF.toMeasure_apply _ .of_discrete, PMF.toOuterMeasure_apply]
  rw [hm_real, hset]
  refine hhoeff.trans_eq ?_
  have heq : (B + 1) - (-(B + 1)) = 2 * (B + 1) := by ring
  rw [heq]

private lemma sum_pmf_pi_eval_mul {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : PMF α) (g : α → ℝ) (i : ι) :
    (∑ w : ι → α, (PMF.pi (fun _ : ι ↦ μ) w).toReal * g (w i)) =
      ∑ a : α, (μ a).toReal * g a := by
  classical
  let eqv := (Equiv.piSplitAt i (fun _ : ι ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (rest : {k : ι // k ≠ i} → α),
      (PMF.pi (fun _ : ι ↦ μ) (eqv (a, rest))).toReal * g (eqv (a, rest) i) =
        ((μ a).toReal * g a) * (PMF.pi (fun _ : {k : ι // k ≠ i} ↦ μ) rest).toReal := by
    intro a rest
    have hi : eqv (a, rest) i = a := by simp [eqv]
    have hpi : PMF.pi (fun _ : ι ↦ μ) (eqv (a, rest)) =
        μ a * PMF.pi (fun _ : {k : ι // k ≠ i} ↦ μ) rest := by
      rw [PMF.pi_apply, PMF.pi_apply, Fintype.prod_eq_mul_prod_subtype_ne _ i, hi]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [eqv, Equiv.piSplitAt_symm_apply, j.2]
    rw [hi, hpi, ENNReal.toReal_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum, (PMF.pi (fun _ : {k : ι // k ≠ i} ↦ μ)).sum_toReal_eq_one,
    mul_one]

private lemma sum_pmf_pi_pair_mul [Fintype α] {m : ℕ} (μ : PMF α) {i j : Fin m} (hne : j ≠ i)
    (G : α → α → ℝ) :
    (∑ w : Fin m → α, (PMF.pi (fun _ : Fin m ↦ μ) w).toReal * G (w i) (w j)) =
      ∑ a : α, ∑ b : α, (μ a).toReal * (μ b).toReal * G a b := by
  classical
  let eqv1 := (Equiv.piSplitAt i (fun _ : Fin m ↦ α)).symm
  let j₀ : {k : Fin m // k ≠ i} := ⟨j, hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hpi1 : ∀ (a : α) (rest : {k : Fin m // k ≠ i} → α),
      (PMF.pi (fun _ : Fin m ↦ μ) (eqv1 (a, rest))).toReal =
        (μ a).toReal * (PMF.pi (fun _ : {k : Fin m // k ≠ i} ↦ μ) rest).toReal := by
    intro a rest
    rw [PMF.pi_apply, PMF.pi_apply, Fintype.prod_eq_mul_prod_subtype_ne _ i,
      show eqv1 (a, rest) i = a from by simp [eqv1], ENNReal.toReal_mul]
    congr 2; refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [eqv1, Equiv.piSplitAt_symm_apply, k.2]
  have hs1 : ∀ (a : α) (rest : {k : Fin m // k ≠ i} → α),
      (PMF.pi (fun _ : Fin m ↦ μ) (eqv1 (a, rest))).toReal *
          G (eqv1 (a, rest) i) (eqv1 (a, rest) j) =
        (μ a).toReal *
          ((PMF.pi (fun _ : {k : Fin m // k ≠ i} ↦ μ) rest).toReal * G a (rest j₀)) := by
    intro a rest
    have h1 : eqv1 (a, rest) i = a := by simp [eqv1]
    have h2 : eqv1 (a, rest) j = rest j₀ := by simp [eqv1, j₀, hne]
    rw [h1, h2, hpi1 a rest]; ring
  simp_rw [hs1, ← Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sum_pmf_pi_eval_mul μ (fun b ↦ G a b) j₀, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Wait-free Chebyshev concentration for i.i.d. sums under `PMF.pi` using only a second-moment
bound `∑ a, ν(a) f(a)^2 ≤ C` (independent of alphabet size). -/
theorem pmf_pi_chebyshev_le [Fintype α] (ν : PMF α) (f : α → ℝ) {C : ℝ}
    (hC : (∑ a : α, (ν a).toReal * (f a) ^ 2) ≤ C) {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ((PMF.pi fun _ : Fin m ↦ ν).toOuterMeasure
        {ω : Fin m → α | (m : ℝ)⁻¹ * ∑ i : Fin m, f (ω i) ≤
          (∑ a : α, (ν a).toReal * f a) - ε}).toReal ≤
      C / ((m : ℝ) * ε ^ 2) := by
  classical
  let μ : ℝ := ∑ a : α, (ν a).toReal * f a
  let g : α → ℝ := fun a ↦ f a - μ
  let π := PMF.pi fun _ : Fin m ↦ ν
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hg_mean : ∑ a : α, (ν a).toReal * g a = 0 := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ν.sum_toReal_eq_one, one_mul]
    exact sub_self μ
  have hg_sq : (∑ a : α, (ν a).toReal * (g a) ^ 2) ≤ C := by
    have hcross : (∑ a : α, (ν a).toReal * (2 * f a * μ)) = 2 * μ ^ 2 := by
      calc (∑ a : α, (ν a).toReal * (2 * f a * μ))
          = 2 * μ * ∑ a : α, (ν a).toReal * f a := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
        _ = 2 * μ ^ 2 := by simp [μ, sq]; ring
    have hconst : (∑ a : α, (ν a).toReal * μ ^ 2) = μ ^ 2 := by
      rw [← Finset.sum_mul, ν.sum_toReal_eq_one, one_mul]
    have heq : (∑ a : α, (ν a).toReal * (f a - μ) ^ 2) =
        (∑ a : α, (ν a).toReal * (f a) ^ 2) - μ ^ 2 := by
      calc (∑ a : α, (ν a).toReal * (f a - μ) ^ 2)
          = ∑ a : α, ((ν a).toReal * (f a) ^ 2 - (ν a).toReal * (2 * f a * μ) +
              (ν a).toReal * μ ^ 2) := by
            refine Finset.sum_congr rfl fun a _ ↦ by ring
        _ = (∑ a : α, (ν a).toReal * (f a) ^ 2) -
              (∑ a : α, (ν a).toReal * (2 * f a * μ)) +
              (∑ a : α, (ν a).toReal * μ ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ a : α, (ν a).toReal * (f a) ^ 2) - μ ^ 2 := by rw [hcross, hconst]; ring
    dsimp only [g]; rw [heq]; linarith [sq_nonneg μ]
  have hvar_eq : (∑ ω : Fin m → α, (π ω).toReal * ((m : ℝ)⁻¹ * ∑ i : Fin m, g (ω i)) ^ 2) ≤
      C / (m : ℝ) := by
    have hexpand : ∀ ω : Fin m → α,
        ((m : ℝ)⁻¹ * ∑ i : Fin m, g (ω i)) ^ 2 =
          (m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, ∑ j : Fin m, g (ω i) * g (ω j) := fun ω ↦ by
      rw [mul_pow, sq (∑ i : Fin m, g (ω i)), Finset.sum_mul_sum]
    have hsum_factor :
        (∑ ω : Fin m → α, (π ω).toReal * ((m : ℝ)⁻¹ * ∑ i : Fin m, g (ω i)) ^ 2) =
          (m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, ∑ j : Fin m, ∑ ω : Fin m → α,
            (π ω).toReal * (g (ω i) * g (ω j)) := by
      calc (∑ ω : Fin m → α, (π ω).toReal * ((m : ℝ)⁻¹ * ∑ i : Fin m, g (ω i)) ^ 2)
          = ∑ ω : Fin m → α, ∑ i : Fin m, ∑ j : Fin m,
              (m : ℝ)⁻¹ ^ 2 * ((π ω).toReal * (g (ω i) * g (ω j))) := by
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            rw [hexpand, ← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (m : ℝ)⁻¹ ^ 2 * ∑ ω : Fin m → α, ∑ i : Fin m, ∑ j : Fin m,
              (π ω).toReal * (g (ω i) * g (ω j)) := by
            simp_rw [← Finset.mul_sum]
        _ = (m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, ∑ j : Fin m, ∑ ω : Fin m → α,
              (π ω).toReal * (g (ω i) * g (ω j)) := by
            congr 1; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    rw [hsum_factor]
    have hpair : ∀ i j : Fin m,
        (∑ w : Fin m → α, (π w).toReal * (g (w i) * g (w j))) ≤ if j = i then C else 0 := by
      intro i j
      by_cases hij : j = i
      · subst hij; simp only [↓reduceIte, ← sq]
        rw [sum_pmf_pi_eval_mul ν (fun a ↦ (g a) ^ 2) j]; exact hg_sq
      · simp only [hij, ↓reduceIte]
        rw [sum_pmf_pi_pair_mul ν hij (fun a b ↦ g a * g b)]
        have hfact : (∑ a : α, ∑ b : α, (ν a).toReal * (ν b).toReal * (g a * g b)) =
            (∑ a : α, (ν a).toReal * g a) * (∑ b : α, (ν b).toReal * g b) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
        rw [hfact, hg_mean, mul_zero]
    have hsum_le : (∑ i : Fin m, ∑ j : Fin m, ∑ w : Fin m → α,
          (π w).toReal * (g (w i) * g (w j))) ≤ (m : ℝ) * C := by
      calc (∑ i : Fin m, ∑ j : Fin m, ∑ w : Fin m → α, (π w).toReal * (g (w i) * g (w j)))
          ≤ ∑ i : Fin m, ∑ j : Fin m, (if j = i then C else 0) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j
        _ = (m : ℝ) * C := by simp
    calc (m : ℝ)⁻¹ ^ 2 * (∑ i : Fin m, ∑ j : Fin m, ∑ w : Fin m → α,
            (π w).toReal * (g (w i) * g (w j)))
        ≤ (m : ℝ)⁻¹ ^ 2 * ((m : ℝ) * C) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = C / (m : ℝ) := by field_simp [hm_pos.ne']
  let S : Set (Fin m → α) := {ω | (m : ℝ)⁻¹ * ∑ i : Fin m, f (ω i) ≤ μ - ε}
  have hmarkov : ε ^ 2 * (π.toOuterMeasure S).toReal ≤
      ∑ ω : Fin m → α, (π ω).toReal * ((m : ℝ)⁻¹ * ∑ i : Fin m, g (ω i)) ^ 2 := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum fun _ _ ↦ ne_top_of_le_ne_top (π.apply_ne_top _)
        (Set.indicator_le_self _ _ _), Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      have hg_sum : (m : ℝ)⁻¹ * ∑ i : Fin m, g (ω i) ≤ -ε := by
        have hmem : (m : ℝ)⁻¹ * ∑ i : Fin m, f (ω i) ≤ μ - ε := hω
        simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hm_pos.ne']
        linarith
      have hsq : ε ^ 2 ≤ ((m : ℝ)⁻¹ * ∑ i : Fin m, g (ω i)) ^ 2 := by
        have hle : ε ≤ -((m : ℝ)⁻¹ * ∑ i : Fin m, g (ω i)) := by linarith
        calc ε ^ 2 ≤ (-((m : ℝ)⁻¹ * ∑ i : Fin m, g (ω i))) ^ 2 :=
              pow_le_pow_left₀ hε.le hle 2
          _ = ((m : ℝ)⁻¹ * ∑ i : Fin m, g (ω i)) ^ 2 := by ring
      rw [mul_comm (ε ^ 2)]
      exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
    · rw [Set.indicator_of_notMem hω, ENNReal.toReal_zero, mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  rw [le_div_iff₀ (mul_pos hm_pos hε2)]
  calc (π.toOuterMeasure S).toReal * ((m : ℝ) * ε ^ 2)
      = (m : ℝ) * (ε ^ 2 * (π.toOuterMeasure S).toReal) := by ring
    _ ≤ (m : ℝ) * (C / (m : ℝ)) := mul_le_mul_of_nonneg_left (hmarkov.trans hvar_eq) hm_pos.le
    _ = C := by field_simp [hm_pos.ne']

private lemma probLe_channelJointPMF_pi_of_subset [Fintype X] {k : ℕ}
    (P_k : PMF (Fin k → X)) (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (s : ℝ) (m n : ℕ) {α α' : ℝ}
    (hsub : ∀ z_blk : (Fin m → Fin k → X) × (Fin m → Fin k → Y),
      PMF.pi (fun _ : Fin m ↦ P_k) z_blk.1 * dmcExtend m (dmcExtend k W) z_blk.1 z_blk.2 ≠ 0 →
      ((n : ℝ)⁻¹ : EReal) *
        tiltedMismatchInfoDensity (PMF.pi fun _ : Fin m ↦ P_k)
          (prodMetric m (prodMetric k q)) s z_blk.1 z_blk.2 ≤ (α : EReal) →
      (m : ℝ)⁻¹ * ∑ i : Fin m,
        ((k : ℝ)⁻¹ * gmiIntegrand P_k (dmcExtend k W) (prodMetric k q) s
          (z_blk.1 i) (z_blk.2 i)) ≤ α') :
    let ν := channelJointPMF P_k (dmcExtend k W)
    probLe (channelJointPMF (PMF.pi fun _ : Fin m ↦ P_k) (dmcExtend m (dmcExtend k W)))
        (fun z ↦ ((n : ℝ)⁻¹ : EReal) *
          tiltedMismatchInfoDensity (PMF.pi fun _ : Fin m ↦ P_k)
            (prodMetric m (prodMetric k q)) s z.1 z.2) α ≤
      ((PMF.pi fun _ : Fin m ↦ ν).toOuterMeasure
        {ω : Fin m → (Fin k → X) × (Fin k → Y) |
          (m : ℝ)⁻¹ * ∑ i : Fin m,
            ((k : ℝ)⁻¹ * gmiIntegrand P_k (dmcExtend k W) (prodMetric k q) s
              (ω i).1 (ω i).2) ≤ α'}).toReal := by
  classical
  dsimp only
  let ν := channelJointPMF P_k (dmcExtend k W)
  let π_joint := channelJointPMF (PMF.pi fun _ : Fin m ↦ P_k) (dmcExtend m (dmcExtend k W))
  let e : (Fin m → (Fin k → X) × (Fin k → Y)) ≃ (Fin m → Fin k → X) × (Fin m → Fin k → Y) :=
    { toFun := fun ω ↦ (fun i ↦ (ω i).1, fun i ↦ (ω i).2)
      invFun := fun z i ↦ (z.1 i, z.2 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hlaw : ∀ ω, (PMF.pi fun _ : Fin m ↦ ν) ω = π_joint (e ω) := fun ω ↦ by
    change (PMF.pi fun _ : Fin m ↦ ν) ω = π_joint (e ω)
    rw [PMF.pi_apply]
    dsimp only [ν, π_joint, e]
    rw [channelJointPMF_apply, PMF.pi_apply, dmcExtend_apply, PMF.pi_apply,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [channelJointPMF_apply]; rfl
  rw [probLe_def, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← e.tsum_eq]
  refine ENNReal.toReal_mono (by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    exact (tsum_le_tsum fun ω ↦ Set.indicator_le_self _ _ ω).trans_eq
      (PMF.pi fun _ : Fin m ↦ ν).tsum_coe) (tsum_le_tsum fun ω ↦ ?_)
  by_cases h0 : π_joint (e ω) = 0
  · exact le_trans (Set.indicator_le_self _ _ (e ω)) (le_trans (le_of_eq h0) zero_le)
  · by_cases hmem : ((n : ℝ)⁻¹ : EReal) *
        tiltedMismatchInfoDensity (PMF.pi fun _ : Fin m ↦ P_k)
          (prodMetric m (prodMetric k q)) s (e ω).1 (e ω).2 ≤ (α : EReal)
    · have h0' : PMF.pi (fun _ : Fin m ↦ P_k) (e ω).1 *
          dmcExtend m (dmcExtend k W) (e ω).1 (e ω).2 ≠ 0 := by
        rw [← channelJointPMF_apply]
        exact h0
      have hmem' := hsub (e ω) h0' hmem
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (by simpa [e] using hmem')]
      exact (hlaw ω).symm.le
    · rw [Set.indicator_of_notMem hmem]; exact zero_le

end ProductConcentration

/-! ### Fixed-`k` and `k_n = o(n)` i.i.d. GMI achievability -/

section IIDAchievability

variable {X Y : Type*}

private lemma ereal_coe_le_of_forall_sub_pos_le {α : ℝ} {x : EReal}
    (h : ∀ ε > 0, ((α - ε : ℝ) : EReal) ≤ x) : (α : EReal) ≤ x := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨y, hyx, hyα⟩ := EReal.exists_between_coe_real hlt
  have hyα' : y < α := EReal.coe_lt_coe_iff.mp hyα
  have hlt' : ((α - (α - y) / 2 : ℝ) : EReal) ≤ (y : EReal) :=
    le_trans (h ((α - y) / 2) (by linarith)) hyx.le
  rw [EReal.coe_le_coe_iff] at hlt'
  linarith

private lemma div_mul_le_self (k n : ℕ) : n / k * k ≤ n := by
  nth_rw 2 [← div_mul_add_mod_eq k n]
  exact Nat.le_add_right _ _

private lemma self_le_div_mul_add (k n : ℕ) (hk : 1 ≤ k) : n ≤ n / k * k + k := by
  have hmod : n % k ≤ k := (Nat.mod_lt n hk).le
  linarith [div_mul_add_mod_eq k n]

private lemma tendsto_div_mul_div (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ ((n / k * k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have h1 : ∀ᶠ n : ℕ in atTop, 1 - (k : ℝ) / (n : ℝ) ≤ ((n / k * k : ℕ) : ℝ) / (n : ℝ) ∧
      ((n / k * k : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
    refine (eventually_ge_atTop 1).mono fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hle1 : ((n / k * k : ℕ) : ℝ) ≤ n := by exact_mod_cast div_mul_le_self k n
    have hge1 : (n : ℝ) - k ≤ ((n / k * k : ℕ) : ℝ) := by
      have hnat : (n : ℝ) ≤ ((n / k * k : ℕ) : ℝ) + k := by
        exact_mod_cast self_le_div_mul_add k n hk
      linarith
    refine ⟨(le_div_iff₀ hn_pos).mpr ?_, (div_le_one hn_pos).mpr hle1⟩
    calc (1 - (k : ℝ) / (n : ℝ)) * (n : ℝ) = (n : ℝ) - k := by field_simp [hn_pos.ne']
      _ ≤ ((n / k * k : ℕ) : ℝ) := hge1
  have hlim : Tendsto (fun n : ℕ ↦ 1 - (k : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have ht : Tendsto (fun n : ℕ ↦ (k : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    (h1.mono fun _ h ↦ h.1) (h1.mono fun _ h ↦ h.2)

private lemma ereal_coe_mul_add_le_coe_iff (n : ℕ) (x α : ℝ) :
    ((n : ℝ)⁻¹ : EReal) * (x : EReal) ≤ (α : EReal) ↔ (n : ℝ)⁻¹ * x ≤ α := by
  rw [← EReal.coe_inv (n : ℝ), ← EReal.coe_mul, EReal.coe_le_coe_iff]

/-- Fixed-`k` i.i.d. achievability: for `1 ≤ k`, `s ∈ (0, 1]`, and `P_k : PMF (Fin k → X)`,
`gmiRate W q k P_k s ≤ mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)`. -/
theorem gmiRate_le_mismatchCapacity [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) {k : ℕ} (hk : 1 ≤ k)
    (P_k : PMF (Fin k → X)) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    ((gmiRate W q k P_k s : ℝ) : EReal) ≤
      mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q) := by
  classical
  let x₀ : X := Classical.arbitrary X
  let Wseq : ChannelSeq X Y := fun n ↦ dmcExtend n W
  let qseq : MetricSeq X Y := fun n ↦ prodMetric n q
  let P_seq : InputDistSeq X := fun n ↦ padBlockPMF k n x₀ (PMF.pi fun _ : Fin (n / k) ↦ P_k)
  refine le_trans ?_ (tiltedSpectralInf_le_mismatchCapacity Wseq qseq P_seq hs)
  refine ereal_coe_le_of_forall_sub_pos_le fun ε hε ↦ coe_le_pliminf_of_tendsto _ _ ?_
  let r : ℝ := gmiRate W q k P_k s
  let ν := channelJointPMF P_k (dmcExtend k W)
  let f : (Fin k → X) × (Fin k → Y) → ℝ := fun z ↦
    (k : ℝ)⁻¹ * gmiIntegrand P_k (dmcExtend k W) (prodMetric k q) s z.1 z.2
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty fun z ↦ |f z|
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun z ↦ |f z|) (Finset.mem_univ (Classical.arbitrary _)))
  have hB : ∀ z, ν z ≠ 0 → |f z| ≤ B := fun z _ ↦ Finset.le_sup' (fun z ↦ |f z|) (Finset.mem_univ z)
  have hf_mean : (∑' z, (ν z).toReal * f z) = r := by
    rw [tsum_fintype, Fintype.sum_prod_type]
    dsimp only [r, f, ν]
    rw [gmiRate_apply]
    simp_rw [channelJointPMF_apply, ENNReal.toReal_mul, mul_left_comm _ (k : ℝ)⁻¹,
      ← Finset.mul_sum]
  let ε' : ℝ := ε / 2
  have hε' : 0 < ε' := half_pos hε
  have ht_ratio := tendsto_div_mul_div k hk
  have hev_ratio : ∀ᶠ n : ℕ in atTop,
      ((n / k * k : ℕ) : ℝ) / (n : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
        |(((n / k * k : ℕ) : ℝ) / (n : ℝ) - 1) * (r - ε')| ≤ ε / 4 := by
    have h1 : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) < ((n / k * k : ℕ) : ℝ) / (n : ℝ) :=
      ht_ratio.eventually (Ioi_mem_nhds (by norm_num))
    have h2 : ∀ᶠ n : ℕ in atTop, ((n / k * k : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
      (eventually_ge_atTop 1).mono fun n hn ↦ (div_le_one (Nat.cast_pos.mpr hn)).mpr
        (by exact_mod_cast div_mul_le_self k n)
    have h3 : ∀ᶠ n : ℕ in atTop,
        |(((n / k * k : ℕ) : ℝ) / (n : ℝ) - 1) * (r - ε')| ≤ ε / 4 := by
      have hzero : |((1 : ℝ) - 1) * (r - ε')| = 0 := by simp
      have ht0 : Tendsto (fun n : ℕ ↦
          |(((n / k * k : ℕ) : ℝ) / (n : ℝ) - 1) * (r - ε')|) atTop (𝓝 0) :=
        hzero ▸ ((ht_ratio.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul_const (r - ε')).abs
      exact ht0.eventually (Iic_mem_nhds (by positivity))
    exact (h1.and h2).and h3 |>.mono fun n ⟨⟨ha, hb⟩, hc⟩ ↦ ⟨⟨ha.le, hb⟩, hc⟩
  have hbound : ∀ᶠ n : ℕ in atTop,
      probLe (channelJointPMF (P_seq n) (Wseq n))
          (normTiltedMismatchDensity qseq P_seq s n) (r - ε) ≤
        Real.exp (-2 * ((n / k : ℕ) : ℝ) * ε' ^ 2 / (2 * (B + 1)) ^ 2) := by
    refine ((eventually_ge_atTop k).and hev_ratio).mono fun n ⟨hnk, hrat, hclose⟩ ↦ ?_
    have hn : 1 ≤ n := hk.trans hnk
    have hm : 1 ≤ n / k := Nat.div_pos hnk hk
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hm_pos : (0 : ℝ) < ((n / k : ℕ) : ℝ) := Nat.cast_pos.mpr hm
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [show Wseq n = dmcExtend n W from rfl,
      show P_seq n = padBlockPMF k n x₀ (PMF.pi fun _ : Fin (n / k) ↦ P_k) from rfl]
    have hpad := probLe_padBlockPMF k n x₀ (PMF.pi fun _ : Fin (n / k) ↦ P_k) W q hq_pos s
      (r - ε)
    have hrhs : probLe (channelJointPMF (padBlockPMF k n x₀ (PMF.pi fun _ : Fin (n / k) ↦ P_k))
          (dmcExtend n W))
        (normTiltedMismatchDensity qseq P_seq s n) (r - ε) =
        probLe (channelJointPMF (padBlockPMF k n x₀ (PMF.pi fun _ : Fin (n / k) ↦ P_k))
          (dmcExtend n W))
        (fun z ↦ ((n : ℝ)⁻¹ : EReal) *
          tiltedMismatchInfoDensity (padBlockPMF k n x₀ (PMF.pi fun _ : Fin (n / k) ↦ P_k))
            (prodMetric n q) s z.1 z.2) (r - ε) := by
      congr 1; funext z
      rw [normTiltedMismatchDensity_def]
    rw [hrhs, hpad]
    have hsub : ∀ z_blk : (Fin (n / k) → Fin k → X) × (Fin (n / k) → Fin k → Y),
        PMF.pi (fun _ : Fin (n / k) ↦ P_k) z_blk.1 *
          dmcExtend (n / k) (dmcExtend k W) z_blk.1 z_blk.2 ≠ 0 →
        ((n : ℝ)⁻¹ : EReal) *
          tiltedMismatchInfoDensity (PMF.pi fun _ : Fin (n / k) ↦ P_k)
            (prodMetric (n / k) (prodMetric k q)) s z_blk.1 z_blk.2 ≤ ((r - ε : ℝ) : EReal) →
        ((n / k : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n / k), f (z_blk.1 i, z_blk.2 i) ≤ r - ε' := by
      intro z_blk hnz hle
      rw [tiltedMismatchInfoDensity_pi P_k W q hq_pos hs.1 (n / k) hnz,
        ereal_coe_mul_add_le_coe_iff n] at hle
      have hscale : (n : ℝ)⁻¹ * ∑ i : Fin (n / k),
            gmiIntegrand P_k (dmcExtend k W) (prodMetric k q) s (z_blk.1 i) (z_blk.2 i) =
          (((n / k * k : ℕ) : ℝ) / (n : ℝ)) *
            (((n / k : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n / k), f (z_blk.1 i, z_blk.2 i)) := by
        dsimp only [f]
        simp_rw [← Finset.mul_sum]
        push_cast
        field_simp [hn_pos.ne', hm_pos.ne', hk_pos.ne']
      rw [hscale] at hle
      have h12 : (1 / 2 : ℝ) ≤ ((n / k * k : ℕ) : ℝ) / (n : ℝ) := hrat.1
      set ρ := ((n / k * k : ℕ) : ℝ) / (n : ℝ)
      set A := ((n / k : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n / k), f (z_blk.1 i, z_blk.2 i)
      have hle1 : -(ε / 4) ≤ (ρ - 1) * (r - ε') := (abs_le.mp hclose).1
      have hprod_le : ρ * (A - (r - ε')) ≤ -(ε / 4) := by
        calc ρ * (A - (r - ε')) = ρ * A - (r - ε') - (ρ - 1) * (r - ε') := by ring
          _ ≤ (r - ε) - (r - ε') - -(ε / 4) := by linarith
          _ = -(ε / 4) := by dsimp [ε']; ring
      have hnonpos : A - (r - ε') ≤ 0 :=
        nonpos_of_mul_nonpos_right (hprod_le.trans (by linarith)) (by linarith)
      linarith
    refine (probLe_channelJointPMF_pi_of_subset P_k W q s (n / k) n hsub).trans ?_
    simpa only [← hf_mean] using pmf_pi_hoeffding_le ν f hB0 hB hm hε'
  have ht_exp : Tendsto (fun n : ℕ ↦
      Real.exp (-2 * ((n / k : ℕ) : ℝ) * ε' ^ 2 / (2 * (B + 1)) ^ 2)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ ((n / k : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_atTop.mpr fun K ↦ ⟨K * k, fun n hn ↦ (Nat.le_div_iff_mul_le hk).mpr hn⟩)
    have harg : Tendsto (fun n : ℕ ↦ -2 * ((n / k : ℕ) : ℝ) * ε' ^ 2 / (2 * (B + 1)) ^ 2)
        atTop atBot := by
      have heq : (fun n : ℕ ↦ -2 * ((n / k : ℕ) : ℝ) * ε' ^ 2 / (2 * (B + 1)) ^ 2) =
          fun n ↦ ((n / k : ℕ) : ℝ) * (-2 * ε' ^ 2 / (2 * (B + 1)) ^ 2) := by
        funext n; ring
      rw [heq]
      refine Filter.Tendsto.atTop_mul_const_of_neg ?_ hdiv
      have hnum : 0 < 2 * ε' ^ 2 := by positivity
      have hden : 0 < (2 * (B + 1)) ^ 2 := by positivity
      have hneg_eq : -2 * ε' ^ 2 / (2 * (B + 1)) ^ 2 = -(2 * ε' ^ 2 / (2 * (B + 1)) ^ 2) := by
        ring
      linarith [div_pos hnum hden]
    exact Real.tendsto_exp_atBot.comp harg
  exact squeeze_zero' (Eventually.of_forall fun n ↦ probLe_nonneg _ _ _) hbound ht_exp

/-- Fixed-`k` i.i.d. capacity achievability: for `1 ≤ k`,
`((gmiCapacity W q k : ℝ) : EReal) ≤
mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)`. -/
theorem gmiCapacity_le_mismatchCapacity [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) {k : ℕ} (hk : 1 ≤ k) :
    ((gmiCapacity W q k : ℝ) : EReal) ≤
      mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q) := by
  refine ereal_coe_le_of_forall_sub_pos_le fun ε hε ↦ ?_
  have hlt : gmiCapacity W q k - ε < gmiCapacity W q k := sub_lt_self _ hε
  rw [gmiCapacity_def] at hlt ⊢
  obtain ⟨P_k, hP⟩ := exists_lt_of_lt_ciSup hlt
  rw [gmiRateSup_def] at hP
  obtain ⟨⟨s, hs⟩, hs_lt⟩ := exists_lt_of_lt_ciSup hP
  exact (EReal.coe_le_coe_iff.mpr hs_lt.le).trans (gmiRate_le_mismatchCapacity W q hq_pos hk P_k hs)

/-- Rate `R ≥ 0` is achievable via `k_n`-block i.i.d. random coding over `Q n`: there exist a
padding symbol `x₀`, codebook sizes `M n > 0` with `R ≤ liminf (1/n) log M n`, and codes `C n`
whose codewords lie in the support of the block-i.i.d. input distribution
`P_seq n = padBlockPMF (k n) n x₀ (PMF.pi fun _ : Fin (n / k n) ↦ Q n)`, such that both the
ensemble-average error probability under `(P_seq n)^{⊗ M_n}` and `stochErrorProb (C n)` tend
to `0`. -/
@[nolint defsWithUnderscore]
def IsBlockIIDAchievableRate {X Y : Type*} (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (k : ℕ → ℕ) (Q : ∀ n : ℕ, PMF (Fin (k n) → X)) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (x₀ : X) (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (C : ∀ n, StochasticCode X n (M n)),
    let P_seq : InputDistSeq X := fun n ↦
      padBlockPMF (k n) n x₀ (PMF.pi fun _ : Fin (n / k n) ↦ Q n)
    (R : EReal) ≤ Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop ∧
    Tendsto (fun n ↦ ensembleStochErrorProb (hM n) (P_seq n)
      (dmcExtend n W) (prodMetric n q)) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, ∀ m : Fin (M n), (C n).encoder m ∈ (P_seq n).support) ∧
    Tendsto (fun n ↦ stochErrorProb (dmcExtend n W) (prodMetric n q)
      (hM n) (C n).encoder) atTop (𝓝 0)

/-- Definitional unfolding of `IsBlockIIDAchievableRate`. -/
theorem isBlockIIDAchievableRate_def {X Y : Type*} (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (k : ℕ → ℕ) (Q : ∀ n : ℕ, PMF (Fin (k n) → X)) (R : ℝ) :
    IsBlockIIDAchievableRate W q k Q R =
      (0 ≤ R ∧ ∃ (x₀ : X) (M : ℕ → ℕ) (hM : ∀ n, 0 < M n)
        (C : ∀ n, StochasticCode X n (M n)),
        let P_seq : InputDistSeq X := fun n ↦
          padBlockPMF (k n) n x₀ (PMF.pi fun _ : Fin (n / k n) ↦ Q n)
        (R : EReal) ≤ Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop ∧
        Tendsto (fun n ↦ ensembleStochErrorProb (hM n) (P_seq n)
          (dmcExtend n W) (prodMetric n q)) atTop (𝓝 0) ∧
        (∀ᶠ n in atTop, ∀ m : Fin (M n), (C n).encoder m ∈ (P_seq n).support) ∧
        Tendsto (fun n ↦ stochErrorProb (dmcExtend n W) (prodMetric n q)
          (hM n) (C n).encoder) atTop (𝓝 0)) := by rfl

/-- Any rate achievable via `k_n`-block i.i.d. random coding is stochastically achievable. -/
theorem IsBlockIIDAchievableRate.isStochAchievableRate {X Y : Type*} {W : DiscreteChannel X Y}
    {q : StochasticMetric X Y} {k : ℕ → ℕ} {Q : ∀ n : ℕ, PMF (Fin (k n) → X)} {R : ℝ}
    (h : IsBlockIIDAchievableRate W q k Q R) :
    IsStochAchievableRate (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q) R := by
  rw [isStochAchievableRate_def]
  rcases h with ⟨hR, _, M, hM, C, hR_lim, _, _, herr⟩
  exact ⟨hR, M, hM, C, hR_lim, herr⟩

/-- **Section 4.C Observation 1 (`k_n = o(n)` i.i.d. scaling)**: for any blocklength sequence
`k : ℕ → ℕ` with `∀ n, 1 ≤ k n` and `k n / n → 0` and any input distributions
`Q n : PMF (Fin (k n) → X)`, every rate
`0 ≤ R < liminf_{n → ∞} expectedMismatchRate W q (k n) (Q n)`
is achievable via `o(n)` block-padded i.i.d. random coding over `Q n`. -/
theorem isStochAchievableRate_of_iid_o_n [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (k : ℕ → ℕ) (hk : ∀ n, 1 ≤ k n)
    (hk_o : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (Q : ∀ n : ℕ, PMF (Fin (k n) → X)) {R : ℝ} (hR : 0 ≤ R)
    (hR_lt : R < Filter.liminf (fun n ↦ expectedMismatchRate W q (k n) (Q n)) atTop) :
    IsBlockIIDAchievableRate W q k Q R := by
  classical
  let x₀ : X := Classical.arbitrary X
  let q_max : ℝ≥0 := Finset.univ.sup fun p : X × Y ↦ q p.1 p.2
  have hq_bdd : ∀ x y, q x y ≤ q_max := fun x y ↦
    Finset.le_sup (f := fun p : X × Y ↦ q p.1 p.2) (Finset.mem_univ (x, y))
  obtain ⟨C, _, hC⟩ := secondMoment_normMismatchDensity_le W q q_max hq_bdd hq_pos
  let f_n : ∀ n : ℕ, (Fin (k n) → X) × (Fin (k n) → Y) → ℝ := fun n z ↦
    (k n : ℝ)⁻¹ * gmiIntegrand (Q n) (dmcExtend (k n) W) (prodMetric (k n) q) 1 z.1 z.2
  let μ_n : ℕ → ℝ := fun n ↦ expectedMismatchRate W q (k n) (Q n)
  have hsecond : ∀ n : ℕ,
      (∑ z : (Fin (k n) → X) × (Fin (k n) → Y),
        (channelJointPMF (Q n) (dmcExtend (k n) W) z).toReal * (f_n n z) ^ 2) ≤ C := fun n ↦ by
    let P_dummy : InputDistSeq X := fun j ↦
      if h : j = k n then h ▸ Q n else PMF.pure (fun _ ↦ x₀)
    have hP_eq : P_dummy (k n) = Q n := by simp [P_dummy]
    have hC_n := hC P_dummy (k n)
    rw [tsum_fintype] at hC_n
    refine le_trans (Finset.sum_le_sum fun z _ ↦ ?_) hC_n
    by_cases hz : channelJointPMF (Q n) (dmcExtend (k n) W) z = 0
    · rw [channelJointPMF_apply] at hz
      rw [channelJointPMF_apply, hz, ENNReal.toReal_zero, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    · rw [channelJointPMF_apply] at hz
      have hgmi_eq : f_n n z =
          normMismatchDensityReal (fun j ↦ prodMetric j q) P_dummy (k n) z := by
        dsimp only [f_n]
        rw [normMismatchDensityReal_def, hP_eq]
        congr 1
        rw [gmiIntegrand_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hz]
        simp_rw [Real.rpow_one]
        have hpx := left_ne_zero_of_mul hz
        have hw := right_ne_zero_of_mul hz
        have hq_pos' : 0 < prodMetric (k n) q z.1 z.2 :=
          prodMetric_pos_of_dmcExtend_ne_zero' W q hq_pos hw
        have hden0 : mismatchedDenom (Q n) (prodMetric (k n) q) z.2 ≠ 0 := by
          have hle : Q n z.1 * (prodMetric (k n) q z.1 z.2 : ℝ≥0∞) ≤
              mismatchedDenom (Q n) (prodMetric (k n) q) z.2 := by
            rw [mismatchedDenom_def]
            exact Summable.le_tsum (f := fun x' ↦ Q n x' * (prodMetric (k n) q x' z.2 : ℝ≥0∞))
              CompleteLattice.summable z.1 fun _ _ ↦ zero_le
          intro h0; rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at hle
          exact hle.elim hpx (ENNReal.coe_ne_zero.mpr hq_pos'.ne')
        have hdentop : mismatchedDenom (Q n) (prodMetric (k n) q) z.2 ≠ ⊤ := by
          rw [mismatchedDenom_def, tsum_fintype]
          exact ENNReal.sum_ne_top.mpr fun _ _ ↦
            ENNReal.mul_ne_top ((Q n).apply_ne_top _) ENNReal.coe_ne_top
        rw [mismatchedInfoDensity_def,
          ENNReal.log_pos_real (ENNReal.div_ne_zero.mpr
            ⟨ENNReal.coe_ne_zero.mpr hq_pos'.ne', hdentop⟩)
            (ENNReal.div_ne_top ENNReal.coe_ne_top hden0),
          EReal.toReal_coe, ENNReal.toReal_div, ENNReal.coe_toReal,
          mismatchedDenom_def, tsum_fintype,
          ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top ((Q n).apply_ne_top _) ENNReal.coe_ne_top]
        congr 2
        exact Finset.sum_congr rfl fun x' _ ↦ by rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
      rw [hgmi_eq, hP_eq]
  have hmean : ∀ n : ℕ,
      (∑ z : (Fin (k n) → X) × (Fin (k n) → Y),
        (channelJointPMF (Q n) (dmcExtend (k n) W) z).toReal * f_n n z) = μ_n n := fun n ↦ by
    rw [Fintype.sum_prod_type]
    dsimp only [μ_n, f_n]
    rw [expectedMismatchRate_def, gmiRate_apply]
    simp_rw [channelJointPMF_apply, ENNReal.toReal_mul, mul_left_comm _ (k n : ℝ)⁻¹,
      ← Finset.mul_sum]
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop μ_n :=
    ⟨-(1 + C), Eventually.of_forall (f := atTop) fun n ↦ by
      have hpt : ∀ z : (Fin (k n) → X) × (Fin (k n) → Y),
          (channelJointPMF (Q n) (dmcExtend (k n) W) z).toReal * (-(1 + (f_n n z) ^ 2)) ≤
            (channelJointPMF (Q n) (dmcExtend (k n) W) z).toReal * f_n n z := fun z ↦ by
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        nlinarith [sq_nonneg (f_n n z + 1 / 2)]
      have hsum := (Finset.sum_le_sum fun z _ ↦ hpt z).trans_eq (hmean n)
      have hlhs : (∑ z : (Fin (k n) → X) × (Fin (k n) → Y),
          (channelJointPMF (Q n) (dmcExtend (k n) W) z).toReal * (-(1 + (f_n n z) ^ 2))) =
          -(1 + ∑ z : (Fin (k n) → X) × (Fin (k n) → Y),
            (channelJointPMF (Q n) (dmcExtend (k n) W) z).toReal * (f_n n z) ^ 2) := by
        simp_rw [mul_neg, mul_add, mul_one, Finset.sum_neg_distrib, Finset.sum_add_distrib,
          (channelJointPMF (Q n) (dmcExtend (k n) W)).sum_toReal_eq_one]
      rw [hlhs] at hsum
      have hbd : -(1 + C) ≤ -(1 + ∑ z : (Fin (k n) → X) × (Fin (k n) → Y),
          (channelJointPMF (Q n) (dmcExtend (k n) W) z).toReal * (f_n n z) ^ 2) := by
        linarith [hsecond n]
      exact hbd.trans hsum⟩
  set L : ℝ := Filter.liminf μ_n atTop
  have hRL : R < L := hR_lt
  set r₁ : ℝ := (3 * R + L) / 4
  set r₂ : ℝ := (R + L) / 2
  set r₃ : ℝ := (R + 3 * L) / 4
  have hRr1 : R < r₁ := by dsimp [r₁]; linarith
  have hr12 : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr23 : r₂ < r₃ := by dsimp [r₂, r₃]; linarith
  have hr3L : r₃ < L := by dsimp [r₃]; linarith
  let M : ℕ → ℕ := fun n ↦ Nat.ceil (Real.exp ((n : ℝ) * R))
  have hM : ∀ n, 0 < M n := fun n ↦ Nat.ceil_pos.mpr (Real.exp_pos _)
  let P_seq : InputDistSeq X := fun n ↦ padBlockPMF (k n) n x₀ (PMF.pi fun _ : Fin (n / k n) ↦ Q n)
  let Wseq : ChannelSeq X Y := fun n ↦ dmcExtend n W
  let qseq : MetricSeq X Y := fun n ↦ prodMetric n q
  set γ : ℝ := (r₁ - R) / 2
  have hγ : 0 < γ := half_pos (sub_pos.mpr hRr1)
  have hC_ex : ∀ n ≥ 1,
      ensembleStochErrorProb (hM n) (P_seq n) (Wseq n) (qseq n) ≤
        probLe (channelJointPMF (P_seq n) (Wseq n)) (normMismatchDensity qseq P_seq n)
          (codeRate n (M n) + γ) + Real.exp (-(n : ℝ) * γ) ∧
      ∃ C_n : StochasticCode X n (M n),
        (∀ m : Fin (M n), C_n.encoder m ∈ (P_seq n).support) ∧
        stochErrorProb (Wseq n) (qseq n) (hM n) C_n.encoder ≤
          probLe (channelJointPMF (P_seq n) (Wseq n)) (normMismatchDensity qseq P_seq n)
            (codeRate n (M n) + γ) + Real.exp (-(n : ℝ) * γ) :=
    fun n hn ↦ exists_code_pe_achiev_ensemble hn (hM n) P_seq Wseq qseq hγ
  let C_seq : ∀ n, StochasticCode X n (M n)
    | 0 => ⟨fun _ i ↦ False.elim (Nat.not_lt_zero _ (by omega : i.1 < 0))⟩
    | n + 1 => (hC_ex (n + 1) (Nat.succ_pos n)).2.choose
  have hm_tendsto : Tendsto (fun n : ℕ ↦ ((n / k n : ℕ) : ℝ)) atTop atTop := by
    have hdiv_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) / (k n : ℝ)) atTop atTop := by
      have hpos : ∀ᶠ n in atTop, 0 < (k n : ℝ) / (n : ℝ) :=
        (eventually_ge_atTop 1).mono fun n hn ↦
          div_pos (Nat.cast_pos.mpr (hk n)) (Nat.cast_pos.mpr hn)
      have h0plus : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨hk_o, hpos⟩
      exact (tendsto_inv_nhdsGT_zero.comp h0plus).congr fun n ↦ by simp [inv_div]
    rw [tendsto_atTop_atTop] at hdiv_atTop ⊢
    intro B
    obtain ⟨N, hN⟩ := hdiv_atTop (B + 1)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdiv_lt : (n : ℝ) < ((n / k n : ℕ) + 1 : ℝ) * (k n : ℝ) := by
      have h1 : n < (n / k n + 1) * k n := by
        have := Nat.div_add_mod n (k n)
        have := Nat.mod_lt n (hk n)
        nlinarith
      exact_mod_cast h1
    have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr (hk n)
    have h2 := (div_lt_iff₀ hk_pos).mpr hdiv_lt
    linarith [hN n hn]
  have hrat_tendsto :
      Tendsto (fun n : ℕ ↦ ((n / k n * k n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h1 : ∀ᶠ n : ℕ in atTop, 1 - (k n : ℝ) / (n : ℝ) ≤
        ((n / k n * k n : ℕ) : ℝ) / (n : ℝ) ∧ ((n / k n * k n : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
      (eventually_ge_atTop 1).mono fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hle1 : ((n / k n * k n : ℕ) : ℝ) ≤ n := by
          exact_mod_cast div_mul_le_self (k n) n
        have hge1 : (n : ℝ) - k n ≤ ((n / k n * k n : ℕ) : ℝ) := by
          have hnat : (n : ℝ) ≤ ((n / k n * k n : ℕ) : ℝ) + k n := by
            exact_mod_cast self_le_div_mul_add (k n) n (hk n)
          linarith
        refine ⟨(le_div_iff₀ hn_pos).mpr ?_, (div_le_one hn_pos).mpr hle1⟩
        calc (1 - (k n : ℝ) / (n : ℝ)) * (n : ℝ) = (n : ℝ) - k n := by field_simp [hn_pos.ne']
          _ ≤ ((n / k n * k n : ℕ) : ℝ) := hge1
    have hlim : Tendsto (fun n : ℕ ↦ 1 - (k n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hk_o
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
      (h1.mono fun _ h ↦ h.1) (h1.mono fun _ h ↦ h.2)
  have hev_rate : ∀ᶠ n : ℕ in atTop, codeRate n (M n) + γ ≤ r₁ := by
    have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log 2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log 2)
    refine ((eventually_ge_atTop 1).and (ht.eventually (Iic_mem_nhds hγ))).mono
      fun n ⟨hn, hlog⟩ ↦ ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hceil : (M n : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R) := by
      have hp := Real.exp_pos ((n : ℝ) * R)
      linarith [Nat.ceil_lt_add_one hp.le, Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) hR)]
    have hl := Real.log_le_log (Nat.cast_pos.mpr (hM n)) hceil
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hl
    have hcr : codeRate n (M n) ≤ R + (n : ℝ)⁻¹ * Real.log 2 := by
      rw [codeRate_def]
      refine (mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul, add_comm]
    dsimp [γ] at hlog ⊢; linarith
  have hev_m : ∀ᶠ n : ℕ in atTop, 1 ≤ n / k n :=
    (hm_tendsto.eventually (eventually_ge_atTop (1 : ℝ))).mono fun n hn ↦ by
      exact_mod_cast hn
  have hev_rat : ∀ᶠ n : ℕ in atTop,
      ((n / k n * k n : ℕ) : ℝ) / (n : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
        |(((n / k n * k n : ℕ) : ℝ) / (n : ℝ) - 1) * r₂| ≤ (r₂ - r₁) / 2 := by
    have h1 : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) < ((n / k n * k n : ℕ) : ℝ) / (n : ℝ) :=
      hrat_tendsto.eventually (Ioi_mem_nhds (by norm_num))
    have h2 : ∀ᶠ n : ℕ in atTop, ((n / k n * k n : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
      (eventually_ge_atTop 1).mono fun n hn ↦ (div_le_one (Nat.cast_pos.mpr hn)).mpr
        (by exact_mod_cast div_mul_le_self (k n) n)
    have h3 : ∀ᶠ n : ℕ in atTop,
        |(((n / k n * k n : ℕ) : ℝ) / (n : ℝ) - 1) * r₂| ≤ (r₂ - r₁) / 2 := by
      have hzero : |((1 : ℝ) - 1) * r₂| = 0 := by simp
      have ht0 : Tendsto (fun n : ℕ ↦
          |(((n / k n * k n : ℕ) : ℝ) / (n : ℝ) - 1) * r₂|) atTop (𝓝 0) :=
        hzero ▸ ((hrat_tendsto.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul_const r₂).abs
      exact ht0.eventually (Iic_mem_nhds (half_pos (sub_pos.mpr hr12)))
    exact (h1.and h2).and h3 |>.mono fun n ⟨⟨ha, hb⟩, hc⟩ ↦ ⟨⟨ha.le, hb⟩, hc⟩
  have hev_mu : ∀ᶠ n : ℕ in atTop, r₃ ≤ μ_n n :=
    (Filter.eventually_lt_of_lt_liminf hr3L hbdd_ge).mono fun _ h ↦ h.le
  have hfein_bound : ∀ᶠ n : ℕ in atTop,
      probLe (channelJointPMF (P_seq n) (Wseq n)) (normMismatchDensity qseq P_seq n)
          (codeRate n (M n) + γ) + Real.exp (-(n : ℝ) * γ) ≤
        C / (((n / k n : ℕ) : ℝ) * (r₃ - r₂) ^ 2) + Real.exp (-(n : ℝ) * γ) := by
    refine ((eventually_ge_atTop 1).and (hev_rate.and (hev_m.and (hev_rat.and hev_mu)))).mono ?_
    rintro n ⟨hn, hrate, hm, ⟨hrat, hclose⟩, hmu⟩
    rcases n with _ | n'
    · exact absurd hn (by decide)
    · set m := (n' + 1) / k (n' + 1)
      have hprob_mono := probLe_mono (μ := channelJointPMF (P_seq (n' + 1)) (Wseq (n' + 1)))
        (f := normMismatchDensity qseq P_seq (n' + 1)) hrate
      have hpad := probLe_padBlockPMF (k (n' + 1)) (n' + 1) x₀
        (PMF.pi fun _ : Fin m ↦ Q (n' + 1)) W q hq_pos 1 r₁
      have hpad_eq : probLe (channelJointPMF (P_seq (n' + 1)) (Wseq (n' + 1)))
            (normMismatchDensity qseq P_seq (n' + 1)) r₁ =
          probLe (channelJointPMF (padBlockPMF (k (n' + 1)) (n' + 1) x₀
              (PMF.pi fun _ : Fin m ↦ Q (n' + 1))) (dmcExtend (n' + 1) W))
            (fun z ↦ (((n' + 1 : ℕ) : ℝ)⁻¹ : EReal) *
              tiltedMismatchInfoDensity (padBlockPMF (k (n' + 1)) (n' + 1) x₀
                (PMF.pi fun _ : Fin m ↦ Q (n' + 1))) (prodMetric (n' + 1) q) 1 z.1 z.2)
            r₁ := by
        congr 1; funext z
        rw [normMismatchDensity_def]; simp only [qseq, P_seq, tiltedMismatchInfoDensity_one]
        rfl
      have hsub : ∀ z_blk : (Fin m → Fin (k (n' + 1)) → X) × (Fin m → Fin (k (n' + 1)) → Y),
          PMF.pi (fun _ : Fin m ↦ Q (n' + 1)) z_blk.1 *
            dmcExtend m (dmcExtend (k (n' + 1)) W) z_blk.1 z_blk.2 ≠ 0 →
          (((n' + 1 : ℕ) : ℝ)⁻¹ : EReal) *
            tiltedMismatchInfoDensity (PMF.pi fun _ : Fin m ↦ Q (n' + 1))
              (prodMetric m (prodMetric (k (n' + 1)) q)) 1 z_blk.1 z_blk.2 ≤ (r₁ : EReal) →
          (m : ℝ)⁻¹ * ∑ i : Fin m, f_n (n' + 1) (z_blk.1 i, z_blk.2 i) ≤
            μ_n (n' + 1) - (r₃ - r₂) := by
        intro z_blk hnz hle
        rw [tiltedMismatchInfoDensity_pi (Q (n' + 1)) W q hq_pos zero_lt_one m hnz,
          ereal_coe_mul_add_le_coe_iff (n' + 1)] at hle
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        have hn_pos : (0 : ℝ) < (n' + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n')
        have hk_pos : (0 : ℝ) < k (n' + 1) := Nat.cast_pos.mpr (hk (n' + 1))
        have hscale : ((n' + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin m,
              gmiIntegrand (Q (n' + 1)) (dmcExtend (k (n' + 1)) W)
                (prodMetric (k (n' + 1)) q) 1 (z_blk.1 i) (z_blk.2 i) =
            (((m * k (n' + 1) : ℕ) : ℝ) / ((n' + 1 : ℕ) : ℝ)) *
              ((m : ℝ)⁻¹ * ∑ i : Fin m, f_n (n' + 1) (z_blk.1 i, z_blk.2 i)) := by
          dsimp only [f_n]; simp_rw [← Finset.mul_sum]; push_cast
          field_simp [hn_pos.ne', hm_pos.ne', hk_pos.ne']
        rw [hscale] at hle
        set ρ := ((m * k (n' + 1) : ℕ) : ℝ) / ((n' + 1 : ℕ) : ℝ)
        set A := (m : ℝ)⁻¹ * ∑ i : Fin m, f_n (n' + 1) (z_blk.1 i, z_blk.2 i)
        have h12 : (1 / 2 : ℝ) ≤ ρ := hrat.1
        have hle1 : -((r₂ - r₁) / 2) ≤ (ρ - 1) * r₂ := (abs_le.mp hclose).1
        have hprod_le : ρ * (A - r₂) ≤ -((r₂ - r₁) / 2) := by
          calc ρ * (A - r₂) = ρ * A - r₂ - (ρ - 1) * r₂ := by ring
            _ ≤ r₁ - r₂ - -((r₂ - r₁) / 2) := by linarith
            _ = -((r₂ - r₁) / 2) := by ring
        have hA_le : A ≤ r₂ :=
          le_of_sub_nonpos (nonpos_of_mul_nonpos_right
            (hprod_le.trans (by linarith)) (by linarith))
        linarith
      have hcheb := pmf_pi_chebyshev_le (channelJointPMF (Q (n' + 1)) (dmcExtend (k (n' + 1)) W))
        (f_n (n' + 1)) (hsecond (n' + 1)) hm (sub_pos.mpr hr23)
      rw [hmean (n' + 1)] at hcheb
      have hpi := probLe_channelJointPMF_pi_of_subset (Q (n' + 1)) W q 1 m (n' + 1) hsub
      linarith [hprob_mono, hpad_eq, hpad, hpi, hcheb]
  have ht_rhs : Tendsto (fun n : ℕ ↦
      C / (((n / k n : ℕ) : ℝ) * (r₃ - r₂) ^ 2) + Real.exp (-(n : ℝ) * γ)) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n : ℕ ↦ C / (((n / k n : ℕ) : ℝ) * (r₃ - r₂) ^ 2)) atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ ↦ ((n / k n : ℕ) : ℝ) * (r₃ - r₂) ^ 2) atTop atTop :=
        hm_tendsto.atTop_mul_const (sq_pos_of_pos (sub_pos.mpr hr23))
      exact tendsto_const_nhds.div_atTop hden
    have ht2 : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * γ)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.Tendsto.atBot_mul_const hγ
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
    simpa using ht1.add ht2
  rw [isBlockIIDAchievableRate_def]
  refine ⟨hR, x₀, M, hM, C_seq, ?_, ?_, ?_, ?_⟩
  · refine Filter.le_liminf_of_le ⟨⊤, fun _ _ ↦ le_top⟩ ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    rw [EReal.coe_le_coe_iff, codeRate_def]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlog := Real.log_le_log (Real.exp_pos _) (Nat.le_ceil (Real.exp ((n : ℝ) * R)))
    rw [Real.log_exp] at hlog
    rw [le_inv_mul_iff₀ hn_pos]; linarith
  · refine squeeze_zero'
      (Eventually.of_forall fun _ ↦ by
        rw [ensembleStochErrorProb_def]; exact ENNReal.toReal_nonneg)
      ?_ ht_rhs
    exact ((eventually_ge_atTop 1).and hfein_bound).mono fun n ⟨hn, hfb⟩ ↦ by
      rcases n with _ | n'
      · omega
      · exact (hC_ex (n' + 1) (Nat.succ_pos n')).1.trans hfb
  · exact (eventually_ge_atTop 1).mono fun n hn ↦ by
      rcases n with _ | n'
      · omega
      · exact (hC_ex (n' + 1) (Nat.succ_pos n')).2.choose_spec.1
  · refine squeeze_zero' (Eventually.of_forall fun n ↦ stochErrorProb_nonneg _ _ _ _) ?_ ht_rhs
    exact ((eventually_ge_atTop 1).and hfein_bound).mono fun n ⟨hn, hfb⟩ ↦ by
      rcases n with _ | n'
      · omega
      · exact (hC_ex (n' + 1) (Nat.succ_pos n')).2.choose_spec.2.trans hfb

end IIDAchievability

end Papers.arxiv_2604_17964
