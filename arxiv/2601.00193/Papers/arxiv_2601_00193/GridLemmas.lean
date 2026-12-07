module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisen Ding, Xiangyi Peng, Dongling Wang,
   "Temporal Two-Grid Compact Difference Scheme for Benjamin-Bona-Mahony-Burgers Equation",
   arXiv:2601.00193, https://arxiv.org/abs/2601.00193. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian
public import Papers.arxiv_2601_00193.Defs

/-! # Discrete Periodic Grid Inequalities, Summation by Parts, and Compact Padé Operators
Periodic grid functional-analytic, Poincaré-Sobolev, summation-by-parts, and Padé operator
lemmas on `ZMod M → ℝ` under standard Lean axioms (`V2.tex` (`arXiv:2601.00193v1`),
Section 2, Lemmas 2.1–2.6 (`V2.tex:220-311`); see `README.md#formalization-notes`). -/

public section
open scoped BigOperators Matrix
namespace Papers.arxiv_2601_00193
/-! ### 1. Periodic sequence correspondence and spatial node evaluations -/
private lemma intCast_periodicRepNat {M : ℕ} [NeZero M] (p : ZMod M) :
    ((periodicRepNat p : ℤ) : ZMod M) = p := by
  rw [Int.cast_natCast, periodicRepNat_apply]; split_ifs with hp
  · rw [ZMod.natCast_self, ((ZMod.val_eq_zero p).mp hp).symm]
  · exact ZMod.natCast_zmod_val p
/-- Extending a grid function `w : ZMod M → ℝ` to `ℤ` produces an `M`-periodic sequence. -/
theorem isPeriodicGridSeq_toPeriodicGridSeq (M : ℕ) (w : ZMod M → ℝ) :
    IsPeriodicGridSeq M (toPeriodicGridSeq w) := by
  rw [isPeriodicGridSeq_iff]; intro p; simp [toPeriodicGridSeq_apply]
/-- Restricting the periodic extension of `w : ZMod M → ℝ` back to `ZMod M` recovers `w`. -/
@[simp] theorem ofPeriodicGridSeq_toPeriodicGridSeq (M : ℕ) [NeZero M] (w : ZMod M → ℝ) :
    ofPeriodicGridSeq M (toPeriodicGridSeq w) = w := by
  ext p; rw [ofPeriodicGridSeq_def]; simp only [toPeriodicGridSeq_apply, intCast_periodicRepNat]
/-- Extending the restriction of an `M`-periodic sequence `w : ℤ → ℝ` recovers `w`. -/
theorem toPeriodicGridSeq_ofPeriodicGridSeq {M : ℕ} [NeZero M] {w : ℤ → ℝ}
    (hw : IsPeriodicGridSeq M w) : toPeriodicGridSeq (ofPeriodicGridSeq M w) = w := by
  have hper : Function.Periodic w (M : ℤ) := by rwa [Function.Periodic, ← isPeriodicGridSeq_iff]
  ext p; rw [toPeriodicGridSeq_apply, ofPeriodicGridSeq_def]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
    (intCast_periodicRepNat (p : ZMod M))
  conv_rhs => rw [show p = (periodicRepNat (p : ZMod M) : ℤ) + k * (M : ℤ) by linarith]
  exact (hper.int_mul k _).symm
private lemma isPer_op2 {M : ℕ} (op : ℝ → ℝ → ℝ)
    (u v : { w : ℤ → ℝ // IsPeriodicGridSeq M w }) :
    IsPeriodicGridSeq M (fun p ↦ op (u.1 p) (v.1 p)) := by
  rw [isPeriodicGridSeq_iff]; intro p
  rw [(isPeriodicGridSeq_iff M u.1).mp u.2 p, (isPeriodicGridSeq_iff M v.1).mp v.2 p]
/-- Scoped additive group structure on `M`-periodic bi-infinite real sequences. -/
scoped instance instAddCommGroupPeriodicGridSeq (M : ℕ) :
    AddCommGroup { w : ℤ → ℝ // IsPeriodicGridSeq M w } :=
  let A := { w : ℤ → ℝ // IsPeriodicGridSeq M w }
  let z : A := ⟨0, by rw [isPeriodicGridSeq_iff]; intro _; rfl⟩; let _ : Zero A := ⟨z⟩
  let _ : Add A := ⟨fun u v ↦ ⟨u.1 + v.1, by exact isPer_op2 (· + ·) u v⟩⟩
  let _ : Neg A := ⟨fun u ↦ ⟨-u.1, by exact isPer_op2 (fun a _ ↦ -a) u z⟩⟩
  let _ : Sub A := ⟨fun u v ↦ ⟨u.1 - v.1, by exact isPer_op2 (· - ·) u v⟩⟩
  let _ : SMul ℕ A := ⟨fun n u ↦ ⟨n • u.1, by exact isPer_op2 (fun a _ ↦ n • a) u z⟩⟩
  let _ : SMul ℤ A := ⟨fun n u ↦ ⟨n • u.1, by exact isPer_op2 (fun a _ ↦ n • a) u z⟩⟩
  Subtype.val_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Scoped real vector space structure on `M`-periodic bi-infinite real sequences. -/
scoped instance instModulePeriodicGridSeq (M : ℕ) :
    Module ℝ { w : ℤ → ℝ // IsPeriodicGridSeq M w } :=
  let _ : SMul ℝ { w : ℤ → ℝ // IsPeriodicGridSeq M w } :=
    ⟨fun c u ↦ ⟨c • u.1, by exact isPer_op2 (fun a _ ↦ c • a) u 0⟩⟩
  Subtype.val_injective.module ℝ ⟨⟨Subtype.val, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)
/-- Linear equivalence between `M`-periodic sequences on `ℤ` and grid functions `ZMod M → ℝ`. -/
def periodicGridSeqEquiv (M : ℕ) [NeZero M] :
    { w : ℤ → ℝ // IsPeriodicGridSeq M w } ≃ₗ[ℝ] (ZMod M → ℝ) where
  toFun u := ofPeriodicGridSeq M u.1
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, ofPeriodicGridSeq_apply]; rfl
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, ofPeriodicGridSeq_apply, RingHom.id_apply]; rfl
  invFun w := ⟨toPeriodicGridSeq w, isPeriodicGridSeq_toPeriodicGridSeq M w⟩
  left_inv u := Subtype.ext (toPeriodicGridSeq_ofPeriodicGridSeq u.2)
  right_inv w := ofPeriodicGridSeq_toPeriodicGridSeq M w
/-- Forward evaluation of `periodicGridSeqEquiv`. -/
@[simp] theorem periodicGridSeqEquiv_apply (M : ℕ) [NeZero M]
    (w : { w : ℤ → ℝ // IsPeriodicGridSeq M w }) :
    periodicGridSeqEquiv M w = ofPeriodicGridSeq M w.1 := by rfl
/-- Inverse evaluation of `periodicGridSeqEquiv`. -/
@[simp] theorem periodicGridSeqEquiv_symm_apply (M : ℕ) [NeZero M] (w : ZMod M → ℝ) :
    ((periodicGridSeqEquiv M).symm w).1 = toPeriodicGridSeq w := by rfl
/-- Strict positivity of `spatialStep L M` when `0 < L` and `[NeZero M]`. -/
theorem spatialStep_pos {L : ℝ} (hL : 0 < L) (M : ℕ) [NeZero M] : 0 < spatialStep L M := by
  rw [spatialStep_apply]; exact div_pos hL (Nat.cast_pos.mpr (NeZero.pos M))
private lemma periodic_eval_int_mul_spatialStep {a L : ℝ} {M : ℕ} [NeZero M] {f : ℝ → ℝ}
    (hf : Function.Periodic f L) (z : ℤ) :
    f (spatialNode a L M (z : ZMod M)) = f (a + (z : ℝ) * spatialStep L M) := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
    (intCast_periodicRepNat (z : ZMod M))
  have hz : (z : ℝ) = (periodicRepNat (z : ZMod M) : ℝ) + (k : ℝ) * (M : ℝ) :=
    by exact_mod_cast (by linarith : z = (periodicRepNat (z : ZMod M) : ℤ) + k * (M : ℤ))
  rw [show a + (z : ℝ) * spatialStep L M = spatialNode a L M (z : ZMod M) + (k : ℤ) * L by
    rw [spatialNode_def, spatialStep_apply, hz]; field_simp; ring, hf.int_mul k]
/-- Evaluating an `L`-periodic function at `spatialNode a L M p` agrees with `a + p.val * h`. -/
theorem periodic_eval_spatialNode_eq {a L : ℝ} {M : ℕ} [NeZero M] {f : ℝ → ℝ}
    (hf : Function.Periodic f L) (p : ZMod M) :
    f (spatialNode a L M p) = f (a + (p.val : ℝ) * spatialStep L M) := by
  have hp : (((p.val : ℤ) : ZMod M)) = p := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  simpa only [hp, Int.cast_natCast] using periodic_eval_int_mul_spatialStep (M := M) hf p.val
private lemma periodic_eval_spatialNode_add_int {a L : ℝ} {M : ℕ} [NeZero M] {f : ℝ → ℝ}
    (hf : Function.Periodic f L) (p : ZMod M) (k : ℤ) :
    f (spatialNode a L M (p + k)) = f (spatialNode a L M p + k * spatialStep L M) := by
  have hp : (((p.val + k : ℤ) : ZMod M)) = p + k := by simp
  have hs : Function.Periodic (fun x ↦ f (x + k * spatialStep L M)) L := fun x ↦ by
    dsimp only; rw [add_right_comm, hf]
  rw [← hp, periodic_eval_int_mul_spatialStep (M := M) hf,
    periodic_eval_spatialNode_eq (a := a) (M := M) hs p]; push_cast; ring_nf
/-- Evaluating an `L`-periodic function at `p + 1` shifts the argument by `+ spatialStep`. -/
theorem periodic_eval_spatialNode_add_one {a L : ℝ} {M : ℕ} [NeZero M] {f : ℝ → ℝ}
    (hf : Function.Periodic f L) (p : ZMod M) :
    f (spatialNode a L M (p + 1)) = f (spatialNode a L M p + spatialStep L M) := by
  simpa using periodic_eval_spatialNode_add_int (a := a) hf p 1
/-- Evaluating an `L`-periodic function at `p - 1` shifts the argument by `- spatialStep`. -/
theorem periodic_eval_spatialNode_sub_one {a L : ℝ} {M : ℕ} [NeZero M] {f : ℝ → ℝ}
    (hf : Function.Periodic f L) (p : ZMod M) :
    f (spatialNode a L M (p - 1)) = f (spatialNode a L M p - spatialStep L M) := by
  simpa [sub_eq_add_neg] using periodic_eval_spatialNode_add_int (a := a) hf p (-1)
/-! ### 2. Basic inner-product, norm, and bridge lemmas -/
private lemma abs_le_of_sq_le {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) (hy : 0 ≤ y) : |x| ≤ y := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hy]; exact Real.sqrt_le_sqrt h
private lemma le_of_sq_le {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) (hy : 0 ≤ y) : x ≤ y :=
  (le_abs_self x).trans (abs_le_of_sq_le h hy)
/-- Three-point centered difference formula for `secondDiffX`. -/
theorem secondDiffX_eq_threePoint (h : ℝ) {M : ℕ} (w : ZMod M → ℝ) (p : ZMod M) :
    secondDiffX h w p = (w (p + 1) - 2 * w p + w (p - 1)) / h ^ 2 := by
  simp only [secondDiffX_apply, forwardDiffX_apply, backwardDiffX_apply]; ring
/-- Bridge identifying `secondDiffX h` with `-(1 / h ^ 2)` times `periodicLaplacian M`. -/
theorem secondDiffX_eq_neg_periodicLaplacian {h : ℝ} {M : ℕ} [NeZero M] (w : ZMod M → ℝ)
    (p : ZMod M) : secondDiffX h w p = -(1 / h ^ 2) * (Matrix.periodicLaplacian M *ᵥ w) p := by
  rw [secondDiffX_eq_threePoint, Matrix.periodicLaplacian_mulVec]; ring
/-- Symmetry of the discrete $L^2$ inner product `gridInner`. -/
theorem gridInner_comm (h : ℝ) {M : ℕ} [NeZero M] (v w : ZMod M → ℝ) :
    gridInner h v w = gridInner h w v := by simp only [gridInner_apply, mul_comm]
/-- Symmetry of the discrete $H^1$-seminorm inner product `gridH1Inner`. -/
theorem gridH1Inner_comm (h : ℝ) {M : ℕ} [NeZero M] (v w : ZMod M → ℝ) :
    gridH1Inner h v w = gridH1Inner h w v := by simp only [gridH1Inner_apply, mul_comm]
private lemma gridH1Inner_eq_bwd (h : ℝ) {M : ℕ} [NeZero M] (v w : ZMod M → ℝ) :
    gridH1Inner h v w = gridInner h (backwardDiffX h v) (backwardDiffX h w) := by simp
private lemma gridH1Seminorm_eq_bwd (h : ℝ) {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    gridH1Seminorm h w = gridL2Norm h (backwardDiffX h w) := by simp
/-- Left zero law for `gridInner`. -/
theorem gridInner_zero_left (h : ℝ) {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    gridInner h 0 w = 0 := by simp
/-- Right zero law for `gridInner`. -/
theorem gridInner_zero_right (h : ℝ) {M : ℕ} [NeZero M] (v : ZMod M → ℝ) :
    gridInner h v 0 = 0 := by simp
/-- Left additivity of `gridInner`. -/
theorem gridInner_add_left (h : ℝ) {M : ℕ} [NeZero M] (u v w : ZMod M → ℝ) :
    gridInner h (u + v) w = gridInner h u w + gridInner h v w := by
  simp only [gridInner_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
/-- Right additivity of `gridInner`. -/
theorem gridInner_add_right (h : ℝ) {M : ℕ} [NeZero M] (u v w : ZMod M → ℝ) :
    gridInner h u (v + w) = gridInner h u v + gridInner h u w := by
  rw [gridInner_comm, gridInner_add_left, gridInner_comm h v, gridInner_comm h w]
/-- Left subtraction law for `gridInner`. -/
theorem gridInner_sub_left (h : ℝ) {M : ℕ} [NeZero M] (u v w : ZMod M → ℝ) :
    gridInner h (u - v) w = gridInner h u w - gridInner h v w := by
  simp only [gridInner_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
/-- Right subtraction law for `gridInner`. -/
theorem gridInner_sub_right (h : ℝ) {M : ℕ} [NeZero M] (u v w : ZMod M → ℝ) :
    gridInner h u (v - w) = gridInner h u v - gridInner h u w := by
  rw [gridInner_comm, gridInner_sub_left, gridInner_comm h v, gridInner_comm h w]
/-- Left scalar linearity of `gridInner`. -/
theorem gridInner_smul_left (h : ℝ) {M : ℕ} [NeZero M] (c : ℝ) (v w : ZMod M → ℝ) :
    gridInner h (c • v) w = c * gridInner h v w := by
  simp only [gridInner_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring
/-- Right scalar linearity of `gridInner`. -/
theorem gridInner_smul_right (h : ℝ) {M : ℕ} [NeZero M] (c : ℝ) (v w : ZMod M → ℝ) :
    gridInner h v (c • w) = c * gridInner h v w := by
  rw [gridInner_comm, gridInner_smul_left, gridInner_comm]
/-- Nonnegativity of `gridInner h w w` for `0 ≤ h`. -/
theorem gridInner_self_nonneg {h : ℝ} (hh : 0 ≤ h) {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    0 ≤ gridInner h w w :=
  gridInner_apply h w w ▸ mul_nonneg hh (Finset.sum_nonneg fun p _ ↦ mul_self_nonneg (w p))
/-- Nonnegativity of `gridH1Inner h w w` for `0 ≤ h`. -/
theorem gridH1Inner_self_nonneg {h : ℝ} (hh : 0 ≤ h) {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    0 ≤ gridH1Inner h w w := gridH1Inner_eq_bwd h w w ▸ gridInner_self_nonneg hh _
/-- Nonnegativity of `gridL2Norm`. -/
theorem gridL2Norm_nonneg (h : ℝ) {M : ℕ} [NeZero M] (w : ZMod M → ℝ) : 0 ≤ gridL2Norm h w :=
  gridL2Norm_apply h w ▸ Real.sqrt_nonneg _
/-- Nonnegativity of `gridH1Seminorm`. -/
theorem gridH1Seminorm_nonneg (h : ℝ) {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    0 ≤ gridH1Seminorm h w := gridH1Seminorm_apply h w ▸ Real.sqrt_nonneg _
/-- Pointwise bound `|w p| ≤ gridMaxNorm w` at every spatial node `p`. -/
theorem abs_apply_le_gridMaxNorm {M : ℕ} [NeZero M] (w : ZMod M → ℝ) (p : ZMod M) :
    |w p| ≤ gridMaxNorm w :=
  gridMaxNorm_apply w ▸ Finset.le_sup' (fun q ↦ |w q|) (Finset.mem_univ p)
/-- Characterization of upper bounds on `gridMaxNorm`. -/
theorem gridMaxNorm_le_iff {M : ℕ} [NeZero M] (w : ZMod M → ℝ) {C : ℝ} :
    gridMaxNorm w ≤ C ↔ ∀ p : ZMod M, |w p| ≤ C := by simp
/-- Nonnegativity of `gridMaxNorm`. -/
theorem gridMaxNorm_nonneg {M : ℕ} [NeZero M] (w : ZMod M → ℝ) : 0 ≤ gridMaxNorm w :=
  (abs_nonneg (w 0)).trans (abs_apply_le_gridMaxNorm w 0)
/-- Squaring `gridL2Norm h w` recovers `gridInner h w w` when `0 ≤ h`. -/
theorem gridL2Norm_sq {h : ℝ} (hh : 0 ≤ h) {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    gridL2Norm h w ^ 2 = gridInner h w w := by
  rw [gridL2Norm_apply, Real.sq_sqrt (gridInner_self_nonneg hh w)]
/-- Squaring `gridH1Seminorm h w` recovers `gridH1Inner h w w` when `0 ≤ h`. -/
theorem gridH1Seminorm_sq {h : ℝ} (hh : 0 ≤ h) {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    gridH1Seminorm h w ^ 2 = gridH1Inner h w w := by
  rw [gridH1Seminorm_apply, Real.sq_sqrt (gridH1Inner_self_nonneg hh w)]
/-- Definite positivity of `gridInner h w w` when `0 < h`. -/
theorem gridInner_self_eq_zero_iff {h : ℝ} (hh : 0 < h) {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    gridInner h w w = 0 ↔ w = 0 := by
  refine ⟨fun h0 ↦ funext fun p ↦ mul_self_eq_zero.mp ?_, fun hw ↦ hw ▸ gridInner_zero_left h 0⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ mul_self_nonneg (w q)).mp
    ((mul_eq_zero.mp (gridInner_apply h w w ▸ h0)).resolve_left hh.ne') p (Finset.mem_univ p)
/-- Definite positivity of `gridL2Norm h w` when `0 < h`. -/
theorem gridL2Norm_eq_zero_iff {h : ℝ} (hh : 0 < h) {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    gridL2Norm h w = 0 ↔ w = 0 := by
  rw [gridL2Norm_apply, Real.sqrt_eq_zero (gridInner_self_nonneg hh.le w),
    gridInner_self_eq_zero_iff hh]
/-- Definite positivity of `gridMaxNorm w`. -/
theorem gridMaxNorm_eq_zero_iff {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    gridMaxNorm w = 0 ↔ w = 0 := by
  refine ⟨fun h0 ↦ funext fun p ↦ abs_eq_zero.mp ?_, fun hw ↦ ?_⟩
  · exact le_antisymm (h0 ▸ abs_apply_le_gridMaxNorm w p) (abs_nonneg _)
  · subst hw; exact le_antisymm ((gridMaxNorm_le_iff 0).mpr (by simp)) (gridMaxNorm_nonneg 0)
/-- Discrete Cauchy-Schwarz inequality for `gridInner` and `gridL2Norm`. -/
theorem abs_gridInner_le {h : ℝ} (hh : 0 ≤ h) {M : ℕ} [NeZero M] (v w : ZMod M → ℝ) :
    |gridInner h v w| ≤ gridL2Norm h v * gridL2Norm h w := by
  have hcs := mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq .univ v w) (sq_nonneg h)
  refine abs_le_of_sq_le ?_ (mul_nonneg (gridL2Norm_nonneg h v) (gridL2Norm_nonneg h w))
  rw [mul_pow, gridL2Norm_sq hh, gridL2Norm_sq hh]
  simp only [gridInner_apply, sq] at *; linarith
/-- Discrete Cauchy-Schwarz inequality for `gridH1Inner` and `gridH1Seminorm`. -/
theorem abs_gridH1Inner_le {h : ℝ} (hh : 0 ≤ h) {M : ℕ} [NeZero M] (v w : ZMod M → ℝ) :
    |gridH1Inner h v w| ≤ gridH1Seminorm h v * gridH1Seminorm h w := by
  simpa only [gridH1Inner_eq_bwd, gridH1Seminorm_eq_bwd] using abs_gridInner_le hh _ _
/-- Triangle inequality for `gridL2Norm`. -/
theorem gridL2Norm_add_le {h : ℝ} (hh : 0 ≤ h) {M : ℕ} [NeZero M] (v w : ZMod M → ℝ) :
    gridL2Norm h (v + w) ≤ gridL2Norm h v + gridL2Norm h w := by
  refine le_of_sq_le ?_ (add_nonneg (gridL2Norm_nonneg h v) (gridL2Norm_nonneg h w))
  rw [gridL2Norm_sq hh (v + w), gridInner_add_left, gridInner_add_right, gridInner_add_right,
    gridInner_comm h w v, ← gridL2Norm_sq hh v, ← gridL2Norm_sq hh w]
  nlinarith [(le_abs_self _).trans (abs_gridInner_le hh v w)]
/-- Triangle inequality for `gridH1Seminorm`. -/
theorem gridH1Seminorm_add_le {h : ℝ} (hh : 0 ≤ h) {M : ℕ} [NeZero M] (v w : ZMod M → ℝ) :
    gridH1Seminorm h (v + w) ≤ gridH1Seminorm h v + gridH1Seminorm h w := by
  have hb : backwardDiffX h (v + w) = backwardDiffX h v + backwardDiffX h w :=
    funext fun _ ↦ by simp only [backwardDiffX_apply, Pi.add_apply]; ring
  simpa only [gridH1Seminorm_eq_bwd, hb] using gridL2Norm_add_le hh _ _
/-- Triangle inequality for `gridMaxNorm`. -/
theorem gridMaxNorm_add_le {M : ℕ} [NeZero M] (v w : ZMod M → ℝ) :
    gridMaxNorm (v + w) ≤ gridMaxNorm v + gridMaxNorm w :=
  (gridMaxNorm_le_iff _).mpr fun p ↦ (abs_add_le (v p) (w p)).trans
    (add_le_add (abs_apply_le_gridMaxNorm v p) (abs_apply_le_gridMaxNorm w p))
/-- Absolute homogeneity of `gridL2Norm`. -/
theorem gridL2Norm_smul (h : ℝ) {M : ℕ} [NeZero M] (c : ℝ) (w : ZMod M → ℝ) :
    gridL2Norm h (c • w) = |c| * gridL2Norm h w := by
  rw [gridL2Norm_apply, gridInner_smul_left, gridInner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← gridL2Norm_apply]
/-- Absolute homogeneity of `gridH1Seminorm`. -/
theorem gridH1Seminorm_smul (h : ℝ) {M : ℕ} [NeZero M] (c : ℝ) (w : ZMod M → ℝ) :
    gridH1Seminorm h (c • w) = |c| * gridH1Seminorm h w := by
  have hb : backwardDiffX h (c • w) = c • backwardDiffX h w :=
    funext fun _ ↦ by simp only [backwardDiffX_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [gridH1Seminorm_eq_bwd, hb, gridL2Norm_smul, ← gridH1Seminorm_eq_bwd]
/-- Absolute homogeneity of `gridMaxNorm`. -/
theorem gridMaxNorm_smul {M : ℕ} [NeZero M] (c : ℝ) (w : ZMod M → ℝ) :
    gridMaxNorm (c • w) = |c| * gridMaxNorm w := by
  have hle : ∀ (d : ℝ) (u : ZMod M → ℝ), gridMaxNorm (d • u) ≤ |d| * gridMaxNorm u := fun d u ↦
    (gridMaxNorm_le_iff _).mpr fun p ↦ by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_apply_le_gridMaxNorm u p) (abs_nonneg d)
  refine le_antisymm (hle c w) ?_; by_cases hc : c = 0
  · subst hc; simp
  · have hp := abs_pos.mpr hc; have hm := mul_le_mul_of_nonneg_left (hle c⁻¹ (c • w)) hp.le
    rwa [inv_smul_smul₀ hc, abs_inv, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at hm
/-- Discrete $L^2$-to-$L^\infty$ bound `gridL2Norm (spatialStep L M) w ≤ √L * gridMaxNorm w`. -/
theorem gridL2Norm_le_sqrt_mul_gridMaxNorm {L : ℝ} (hL : 0 < L) {M : ℕ} [NeZero M]
    (w : ZMod M → ℝ) : gridL2Norm (spatialStep L M) w ≤ Real.sqrt L * gridMaxNorm w := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hle : ∑ p : ZMod M, w p * w p ≤ ∑ _p : ZMod M, gridMaxNorm w ^ 2 :=
    Finset.sum_le_sum fun p _ ↦ by
      rw [← abs_mul_abs_self, sq]
      exact mul_self_le_mul_self (abs_nonneg _) (abs_apply_le_gridMaxNorm w p)
  have hsum : ∑ p : ZMod M, w p * w p ≤ (M : ℝ) * gridMaxNorm w ^ 2 := by
    simpa only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] using hle
  refine le_of_sq_le ?_ (mul_nonneg (Real.sqrt_nonneg L) (gridMaxNorm_nonneg w))
  rw [gridL2Norm_sq (spatialStep_pos hL M).le, gridInner_apply, spatialStep_apply, mul_pow,
    Real.sq_sqrt hL.le]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp)
/-- Inverse $L^\infty$-to-$L^2$ bound `gridMaxNorm w ≤ (1 / √h) * gridL2Norm h w`. -/
theorem gridMaxNorm_le_inv_sqrt_gridL2Norm {h : ℝ} (hh : 0 < h) {M : ℕ} [NeZero M]
    (w : ZMod M → ℝ) : gridMaxNorm w ≤ (1 / Real.sqrt h) * gridL2Norm h w :=
  (gridMaxNorm_le_iff w).mpr fun p ↦ abs_le_of_sq_le (by
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hh.le, gridL2Norm_sq hh.le, one_div_mul_eq_div,
      le_div_iff₀ hh, gridInner_apply, sq]; linarith [mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun q _ ↦ mul_self_nonneg (w q)) (Finset.mem_univ p)) hh.le])
    (mul_nonneg (by positivity) (gridL2Norm_nonneg h w))
/-- Translation invariance of `gridL2Norm` under `shiftPlus`. -/
theorem gridL2Norm_shiftPlus (h : ℝ) {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    gridL2Norm h (shiftPlus w) = gridL2Norm h w := by
  simp only [gridL2Norm_apply, gridInner_apply, shiftPlus_apply]; congr 2
  exact Equiv.sum_comp (Equiv.addRight (1 : ZMod M)) (fun p ↦ w p * w p)
/-- Translation invariance of `gridL2Norm` under `shiftMinus`. -/
theorem gridL2Norm_shiftMinus (h : ℝ) {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    gridL2Norm h (shiftMinus w) = gridL2Norm h w := by
  simp only [gridL2Norm_apply, gridInner_apply, shiftMinus_apply]; congr 2
  exact Equiv.sum_comp (Equiv.subRight (1 : ZMod M)) (fun p ↦ w p * w p)
/-- The discrete $L^2$ norm of `forwardDiffX h w` equals `gridH1Seminorm h w`. -/
theorem gridL2Norm_forwardDiffX_eq_gridH1Seminorm (h : ℝ) {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    gridL2Norm h (forwardDiffX h w) = gridH1Seminorm h w := by
  rw [show forwardDiffX h w = shiftPlus (backwardDiffX h w) from funext fun p ↦ by
    rw [forwardDiffX_apply, shiftPlus_apply, backwardDiffX_apply, add_sub_cancel_right],
    gridL2Norm_shiftPlus, gridH1Seminorm_eq_bwd]
/-- Crank-Nicolson temporal difference-average identity for `gridInner`. -/
theorem gridInner_timeDiff_timeAvg {h τ : ℝ} (hh : 0 ≤ h) (hτ : τ ≠ 0) {M : ℕ} [NeZero M]
    (u : ℕ → ZMod M → ℝ) (l : ℕ) : gridInner h (timeDiff τ u l) (timeAvg u l) =
      (1 / (2 * τ)) * (gridL2Norm h (u l) ^ 2 - gridL2Norm h (u (l - 1)) ^ 2) := by
  rw [gridL2Norm_sq hh, gridL2Norm_sq hh, gridInner_apply, gridInner_apply, gridInner_apply]
  have hpt : ∀ p : ZMod M, timeDiff τ u l p * timeAvg u l p =
      (1 / (2 * τ)) * (u l p * u l p - u (l - 1) p * u (l - 1) p) := fun p ↦ by
    rw [timeDiff_apply, timeAvg_apply]; field_simp; ring
  simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib]; ring
private lemma bwd_timeAvg (h : ℝ) {M : ℕ} (u : ℕ → ZMod M → ℝ) (l : ℕ) :
    backwardDiffX h (timeAvg u l) = timeAvg (fun n ↦ backwardDiffX h (u n)) l :=
  funext fun p ↦ by simp only [backwardDiffX_apply, timeAvg_apply]; ring
/-- Crank-Nicolson temporal difference-average identity for `gridH1Inner`. -/
theorem gridH1Inner_timeDiff_timeAvg {h τ : ℝ} (hh : 0 ≤ h) (hτ : τ ≠ 0) {M : ℕ} [NeZero M]
    (u : ℕ → ZMod M → ℝ) (l : ℕ) : gridH1Inner h (timeDiff τ u l) (timeAvg u l) =
      (1 / (2 * τ)) * (gridH1Seminorm h (u l) ^ 2 - gridH1Seminorm h (u (l - 1)) ^ 2) := by
  rw [gridH1Inner_eq_bwd, show backwardDiffX h (timeDiff τ u l) =
    timeDiff τ (fun n ↦ backwardDiffX h (u n)) l from funext fun _ ↦ by
      simp only [backwardDiffX_apply, timeDiff_apply]; ring,
    bwd_timeAvg, gridInner_timeDiff_timeAvg hh hτ, ← gridH1Seminorm_eq_bwd,
    ← gridH1Seminorm_eq_bwd]
/-- Convexity bound for the squared $L^2$ norm of the Crank-Nicolson temporal average. -/
theorem gridL2Norm_timeAvg_sq_le {h : ℝ} (hh : 0 ≤ h) {M : ℕ} [NeZero M]
    (u : ℕ → ZMod M → ℝ) (l : ℕ) : gridL2Norm h (timeAvg u l) ^ 2 ≤
      (1 / 2 : ℝ) * (gridL2Norm h (u l) ^ 2 + gridL2Norm h (u (l - 1)) ^ 2) := by
  simp only [gridL2Norm_sq hh, gridInner_apply]
  have hsum : ∑ p : ZMod M, timeAvg u l p * timeAvg u l p ≤ (1 / 2 : ℝ) *
      (∑ p : ZMod M, u l p * u l p + ∑ p : ZMod M, u (l - 1) p * u (l - 1) p) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_le_sum fun p _ ↦ by
      rw [timeAvg_apply]; nlinarith [sq_nonneg (u l p - u (l - 1) p)]
  linarith [mul_le_mul_of_nonneg_left hsum hh]
/-- Convexity bound for the squared $H^1$ seminorm of the Crank-Nicolson temporal average. -/
theorem gridH1Seminorm_timeAvg_sq_le {h : ℝ} (hh : 0 ≤ h) {M : ℕ} [NeZero M]
    (u : ℕ → ZMod M → ℝ) (l : ℕ) : gridH1Seminorm h (timeAvg u l) ^ 2 ≤
      (1 / 2 : ℝ) * (gridH1Seminorm h (u l) ^ 2 + gridH1Seminorm h (u (l - 1)) ^ 2) := by
  simpa only [gridH1Seminorm_eq_bwd, bwd_timeAvg] using gridL2Norm_timeAvg_sq_le hh _ l
/-! ### 3. Discrete inverse and periodic Poincaré-Sobolev inequalities -/
/-- Discrete inverse inequality `gridH1Seminorm h w ≤ (2 / h) * gridL2Norm h w` for `0 < h`. -/
theorem gridH1Seminorm_le_two_div_step_gridL2Norm {h : ℝ} (hh : 0 < h) {M : ℕ} [NeZero M]
    (w : ZMod M → ℝ) : gridH1Seminorm h w ≤ (2 / h) * gridL2Norm h w := by
  have hd : backwardDiffX h w = (1 / h) • (w + (-1 : ℝ) • shiftMinus w) := funext fun p ↦ by
    simp only [backwardDiffX_apply, Pi.smul_apply, Pi.add_apply, shiftMinus_apply, smul_eq_mul]
    ring
  have htri := gridL2Norm_add_le hh.le w ((-1 : ℝ) • shiftMinus w)
  rw [gridL2Norm_smul, abs_neg, abs_one, one_mul, gridL2Norm_shiftMinus] at htri
  rw [gridH1Seminorm_eq_bwd, hd, gridL2Norm_smul, abs_of_pos (one_div_pos.mpr hh)]
  exact (mul_le_mul_of_nonneg_left htri (one_div_nonneg.mpr hh.le)).trans_eq (by ring)
/-- Centered-difference $L^2$ bound `gridL2Norm h (centerDiffX h w) ≤ gridH1Seminorm h w`. -/
theorem gridL2Norm_centerDiffX_le_gridH1Seminorm {h : ℝ} (hh : 0 ≤ h) {M : ℕ} [NeZero M]
    (w : ZMod M → ℝ) : gridL2Norm h (centerDiffX h w) ≤ gridH1Seminorm h w := by
  have havg : centerDiffX h w = (1 / 2 : ℝ) • (forwardDiffX h w + backwardDiffX h w) := by
    ext p; simp only [centerDiffX_apply, Pi.smul_apply, Pi.add_apply, forwardDiffX_apply,
      backwardDiffX_apply, smul_eq_mul]; ring
  rw [havg, gridL2Norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have htri := gridL2Norm_add_le hh (forwardDiffX h w) (backwardDiffX h w)
  rw [gridL2Norm_forwardDiffX_eq_gridH1Seminorm, ← gridH1Seminorm_eq_bwd] at htri; linarith
private def finEquivZMod (M : ℕ) [NeZero M] : Fin M ≃ ZMod M where
  toFun j := (j.val : ZMod M); invFun p := ⟨p.val, ZMod.val_lt p⟩
  left_inv j := by ext; dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
  right_inv p := ZMod.natCast_zmod_val p
private lemma sum_range_add_natCast {M : ℕ} [NeZero M] (g : ZMod M → ℝ) (q : ZMod M) :
    ∑ j ∈ Finset.range M, g (q + (j : ZMod M)) = ∑ p : ZMod M, g p := by
  rw [← Fin.sum_univ_eq_sum_range]; exact Equiv.sum_comp ((finEquivZMod M).trans (.addLeft q)) g
private lemma telescoping_add_natCast {M : ℕ} (w : ZMod M → ℝ) (q : ZMod M) (k : ℕ) :
    w (q + (k : ZMod M)) - w q =
      ∑ j ∈ Finset.range k, (w (q + (j : ZMod M) + 1) - w (q + (j : ZMod M))) := by
  induction k with | zero => simp | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.cast_add, Nat.cast_one, ← add_assoc]; ring
private lemma neg_telescoping_complement {M : ℕ} (w : ZMod M → ℝ) (q : ZMod M) {k : ℕ}
    (hk : k ≤ M) : w (q + (k : ZMod M)) - w q = -∑ j ∈ Finset.range (M - k),
      (w (q + ((k + j : ℕ) : ZMod M) + 1) - w (q + ((k + j : ℕ) : ZMod M))) := by
  have hf := telescoping_add_natCast w q M; rw [ZMod.natCast_self, add_zero, sub_self] at hf
  have hsp := Finset.sum_range_add (fun j ↦ w (q + j + 1) - w (q + j)) k (M - k)
  rw [Nat.add_sub_cancel' hk, ← hf, ← telescoping_add_natCast w q k] at hsp; linarith
private lemma sum_forward_diff_sq_eq {L : ℝ} (hL : 0 < L) {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    ∑ r : ZMod M, (w (r + 1) - w r) ^ 2 =
      spatialStep L M * gridH1Seminorm (spatialStep L M) w ^ 2 := by
  have hh := spatialStep_pos hL M; have hh_ne : spatialStep L M ≠ 0 := hh.ne'
  rw [← gridL2Norm_forwardDiffX_eq_gridH1Seminorm, gridL2Norm_sq hh.le, gridInner_apply,
    ← mul_assoc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [forwardDiffX_apply]; field_simp
private lemma mul_sub_sq_le {M : ℕ} [NeZero M] (w : ZMod M → ℝ) (q : ZMod M) {k : ℕ}
    (hk : k ≤ M) : (M : ℝ) * (w (q + (k : ZMod M)) - w q) ^ 2 ≤
      ((k : ℝ) * ((M : ℝ) - (k : ℝ))) * ∑ r : ZMod M, (w (r + 1) - w r) ^ 2 := by
  let d : ZMod M → ℝ := fun r ↦ w (r + 1) - w r
  have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (.range k) (fun _ ↦ (1 : ℝ)) fun j ↦ d (q + j)
  have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (.range (M - k)) (fun _ ↦ (1 : ℝ))
    fun j ↦ d (q + ↑(k + j))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at hcs1 hcs2; rw [← telescoping_add_natCast w q k] at hcs1
  rw [show (∑ j ∈ Finset.range (M - k), d (q + ((k + j : ℕ) : ZMod M))) ^ 2 =
    (w (q + (k : ZMod M)) - w q) ^ 2 by rw [neg_telescoping_complement w q hk, neg_sq],
    Nat.cast_sub hk] at hcs2
  have hm := add_le_add (mul_le_mul_of_nonneg_left hcs1 (sub_nonneg.mpr (Nat.cast_le.mpr hk)))
    (mul_le_mul_of_nonneg_left hcs2 (Nat.cast_nonneg k))
  have hsp := Finset.sum_range_add (fun j ↦ d (q + (j : ZMod M)) ^ 2) k (M - k)
  rw [Nat.add_sub_cancel' hk, sum_range_add_natCast (fun r ↦ d r ^ 2) q] at hsp
  exact (by ring : (M : ℝ) * (w (q + (k : ZMod M)) - w q) ^ 2 = _).trans_le
    (hm.trans_eq (by linear_combination ((k : ℝ) * ((M : ℝ) - (k : ℝ))) * hsp.symm))
private lemma abs_sub_le_sqrt_div_two_h1 {L : ℝ} (hL : 0 < L) {M : ℕ} [NeZero M]
    (w : ZMod M → ℝ) (p q : ZMod M) :
    |w p - w q| ≤ (Real.sqrt L / 2) * gridH1Seminorm (spatialStep L M) w := by
  let k : ℕ := (p - q).val; have hk : k ≤ M := (ZMod.val_lt (p - q)).le
  have hpq : q + (k : ZMod M) = p := by dsimp [k]; rw [ZMod.natCast_zmod_val, add_sub_cancel]
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M); have hM_ne := hM_pos.ne'
  set g := gridH1Seminorm (spatialStep L M) w ^ 2; have hterm := mul_sub_sq_le w q hk
  rw [hpq, sum_forward_diff_sq_eq hL, show gridH1Seminorm (spatialStep L M) w ^ 2 = g from rfl,
    spatialStep_apply] at hterm
  have ham : (k : ℝ) * (M - k) ≤ (M : ℝ) ^ 2 / 4 := by nlinarith [sq_nonneg (2 * (k : ℝ) - M)]
  have hbound : (M : ℝ) * (w p - w q) ^ 2 ≤ (M : ℝ) * ((L / 4) * g) :=
    hterm.trans ((mul_le_mul_of_nonneg_right ham (by positivity)).trans_eq (by field_simp))
  refine abs_le_of_sq_le ?_ (mul_nonneg (by positivity) (gridH1Seminorm_nonneg _ w))
  rw [mul_pow, div_pow, Real.sq_sqrt hL.le, show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact le_of_mul_le_mul_left hbound hM_pos
private lemma sum_sub_sq_le_h1 {M : ℕ} [NeZero M] (w : ZMod M → ℝ) (q : ZMod M) :
    ∑ p : ZMod M, (w p - w q) ^ 2 ≤
      ((M : ℝ) ^ 2 / 6) * ∑ r : ZMod M, (w (r + 1) - w r) ^ 2 := by
  have h1 : ∀ n : ℕ, 2 * ∑ k ∈ Finset.range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := fun n ↦ by
    induction n with | zero => simp | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hc : ∀ n : ℕ, 6 * ∑ k ∈ Finset.range n, (k : ℝ) * (n - k) = (n : ℝ) ^ 3 - n := fun n ↦ by
    induction n with | zero => simp | succ n ih =>
      rw [Finset.sum_range_succ, show ∑ k ∈ Finset.range n, (k : ℝ) * (↑(n + 1) - (k : ℝ)) =
        (∑ k ∈ Finset.range n, (k : ℝ) * (n - k)) + ∑ k ∈ Finset.range n, (k : ℝ) by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring]
      push_cast; linear_combination ih + 3 * h1 n
  have hcube_le : ∑ k ∈ Finset.range M, (k : ℝ) * ((M : ℝ) - (k : ℝ)) ≤ (M : ℝ) ^ 3 / 6 := by
    linarith [hc M, Nat.cast_nonneg (α := ℝ) M]
  have hs := Finset.sum_le_sum fun k hk ↦ mul_sub_sq_le w q (Finset.mem_range.mp hk).le
  rw [← Finset.mul_sum, sum_range_add_natCast (fun p ↦ (w p - w q) ^ 2) q,
    ← Finset.sum_mul] at hs
  have hS : 0 ≤ ∑ r : ZMod M, (w (r + 1) - w r) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact le_of_mul_le_mul_left (hs.trans ((mul_le_mul_of_nonneg_right hcube_le hS).trans_eq
    (by ring))) (Nat.cast_pos.mpr (NeZero.pos M))
/-- Discrete periodic Sobolev $L^\infty$ inequality for grid functions vanishing at a node. -/
theorem gridMaxNorm_le_of_exists_eq_zero {L : ℝ} (hL : 0 < L) {M : ℕ} [NeZero M]
    {w : ZMod M → ℝ} (hzero : ∃ p₀ : ZMod M, w p₀ = 0) :
    gridMaxNorm w ≤ (Real.sqrt L / 2) * gridH1Seminorm (spatialStep L M) w := by
  obtain ⟨p₀, hp₀⟩ := hzero; exact (gridMaxNorm_le_iff w).mpr fun p ↦ by
    simpa only [hp₀, sub_zero] using abs_sub_le_sqrt_div_two_h1 hL w p p₀
/-- Discrete periodic Poincaré $L^2$ inequality for grid functions vanishing at a node. -/
theorem gridL2Norm_le_of_exists_eq_zero {L : ℝ} (hL : 0 < L) {M : ℕ} [NeZero M]
    {w : ZMod M → ℝ} (hzero : ∃ p₀ : ZMod M, w p₀ = 0) : gridL2Norm (spatialStep L M) w ≤
      (L / Real.sqrt 6) * gridH1Seminorm (spatialStep L M) w := by
  obtain ⟨p₀, hp₀⟩ := hzero; have hh : 0 < spatialStep L M := spatialStep_pos hL M
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M); have hs := sum_sub_sq_le_h1 w p₀
  simp only [hp₀, sub_zero, sum_forward_diff_sq_eq hL] at hs
  refine le_of_sq_le ?_ (mul_nonneg (by positivity) (gridH1Seminorm_nonneg _ w))
  rw [gridL2Norm_sq hh.le, gridInner_apply, mul_pow, div_pow, Real.sq_sqrt (by norm_num),
    show ∑ p : ZMod M, w p * w p = ∑ p : ZMod M, w p ^ 2 from
      Finset.sum_congr rfl fun p _ ↦ (sq (w p)).symm]
  exact (mul_le_mul_of_nonneg_left hs hh.le).trans_eq (by rw [spatialStep_apply]; field_simp)
/-- Unconditional mean-subtracted discrete periodic Sobolev $L^\infty$ inequality. -/
theorem gridMaxNorm_sub_gridMean_le {L : ℝ} (hL : 0 < L) {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    gridMaxNorm (fun p ↦ w p - gridMean w) ≤
      (Real.sqrt L / 2) * gridH1Seminorm (spatialStep L M) w := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M); have hM_ne := hM_pos.ne'
  refine (gridMaxNorm_le_iff _).mpr fun p ↦ ?_
  rw [show w p - gridMean w = (∑ q : ZMod M, (w p - w q)) / (M : ℝ) by
    rw [gridMean_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]; field_simp, abs_div, abs_of_pos hM_pos, div_le_iff₀ hM_pos]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun q _ ↦ abs_sub_le_sqrt_div_two_h1 hL w p q).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring))
/-- Unconditional mean-subtracted discrete periodic Poincaré $L^2$ inequality. -/
theorem gridL2Norm_sub_gridMean_le {L : ℝ} (hL : 0 < L) {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    gridL2Norm (spatialStep L M) (fun p ↦ w p - gridMean w) ≤
      (L / Real.sqrt 6) * gridH1Seminorm (spatialStep L M) w := by
  let h := spatialStep L M; have hh : 0 < h := spatialStep_pos hL M
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M); let v := fun p ↦ w p - w 0
  have hv_h1 : gridH1Seminorm h v = gridH1Seminorm h w := by
    rw [gridH1Seminorm_eq_bwd, show backwardDiffX h v = backwardDiffX h w from
      funext fun p ↦ by simp only [backwardDiffX_apply, v]; ring, ← gridH1Seminorm_eq_bwd]
  have hsz : ∑ p : ZMod M, (w p - gridMean w) = 0 := by
    rw [gridMean_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]; field_simp; ring
  have hpy : ∑ p : ZMod M, v p * v p = (∑ p : ZMod M, (w p - gridMean w) * (w p - gridMean w)) +
      (M : ℝ) * (gridMean w - w 0) ^ 2 := by
    have hpt : ∀ p : ZMod M, v p * v p = (w p - gridMean w) * (w p - gridMean w) +
        2 * (gridMean w - w 0) * (w p - gridMean w) + (gridMean w - w 0) ^ 2 := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsz, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  refine (le_of_sq_le ?_ (gridL2Norm_nonneg h v)).trans
    (hv_h1 ▸ gridL2Norm_le_of_exists_eq_zero hL (w := v) ⟨0, sub_self (w 0)⟩)
  rw [gridL2Norm_sq hh.le, gridL2Norm_sq hh.le, gridInner_apply, gridInner_apply, hpy, mul_add]
  linarith [show 0 ≤ h * ((M : ℝ) * (gridMean w - w 0) ^ 2) by positivity]
/-- Discrete periodic Sobolev $L^\infty$ inequality for zero-sum periodic grid functions. -/
theorem gridMaxNorm_le_of_sum_eq_zero {L : ℝ} (hL : 0 < L) {M : ℕ} [NeZero M]
    {w : ZMod M → ℝ} (hmean : ∑ p : ZMod M, w p = 0) :
    gridMaxNorm w ≤ (Real.sqrt L / 2) * gridH1Seminorm (spatialStep L M) w := by
  simpa only [gridMean_apply, hmean, zero_div, sub_zero] using gridMaxNorm_sub_gridMean_le hL w
/-- Discrete periodic Poincaré $L^2$ inequality for zero-sum periodic grid functions. -/
theorem gridL2Norm_le_of_sum_eq_zero {L : ℝ} (hL : 0 < L) {M : ℕ} [NeZero M]
    {w : ZMod M → ℝ} (hmean : ∑ p : ZMod M, w p = 0) : gridL2Norm (spatialStep L M) w ≤
      (L / Real.sqrt 6) * gridH1Seminorm (spatialStep L M) w := by
  simpa only [gridMean_apply, hmean, zero_div, sub_zero] using gridL2Norm_sub_gridMean_le hL w
/-- Unconditional full-$H^1$ discrete periodic Sobolev $L^\infty$ embedding. -/
theorem gridMaxNorm_le_l2_add_h1 {L : ℝ} (hL : 0 < L) {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    gridMaxNorm w ≤ (1 / Real.sqrt L) * gridL2Norm (spatialStep L M) w +
      (Real.sqrt L / 2) * gridH1Seminorm (spatialStep L M) w := by
  have hh : 0 ≤ spatialStep L M := (spatialStep_pos hL M).le
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod M)) (fun _ ↦ (1 : ℝ)) w
  simp only [one_mul, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
    sq] at hc
  have hmean_le : |gridMean w| ≤ (1 / Real.sqrt L) * gridL2Norm (spatialStep L M) w :=
    abs_le_of_sq_le (by
      rw [gridMean_apply, div_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt hL.le,
        gridL2Norm_sq hh, gridInner_apply, spatialStep_apply, div_le_iff₀ (by positivity)]
      exact (by rw [sq] : (∑ p : ZMod M, w p) ^ 2 = _).trans_le (hc.trans_eq (by field_simp)))
      (mul_nonneg (by positivity) (gridL2Norm_nonneg _ w))
  refine (gridMaxNorm_le_iff w).mpr fun p ↦ ?_
  have hsub := (abs_apply_le_gridMaxNorm (fun q ↦ w q - gridMean w) p).trans
    (gridMaxNorm_sub_gridMean_le hL w)
  linarith [show |w p| ≤ |gridMean w| + |w p - gridMean w| by
    simpa only [add_sub_cancel] using abs_add_le (gridMean w) (w p - gridMean w)]
/-! ### 4. Discrete summation-by-parts and skew-symmetry identities -/
private lemma sum_shift_mul {M : ℕ} [NeZero M] (a b : ZMod M → ℝ) :
    ∑ p : ZMod M, a (p + 1) * b p = ∑ p : ZMod M, a p * b (p - 1) := by
  simpa only [Equiv.subRight_apply, sub_add_cancel] using
    (Equiv.sum_comp (Equiv.subRight (1 : ZMod M)) (fun p ↦ a (p + 1) * b p)).symm
/-- Discrete summation by parts on the right: `⟨v, δ_xx w⟩ = -(v, w)`. -/
theorem gridInner_secondDiffX_right {h : ℝ} (hh : h ≠ 0) {M : ℕ} [NeZero M]
    (v w : ZMod M → ℝ) : gridInner h v (secondDiffX h w) = -gridH1Inner h v w := by
  rw [gridInner_apply, gridH1Inner_apply, Finset.mul_sum, Finset.mul_sum]
  have hpt : ∀ p : ZMod M, h * (v p * secondDiffX h w p) =
      backwardDiffX h w (p + 1) * v p - v p * backwardDiffX h w p := fun p ↦ by
    simp only [secondDiffX_eq_threePoint, backwardDiffX_apply, add_sub_cancel_right]
    field_simp; ring
  simp_rw [hpt, Finset.sum_sub_distrib]; rw [sum_shift_mul (backwardDiffX h w) v,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by simp only [backwardDiffX_apply]; field_simp; ring
/-- Discrete summation by parts on the left: `⟨δ_xx v, w⟩ = -(v, w)`. -/
theorem gridInner_secondDiffX_left {h : ℝ} (hh : h ≠ 0) {M : ℕ} [NeZero M] (v w : ZMod M → ℝ) :
    gridInner h (secondDiffX h v) w = -gridH1Inner h v w := by
  rw [gridInner_comm, gridInner_secondDiffX_right hh, gridH1Inner_comm]
/-- Symmetry of `secondDiffX` with respect to `gridInner`. -/
theorem gridInner_secondDiffX_symm {h : ℝ} (hh : h ≠ 0) {M : ℕ} [NeZero M] (v w : ZMod M → ℝ) :
    gridInner h v (secondDiffX h w) = gridInner h (secondDiffX h v) w := by
  rw [gridInner_secondDiffX_right hh, gridInner_secondDiffX_left hh]
/-- Skew-symmetry of `centerDiffX` with respect to `gridInner`. -/
theorem gridInner_centerDiffX_skew {h : ℝ} (hh : h ≠ 0) {M : ℕ} [NeZero M] (v w : ZMod M → ℝ) :
    gridInner h (centerDiffX h v) w = -gridInner h v (centerDiffX h w) := by
  have hc : ∀ (a b : ZMod M → ℝ) (p : ZMod M), h * (centerDiffX h a p * b p) =
      (1 / 2 : ℝ) * (a (p + 1) * b p - b p * a (p - 1)) := fun a b p ↦ by
    rw [centerDiffX_apply]; field_simp
  rw [gridInner_comm h v, gridInner_apply, gridInner_apply, Finset.mul_sum, Finset.mul_sum]
  simp_rw [hc, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [sum_shift_mul v w, sum_shift_mul w v]; ring
/-- Orthogonality `⟨Δ_x w, w⟩ = 0` for any periodic grid function `w`. -/
theorem gridInner_centerDiffX_self {h : ℝ} (hh : h ≠ 0) {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    gridInner h (centerDiffX h w) w = 0 := by
  have h1 := gridInner_centerDiffX_skew hh w w; rw [gridInner_comm h w] at h1; linarith
/-- `centerDiffX` and `secondDiffX` commute on periodic grid functions. -/
theorem centerDiffX_secondDiffX_comm (h : ℝ) {M : ℕ} (w : ZMod M → ℝ) :
    centerDiffX h (secondDiffX h w) = secondDiffX h (centerDiffX h w) := by
  ext p; simp only [centerDiffX_apply, secondDiffX_eq_threePoint]; ring_nf
/-- Orthogonality `⟨Δ_x w, δ_xx w⟩ = 0` for any periodic grid function `w`. -/
theorem gridInner_centerDiffX_secondDiffX_self {h : ℝ} (hh : h ≠ 0) {M : ℕ} [NeZero M]
    (w : ZMod M → ℝ) : gridInner h (centerDiffX h w) (secondDiffX h w) = 0 := by
  have h1 := gridInner_centerDiffX_skew hh w (secondDiffX h w)
  rw [centerDiffX_secondDiffX_comm, gridInner_secondDiffX_symm hh w (centerDiffX h w),
    gridInner_comm h (secondDiffX h w)] at h1; linarith
/-- Skew-symmetry of `u ↦ advectionPsi h v u` with respect to `gridInner`. -/
theorem gridInner_advectionPsi_skew {h : ℝ} (hh : h ≠ 0) {M : ℕ} [NeZero M]
    (v u z : ZMod M → ℝ) :
    gridInner h (advectionPsi h v u) z = -gridInner h u (advectionPsi h v z) := by
  have hexp : ∀ a : ZMod M → ℝ, advectionPsi h v a =
      (1 / 3 : ℝ) • ((fun p ↦ v p * centerDiffX h a p) + centerDiffX h (fun p ↦ v p * a p)) :=
    fun a ↦ funext fun p ↦ by simp [advectionPsi_apply]
  have hm : ∀ a b, gridInner h (fun p ↦ v p * a p) b = gridInner h a (fun p ↦ v p * b p) := by
    intro a b; simp only [gridInner_apply]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp u, hexp z, gridInner_smul_left, gridInner_smul_right, gridInner_add_left,
    gridInner_add_right, hm (centerDiffX h u) z, gridInner_centerDiffX_skew hh u,
    gridInner_centerDiffX_skew hh (fun p ↦ v p * u p) z, hm u (centerDiffX h z)]; ring
/-- Energy-conservation orthogonality `⟨Ψ(v, w), w⟩ = 0` for the discrete Burgers operator. -/
theorem gridInner_advectionPsi_self {h : ℝ} (hh : h ≠ 0) {M : ℕ} [NeZero M] (v w : ZMod M → ℝ) :
    gridInner h (advectionPsi h v w) w = 0 := by
  have h1 := gridInner_advectionPsi_skew hh v w w; rw [gridInner_comm h w] at h1; linarith
/-! ### 5. Compact Padé energy coercivity, auxiliary identities, and operator invertibility -/
/-- `secondDiffX h` bundled as an `ℝ`-linear map on `ZMod M → ℝ`. -/
noncomputable def secondDiffXLinearMap (h : ℝ) {M : ℕ} : (ZMod M → ℝ) →ₗ[ℝ] (ZMod M → ℝ) where
  toFun := secondDiffX h
  map_add' _ _ := funext fun _ ↦ by simp only [secondDiffX_eq_threePoint, Pi.add_apply]; ring
  map_smul' _ _ := funext fun _ ↦ by
    simp only [secondDiffX_eq_threePoint, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
/-- Evaluation of `secondDiffXLinearMap`. -/
@[simp] theorem secondDiffXLinearMap_apply (h : ℝ) {M : ℕ} (w : ZMod M → ℝ) :
    secondDiffXLinearMap h w = secondDiffX h w := by rfl
/-- Lower bound `|u|_1^2 + (h^2 / 18) ‖w‖^2 ≤ compactSliceEnergy h u w` for `0 < h`. -/
theorem compactSliceEnergy_ge {h : ℝ} (hh : 0 < h) {M : ℕ} [NeZero M] (u w : ZMod M → ℝ) :
    gridH1Seminorm h u ^ 2 + (h ^ 2 / 18) * gridL2Norm h w ^ 2 ≤ compactSliceEnergy h u w := by
  have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gridH1Seminorm_nonneg h w)
    (gridH1Seminorm_le_two_div_step_gridL2Norm hh w) 2) (by positivity : 0 ≤ h ^ 4 / 144)
  have hh_ne : h ≠ 0 := hh.ne'; rw [show (h ^ 4 / 144) * ((2 / h) * gridL2Norm h w) ^ 2 =
    (h ^ 2 / 36) * gridL2Norm h w ^ 2 by field_simp; ring] at hmul
  rw [compactSliceEnergy_apply]; linarith
/-- Nonnegativity of `compactSliceEnergy h u w` for `0 < h`. -/
theorem compactSliceEnergy_nonneg {h : ℝ} (hh : 0 < h) {M : ℕ} [NeZero M] (u w : ZMod M → ℝ) :
    0 ≤ compactSliceEnergy h u w := by
  linarith [compactSliceEnergy_ge hh u w, sq_nonneg (gridH1Seminorm h u),
    show 0 ≤ (h ^ 2 / 18) * gridL2Norm h w ^ 2 by positivity]
private lemma compactAux_eqs {h : ℝ} {M : ℕ} {v w S : ZMod M → ℝ}
    (hw : ∀ p, w p = secondDiffX h v p - (h ^ 2 / 12) * secondDiffX h w p + S p) :
    w = secondDiffX h v - (h ^ 2 / 12) • secondDiffX h w + S ∧
      secondDiffX h v = w + (h ^ 2 / 12) • secondDiffX h w - S := by
  refine ⟨funext fun p ↦ ?_, funext fun p ↦ ?_⟩ <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> linarith [hw p]
/-- Polarized inner-product identity for pairs satisfying the compact Padé relation. -/
theorem gridInner_polarized_of_compactAux {h : ℝ} (hh : h ≠ 0) {M : ℕ} [NeZero M]
    {v₁ w₁ S₁ v₂ w₂ S₂ : ZMod M → ℝ}
    (hw₁ : ∀ p : ZMod M, w₁ p = secondDiffX h v₁ p - (h ^ 2 / 12) * secondDiffX h w₁ p + S₁ p)
    (hw₂ : ∀ p : ZMod M, w₂ p = secondDiffX h v₂ p - (h ^ 2 / 12) * secondDiffX h w₂ p + S₂ p) :
    gridInner h w₁ v₂ = -gridH1Inner h v₁ v₂ - (h ^ 2 / 12) * gridInner h w₁ w₂ +
      (h ^ 4 / 144) * gridH1Inner h w₁ w₂ + (h ^ 2 / 12) * gridInner h w₁ S₂ +
        gridInner h S₁ v₂ := by
  (conv_lhs => rw [(compactAux_eqs hw₁).1]); rw [gridInner_add_left, gridInner_sub_left,
    gridInner_smul_left, gridInner_secondDiffX_left hh v₁ v₂,
    ← gridInner_secondDiffX_symm hh w₁ v₂, (compactAux_eqs hw₂).2, gridInner_sub_right,
    gridInner_add_right, gridInner_smul_right, gridInner_secondDiffX_right hh w₁ w₂]; ring
/-- Exact inner-product identity for `w_p = δ_xx v_p - (h^2 / 12) δ_xx w_p + S_p`. -/
theorem gridInner_eq_of_compactAux {h : ℝ} (hh : 0 < h) {M : ℕ} [NeZero M] {v w S : ZMod M → ℝ}
    (hw : ∀ p : ZMod M, w p = secondDiffX h v p - (h ^ 2 / 12) * secondDiffX h w p + S p) :
    gridInner h w v = -gridH1Seminorm h v ^ 2 - (h ^ 2 / 12) * gridL2Norm h w ^ 2 +
      (h ^ 4 / 144) * gridH1Seminorm h w ^ 2 + (h ^ 2 / 12) * gridInner h w S +
        gridInner h S v := by
  rw [gridInner_polarized_of_compactAux hh.ne' hw hw, ← gridH1Seminorm_sq hh.le v,
    ← gridL2Norm_sq hh.le w, ← gridH1Seminorm_sq hh.le w]
/-- Upper bound on `⟨w, v⟩` for `w_p = δ_xx v_p - (h^2 / 12) δ_xx w_p + S_p`. -/
theorem gridInner_le_of_compactAux {h : ℝ} (hh : 0 < h) {M : ℕ} [NeZero M] {v w S : ZMod M → ℝ}
    (hw : ∀ p : ZMod M, w p = secondDiffX h v p - (h ^ 2 / 12) * secondDiffX h w p + S p) :
    gridInner h w v ≤ -gridH1Seminorm h v ^ 2 - (h ^ 2 / 18) * gridL2Norm h w ^ 2 +
      (h ^ 2 / 12) * gridInner h w S + gridInner h S v := by
  have hge := compactSliceEnergy_ge hh v w; rw [compactSliceEnergy_apply] at hge
  linarith [gridInner_eq_of_compactAux hh hw]
/-- Centered-difference identity for `w_p = δ_xx v_p - (h^2 / 12) δ_xx w_p + S_p`. -/
theorem gridInner_centerDiffX_of_compactAux {h : ℝ} (hh : h ≠ 0) {M : ℕ} [NeZero M]
    {v w S : ZMod M → ℝ}
    (hw : ∀ p : ZMod M, w p = secondDiffX h v p - (h ^ 2 / 12) * secondDiffX h w p + S p) :
    gridInner h (centerDiffX h w) v =
      (h ^ 2 / 12) * gridInner h (centerDiffX h w) S + gridInner h (centerDiffX h S) v := by
  have hcw : centerDiffX h w = centerDiffX h (secondDiffX h v) -
      (h ^ 2 / 12) • centerDiffX h (secondDiffX h w) + centerDiffX h S := by
    (conv_lhs => rw [(compactAux_eqs hw).1]); ext p
    simp only [centerDiffX_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  (conv_lhs => rw [hcw]); rw [gridInner_add_left, gridInner_sub_left, gridInner_smul_left,
    centerDiffX_secondDiffX_comm, centerDiffX_secondDiffX_comm,
    ← gridInner_secondDiffX_symm hh (centerDiffX h v) v,
    gridInner_centerDiffX_secondDiffX_self hh v,
    ← gridInner_secondDiffX_symm hh (centerDiffX h w) v, (compactAux_eqs hw).2,
    gridInner_sub_right, gridInner_add_right, gridInner_smul_right,
    gridInner_centerDiffX_self hh, gridInner_centerDiffX_secondDiffX_self hh]; ring
private noncomputable def padeLinearMap (h : ℝ) {M : ℕ} : (ZMod M → ℝ) →ₗ[ℝ] (ZMod M → ℝ) where
  toFun := padeOperator h
  map_add' _ _ := funext fun _ ↦ by
    simp only [padeOperator_apply, secondDiffX_eq_threePoint, Pi.add_apply]; ring
  map_smul' _ _ := funext fun _ ↦ by
    simp only [padeOperator_apply, secondDiffX_eq_threePoint, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]; ring
/-- Uniform $L^2$ coercivity `(2 / 3) ‖w‖^2 ≤ ⟨padeOperator h w, w⟩` for `0 < h`. -/
theorem two_thirds_l2_sq_le_gridInner_padeOperator {h : ℝ} (hh : 0 < h) {M : ℕ} [NeZero M]
    (w : ZMod M → ℝ) : (2 / 3 : ℝ) * gridL2Norm h w ^ 2 ≤ gridInner h (padeOperator h w) w := by
  have hpade : padeOperator h w = w + (h ^ 2 / 12) • secondDiffX h w :=
    funext fun p ↦ by simp only [padeOperator_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hpade, gridInner_add_left, gridInner_smul_left, ← gridL2Norm_sq hh.le w,
    gridInner_secondDiffX_left hh.ne' w w, ← gridH1Seminorm_sq hh.le w]
  have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gridH1Seminorm_nonneg h w)
    (gridH1Seminorm_le_two_div_step_gridL2Norm hh w) 2) (by positivity : 0 ≤ h ^ 2 / 12)
  have hh_ne : h ≠ 0 := hh.ne'; rw [show (h ^ 2 / 12) * ((2 / h) * gridL2Norm h w) ^ 2 =
    (1 / 3 : ℝ) * gridL2Norm h w ^ 2 by field_simp; ring] at hmul; linarith
private lemma padeLinearMap_injective {L : ℝ} (hL : 0 < L) (M : ℕ) [NeZero M] :
    Function.Injective (padeLinearMap (spatialStep L M) (M := M)) := by
  have hh : 0 < spatialStep L M := spatialStep_pos hL M; intro u v huv
  have hcoerc := two_thirds_l2_sq_le_gridInner_padeOperator hh (u - v)
  rw [show padeOperator (spatialStep L M) (u - v) = 0 from by
    change padeLinearMap (spatialStep L M) (u - v) = 0; rw [map_sub, huv, sub_self],
    gridInner_zero_left] at hcoerc
  exact sub_eq_zero.mp ((gridL2Norm_eq_zero_iff hh (u - v)).mp
    (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))))
/-- Linear automorphism induced by the fourth-order Padé operator `I + (h^2 / 12) δ_xx`. -/
noncomputable def padeLinearEquiv (L : ℝ) (hL : 0 < L) (M : ℕ) [NeZero M] :
    (ZMod M → ℝ) ≃ₗ[ℝ] (ZMod M → ℝ) :=
  LinearEquiv.ofBijective (padeLinearMap (spatialStep L M)) ⟨padeLinearMap_injective hL M,
    LinearMap.injective_iff_surjective.mp (padeLinearMap_injective hL M)⟩
/-- Forward evaluation of `padeLinearEquiv` equals `padeOperator (spatialStep L M)`. -/
@[simp] theorem padeLinearEquiv_apply (L : ℝ) (hL : 0 < L) (M : ℕ) [NeZero M] (w : ZMod M → ℝ) :
    padeLinearEquiv L hL M w = padeOperator (spatialStep L M) w := by rfl
/-- Uniform $L^2$ operator-norm bound `(3 / 2)` for `(padeLinearEquiv L hL M).symm`. -/
theorem gridL2Norm_padeLinearEquiv_symm_le {L : ℝ} (hL : 0 < L) {M : ℕ} [NeZero M]
    (z : ZMod M → ℝ) : gridL2Norm (spatialStep L M) ((padeLinearEquiv L hL M).symm z) ≤
      (3 / 2 : ℝ) * gridL2Norm (spatialStep L M) z := by
  let h := spatialStep L M; have hh : 0 < h := spatialStep_pos hL M
  set w := (padeLinearEquiv L hL M).symm z; have hwz : padeOperator h w = z := by
    simpa only [padeLinearEquiv_apply] using (padeLinearEquiv L hL M).apply_symm_apply z
  have hcomb : (2 / 3 : ℝ) * gridL2Norm h w ^ 2 ≤ gridL2Norm h z * gridL2Norm h w :=
    (hwz ▸ two_thirds_l2_sq_le_gridInner_padeOperator hh w).trans
      ((le_abs_self _).trans (abs_gridInner_le hh.le z w)); by_cases hw0 : gridL2Norm h w = 0
  · rw [hw0]; exact mul_nonneg (by norm_num) (gridL2Norm_nonneg h z)
  · nlinarith [lt_of_le_of_ne (gridL2Norm_nonneg h w) (Ne.symm hw0)]
/-- Resolved fourth-order compact second-difference operator `(I + (h^2 / 12) δ_xx)⁻¹ δ_xx`. -/
noncomputable def compactSecondDiff (L : ℝ) (hL : 0 < L) (M : ℕ) [NeZero M] :
    (ZMod M → ℝ) →ₗ[ℝ] (ZMod M → ℝ) :=
  (padeLinearEquiv L hL M).symm.toLinearMap.comp (secondDiffXLinearMap (spatialStep L M))
/-- Definition of `compactSecondDiff`. -/
theorem compactSecondDiff_def (L : ℝ) (hL : 0 < L) (M : ℕ) [NeZero M] :
    compactSecondDiff L hL M = (padeLinearEquiv L hL M).symm.toLinearMap.comp
      (secondDiffXLinearMap (spatialStep L M)) := by rfl
/-- Evaluation of `compactSecondDiff`. -/
@[simp] theorem compactSecondDiff_apply (L : ℝ) (hL : 0 < L) (M : ℕ) [NeZero M]
    (u : ZMod M → ℝ) : compactSecondDiff L hL M u =
      (padeLinearEquiv L hL M).symm (secondDiffX (spatialStep L M) u) := by rfl
/-- Equivalence between `w = compactSecondDiff L hL M u` and the implicit Padé relation. -/
theorem eq_compactSecondDiff_iff {L : ℝ} (hL : 0 < L) {M : ℕ} [NeZero M] (u w : ZMod M → ℝ) :
    w = compactSecondDiff L hL M u ↔ ∀ p : ZMod M, w p = secondDiffX (spatialStep L M) u p -
      (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) w p := by
  rw [compactSecondDiff_apply, LinearEquiv.eq_symm_apply, padeLinearEquiv_apply]
  exact ⟨fun h p ↦ by have hp := congrFun h p; rw [padeOperator_apply] at hp; linarith,
    fun h ↦ funext fun p ↦ by have hp := h p; rw [padeOperator_apply]; linarith⟩
/-! ### 6. Discrete product rule for centered differences and Burgers expansion -/
/-- Pointwise discrete product rule for `centerDiffX`. -/
theorem centerDiffX_mul_apply (h : ℝ) {M : ℕ} (v w : ZMod M → ℝ) (p : ZMod M) :
    centerDiffX h (fun j ↦ v j * w j) p = (1 / 2 : ℝ) * shiftPlus w p * forwardDiffX h v p +
      (1 / 2 : ℝ) * shiftMinus w p * backwardDiffX h v p + v p * centerDiffX h w p := by
  have hh : 1 / (2 * h) = (1 / 2 : ℝ) * (1 / h) := by ring
  rw [centerDiffX_apply, shiftPlus_apply, forwardDiffX_apply, shiftMinus_apply,
    backwardDiffX_apply, centerDiffX_apply, hh]; ring
/-- Vector form of the discrete product rule for `centerDiffX`. -/
theorem centerDiffX_mul (h : ℝ) {M : ℕ} (v w : ZMod M → ℝ) : centerDiffX h (v * w) =
    (1 / 2 : ℝ) • (shiftPlus w * forwardDiffX h v) +
      (1 / 2 : ℝ) • (shiftMinus w * backwardDiffX h v) + v * centerDiffX h w := by
  ext p; rw [Pi.mul_def]; simpa only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mul_assoc] using centerDiffX_mul_apply h v w p
/-- Expanded stencil identity for `3 * advectionPsi h v w p`. -/
theorem three_mul_advectionPsi_apply (h : ℝ) {M : ℕ} (v w : ZMod M → ℝ) (p : ZMod M) :
    3 * advectionPsi h v w p = 2 * v p * centerDiffX h w p + (1 / 2 : ℝ) * shiftPlus w p *
      forwardDiffX h v p + (1 / 2 : ℝ) * shiftMinus w p * backwardDiffX h v p := by
  rw [advectionPsi_apply, centerDiffX_mul_apply]; ring
/-! ### 7. Crank-Nicolson temporal compact second-difference identities -/
private lemma op_compactAux (a b : ℝ) {h : ℝ} {M N l : ℕ} {v w S : ℕ → ZMod M → ℝ}
    (op : (ℕ → ZMod M → ℝ) → ZMod M → ℝ) (hop : ∀ u, op u = a • u l + b • u (l - 1))
    (hw : ∀ n ∈ Finset.Icc 0 N, ∀ p,
      w n p = secondDiffX h (v n) p - (h ^ 2 / 12) * secondDiffX h (w n) p + S n p)
    (hl : l ∈ Finset.Icc 1 N) (p : ZMod M) :
    op w p = secondDiffX h (op v) p - (h ^ 2 / 12) * secondDiffX h (op w) p + op S p := by
  rw [Finset.mem_Icc] at hl; have h1 := hw l (Finset.mem_Icc.mpr ⟨by omega, hl.2⟩) p
  have h0 := hw (l - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) p; rw [hop w, hop v, hop S]
  simp only [secondDiffX_eq_threePoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h0 ⊢
  linear_combination a * h1 + b * h0
private lemma timeAvg_smul {M : ℕ} (u : ℕ → ZMod M → ℝ) (l : ℕ) :
    timeAvg u l = (1 / 2 : ℝ) • u l + (1 / 2 : ℝ) • u (l - 1) :=
  funext fun _ ↦ by simp only [timeAvg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
private lemma timeDiff_smul (τ : ℝ) {M : ℕ} (u : ℕ → ZMod M → ℝ) (l : ℕ) :
    timeDiff τ u l = (1 / τ) • u l + (-1 / τ) • u (l - 1) :=
  funext fun _ ↦ by simp only [timeDiff_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- Crank-Nicolson compact identity for `⟨w^{l-1/2}, δ_t v^{l-1/2}⟩`. -/
theorem gridInner_timeAvg_timeDiff_of_compactAux {h τ : ℝ} (hh : 0 < h) (hτ : τ ≠ 0)
    {M N : ℕ} [NeZero M] {v w S : ℕ → ZMod M → ℝ} (hw : ∀ n ∈ Finset.Icc 0 N, ∀ p : ZMod M,
      w n p = secondDiffX h (v n) p - (h ^ 2 / 12) * secondDiffX h (w n) p + S n p)
    {l : ℕ} (hl : l ∈ Finset.Icc 1 N) : gridInner h (timeAvg w l) (timeDiff τ v l) =
      -(1 / (2 * τ)) * ((gridH1Seminorm h (v l) ^ 2 - gridH1Seminorm h (v (l - 1)) ^ 2) +
        (h ^ 2 / 12) * (gridL2Norm h (w l) ^ 2 - gridL2Norm h (w (l - 1)) ^ 2) -
        (h ^ 4 / 144) * (gridH1Seminorm h (w l) ^ 2 - gridH1Seminorm h (w (l - 1)) ^ 2)) +
        (h ^ 2 / 12) * gridInner h (timeAvg w l) (timeDiff τ S l) +
        gridInner h (timeAvg S l) (timeDiff τ v l) := by
  rw [gridInner_polarized_of_compactAux hh.ne'
      (op_compactAux (1 / 2) (1 / 2) (timeAvg · l) (timeAvg_smul · l) hw hl)
      (op_compactAux (1 / τ) (-1 / τ) (timeDiff τ · l) (timeDiff_smul τ · l) hw hl),
    gridH1Inner_comm h (timeAvg v l), gridH1Inner_timeDiff_timeAvg hh.le hτ v l,
    gridInner_comm h (timeAvg w l), gridInner_timeDiff_timeAvg hh.le hτ w l,
    gridH1Inner_comm h (timeAvg w l), gridH1Inner_timeDiff_timeAvg hh.le hτ w l]; ring
/-- Crank-Nicolson compact identity for `⟨δ_t w^{l-1/2}, v^{l-1/2}⟩`. -/
theorem gridInner_timeDiff_timeAvg_of_compactAux {h τ : ℝ} (hh : 0 < h) (hτ : τ ≠ 0)
    {M N : ℕ} [NeZero M] {v w S : ℕ → ZMod M → ℝ} (hw : ∀ n ∈ Finset.Icc 0 N, ∀ p : ZMod M,
      w n p = secondDiffX h (v n) p - (h ^ 2 / 12) * secondDiffX h (w n) p + S n p)
    {l : ℕ} (hl : l ∈ Finset.Icc 1 N) : gridInner h (timeDiff τ w l) (timeAvg v l) =
      -(1 / (2 * τ)) * ((gridH1Seminorm h (v l) ^ 2 - gridH1Seminorm h (v (l - 1)) ^ 2) +
        (h ^ 2 / 12) * (gridL2Norm h (w l) ^ 2 - gridL2Norm h (w (l - 1)) ^ 2) -
        (h ^ 4 / 144) * (gridH1Seminorm h (w l) ^ 2 - gridH1Seminorm h (w (l - 1)) ^ 2)) +
        (h ^ 2 / 12) * gridInner h (timeDiff τ w l) (timeAvg S l) +
        gridInner h (timeDiff τ S l) (timeAvg v l) := by
  rw [gridInner_polarized_of_compactAux hh.ne'
      (op_compactAux (1 / τ) (-1 / τ) (timeDiff τ · l) (timeDiff_smul τ · l) hw hl)
      (op_compactAux (1 / 2) (1 / 2) (timeAvg · l) (timeAvg_smul · l) hw hl),
    gridH1Inner_timeDiff_timeAvg hh.le hτ v l, gridInner_timeDiff_timeAvg hh.le hτ w l,
    gridH1Inner_timeDiff_timeAvg hh.le hτ w l]; ring
end Papers.arxiv_2601_00193
