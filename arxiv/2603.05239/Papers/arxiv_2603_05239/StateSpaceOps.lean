module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talitha Nauta, Richard Pates, "Computing
   Scaled Relative Graphs of Discrete-time LTI Systems from Data", arXiv:2603.05239 (v2),
   https://arxiv.org/abs/2603.05239, DOI: https://doi.org/10.1109/LCSYS.2026.3700680. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.NNReal.Defs
public import Papers.arxiv_2603_05239.Preliminaries
public import Papers.arxiv_2603_05239.StorageKYP

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Discrete-Time State-Space Operators, Closedness, and the Circle Theorem

Constructs the finite-horizon truncated operators `truncL2Op sys τ` and infinite-horizon $\ell_2$
operators `l2Op sys` associated with a discrete-time LTI state-space system
`sys : StateSpaceSystem n m`, proves closedness of both operators, establishes output-shift,
inversion, and monotonicity/convergence properties, and proves the Circle Theorem for both
`truncL2Op` and `l2Op` together with real–complex quadratic gain reductions.

## Main declarations

- `linearSRG_eq_monotoneOperator_srg`: bridge connecting `linearSRG` to canonical
  `MonotoneOperator.srg` on the underlying real inner product space.
- `truncL2Op`, `truncL2Op_def`, `isClosed_truncL2Op`: finite-horizon operator $T^\tau$ on
  $\ell_{2,\tau}^m$.
- `l2OpDomain`, `l2Op`, `l2Op_def`, `isClosed_l2Op`: $\ell_2$ operator $T$ with domain
  $\{u \in \ell_2^m \mid y \in \ell_2^m\}$.
- `truncL2Op_shiftOutput`, `l2Op_shiftOutput`: output-shift identities
  $T(D - \alpha I) = T - \alpha I$.
- `minGain_truncL2Op_eq_maxGain_invSystem`: minimum-gain inversion identity for $T^\tau$.
- `shiftRightL2ℂ`, `not_finiteDimensional_l2Op_domain`: isometric right-shift intertwiner and
  infinite-dimensionality of `(l2Op sys).domain` for `0 < m`.
- `setLimit_linearSRG_truncL2Op`, `closure_linearSRG_l2Op`: Circle Theorem for $T^\tau$ and $T$.
- `monotone_maxGain_truncL2Op_sub`, `antitone_minGain_truncL2Op_sub`,
  `tendsto_maxGain_truncL2Op_sub`, `tendsto_minGain_truncL2Op_sub`: monotonicity and limits of
  truncated gains.
- `maxGain_truncL2Op_iSup_le_iff`, `le_minGain_truncL2Op_iInf_iff`, `maxGain_l2Op_le_iff`,
  `le_minGain_l2Op_iff`: real–complex quadratic gain characterizations.

## Source correspondence

Corresponds to Section II (`sections/results.tex:1-50`, Definitions 1–2 at
`sections/results.tex:12-36`, and Corollary 1 at `sections/results.tex:39-49`) of Talitha Nauta
and Richard Pates, *Computing Scaled Relative Graphs of Discrete-time LTI Systems from Data*,
`arXiv:2603.05239v2`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Metric Set Submodule Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2603_05239

/-! ### Section 1: Canonical SRG Bridge and Sequence Embeddings -/

section CanonicalBridge

/-- For any complex linear partial operator `L : H →ₗ.[ℂ] H`, `linearSRG L` coincides with
`MonotoneOperator.srg` of its graph relation on the induced real inner product space. -/
theorem linearSRG_eq_monotoneOperator_srg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (L : H →ₗ.[ℂ] H) :
    linearSRG L =
      @MonotoneOperator.srg H _ (InnerProductSpace.rclikeToReal ℂ H)
        (fun x ↦ {y | ∃ hx : x ∈ L.domain, L ⟨x, hx⟩ = y}) := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let A : H → Set H := fun x ↦ {y | ∃ hx : x ∈ L.domain, L ⟨x, hx⟩ = y}
  have hsingle : MonotoneOperator.IsAtMostSingleValued A := by
    rw [MonotoneOperator.isAtMostSingleValued_iff]
    rintro x _ ⟨hx₁, rfl⟩ _ ⟨hx₂, rfl⟩
    rfl
  ext z
  induction z using OnePoint.rec with
  | infty =>
    rw [MonotoneOperator.infty_mem_srg_iff]
    simp only [infty_notMem_linearSRG, false_iff, not_not]
    exact hsingle
  | coe w =>
    rw [coe_mem_linearSRG_iff, MonotoneOperator.coe_mem_srg_iff]
    constructor
    · rintro ⟨u, sgn, hu, rfl⟩
      refine ⟨(u : H), 0, L u, 0, sgn, ⟨u.2, rfl⟩, ⟨L.domain.zero_mem, L.map_zero⟩, hu, ?_⟩
      rw [MonotoneOperator.srgPoint_def]
      simp only [sub_zero, opAngle_def]
      rw [MonotoneOperator.zeroedAngle_comm]
    · rintro ⟨x, y, u, v, sgn, ⟨hx, rfl⟩, ⟨hy, rfl⟩, hxy, rfl⟩
      let d : L.domain := ⟨x - y, L.domain.sub_mem hx hy⟩
      have hd_ne : (d : H) ≠ 0 := sub_ne_zero.mpr hxy
      have hLd : L d = L ⟨x, hx⟩ - L ⟨y, hy⟩ := by
        have h := L.map_add d ⟨y, hy⟩
        have hsum : d + ⟨y, hy⟩ = ⟨x, hx⟩ := Subtype.ext (sub_add_cancel x y)
        rw [hsum] at h
        exact eq_sub_of_add_eq h.symm
      refine ⟨d, sgn, hd_ne, ?_⟩
      rw [MonotoneOperator.srgPoint_def, hLd]
      simp only [d, opAngle_def]
      rw [MonotoneOperator.zeroedAngle_comm]

end CanonicalBridge

section Operators

variable {n m : ℕ}

/-- Extract coordinate sequence `ℕ → Fin m → ℂ` from an element of `L2Seqℂ m`. -/
@[expose] def l2SeqToVec (f : L2Seqℂ m) : ℕ → Fin m → ℂ := fun k i ↦ f k i

theorem l2SeqToVec_def (f : L2Seqℂ m) : l2SeqToVec f = fun k i ↦ f k i := rfl

@[simp]
lemma l2SeqToVec_apply (f : L2Seqℂ m) (k : ℕ) (i : Fin m) :
    l2SeqToVec f k i = f k i := rfl

lemma l2SeqToVec_add (f g : L2Seqℂ m) :
    l2SeqToVec (f + g) = l2SeqToVec f + l2SeqToVec g := rfl

lemma l2SeqToVec_smul (c : ℂ) (f : L2Seqℂ m) :
    l2SeqToVec (c • f) = c • l2SeqToVec f := rfl

lemma norm_sq_l2Seq_apply (f : L2Seqℂ m) (k : ℕ) :
    ‖f k‖ ^ 2 = ∑ i : Fin m, ‖l2SeqToVec f k i‖ ^ 2 := by
  simpa [l2SeqToVec] using EuclideanSpace.norm_sq_eq (f k)

/-- Summability of pointwise squared Euclidean norms for `f : L2Seqℂ m`. -/
theorem summable_l2Seq_norm_sq (f : L2Seqℂ m) :
    Summable (fun k : ℕ ↦ ∑ i : Fin m, ‖l2SeqToVec f k i‖ ^ 2) := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hmem := (memℓp_gen_iff h2).mp f.property
  have heq : (fun k : ℕ ↦ ‖f k‖ ^ (2 : ℝ≥0∞).toReal) =
      fun k : ℕ ↦ ∑ i : Fin m, ‖l2SeqToVec f k i‖ ^ 2 := by
    ext k
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, norm_sq_l2Seq_apply]
  rwa [← heq]

/-- Squared `ℓ₂` norm of `f : L2Seqℂ m` written as the series of squared coordinates. -/
theorem norm_sq_l2Seq_eq (f : L2Seqℂ m) :
    ‖f‖ ^ 2 = ∑' k : ℕ, ∑ i : Fin m, ‖l2SeqToVec f k i‖ ^ 2 := by
  rw [l2Seqℂ_norm_sq_eq_tsum]
  congr 1; ext k
  exact norm_sq_l2Seq_apply f k

/-- Construct an element of `L2Seqℂ m` from a square-summable coordinate sequence. -/
@[expose] noncomputable def l2SeqOfVec (g : ℕ → Fin m → ℂ)
    (hg : Summable (fun k : ℕ ↦ ∑ i : Fin m, ‖g k i‖ ^ 2)) : L2Seqℂ m :=
  ⟨fun k ↦ WithLp.toLp 2 (g k), by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    change Memℓp (fun k ↦ WithLp.toLp 2 (g k)) 2
    rw [memℓp_gen_iff h2]
    have heq : (fun k : ℕ ↦ ‖WithLp.toLp 2 (g k)‖ ^ (2 : ℝ≥0∞).toReal) =
        fun k : ℕ ↦ ∑ i : Fin m, ‖g k i‖ ^ 2 := by
      ext k
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two]
      simpa using EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (g k))
    rwa [heq]⟩

@[simp]
lemma l2SeqOfVec_apply (g : ℕ → Fin m → ℂ)
    (hg : Summable (fun k : ℕ ↦ ∑ i : Fin m, ‖g k i‖ ^ 2)) (k : ℕ) (i : Fin m) :
    l2SeqOfVec g hg k i = g k i := rfl

@[simp]
lemma l2SeqToVec_l2SeqOfVec (g : ℕ → Fin m → ℂ)
    (hg : Summable (fun k : ℕ ↦ ∑ i : Fin m, ‖g k i‖ ^ 2)) :
    l2SeqToVec (l2SeqOfVec g hg) = g := rfl

lemma norm_sq_l2SeqOfVec (g : ℕ → Fin m → ℂ)
    (hg : Summable (fun k : ℕ ↦ ∑ i : Fin m, ‖g k i‖ ^ 2)) :
    ‖l2SeqOfVec g hg‖ ^ 2 = ∑' k : ℕ, ∑ i : Fin m, ‖g k i‖ ^ 2 := by
  rw [norm_sq_l2Seq_eq, l2SeqToVec_l2SeqOfVec]

/-- Squared norm of a truncated sequence `u : TruncatedL2Seqℂ m τ` as a finite sum over `k < τ`. -/
theorem norm_sq_truncatedL2Seq_eq (τ : ℕ) (u : TruncatedL2Seqℂ m τ) :
    ‖u‖ ^ 2 = ∑ k ∈ Finset.range τ, ∑ i : Fin m, ‖l2SeqToVec (u : L2Seqℂ m) k i‖ ^ 2 := by
  rw [← norm_truncIncl_apply m τ u, truncIncl_apply, norm_sq_l2Seq_eq]
  refine tsum_eq_sum fun k hk ↦ ?_
  have hk' : τ ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
  have huk : (u : L2Seqℂ m) k = 0 := (mem_truncatedL2Seqℂ_iff.mp u.2) k hk'
  exact Finset.sum_eq_zero fun i _ ↦ by simp [l2SeqToVec, huk]

/-- Any finitely supported sequence `k < τ ↦ g k` has summable squared coordinate norms. -/
theorem summable_trunc_vec {m τ : ℕ} (g : ℕ → Fin m → ℂ) :
    Summable (fun k : ℕ ↦ ∑ i : Fin m, ‖(if k < τ then g k else 0) i‖ ^ 2) :=
  summable_of_ne_finset_zero (s := Finset.range τ) fun k hk ↦ by
    have hk' : ¬ (k < τ) := Finset.mem_range.not.mp hk
    simp [hk']

private lemma stateSeqℂ_congr {sys : StateSpaceSystem n m} {u₁ u₂ : ℕ → Fin m → ℂ} {K : ℕ}
    (h : ∀ k < K, u₁ k = u₂ k) :
    stateSeqℂ sys u₁ K = stateSeqℂ sys u₂ K := by
  rw [stateSeqℂ_def, stateSeqℂ_def]
  exact Matrix.controlTrajectory_congr h

private lemma outputSeqℂ_congr {sys : StateSpaceSystem n m} {u₁ u₂ : ℕ → Fin m → ℂ} {k : ℕ}
    (h : ∀ j ≤ k, u₁ j = u₂ j) :
    outputSeqℂ sys u₁ k = outputSeqℂ sys u₂ k := by
  rw [outputSeqℂ_apply, outputSeqℂ_apply,
    stateSeqℂ_congr fun j hj ↦ h j (le_of_lt hj), h k le_rfl]

private lemma stateSeqℂ_zero_input (sys : StateSpaceSystem n m) (k : ℕ) :
    stateSeqℂ sys (0 : ℕ → Fin m → ℂ) k = 0 := by
  rw [stateSeqℂ_def, Matrix.controlTrajectory_zero_control, Matrix.mulVec_zero]

private lemma outputSeqℂ_zero_input (sys : StateSpaceSystem n m) (k : ℕ) :
    outputSeqℂ sys (0 : ℕ → Fin m → ℂ) k = 0 := by
  simp [outputSeqℂ_apply, stateSeqℂ_zero_input]

private lemma stateSeqℂ_add (sys : StateSpaceSystem n m) (u₁ u₂ : ℕ → Fin m → ℂ) (k : ℕ) :
    stateSeqℂ sys (u₁ + u₂) k = stateSeqℂ sys u₁ k + stateSeqℂ sys u₂ k := by
  rw [stateSeqℂ_def, ← zero_add (0 : Fin n → ℂ), Matrix.controlTrajectory_add,
    stateSeqℂ_def, stateSeqℂ_def]

private lemma outputSeqℂ_add (sys : StateSpaceSystem n m) (u₁ u₂ : ℕ → Fin m → ℂ) (k : ℕ) :
    outputSeqℂ sys (u₁ + u₂) k = outputSeqℂ sys u₁ k + outputSeqℂ sys u₂ k := by
  simp only [outputSeqℂ_apply, stateSeqℂ_add, Pi.add_apply, Matrix.mulVec_add]
  abel

private lemma stateSeqℂ_smul (sys : StateSpaceSystem n m) (c : ℂ) (u : ℕ → Fin m → ℂ) (k : ℕ) :
    stateSeqℂ sys (c • u) k = c • stateSeqℂ sys u k := by
  rw [stateSeqℂ_def, ← smul_zero c, Matrix.controlTrajectory_smul, stateSeqℂ_def]

private lemma outputSeqℂ_smul (sys : StateSpaceSystem n m) (c : ℂ) (u : ℕ → Fin m → ℂ) (k : ℕ) :
    outputSeqℂ sys (c • u) k = c • outputSeqℂ sys u k := by
  simp only [outputSeqℂ_apply, stateSeqℂ_smul, Pi.smul_apply, Matrix.mulVec_smul, smul_add]

/-- Finite-horizon truncated state-space operator `T^τ : ℓ_{2,τ}^m → ℓ_{2,τ}^m`. -/
@[expose] noncomputable def truncL2Op (sys : StateSpaceSystem n m) (τ : ℕ) :
    L2Seqℂ m →ₗ.[ℂ] L2Seqℂ m where
  domain := TruncatedL2Seqℂ m τ
  toFun :=
    { toFun := fun u ↦
        l2SeqOfVec (fun k ↦ if k < τ then outputSeqℂ sys (l2SeqToVec (u : L2Seqℂ m)) k else 0)
          (summable_trunc_vec _)
      map_add' := fun u v ↦ by
        ext k i
        simp only [lp.coeFn_add, Pi.add_apply, PiLp.add_apply, l2SeqOfVec_apply]
        split_ifs
        · rw [Submodule.coe_add, l2SeqToVec_add, outputSeqℂ_add]; rfl
        · simp
      map_smul' := fun c u ↦ by
        ext k i
        simp only [lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, RingHom.id_apply,
          l2SeqOfVec_apply]
        split_ifs
        · rw [Submodule.coe_smul, l2SeqToVec_smul, outputSeqℂ_smul]; rfl
        · simp }

theorem truncL2Op_def (sys : StateSpaceSystem n m) (τ : ℕ) :
    (truncL2Op sys τ).domain = TruncatedL2Seqℂ m τ := rfl

@[simp]
lemma truncL2Op_domain (sys : StateSpaceSystem n m) (τ : ℕ) :
    (truncL2Op sys τ).domain = TruncatedL2Seqℂ m τ := rfl

@[simp]
lemma truncL2Op_apply_coord (sys : StateSpaceSystem n m) (τ : ℕ)
    (u : (truncL2Op sys τ).domain) (k : ℕ) (i : Fin m) :
    (truncL2Op sys τ u : L2Seqℂ m) k i =
      if k < τ then outputSeqℂ sys (l2SeqToVec (u : L2Seqℂ m)) k i else 0 := by
  change (if k < τ then outputSeqℂ sys (l2SeqToVec (u : L2Seqℂ m)) k else 0) i = _
  split_ifs <;> rfl

/-- Squared norm of `truncL2Op sys τ u` as a finite sum over `k < τ`. -/
theorem norm_sq_truncL2Op_apply (sys : StateSpaceSystem n m) (τ : ℕ)
    (u : (truncL2Op sys τ).domain) :
    ‖truncL2Op sys τ u‖ ^ 2 =
      ∑ k ∈ Finset.range τ,
        ∑ i : Fin m, ‖outputSeqℂ sys (l2SeqToVec (u : L2Seqℂ m)) k i‖ ^ 2 := by
  rw [norm_sq_l2Seq_eq]
  have hzero : ∀ k ∉ Finset.range τ,
      (∑ i : Fin m, ‖l2SeqToVec (truncL2Op sys τ u) k i‖ ^ 2) = 0 := fun k hk ↦ by
    have hk' : ¬ (k < τ) := Finset.mem_range.not.mp hk
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change ‖(truncL2Op sys τ u : L2Seqℂ m) k i‖ ^ 2 = 0
    rw [truncL2Op_apply_coord]
    simp only [hk', ↓reduceIte, norm_zero, zero_pow two_ne_zero]
  rw [tsum_eq_sum hzero]
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hk' : k < τ := Finset.mem_range.mp hk
  change ‖(truncL2Op sys τ u : L2Seqℂ m) k i‖ ^ 2 = _
  rw [truncL2Op_apply_coord]
  simp only [hk', ↓reduceIte]

private lemma truncL2Op_mem_truncated (sys : StateSpaceSystem n m) (τ : ℕ)
    (u : (truncL2Op sys τ).domain) :
    truncL2Op sys τ u ∈ TruncatedL2Seqℂ m τ := by
  rw [mem_truncatedL2Seqℂ_iff]
  intro k hk
  ext i
  change (truncL2Op sys τ u : L2Seqℂ m) k i = 0
  rw [truncL2Op_apply_coord]
  simp only [not_lt.mpr hk, ↓reduceIte]

private noncomputable def truncL2OpElem (sys : StateSpaceSystem n m) (τ : ℕ) :
    TruncatedL2Seqℂ m τ →ₗ[ℂ] TruncatedL2Seqℂ m τ where
  toFun u := ⟨truncL2Op sys τ u, truncL2Op_mem_truncated sys τ u⟩
  map_add' u v := Subtype.ext ((truncL2Op sys τ).map_add u v)
  map_smul' c u := Subtype.ext ((truncL2Op sys τ).map_smul c u)

private lemma summable_outputSeqℂ_add {sys : StateSpaceSystem n m} {u₁ u₂ : ℕ → Fin m → ℂ}
    (h₁ : Summable (fun k : ℕ ↦ ∑ i : Fin m, ‖outputSeqℂ sys u₁ k i‖ ^ 2))
    (h₂ : Summable (fun k : ℕ ↦ ∑ i : Fin m, ‖outputSeqℂ sys u₂ k i‖ ^ 2)) :
    Summable (fun k : ℕ ↦ ∑ i : Fin m, ‖outputSeqℂ sys (u₁ + u₂) k i‖ ^ 2) := by
  have hle : ∀ k : ℕ, (∑ i : Fin m, ‖outputSeqℂ sys (u₁ + u₂) k i‖ ^ 2) ≤
      2 * (∑ i : Fin m, ‖outputSeqℂ sys u₁ k i‖ ^ 2) +
        2 * (∑ i : Fin m, ‖outputSeqℂ sys u₂ k i‖ ^ 2) := fun k ↦ by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [outputSeqℂ_add, Pi.add_apply]
    have htri : ‖outputSeqℂ sys u₁ k i + outputSeqℂ sys u₂ k i‖ ≤
        ‖outputSeqℂ sys u₁ k i‖ + ‖outputSeqℂ sys u₂ k i‖ := norm_add_le _ _
    have hsq : (‖outputSeqℂ sys u₁ k i‖ + ‖outputSeqℂ sys u₂ k i‖) ^ 2 ≤
        2 * ‖outputSeqℂ sys u₁ k i‖ ^ 2 + 2 * ‖outputSeqℂ sys u₂ k i‖ ^ 2 := by
      nlinarith [sq_nonneg (‖outputSeqℂ sys u₁ k i‖ - ‖outputSeqℂ sys u₂ k i‖)]
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri).trans hsq
  exact Summable.of_nonneg_of_le
    (fun k ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hle
    ((h₁.mul_left 2).add (h₂.mul_left 2))

private lemma summable_outputSeqℂ_smul {sys : StateSpaceSystem n m} (c : ℂ) {u : ℕ → Fin m → ℂ}
    (h : Summable (fun k : ℕ ↦ ∑ i : Fin m, ‖outputSeqℂ sys u k i‖ ^ 2)) :
    Summable (fun k : ℕ ↦ ∑ i : Fin m, ‖outputSeqℂ sys (c • u) k i‖ ^ 2) := by
  have heq : (fun k : ℕ ↦ ∑ i : Fin m, ‖outputSeqℂ sys (c • u) k i‖ ^ 2) =
      fun k : ℕ ↦ ‖c‖ ^ 2 * (∑ i : Fin m, ‖outputSeqℂ sys u k i‖ ^ 2) := by
    ext k
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [outputSeqℂ_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  rw [heq]
  exact h.mul_left (‖c‖ ^ 2)

/-- Domain `{u ∈ ℓ₂^m | y ∈ ℓ₂^m}` of the infinite-horizon state-space operator `l2Op sys`. -/
@[expose] def l2OpDomain (sys : StateSpaceSystem n m) : Submodule ℂ (L2Seqℂ m) where
  carrier := {u : L2Seqℂ m |
    Summable (fun k : ℕ ↦ ∑ i : Fin m, ‖outputSeqℂ sys (l2SeqToVec u) k i‖ ^ 2)}
  zero_mem' := by
    have heq : (fun k : ℕ ↦ ∑ i : Fin m, ‖outputSeqℂ sys (l2SeqToVec (0 : L2Seqℂ m)) k i‖ ^ 2) =
        fun _ ↦ (0 : ℝ) := funext fun k ↦ by
      have h0 : l2SeqToVec (0 : L2Seqℂ m) = 0 := rfl
      rw [h0, outputSeqℂ_zero_input]
      simp
    change Summable _
    rw [heq]
    exact summable_zero
  add_mem' {u v} hu hv := by
    change Summable _
    rw [l2SeqToVec_add]
    exact summable_outputSeqℂ_add hu hv
  smul_mem' c {u} hu := by
    change Summable _
    rw [l2SeqToVec_smul]
    exact summable_outputSeqℂ_smul c hu

theorem mem_l2OpDomain_iff {sys : StateSpaceSystem n m} {u : L2Seqℂ m} :
    u ∈ l2OpDomain sys ↔
      Summable (fun k : ℕ ↦ ∑ i : Fin m, ‖outputSeqℂ sys (l2SeqToVec u) k i‖ ^ 2) :=
  Iff.rfl

/-- Infinite-horizon $\ell_2$ state-space operator `T : D_T ⊆ ℓ₂^m → ℓ₂^m`. -/
@[expose] noncomputable def l2Op (sys : StateSpaceSystem n m) : L2Seqℂ m →ₗ.[ℂ] L2Seqℂ m where
  domain := l2OpDomain sys
  toFun :=
    { toFun := fun u ↦ l2SeqOfVec (outputSeqℂ sys (l2SeqToVec (u : L2Seqℂ m))) u.2
      map_add' := fun u v ↦ by
        ext k i
        simp only [lp.coeFn_add, Pi.add_apply, PiLp.add_apply, l2SeqOfVec_apply,
          Submodule.coe_add, l2SeqToVec_add, outputSeqℂ_add]
        rfl
      map_smul' := fun c u ↦ by
        ext k i
        simp only [lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
          l2SeqOfVec_apply, Submodule.coe_smul, l2SeqToVec_smul, outputSeqℂ_smul]
        rfl }

theorem l2Op_def (sys : StateSpaceSystem n m) :
    (l2Op sys).domain = l2OpDomain sys := rfl

@[simp]
lemma l2Op_domain (sys : StateSpaceSystem n m) :
    (l2Op sys).domain = l2OpDomain sys := rfl

@[simp]
lemma l2Op_apply_coord (sys : StateSpaceSystem n m) (u : (l2Op sys).domain)
    (k : ℕ) (i : Fin m) :
    (l2Op sys u : L2Seqℂ m) k i = outputSeqℂ sys (l2SeqToVec (u : L2Seqℂ m)) k i := rfl

/-- Squared norm of `l2Op sys u` as an infinite series of squared output coordinates. -/
theorem norm_sq_l2Op_apply (sys : StateSpaceSystem n m) (u : (l2Op sys).domain) :
    ‖l2Op sys u‖ ^ 2 =
      ∑' k : ℕ, ∑ i : Fin m, ‖outputSeqℂ sys (l2SeqToVec (u : L2Seqℂ m)) k i‖ ^ 2 := by
  rw [norm_sq_l2Seq_eq (l2Op sys u)]
  rfl

private lemma continuous_l2Seq_eval_coord (m : ℕ) (k : ℕ) (i : Fin m) :
    Continuous (fun f : L2Seqℂ m ↦ f k i) := by
  have heval : Continuous (fun f : L2Seqℂ m ↦ f k) :=
    Metric.continuous_iff.mpr fun f ε hε ↦ ⟨ε, hε, fun g hg ↦ by
      rw [dist_eq_norm] at hg ⊢
      exact (lp.norm_apply_le_norm (p := 2) (by norm_num) (g - f) k).trans_lt hg⟩
  exact (EuclideanSpace.proj i).continuous.comp heval

private lemma continuous_finset_sum' {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_outputSeqℂ_coord (sys : StateSpaceSystem n m) (k : ℕ) (i : Fin m) :
    Continuous (fun f : L2Seqℂ m ↦ outputSeqℂ sys (l2SeqToVec f) k i) := by
  have hsum : (fun f : L2Seqℂ m ↦ outputSeqℂ sys (l2SeqToVec f) k i) =
      fun f ↦
        (∑ j ∈ Finset.range k,
          ∑ c : Fin m, ((sys.C * sys.A ^ (k - 1 - j) * sys.B) i c : ℂ) * f j c) +
          ∑ c : Fin m, (sys.D i c : ℂ) * f k c := by
    ext f
    rw [outputSeqℂ_eq_sum]
    simp only [Pi.add_apply, Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, l2SeqToVec_apply]
  rw [hsum]
  refine Continuous.add ?_ ?_
  · exact continuous_finset_sum' _ _ fun j _ ↦ continuous_finset_sum' _ _ fun c _ ↦
      continuous_const.mul (continuous_l2Seq_eval_coord m j c)
  · exact continuous_finset_sum' _ _ fun c _ ↦
      continuous_const.mul (continuous_l2Seq_eval_coord m k c)

/-- The infinite-horizon operator `l2Op sys` is closed (`(l2Op sys).IsClosed`). -/
theorem isClosed_l2Op (sys : StateSpaceSystem n m) : (l2Op sys).IsClosed := by
  have hgraph : ((l2Op sys).graph : Set (L2Seqℂ m × L2Seqℂ m)) =
      ⋂ (k : ℕ) (i : Fin m),
        {p : L2Seqℂ m × L2Seqℂ m | p.2 k i = outputSeqℂ sys (l2SeqToVec p.1) k i} := by
    ext ⟨u, y⟩
    simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨hu, rfl, rfl⟩ k i
      exact (l2Op_apply_coord sys hu k i).symm
    · intro h
      have hu : u ∈ (l2Op sys).domain := by
        rw [l2Op_domain, mem_l2OpDomain_iff]
        have heq : (fun k : ℕ ↦ ∑ i : Fin m, ‖outputSeqℂ sys (l2SeqToVec u) k i‖ ^ 2) =
            fun k : ℕ ↦ ∑ i : Fin m, ‖l2SeqToVec y k i‖ ^ 2 := by
          ext k
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← h k i, l2SeqToVec_apply]
        rw [heq]
        exact summable_l2Seq_norm_sq y
      refine ⟨⟨u, hu⟩, rfl, ?_⟩
      ext k i
      exact (h k i).symm
  rw [LinearPMap.IsClosed, hgraph]
  refine isClosed_iInter fun k ↦ isClosed_iInter fun i ↦ ?_
  exact isClosed_eq ((continuous_l2Seq_eval_coord m k i).comp continuous_snd)
    ((continuous_outputSeqℂ_coord sys k i).comp continuous_fst)

/-! ### Section 2: Output Shift and Inverse-System Operator Identities -/

private lemma stateSeqℂ_shiftOutput (sys : StateSpaceSystem n m) (α : ℝ)
    (u : ℕ → Fin m → ℂ) (k : ℕ) :
    stateSeqℂ (sys.shiftOutput α) u k = stateSeqℂ sys u k := by
  induction k with
  | zero => simp [stateSeqℂ_zero]
  | succ k ih => simp [stateSeqℂ_succ, ih]

private lemma outputSeqℂ_shiftOutput (sys : StateSpaceSystem n m) (α : ℝ)
    (u : ℕ → Fin m → ℂ) (k : ℕ) :
    outputSeqℂ (sys.shiftOutput α) u k = outputSeqℂ sys u k - (α : ℂ) • u k := by
  rw [outputSeqℂ_apply, outputSeqℂ_apply, stateSeqℂ_shiftOutput, StateSpaceSystem.shiftOutput_C,
    StateSpaceSystem.shiftOutput_D]
  have hD : (sys.D - α • (1 : Matrix (Fin m) (Fin m) ℝ)).map Complex.ofRealHom =
      sys.D.map Complex.ofRealHom - (α : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext i j
    simp [Matrix.one_apply]
    split_ifs <;> simp
  rw [hD, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  abel

/-- Shifting the feedthrough matrix `D ↦ D - α I` corresponds to `T^τ - α I`. -/
theorem truncL2Op_shiftOutput (sys : StateSpaceSystem n m) (τ : ℕ) (α : ℝ) :
    truncL2Op (sys.shiftOutput α) τ =
      truncL2Op sys τ - (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤ := by
  refine LinearPMap.ext
    (by simp [LinearPMap.sub_domain, LinearPMap.smul_domain, LinearMap.toPMap_domain])
    fun u hu₁ _ ↦ ?_
  ext k i
  simp only [LinearPMap.sub_apply, LinearPMap.smul_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
    Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  change (truncL2Op (sys.shiftOutput α) τ ⟨u, hu₁⟩ : L2Seqℂ m) k i =
    (truncL2Op sys τ ⟨u, hu₁⟩ : L2Seqℂ m) k i - (α : ℂ) * u k i
  rw [truncL2Op_apply_coord, truncL2Op_apply_coord, outputSeqℂ_shiftOutput]
  split_ifs with hk
  · simp [l2SeqToVec]
  · have huk : u k = 0 := (mem_truncatedL2Seqℂ_iff.mp hu₁) k (not_lt.mp hk)
    simp [huk]

/-- Shifting the feedthrough matrix `D ↦ D - α I` corresponds to `T - α I`. -/
theorem l2Op_shiftOutput (sys : StateSpaceSystem n m) (α : ℝ) :
    l2Op (sys.shiftOutput α) =
      l2Op sys - (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤ := by
  have hdom : (l2Op (sys.shiftOutput α)).domain =
      (l2Op sys - (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤).domain := by
    ext u
    simp only [l2Op_domain, LinearPMap.sub_domain, LinearPMap.smul_domain,
      LinearMap.toPMap_domain, le_top, inf_of_le_left, mem_l2OpDomain_iff]
    constructor
    · intro h
      have hu_sum : Summable (fun k : ℕ ↦ ∑ i : Fin m, ‖(α : ℂ) • l2SeqToVec u k i‖ ^ 2) := by
        have heq_u : (fun k : ℕ ↦ ∑ i : Fin m, ‖(α : ℂ) • l2SeqToVec u k i‖ ^ 2) =
            fun k : ℕ ↦ ‖(α : ℂ)‖ ^ 2 * ∑ i : Fin m, ‖l2SeqToVec u k i‖ ^ 2 := by
          ext k; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, mul_pow]
        rw [heq_u]
        exact (summable_l2Seq_norm_sq u).mul_left _
      have hle : ∀ k : ℕ, (∑ i : Fin m, ‖outputSeqℂ sys (l2SeqToVec u) k i‖ ^ 2) ≤
          2 * (∑ i : Fin m, ‖outputSeqℂ (sys.shiftOutput α) (l2SeqToVec u) k i‖ ^ 2) +
            2 * (∑ i : Fin m, ‖(α : ℂ) • l2SeqToVec u k i‖ ^ 2) := fun k ↦ by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hpt : outputSeqℂ sys (l2SeqToVec u) k i =
            outputSeqℂ (sys.shiftOutput α) (l2SeqToVec u) k i + (α : ℂ) • l2SeqToVec u k i := by
          rw [outputSeqℂ_shiftOutput]; simp
        rw [hpt]
        have htri := norm_add_le (outputSeqℂ (sys.shiftOutput α) (l2SeqToVec u) k i)
          ((α : ℂ) • l2SeqToVec u k i)
        have hsq : (‖outputSeqℂ (sys.shiftOutput α) (l2SeqToVec u) k i‖ +
            ‖(α : ℂ) • l2SeqToVec u k i‖) ^ 2 ≤
            2 * ‖outputSeqℂ (sys.shiftOutput α) (l2SeqToVec u) k i‖ ^ 2 +
              2 * ‖(α : ℂ) • l2SeqToVec u k i‖ ^ 2 := by
          nlinarith [sq_nonneg (‖outputSeqℂ (sys.shiftOutput α) (l2SeqToVec u) k i‖ -
            ‖(α : ℂ) • l2SeqToVec u k i‖)]
        exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri).trans hsq
      exact Summable.of_nonneg_of_le
        (fun k ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hle
        ((h.mul_left 2).add (hu_sum.mul_left 2))
    · intro h
      have hu_sum : Summable (fun k : ℕ ↦ ∑ i : Fin m, ‖(-(α : ℂ)) • l2SeqToVec u k i‖ ^ 2) := by
        have heq_u : (fun k : ℕ ↦ ∑ i : Fin m, ‖(-(α : ℂ)) • l2SeqToVec u k i‖ ^ 2) =
            fun k : ℕ ↦ ‖(-(α : ℂ))‖ ^ 2 * ∑ i : Fin m, ‖l2SeqToVec u k i‖ ^ 2 := by
          ext k; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, mul_pow]
        rw [heq_u]
        exact (summable_l2Seq_norm_sq u).mul_left _
      have hle : ∀ k : ℕ,
          (∑ i : Fin m, ‖outputSeqℂ (sys.shiftOutput α) (l2SeqToVec u) k i‖ ^ 2) ≤
          2 * (∑ i : Fin m, ‖outputSeqℂ sys (l2SeqToVec u) k i‖ ^ 2) +
            2 * (∑ i : Fin m, ‖(-(α : ℂ)) • l2SeqToVec u k i‖ ^ 2) := fun k ↦ by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hpt : outputSeqℂ (sys.shiftOutput α) (l2SeqToVec u) k i =
            outputSeqℂ sys (l2SeqToVec u) k i + (-(α : ℂ)) • l2SeqToVec u k i := by
          rw [outputSeqℂ_shiftOutput]; simp [sub_eq_add_neg]
        rw [hpt]
        have htri := norm_add_le (outputSeqℂ sys (l2SeqToVec u) k i)
          ((-(α : ℂ)) • l2SeqToVec u k i)
        have hsq : (‖outputSeqℂ sys (l2SeqToVec u) k i‖ + ‖(-(α : ℂ)) • l2SeqToVec u k i‖) ^ 2 ≤
            2 * ‖outputSeqℂ sys (l2SeqToVec u) k i‖ ^ 2 +
              2 * ‖(-(α : ℂ)) • l2SeqToVec u k i‖ ^ 2 := by
          nlinarith [sq_nonneg (‖outputSeqℂ sys (l2SeqToVec u) k i‖ -
            ‖(-(α : ℂ)) • l2SeqToVec u k i‖)]
        exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri).trans hsq
      exact Summable.of_nonneg_of_le
        (fun k ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hle
        ((h.mul_left 2).add (hu_sum.mul_left 2))
  refine LinearPMap.ext hdom fun u _ _ ↦ ?_
  ext k i
  simp only [LinearPMap.sub_apply, LinearPMap.smul_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
    Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, l2Op_apply_coord,
    outputSeqℂ_shiftOutput]
  rfl

private lemma invSystem_traj_ℂ {sys : StateSpaceSystem n m} (hD : IsUnit sys.D)
    (u : ℕ → Fin m → ℂ) :
    ∀ k : ℕ, stateSeqℂ sys.invSystem (outputSeqℂ sys u) k = stateSeqℂ sys u k ∧
      outputSeqℂ sys.invSystem (outputSeqℂ sys u) k = u k := by
  have hdet : IsUnit sys.D.det := (Matrix.isUnit_iff_isUnit_det sys.D).mp hD
  have hDD : sys.D⁻¹.map Complex.ofRealHom * sys.D.map Complex.ofRealHom =
      (1 : Matrix (Fin m) (Fin m) ℂ) := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul sys.D hdet]
    ext i j; simp [Matrix.one_apply]
  have hAeq : (sys.invSystem.A).map Complex.ofRealHom =
      sys.A.map Complex.ofRealHom -
        (sys.B * sys.D⁻¹).map Complex.ofRealHom * sys.C.map Complex.ofRealHom := by
    ext i j
    simp [StateSpaceSystem.invSystem_A, Matrix.mul_apply, map_sub, map_sum, map_mul]
  have hBeq : (sys.invSystem.B).map Complex.ofRealHom =
      (sys.B * sys.D⁻¹).map Complex.ofRealHom := by
    simp only [StateSpaceSystem.invSystem_B]
  have hCeq : (sys.invSystem.C).map Complex.ofRealHom =
      -(sys.D⁻¹.map Complex.ofRealHom * sys.C.map Complex.ofRealHom) := by
    ext i j
    simp [StateSpaceSystem.invSystem_C, Matrix.mul_apply, map_neg, map_sum, map_mul]
  have hDeq : (sys.invSystem.D).map Complex.ofRealHom = sys.D⁻¹.map Complex.ofRealHom := by
    simp only [StateSpaceSystem.invSystem_D]
  have hBD_D : (sys.B * sys.D⁻¹).map Complex.ofRealHom * sys.D.map Complex.ofRealHom =
      sys.B.map Complex.ofRealHom := by
    rw [← Matrix.map_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul sys.D hdet, Matrix.mul_one]
  have step : ∀ k, stateSeqℂ sys.invSystem (outputSeqℂ sys u) k = stateSeqℂ sys u k →
      outputSeqℂ sys.invSystem (outputSeqℂ sys u) k = u k := fun k hst ↦ by
    rw [outputSeqℂ_apply, hst, hCeq, hDeq, outputSeqℂ_apply, Matrix.mulVec_add,
      Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hDD, Matrix.one_mulVec]
    abel
  intro k
  induction k with
  | zero =>
    have h0 : stateSeqℂ sys.invSystem (outputSeqℂ sys u) 0 = stateSeqℂ sys u 0 := by
      simp [stateSeqℂ_zero]
    exact ⟨h0, step 0 h0⟩
  | succ k ih =>
    have hsucc : stateSeqℂ sys.invSystem (outputSeqℂ sys u) (k + 1) =
        stateSeqℂ sys u (k + 1) := by
      rw [stateSeqℂ_succ, ih.1, hAeq, hBeq, outputSeqℂ_apply, Matrix.sub_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hBD_D, stateSeqℂ_succ]
      abel
    exact ⟨hsucc, step (k + 1) hsucc⟩

private lemma truncL2OpElem_invSystem_comp {sys : StateSpaceSystem n m} (hD : IsUnit sys.D)
    (τ : ℕ) (u : TruncatedL2Seqℂ m τ) :
    truncL2OpElem sys.invSystem τ (truncL2OpElem sys τ u) = u := by
  ext k i
  change (truncL2Op sys.invSystem τ ⟨truncL2Op sys τ u, _⟩ : L2Seqℂ m) k i = (u : L2Seqℂ m) k i
  rw [truncL2Op_apply_coord]
  split_ifs with hk
  · have hcongr : outputSeqℂ sys.invSystem
        (l2SeqToVec (truncL2Op sys τ u : L2Seqℂ m)) k =
        outputSeqℂ sys.invSystem (outputSeqℂ sys (l2SeqToVec (u : L2Seqℂ m))) k := by
      refine outputSeqℂ_congr fun j hj ↦ ?_
      ext c
      change (truncL2Op sys τ u : L2Seqℂ m) j c = _
      rw [truncL2Op_apply_coord sys τ u j c]
      simp only [lt_of_le_of_lt hj hk, ↓reduceIte]
    rw [hcongr, (invSystem_traj_ℂ hD (l2SeqToVec (u : L2Seqℂ m)) k).2]
    rfl
  · have huk : (u : L2Seqℂ m) k = 0 := (mem_truncatedL2Seqℂ_iff.mp u.2) k (not_lt.mp hk)
    simp [huk]

/-- Minimum-gain inversion identity `minGain (truncL2Op sys τ) = (maxGain (truncL2Op sys⁻¹ τ))⁻¹`
when `sys.D` is invertible. -/
theorem minGain_truncL2Op_eq_maxGain_invSystem {sys : StateSpaceSystem n m}
    (hD : IsUnit sys.D) (τ : ℕ) :
    minGain (truncL2Op sys τ) = (maxGain (truncL2Op sys.invSystem τ))⁻¹ := by
  have hDinv : IsUnit sys.invSystem.D := by
    simpa [StateSpaceSystem.invSystem_D, Matrix.isUnit_nonsing_inv_iff] using hD
  have hleft : ∀ u : TruncatedL2Seqℂ m τ,
      truncL2OpElem sys.invSystem τ (truncL2OpElem sys τ u) = u :=
    truncL2OpElem_invSystem_comp hD τ
  have hright : ∀ y : TruncatedL2Seqℂ m τ,
      truncL2OpElem sys τ (truncL2OpElem sys.invSystem τ y) = y := fun y ↦ by
    have h := truncL2OpElem_invSystem_comp hDinv τ y
    rwa [StateSpaceSystem.invSystem_invSystem hD] at h
  refine le_antisymm ?_ ?_
  · rw [ENNReal.le_inv_iff_le_inv, maxGain_le_iff]
    intro y hy
    let u : (truncL2Op sys τ).domain := truncL2OpElem sys.invSystem τ y
    have hu_app : truncL2Op sys τ u = (y : L2Seqℂ m) :=
      congrArg Subtype.val (hright y)
    have hu : (u : L2Seqℂ m) ≠ 0 := fun hu0 ↦ by
      have hu' : u = 0 := Subtype.ext hu0
      have hy0 : (y : L2Seqℂ m) = 0 := by rw [← hu_app, hu', (truncL2Op sys τ).map_zero]
      exact hy hy0
    have hpos : 0 < ‖truncL2Op sys τ u‖ / ‖(u : L2Seqℂ m)‖ := by
      rw [hu_app]; exact div_pos (norm_pos_iff.mpr hy) (norm_pos_iff.mpr hu)
    have hratio : ENNReal.ofReal (‖truncL2Op sys.invSystem τ y‖ / ‖(y : L2Seqℂ m)‖) =
        (ENNReal.ofReal (‖truncL2Op sys τ u‖ / ‖(u : L2Seqℂ m)‖))⁻¹ := by
      have hyinv : truncL2Op sys.invSystem τ y = (u : L2Seqℂ m) := rfl
      rw [hyinv, ← hu_app, ← ENNReal.ofReal_inv_of_pos hpos, inv_div]
    rw [hratio]
    exact ENNReal.inv_le_inv.mpr (minGain_le hu)
  · rw [le_minGain_iff]
    intro u hu
    let y : (truncL2Op sys.invSystem τ).domain := truncL2OpElem sys τ u
    have hy_app : truncL2Op sys.invSystem τ y = (u : L2Seqℂ m) :=
      congrArg Subtype.val (hleft u)
    have hy : (y : L2Seqℂ m) ≠ 0 := fun hy0 ↦ by
      have hy' : y = 0 := Subtype.ext hy0
      have hu0 : (u : L2Seqℂ m) = 0 := by rw [← hy_app, hy', (truncL2Op sys.invSystem τ).map_zero]
      exact hu hu0
    have hpos : 0 < ‖truncL2Op sys.invSystem τ y‖ / ‖(y : L2Seqℂ m)‖ := by
      rw [hy_app]; exact div_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hy)
    have hratio : ENNReal.ofReal (‖truncL2Op sys τ u‖ / ‖(u : L2Seqℂ m)‖) =
        (ENNReal.ofReal (‖truncL2Op sys.invSystem τ y‖ / ‖(y : L2Seqℂ m)‖))⁻¹ := by
      have huy : truncL2Op sys τ u = (y : L2Seqℂ m) := rfl
      rw [huy, ← hy_app, ← ENNReal.ofReal_inv_of_pos hpos, inv_div]
    rw [hratio]
    exact ENNReal.inv_le_inv.mpr (le_maxGain hy)

end Operators

/-! ### Section 3: Isometric Right-Shift Intertwiner and the Circle Theorem -/

section CircleTheoremStateSpace

variable {n m : ℕ}

private lemma summable_shiftRight {m : ℕ} (f : L2Seqℂ m) :
    Summable (fun k : ℕ ↦
      ∑ i : Fin m, ‖(if k = 0 then (0 : Fin m → ℂ) else l2SeqToVec f (k - 1)) i‖ ^ 2) := by
  rw [← summable_nat_add_iff 1]
  simpa using summable_l2Seq_norm_sq f

/-- Right-shift linear isometry `S : ℓ₂^m →ₗᵢ[ℂ] ℓ₂^m`, `(S f)_0 = 0`, `(S f)_{k+1} = f_k`. -/
noncomputable def shiftRightL2ℂ (m : ℕ) : L2Seqℂ m →ₗᵢ[ℂ] L2Seqℂ m where
  toFun f := l2SeqOfVec (fun k ↦ if k = 0 then 0 else l2SeqToVec f (k - 1)) (summable_shiftRight f)
  map_add' f g := by
    ext k i
    simp only [lp.coeFn_add, Pi.add_apply, l2SeqOfVec_apply]
    by_cases hk : k = 0 <;> simp [hk, l2SeqToVec]
  map_smul' c f := by
    ext k i
    simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, l2SeqOfVec_apply]
    by_cases hk : k = 0 <;> simp [hk, l2SeqToVec]
  norm_map' f := by
    change ‖l2SeqOfVec (fun k ↦ if k = 0 then 0 else l2SeqToVec f (k - 1))
      (summable_shiftRight f)‖ = ‖f‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_l2SeqOfVec, norm_sq_l2Seq_eq]
    rw [Summable.tsum_eq_zero_add (summable_shiftRight f)]
    simp

@[simp]
lemma shiftRightL2ℂ_zero (m : ℕ) (f : L2Seqℂ m) : shiftRightL2ℂ m f 0 = 0 := by
  ext i; simp [shiftRightL2ℂ]

@[simp]
lemma shiftRightL2ℂ_succ (m : ℕ) (f : L2Seqℂ m) (k : ℕ) :
    shiftRightL2ℂ m f (k + 1) = f k := by
  ext i; simp [shiftRightL2ℂ, l2SeqToVec]

private lemma stateSeqℂ_shiftRight (sys : StateSpaceSystem n m) (u : ℕ → Fin m → ℂ) :
    ∀ k : ℕ, stateSeqℂ sys (fun j ↦ if j = 0 then 0 else u (j - 1)) (k + 1) =
      stateSeqℂ sys u k := by
  intro k
  induction k with
  | zero => simp [stateSeqℂ_succ]
  | succ k ih => rw [stateSeqℂ_succ, ih, stateSeqℂ_succ]; rfl

private lemma outputSeqℂ_shiftRight_zero (sys : StateSpaceSystem n m) (u : ℕ → Fin m → ℂ) :
    outputSeqℂ sys (fun j ↦ if j = 0 then 0 else u (j - 1)) 0 = 0 := by
  simp [outputSeqℂ_apply]

private lemma outputSeqℂ_shiftRight_succ (sys : StateSpaceSystem n m) (u : ℕ → Fin m → ℂ) (k : ℕ) :
    outputSeqℂ sys (fun j ↦ if j = 0 then 0 else u (j - 1)) (k + 1) =
      outputSeqℂ sys u k := by
  rw [outputSeqℂ_apply, stateSeqℂ_shiftRight, outputSeqℂ_apply]
  rfl

private lemma truncL2Op_dom_shift (sys : StateSpaceSystem n m) (τ : ℕ)
    (u : L2Seqℂ m) (hu : u ∈ (truncL2Op sys (τ + 1)).domain) :
    shiftRightL2ℂ m u ∈ (truncL2Op sys (τ + 2)).domain := by
  rw [truncL2Op_domain, mem_truncatedL2Seqℂ_iff] at hu ⊢
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact shiftRightL2ℂ_zero m u
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hkpos
    rw [Nat.add_comm 1 k', shiftRightL2ℂ_succ]
    exact hu k' (by omega)

private lemma truncL2Op_intertwine (sys : StateSpaceSystem n m) (τ : ℕ)
    (u : (truncL2Op sys (τ + 1)).domain)
    (hu : shiftRightL2ℂ m u ∈ (truncL2Op sys (τ + 2)).domain) :
    truncL2Op sys (τ + 2) ⟨shiftRightL2ℂ m u, hu⟩ =
      shiftRightL2ℂ m (truncL2Op sys (τ + 1) u) := by
  ext k i
  rw [truncL2Op_apply_coord]
  have hvec : l2SeqToVec (shiftRightL2ℂ m u) =
      fun j ↦ if j = 0 then 0 else l2SeqToVec (u : L2Seqℂ m) (j - 1) := by
    ext j c
    rcases eq_or_ne j 0 with rfl | hj
    · simp [l2SeqToVec]
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (Nat.one_le_iff_ne_zero.mpr hj)
      rw [Nat.add_comm 1 j']
      simp [l2SeqToVec]
  rw [hvec]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le (Nat.one_le_iff_ne_zero.mpr hk0)
    rw [Nat.add_comm 1 k', outputSeqℂ_shiftRight_succ]
    change (if k' + 1 < τ + 2 then outputSeqℂ sys (l2SeqToVec (u : L2Seqℂ m)) k' i else 0) =
      (shiftRightL2ℂ m (truncL2Op sys (τ + 1) u)) (k' + 1) i
    rw [shiftRightL2ℂ_succ]
    change _ = (truncL2Op sys (τ + 1) u : L2Seqℂ m) k' i
    rw [truncL2Op_apply_coord]
    simp only [show (k' + 1 < τ + 2) ↔ (k' < τ + 1) by omega]

/-- `TruncatedL2Seqℂ m τ` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_truncatedL2Seqℂ (m τ : ℕ) :
    FiniteDimensional ℂ (TruncatedL2Seqℂ m τ) := by
  let φ : TruncatedL2Seqℂ m τ →ₗ[ℂ] (Fin τ → Fin m → ℂ) :=
    { toFun := fun u k i ↦ (u : L2Seqℂ m) k.1 i
      map_add' := fun u v ↦ rfl
      map_smul' := fun c u ↦ rfl }
  have hinj : LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    ext k i
    by_cases hk : k < τ
    · exact congrFun (congrFun hu ⟨k, hk⟩) i
    · have huk : (u : L2Seqℂ m) k = 0 := (mem_truncatedL2Seqℂ_iff.mp u.2) k (not_lt.mp hk)
      simp [huk]
  exact Module.Finite.of_injective φ (LinearMap.ker_eq_bot.mp hinj)

/-- The finite-horizon operator `truncL2Op sys τ` is closed (`(truncL2Op sys τ).IsClosed`). -/
theorem isClosed_truncL2Op (sys : StateSpaceSystem n m) (τ : ℕ) :
    (truncL2Op sys τ).IsClosed :=
  isClosed_of_finiteDimensional (truncL2Op sys τ) (finiteDimensional_truncatedL2Seqℂ m τ)

/-- `TruncatedL2Seqℂ m (τ + 1)` is nontrivial whenever `0 < m`. -/
theorem truncatedL2Seqℂ_succ_ne_bot (hm : 0 < m) (τ : ℕ) :
    TruncatedL2Seqℂ m (τ + 1) ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  let g : ℕ → Fin m → ℂ := fun k ↦ if k < 1 then Pi.single ⟨0, hm⟩ 1 else 0
  have hg_sum : Summable (fun k : ℕ ↦ ∑ i : Fin m, ‖g k i‖ ^ 2) :=
    summable_trunc_vec (τ := 1) (fun _ ↦ Pi.single ⟨0, hm⟩ 1)
  have hg_mem : l2SeqOfVec g hg_sum ∈ TruncatedL2Seqℂ m (τ + 1) := by
    rw [mem_truncatedL2Seqℂ_iff]
    intro k hk
    ext i
    simp [g, show k ≠ 0 by omega]
  refine ⟨l2SeqOfVec g hg_sum, hg_mem, fun h0 ↦ ?_⟩
  have h00 := congrArg (fun x : L2Seqℂ m ↦ x 0 ⟨0, hm⟩) h0
  simp [g] at h00

/-- Every nonzero submodule of a complex inner product space contains a unit vector. -/
theorem exists_unit_mem_of_ne_bot {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {p : Submodule ℂ H} (hp : p ≠ ⊥) :
    ∃ u : p, ‖(u : H)‖ = 1 := by
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  refine ⟨⟨(‖v‖⁻¹ : ℂ) • v, p.smul_mem _ hv_mem⟩, ?_⟩
  rw [norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']

private lemma not_finiteDimensional_of_nat_linearIndependent {V : Type*} [AddCommGroup V]
    [Module ℂ V] (f : ℕ → V) (hf : LinearIndependent ℂ f) :
    ¬ FiniteDimensional ℂ V := by
  intro hfd
  let d := Module.finrank ℂ V
  have hfin : LinearIndependent ℂ (fun i : Fin (d + 1) ↦ f i.1) :=
    hf.comp Fin.val Fin.val_injective
  have hle : Fintype.card (Fin (d + 1)) ≤ Module.finrank ℂ V :=
    hfin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

private lemma eval_finset_sum_l2Seq {m : ℕ} (s : Finset ℕ) (f : ℕ → L2Seqℂ m)
    (k : ℕ) (i : Fin m) :
    (∑ j ∈ s, f j) k i = ∑ j ∈ s, f j k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply]
    exact congrArg ((f a) k i + ·) ih

/-- For any `sys : StateSpaceSystem n m` with `0 < m`, `(l2Op sys).domain` is
infinite-dimensional. -/
theorem not_finiteDimensional_l2Op_domain (sys : StateSpaceSystem n m) (hm : 0 < m) :
    ¬ FiniteDimensional ℂ (l2Op sys).domain := by
  let p := sys.A.charpoly
  have hchar : ∑ k ∈ Finset.range (n + 1), p.coeff k • sys.A ^ k = 0 := by
    have h := Matrix.aeval_self_charpoly sys.A
    rwa [Polynomial.aeval_eq_sum_range, sys.A.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
  have hcn : p.coeff n = 1 := by
    have h := sys.A.charpoly_monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, sys.A.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
  let i₀ : Fin m := ⟨0, hm⟩
  let e₀ : Fin m → ℂ := Pi.single i₀ 1
  let uBlock : ℕ → Fin m → ℂ :=
    fun j ↦ if j ≤ n then ((p.coeff (n - j) : ℝ) : ℂ) • e₀ else 0
  have huBlock_zero : ∀ j, n + 1 ≤ j → uBlock j = 0 := fun j hj ↦ by
    simp [uBlock, show ¬ (j ≤ n) by omega]
  have hxBlock_zero : stateSeqℂ sys uBlock (n + 1) = 0 := by
    rw [stateSeqℂ_def, Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_zero, zero_add]
    let Aℂ := sys.A.map Complex.ofRealHom
    let Bℂ := sys.B.map Complex.ofRealHom
    have hterm : ∀ j ∈ Finset.range (n + 1),
        (Aℂ ^ (n + 1 - 1 - j) * Bℂ) *ᵥ uBlock j =
          ((p.coeff (n - j) • (sys.A ^ (n - j) * sys.B)).map Complex.ofRealHom) *ᵥ e₀ := by
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n + 1 - 1 - j = n - j by omega,
        show uBlock j = ((p.coeff (n - j) : ℝ) : ℂ) • e₀ by simp [uBlock, hj'],
        Matrix.mulVec_smul, ← Matrix.smul_mulVec]
      congr 1
      have hAB : Aℂ ^ (n - j) * Bℂ = (sys.A ^ (n - j) * sys.B).map Complex.ofRealHom := by
        have h1 : Aℂ ^ (n - j) = (sys.A ^ (n - j)).map Complex.ofRealHom := by
          simpa [Aℂ] using (RingHom.mapMatrix Complex.ofRealHom).map_pow sys.A (n - j) |>.symm
        rw [h1, ← Matrix.map_mul]
      rw [hAB]
      ext r c
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        Complex.ofReal_mul]
    rw [Finset.sum_congr rfl hterm]
    have hsum_mat : (∑ j ∈ Finset.range (n + 1),
        (p.coeff (n - j) • (sys.A ^ (n - j) * sys.B)).map Complex.ofRealHom) = 0 := by
      have hreal : (∑ j ∈ Finset.range (n + 1), p.coeff (n - j) • (sys.A ^ (n - j) * sys.B)) =
          (∑ j ∈ Finset.range (n + 1), p.coeff (n - j) • sys.A ^ (n - j)) * sys.B := by
        rw [Matrix.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.smul_mul]
      have hrefl : (∑ j ∈ Finset.range (n + 1), p.coeff (n - j) • sys.A ^ (n - j)) =
          ∑ k ∈ Finset.range (n + 1), p.coeff k • sys.A ^ k := by
        simpa using Finset.sum_range_reflect (fun k ↦ p.coeff k • sys.A ^ k) (n + 1)
      rw [hrefl, hchar, Matrix.zero_mul] at hreal
      ext r c
      have hrc := congrFun (congrFun hreal r) c
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
        Matrix.map_apply, Complex.ofRealHom_eq_coe] at hrc ⊢
      exact_mod_cast hrc
    have hlin : (∑ j ∈ Finset.range (n + 1),
        ((p.coeff (n - j) • (sys.A ^ (n - j) * sys.B)).map Complex.ofRealHom) *ᵥ e₀) =
        (∑ j ∈ Finset.range (n + 1),
          (p.coeff (n - j) • (sys.A ^ (n - j) * sys.B)).map Complex.ofRealHom) *ᵥ e₀ := by
      ext r
      simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply,
        Finset.sum_mul]
      exact Finset.sum_comm
    rw [hlin, hsum_mat, Matrix.zero_mulVec]
  let B := n + 1
  let uShift : ℕ → ℕ → Fin m → ℂ :=
    fun r k ↦ if r * B ≤ k then uBlock (k - r * B) else 0
  have huShift_hi : ∀ r k, (r + 1) * B ≤ k → uShift r k = 0 := fun r k hk ↦ by
    have hle : r * B ≤ k := by nlinarith
    simp only [uShift, hle, ↓reduceIte]
    exact huBlock_zero _ (by rw [Nat.succ_mul] at hk; omega)
  have hxShift_lo : ∀ r k, k ≤ r * B → stateSeqℂ sys (uShift r) k = 0 := by
    intro r k hk
    induction k with
    | zero => simp [stateSeqℂ_zero]
    | succ k ih =>
      rw [stateSeqℂ_succ, ih (by omega)]
      simp [uShift, show ¬ (r * B ≤ k) by omega]
  have hxShift_mid : ∀ r t, stateSeqℂ sys (uShift r) (r * B + t) = stateSeqℂ sys uBlock t := by
    intro r t
    induction t with
    | zero => rw [add_zero, hxShift_lo r (r * B) le_rfl, stateSeqℂ_zero]
    | succ t ih =>
      rw [← add_assoc, stateSeqℂ_succ, ih]
      simp only [uShift, show r * B ≤ r * B + t by omega, ↓reduceIte,
        Nat.add_sub_cancel_left, stateSeqℂ_succ]
  have hxShift_hi : ∀ r k, (r + 1) * B ≤ k → stateSeqℂ sys (uShift r) k = 0 := by
    intro r k hk
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction t with
    | zero =>
      rw [add_zero, Nat.succ_mul, hxShift_mid r B]
      exact hxBlock_zero
    | succ t ih =>
      rw [← add_assoc, stateSeqℂ_succ, ih (by omega),
        huShift_hi r ((r + 1) * B + t) (by omega),
        Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
  have hyShift_hi : ∀ r k, (r + 1) * B ≤ k → outputSeqℂ sys (uShift r) k = 0 := by
    intro r k hk
    simp [outputSeqℂ_apply, hxShift_hi r k hk, huShift_hi r k hk]
  have huShift_mem : ∀ r, Summable (fun k : ℕ ↦ ∑ i : Fin m, ‖uShift r k i‖ ^ 2) := fun r ↦
    summable_of_ne_finset_zero (s := Finset.range ((r + 1) * B)) fun k hk ↦ by
      rw [huShift_hi r k (not_lt.mp (Finset.mem_range.not.mp hk))]
      simp
  have hyShift_mem : ∀ r,
      Summable (fun k : ℕ ↦ ∑ i : Fin m, ‖outputSeqℂ sys (uShift r) k i‖ ^ 2) := fun r ↦
    summable_of_ne_finset_zero (s := Finset.range ((r + 1) * B)) fun k hk ↦ by
      rw [hyShift_hi r k (not_lt.mp (Finset.mem_range.not.mp hk))]
      simp
  let U : ℕ → (l2Op sys).domain := fun r ↦
    ⟨l2SeqOfVec (uShift r) (huShift_mem r),
      by rw [l2Op_domain, mem_l2OpDomain_iff, l2SeqToVec_l2SeqOfVec]; exact hyShift_mem r⟩
  refine not_finiteDimensional_of_nat_linearIndependent U ?_
  rw [linearIndependent_iff']
  intro s c hsum r hr
  have hind : ∀ N : ℕ, ∀ t ⊆ Finset.range N,
      (∑ j ∈ t, c j • U j) = 0 → ∀ j ∈ t, c j = 0 := by
    intro N
    induction N with
    | zero =>
      intro t ht _ j hj
      rw [Finset.range_zero, Finset.subset_empty] at ht
      subst ht
      exact (Finset.notMem_empty j hj).elim
    | succ N ih =>
      intro t ht htsum j hj
      by_cases hN : N ∈ t
      · have hcN : c N = 0 := by
          have hcoe : ((∑ k ∈ t, c k • U k : (l2Op sys).domain) : L2Seqℂ m) = 0 := by
            rw [htsum]; rfl
          have h0 := congrArg (fun x : L2Seqℂ m ↦ x (N * B) i₀) hcoe
          rw [Submodule.coe_sum, eval_finset_sum_l2Seq] at h0
          have hterm_val : (∑ k ∈ t, ((c k • U k : (l2Op sys).domain) : L2Seqℂ m) (N * B) i₀) =
              ∑ k ∈ t, c k * uShift k (N * B) i₀ :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply]
              rfl
          rw [hterm_val, Finset.sum_eq_single N] at h0
          · have hNN : uShift N (N * B) i₀ = 1 := by
              simp [uShift, uBlock, hcn, e₀, i₀]
            simpa [hNN] using h0
          · intro a hat haN
            have ha_lt : a < N :=
              lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp (ht hat))) haN
            have ha_le : (a + 1) * B ≤ N * B := Nat.mul_le_mul_right B (Nat.succ_le_of_lt ha_lt)
            rw [huShift_hi a (N * B) ha_le, Pi.zero_apply, mul_zero]
          · exact fun h ↦ (h hN).elim
        have hsub : t.erase N ⊆ Finset.range N := fun a ha ↦ by
          obtain ⟨hane, hat⟩ := Finset.mem_erase.mp ha
          exact Finset.mem_range.mpr
            (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp (ht hat))) hane)
        have hsum_erase : (∑ k ∈ t.erase N, c k • U k) = 0 := by
          rw [← Finset.add_sum_erase t (fun k ↦ c k • U k) hN, hcN, zero_smul, zero_add] at htsum
          exact htsum
        rcases eq_or_ne j N with rfl | hjN
        · exact hcN
        · exact ih (t.erase N) hsub hsum_erase j (Finset.mem_erase.mpr ⟨hjN, hj⟩)
      · exact ih t (fun a ha ↦ Finset.mem_range.mpr
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp (ht ha)))
            (fun h ↦ hN (h ▸ ha)))) htsum j hj
  obtain ⟨N, hN⟩ := s.exists_nat_subset_range
  exact hind N s hN hsum r hr

private lemma l2Seqℂ_zero_subsingleton (u : L2Seqℂ 0) : u = 0 := by ext k i; exact Fin.elim0 i

private lemma linearSRG_eq_empty_of_zero {L : L2Seqℂ 0 →ₗ.[ℂ] L2Seqℂ 0} : linearSRG L = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz ↦ ?_
  rcases z with _ | w
  · exact infty_notMem_linearSRG L hz
  · rcases coe_mem_linearSRG_iff.mp hz with ⟨u, _, hu, _⟩; exact hu (l2Seqℂ_zero_subsingleton u)

private lemma minGain_eq_top_of_zero (L : L2Seqℂ 0 →ₗ.[ℂ] L2Seqℂ 0) : minGain L = ⊤ :=
  eq_top_iff.mpr (le_minGain_iff.mpr fun u hu ↦ (hu (l2Seqℂ_zero_subsingleton u)).elim)

private lemma maxGain_eq_zero_of_zero (L : L2Seqℂ 0 →ₗ.[ℂ] L2Seqℂ 0) : maxGain L = 0 :=
  le_antisymm (maxGain_le_iff.mpr fun u hu ↦ (hu (l2Seqℂ_zero_subsingleton u)).elim) bot_le

private lemma srgAnnulus_top_zero_eq_empty (α : ℝ) : srgAnnulus α ⊤ 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz ↦ ?_
  rcases z with _ | w
  · exact ENNReal.zero_ne_top (infty_mem_srgAnnulus_iff.mp hz)
  · exact not_le_of_gt ENNReal.ofReal_lt_top (coe_mem_srgAnnulus_iff.mp hz).1

/-- **Circle Theorem for `truncL2Op`**: for any `sys : StateSpaceSystem n m`,
`lim_{τ → ∞} SRG(T^τ)` equals the intersection over `α : ℝ` of real-centered annuli with inner and
outer radii `⨅ τ, minGain (T^{τ+1} - α I)` and `⨆ τ, maxGain (T^{τ+1} - α I)`. -/
theorem setLimit_linearSRG_truncL2Op (sys : StateSpaceSystem n m) :
    setLimit (fun τ ↦ linearSRG (truncL2Op sys (τ + 1))) =
      ⋂ α : ℝ, srgAnnulus α
        (⨅ τ : ℕ, minGain (truncL2Op sys (τ + 1) -
          (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤))
        (⨆ τ : ℕ, maxGain (truncL2Op sys (τ + 1) -
          (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤)) := by
  by_cases hm : 0 < m
  · exact setLimit_linearSRG_eq_iInter_annuli_of_isometry
      (fun τ ↦ truncL2Op sys τ) (fun _ ↦ shiftRightL2ℂ m)
      (fun τ u hu ↦ truncL2Op_dom_shift sys τ u hu)
      (fun τ u hu ↦ truncL2Op_intertwine sys τ u hu)
      (fun τ ↦ finiteDimensional_truncatedL2Seqℂ m (τ + 1))
      (by rw [truncL2Op_domain]; exact truncatedL2Seqℂ_succ_ne_bot hm 0)
  · obtain rfl : m = 0 := by omega
    refine (Set.eq_empty_of_subset_empty ?_).trans (Set.eq_empty_of_subset_empty ?_).symm
    · intro z hz; obtain ⟨z_seq, hz_seq, _⟩ := mem_setLimit_iff.mp hz
      have h := hz_seq 0; rwa [linearSRG_eq_empty_of_zero] at h
    · refine Set.iInter_subset_of_subset 0 ?_
      simp only [minGain_eq_top_of_zero, maxGain_eq_zero_of_zero, iInf_const, iSup_const]
      exact (srgAnnulus_top_zero_eq_empty 0).subset

/-- **Circle Theorem for `l2Op`**: for any `sys : StateSpaceSystem n m`, `cl SRG(T)`
equals the intersection over `α : ℝ` of real-centered annuli with inner and outer radii
`minGain (T - α I)` and `maxGain (T - α I)`. -/
theorem closure_linearSRG_l2Op (sys : StateSpaceSystem n m) :
    closure (linearSRG (l2Op sys)) =
      ⋂ α : ℝ, srgAnnulus α
        (minGain (l2Op sys -
          (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤))
        (maxGain (l2Op sys -
          (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤)) := by
  by_cases hm : 0 < m
  · exact closure_linearSRG_eq_iInter_annuli (l2Op sys)
      (Or.inr (not_finiteDimensional_l2Op_domain sys hm))
  · obtain rfl : m = 0 := by omega
    rw [linearSRG_eq_empty_of_zero, closure_empty]; symm
    exact Set.eq_empty_of_subset_empty (Set.iInter_subset_of_subset 0
      (by rw [minGain_eq_top_of_zero, maxGain_eq_zero_of_zero, srgAnnulus_top_zero_eq_empty]))

end CircleTheoremStateSpace

/-! ### Section 4: Gain Monotonicity, Limits, and Real–Complex Quadratic Reductions -/

section GainReductions

variable {n m : ℕ}

private lemma truncL2Op_sub_smul_intertwine (sys : StateSpaceSystem n m) (τ : ℕ) (α : ℝ)
    (u : (truncL2Op sys (τ + 1) -
      (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤).domain) :
    ∃ v : (truncL2Op sys (τ + 2) -
      (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤).domain,
      (v : L2Seqℂ m) = shiftRightL2ℂ m (u : L2Seqℂ m) ∧
      (truncL2Op sys (τ + 2) -
        (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤) v =
        shiftRightL2ℂ m ((truncL2Op sys (τ + 1) -
          (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤) u) := by
  have hu_dom : shiftRightL2ℂ m (u : L2Seqℂ m) ∈ (truncL2Op sys (τ + 2)).domain :=
    truncL2Op_dom_shift sys τ u u.2.1
  refine ⟨⟨shiftRightL2ℂ m (u : L2Seqℂ m), hu_dom, trivial⟩, rfl, ?_⟩
  change truncL2Op sys (τ + 2) ⟨shiftRightL2ℂ m (u : L2Seqℂ m), hu_dom⟩ -
      (α : ℂ) • shiftRightL2ℂ m (u : L2Seqℂ m) =
    shiftRightL2ℂ m (truncL2Op sys (τ + 1) ⟨u, u.2.1⟩ - (α : ℂ) • (u : L2Seqℂ m))
  rw [truncL2Op_intertwine sys τ ⟨u, u.2.1⟩ hu_dom, map_sub, map_smul]

/-- Monotonicity of `maxGain (truncL2Op sys (τ + 1) - α I)` with respect to the horizon `τ`. -/
theorem monotone_maxGain_truncL2Op_sub (sys : StateSpaceSystem n m) (α : ℝ) :
    Monotone (fun τ : ℕ ↦ maxGain (truncL2Op sys (τ + 1) -
      (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤)) := by
  refine monotone_nat_of_le_succ fun τ ↦ ?_
  rw [maxGain_le_iff]
  intro u hu
  obtain ⟨v, hv_eq, hv_app⟩ := truncL2Op_sub_smul_intertwine sys τ α u
  have hv_ne : (v : L2Seqℂ m) ≠ 0 := by
    rw [hv_eq]
    intro h0
    exact hu ((shiftRightL2ℂ m).injective (by simpa using h0))
  have hnorm_u : ‖(v : L2Seqℂ m)‖ = ‖(u : L2Seqℂ m)‖ := by
    rw [hv_eq, (shiftRightL2ℂ m).norm_map]
  have hnorm_y :
      ‖(truncL2Op sys (τ + 2) -
        (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤) v‖ =
      ‖(truncL2Op sys (τ + 1) -
        (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤) u‖ := by
    rw [hv_app, (shiftRightL2ℂ m).norm_map]
  rw [← hnorm_u, ← hnorm_y]
  exact le_maxGain hv_ne

/-- Antitonicity of `minGain (truncL2Op sys (τ + 1) - α I)` with respect to the horizon `τ`. -/
theorem antitone_minGain_truncL2Op_sub (sys : StateSpaceSystem n m) (α : ℝ) :
    Antitone (fun τ : ℕ ↦ minGain (truncL2Op sys (τ + 1) -
      (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤)) := by
  refine antitone_nat_of_succ_le fun τ ↦ ?_
  rw [le_minGain_iff]
  intro u hu
  obtain ⟨v, hv_eq, hv_app⟩ := truncL2Op_sub_smul_intertwine sys τ α u
  have hv_ne : (v : L2Seqℂ m) ≠ 0 := by
    rw [hv_eq]
    intro h0
    exact hu ((shiftRightL2ℂ m).injective (by simpa using h0))
  have hnorm_u : ‖(v : L2Seqℂ m)‖ = ‖(u : L2Seqℂ m)‖ := by
    rw [hv_eq, (shiftRightL2ℂ m).norm_map]
  have hnorm_y :
      ‖(truncL2Op sys (τ + 2) -
        (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤) v‖ =
      ‖(truncL2Op sys (τ + 1) -
        (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤) u‖ := by
    rw [hv_app, (shiftRightL2ℂ m).norm_map]
  rw [← hnorm_u, ← hnorm_y]
  exact minGain_le hv_ne

/-- Convergence `lim_{τ → ∞} maxGain (T^{τ+1} - α I) = ⨆ τ, maxGain (T^{τ+1} - α I)`. -/
theorem tendsto_maxGain_truncL2Op_sub (sys : StateSpaceSystem n m) (α : ℝ) :
    Tendsto (fun τ : ℕ ↦ maxGain (truncL2Op sys (τ + 1) -
      (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤))
      atTop (𝓝 (⨆ τ : ℕ, maxGain (truncL2Op sys (τ + 1) -
        (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤))) :=
  tendsto_atTop_iSup (monotone_maxGain_truncL2Op_sub sys α)

/-- Convergence `lim_{τ → ∞} minGain (T^{τ+1} - α I) = ⨅ τ, minGain (T^{τ+1} - α I)`. -/
theorem tendsto_minGain_truncL2Op_sub (sys : StateSpaceSystem n m) (α : ℝ) :
    Tendsto (fun τ : ℕ ↦ minGain (truncL2Op sys (τ + 1) -
      (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤))
      atTop (𝓝 (⨅ τ : ℕ, minGain (truncL2Op sys (τ + 1) -
        (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤))) :=
  tendsto_atTop_iInf (antitone_minGain_truncL2Op_sub sys α)

private lemma real_outputSeq_re_im (sys : StateSpaceSystem n m) (u : ℕ → Fin m → ℂ) (k : ℕ) :
    outputSeqℂ sys u k =
      realVecToℂ (outputSeq sys 0 (fun j ↦ complexVecToRe (u j)) k) +
        Complex.I • realVecToℂ (outputSeq sys 0 (fun j ↦ complexVecToIm (u j)) k) := by
  have hu : u = (fun j ↦ realVecToℂ (complexVecToRe (u j))) +
      Complex.I • (fun j ↦ realVecToℂ (complexVecToIm (u j))) := by
    ext j i
    exact congrFun (eq_realVecToℂ_add_I_smul (u j)) i
  conv_lhs => rw [hu, outputSeqℂ_add, outputSeqℂ_smul, outputSeqℂ_realVecToℂ,
    outputSeqℂ_realVecToℂ]

private lemma norm_sq_outputSeqℂ_decomp (sys : StateSpaceSystem n m) (u : ℕ → Fin m → ℂ) (k : ℕ) :
    (∑ i : Fin m, ‖outputSeqℂ sys u k i‖ ^ 2) =
      (outputSeq sys 0 (fun j ↦ complexVecToRe (u j)) k ⬝ᵥ
        outputSeq sys 0 (fun j ↦ complexVecToRe (u j)) k) +
      (outputSeq sys 0 (fun j ↦ complexVecToIm (u j)) k ⬝ᵥ
        outputSeq sys 0 (fun j ↦ complexVecToIm (u j)) k) := by
  rw [sum_norm_sq_eq_dotProduct_re_add_im]
  have hre : complexVecToRe (outputSeqℂ sys u k) =
      outputSeq sys 0 (fun j ↦ complexVecToRe (u j)) k := by
    ext i
    rw [real_outputSeq_re_im]
    simp only [complexVecToRe_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, realVecToℂ_apply,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  have him : complexVecToIm (outputSeqℂ sys u k) =
      outputSeq sys 0 (fun j ↦ complexVecToIm (u j)) k := by
    ext i
    rw [real_outputSeq_re_im]
    simp only [complexVecToIm_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, realVecToℂ_apply,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, one_mul, mul_zero, zero_add]
  rw [hre, him]

private lemma norm_sq_vecℂ_decomp (u : ℕ → Fin m → ℂ) (k : ℕ) :
    (∑ i : Fin m, ‖u k i‖ ^ 2) =
      (complexVecToRe (u k) ⬝ᵥ complexVecToRe (u k)) +
      (complexVecToIm (u k) ⬝ᵥ complexVecToIm (u k)) :=
  sum_norm_sq_eq_dotProduct_re_add_im (u k)

private lemma real_to_complex_traj_norm (sys : StateSpaceSystem n m) (u : ℕ → Fin m → ℝ) (k : ℕ) :
    (∑ i : Fin m, ‖(fun j ↦ realVecToℂ (u j)) k i‖ ^ 2) = u k ⬝ᵥ u k ∧
    (∑ i : Fin m, ‖outputSeqℂ sys (fun j ↦ realVecToℂ (u j)) k i‖ ^ 2) =
      outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k := by
  refine ⟨sum_norm_sq_realVecToℂ (u k), ?_⟩
  rw [outputSeqℂ_realVecToℂ]
  exact sum_norm_sq_realVecToℂ (outputSeq sys 0 u k)

private lemma exists_truncL2Op_of_real (sys : StateSpaceSystem n m) (τ : ℕ)
    (u : ℕ → Fin m → ℝ) :
    ∃ uℂ : (truncL2Op sys (τ + 1)).domain,
      ‖(uℂ : L2Seqℂ m)‖ ^ 2 = ∑ k ∈ Finset.range (τ + 1), (u k ⬝ᵥ u k) ∧
      ‖truncL2Op sys (τ + 1) uℂ‖ ^ 2 =
        ∑ k ∈ Finset.range (τ + 1), (outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k) := by
  let g : ℕ → Fin m → ℂ := fun k ↦ if k < τ + 1 then realVecToℂ (u k) else 0
  have hg_sum : Summable (fun k : ℕ ↦ ∑ i : Fin m, ‖g k i‖ ^ 2) :=
    summable_trunc_vec (τ := τ + 1) (fun k ↦ realVecToℂ (u k))
  have hg_mem : l2SeqOfVec g hg_sum ∈ TruncatedL2Seqℂ m (τ + 1) := by
    rw [mem_truncatedL2Seqℂ_iff]
    intro k hk
    ext i
    simp [g, show ¬ (k ≤ τ) by omega]
  let uℂ : (truncL2Op sys (τ + 1)).domain := ⟨l2SeqOfVec g hg_sum, hg_mem⟩
  refine ⟨uℂ, ?_, ?_⟩
  · rw [← truncIncl_apply m (τ + 1) uℂ, norm_truncIncl_apply m (τ + 1) uℂ,
      norm_sq_truncatedL2Seq_eq (τ + 1) uℂ]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < τ + 1 := Finset.mem_range.mp hk
    have hvec : l2SeqToVec (uℂ : L2Seqℂ m) k = realVecToℂ (u k) := by
      ext i; simp [uℂ, g, show k ≤ τ by omega, l2SeqToVec]
    rw [hvec, sum_norm_sq_realVecToℂ]
  · rw [norm_sq_truncL2Op_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < τ + 1 := Finset.mem_range.mp hk
    have hcongr : outputSeqℂ sys (l2SeqToVec (uℂ : L2Seqℂ m)) k =
        outputSeqℂ sys (fun j ↦ realVecToℂ (u j)) k :=
      outputSeqℂ_congr fun j hj ↦ by
        ext i; simp [uℂ, g, show j ≤ τ by omega, l2SeqToVec]
    rw [hcongr]
    exact (real_to_complex_traj_norm sys u k).2

private lemma truncL2Op_norm_sq_re_im (sys : StateSpaceSystem n m) (τ : ℕ)
    (u : (truncL2Op sys (τ + 1)).domain) :
    let uRe : ℕ → Fin m → ℝ := fun k ↦ complexVecToRe (l2SeqToVec (u : L2Seqℂ m) k)
    let uIm : ℕ → Fin m → ℝ := fun k ↦ complexVecToIm (l2SeqToVec (u : L2Seqℂ m) k)
    ‖truncL2Op sys (τ + 1) u‖ ^ 2 =
      (∑ k ∈ Finset.range (τ + 1), (outputSeq sys 0 uRe k ⬝ᵥ outputSeq sys 0 uRe k)) +
      (∑ k ∈ Finset.range (τ + 1), (outputSeq sys 0 uIm k ⬝ᵥ outputSeq sys 0 uIm k)) ∧
    ‖(u : L2Seqℂ m)‖ ^ 2 =
      (∑ k ∈ Finset.range (τ + 1), (uRe k ⬝ᵥ uRe k)) +
      (∑ k ∈ Finset.range (τ + 1), (uIm k ⬝ᵥ uIm k)) := by
  intro uRe uIm
  refine ⟨?_, ?_⟩
  · rw [norm_sq_truncL2Op_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ norm_sq_outputSeqℂ_decomp sys _ k
  · rw [← truncIncl_apply m (τ + 1) u, norm_truncIncl_apply m (τ + 1) u,
      norm_sq_truncatedL2Seq_eq (τ + 1) u, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ norm_sq_vecℂ_decomp _ k

private lemma exists_l2Op_of_real (sys : StateSpaceSystem n m) (u : ℕ → Fin m → ℝ)
    (hu : Summable (fun k ↦ u k ⬝ᵥ u k))
    (hy : Summable (fun k ↦ outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k)) :
    ∃ uℂ : (l2Op sys).domain,
      ‖(uℂ : L2Seqℂ m)‖ ^ 2 = ∑' k, (u k ⬝ᵥ u k) ∧
      ‖l2Op sys uℂ‖ ^ 2 = ∑' k, (outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k) := by
  have huℂ_sum : Summable (fun k : ℕ ↦ ∑ i : Fin m, ‖realVecToℂ (u k) i‖ ^ 2) := by
    simpa only [sum_norm_sq_realVecToℂ] using hu
  have hyℂ_mem : l2SeqOfVec (fun k ↦ realVecToℂ (u k)) huℂ_sum ∈ (l2Op sys).domain := by
    rw [l2Op_domain, mem_l2OpDomain_iff, l2SeqToVec_l2SeqOfVec]
    have heq : (fun k : ℕ ↦ ∑ i : Fin m, ‖outputSeqℂ sys (fun j ↦ realVecToℂ (u j)) k i‖ ^ 2) =
        fun k ↦ outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k := funext fun k ↦
      (real_to_complex_traj_norm sys u k).2
    rw [heq]
    exact hy
  let uℂ : (l2Op sys).domain := ⟨l2SeqOfVec (fun k ↦ realVecToℂ (u k)) huℂ_sum, hyℂ_mem⟩
  refine ⟨uℂ, ?_, ?_⟩
  · rw [show (uℂ : L2Seqℂ m) = l2SeqOfVec (fun k ↦ realVecToℂ (u k)) huℂ_sum from rfl,
      norm_sq_l2SeqOfVec]
    congr 1; ext k; exact sum_norm_sq_realVecToℂ (u k)
  · rw [norm_sq_l2Op_apply]
    congr 1; ext k; exact (real_to_complex_traj_norm sys u k).2

private lemma l2Op_norm_sq_re_im (sys : StateSpaceSystem n m) (u : (l2Op sys).domain) :
    let uRe : ℕ → Fin m → ℝ := fun k ↦ complexVecToRe (l2SeqToVec (u : L2Seqℂ m) k)
    let uIm : ℕ → Fin m → ℝ := fun k ↦ complexVecToIm (l2SeqToVec (u : L2Seqℂ m) k)
    Summable (fun k ↦ uRe k ⬝ᵥ uRe k) ∧
    Summable (fun k ↦ uIm k ⬝ᵥ uIm k) ∧
    Summable (fun k ↦ outputSeq sys 0 uRe k ⬝ᵥ outputSeq sys 0 uRe k) ∧
    Summable (fun k ↦ outputSeq sys 0 uIm k ⬝ᵥ outputSeq sys 0 uIm k) ∧
    ‖l2Op sys u‖ ^ 2 =
      (∑' k, outputSeq sys 0 uRe k ⬝ᵥ outputSeq sys 0 uRe k) +
      (∑' k, outputSeq sys 0 uIm k ⬝ᵥ outputSeq sys 0 uIm k) ∧
    ‖(u : L2Seqℂ m)‖ ^ 2 =
      (∑' k, uRe k ⬝ᵥ uRe k) + (∑' k, uIm k ⬝ᵥ uIm k) := by
  intro uRe uIm
  have hu_sum_ℂ := summable_l2Seq_norm_sq (u : L2Seqℂ m)
  have hy_sum_ℂ : Summable (fun k : ℕ ↦
      ∑ i : Fin m, ‖outputSeqℂ sys (l2SeqToVec (u : L2Seqℂ m)) k i‖ ^ 2) := u.2
  have huRe_sum : Summable (fun k ↦ uRe k ⬝ᵥ uRe k) :=
    Summable.of_nonneg_of_le (fun k ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
      (fun k ↦ by
        rw [norm_sq_vecℂ_decomp (l2SeqToVec (u : L2Seqℂ m)) k]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)) hu_sum_ℂ
  have huIm_sum : Summable (fun k ↦ uIm k ⬝ᵥ uIm k) :=
    Summable.of_nonneg_of_le (fun k ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
      (fun k ↦ by
        rw [norm_sq_vecℂ_decomp (l2SeqToVec (u : L2Seqℂ m)) k]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)) hu_sum_ℂ
  have hyRe_sum : Summable (fun k ↦ outputSeq sys 0 uRe k ⬝ᵥ outputSeq sys 0 uRe k) :=
    Summable.of_nonneg_of_le (fun k ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
      (fun k ↦ by
        rw [norm_sq_outputSeqℂ_decomp sys (l2SeqToVec (u : L2Seqℂ m)) k]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)) hy_sum_ℂ
  have hyIm_sum : Summable (fun k ↦ outputSeq sys 0 uIm k ⬝ᵥ outputSeq sys 0 uIm k) :=
    Summable.of_nonneg_of_le (fun k ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
      (fun k ↦ by
        rw [norm_sq_outputSeqℂ_decomp sys (l2SeqToVec (u : L2Seqℂ m)) k]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)) hy_sum_ℂ
  refine ⟨huRe_sum, huIm_sum, hyRe_sum, hyIm_sum, ?_, ?_⟩
  · rw [norm_sq_l2Op_apply, ← hyRe_sum.tsum_add hyIm_sum]
    congr 1; ext k; exact norm_sq_outputSeqℂ_decomp sys _ k
  · rw [norm_sq_l2Seq_eq, ← huRe_sum.tsum_add huIm_sum]
    congr 1; ext k; exact norm_sq_vecℂ_decomp _ k

/-- Real–complex reduction for `⨆ τ, maxGain (truncL2Op sys (τ + 1)) ≤ γ`. -/
theorem maxGain_truncL2Op_iSup_le_iff (sys : StateSpaceSystem n m) (γ : ℝ≥0) :
    (⨆ τ : ℕ, maxGain (truncL2Op sys (τ + 1))) ≤ (γ : ℝ≥0∞) ↔
      ∀ (N : ℕ) (u : ℕ → Fin m → ℝ),
        ∑ k ∈ Finset.range N, (outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k) ≤
          (γ : ℝ) ^ 2 * ∑ k ∈ Finset.range N, (u k ⬝ᵥ u k) := by
  constructor
  · intro hsup N u
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · obtain ⟨τ, rfl⟩ := Nat.exists_eq_add_of_le hN
      rw [Nat.add_comm 1 τ]
      have hmax : maxGain (truncL2Op sys (τ + 1)) ≤ (γ : ℝ≥0∞) :=
        (le_iSup (fun t ↦ maxGain (truncL2Op sys (t + 1))) τ).trans hsup
      obtain ⟨uℂ, hu_norm, hy_norm⟩ := exists_truncL2Op_of_real sys τ u
      have hle_norm : ‖truncL2Op sys (τ + 1) uℂ‖ ≤ (γ : ℝ) * ‖(uℂ : L2Seqℂ m)‖ := by
        by_cases hu0 : (uℂ : L2Seqℂ m) = 0
        · have hu' : uℂ = 0 := Subtype.ext hu0
          rw [hu', (truncL2Op sys (τ + 1)).map_zero, norm_zero]
          exact mul_nonneg γ.coe_nonneg (norm_nonneg _)
        · have hle_of : ENNReal.ofReal (‖truncL2Op sys (τ + 1) uℂ‖ / ‖(uℂ : L2Seqℂ m)‖) ≤
              ENNReal.ofReal (γ : ℝ) := by
            rw [ENNReal.ofReal_coe_nnreal]
            exact (le_maxGain hu0).trans hmax
          exact (div_le_iff₀ (norm_pos_iff.mpr hu0)).mp
            ((ENNReal.ofReal_le_ofReal_iff γ.coe_nonneg).mp hle_of)
      have hsq : ‖truncL2Op sys (τ + 1) uℂ‖ ^ 2 ≤ ((γ : ℝ) * ‖(uℂ : L2Seqℂ m)‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg γ.coe_nonneg (norm_nonneg _))).mpr hle_norm
      rw [mul_pow, hy_norm, hu_norm] at hsq
      exact hsq
  · intro hreal
    refine iSup_le fun τ ↦ maxGain_le_iff.mpr fun u hu ↦ ?_
    have hpos : 0 < ‖(u : L2Seqℂ m)‖ := norm_pos_iff.mpr hu
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff γ.coe_nonneg, div_le_iff₀ hpos,
      ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg γ.coe_nonneg (norm_nonneg _)), mul_pow]
    obtain ⟨hy_eq, hu_eq⟩ := truncL2Op_norm_sq_re_im sys τ u
    rw [hy_eq, hu_eq, mul_add]
    exact add_le_add (hreal (τ + 1) _) (hreal (τ + 1) _)

/-- Real–complex reduction for `ζ ≤ ⨅ τ, minGain (truncL2Op sys (τ + 1))`. -/
theorem le_minGain_truncL2Op_iInf_iff (sys : StateSpaceSystem n m) (ζ : ℝ≥0) :
    (ζ : ℝ≥0∞) ≤ (⨅ τ : ℕ, minGain (truncL2Op sys (τ + 1))) ↔
      ∀ (N : ℕ) (u : ℕ → Fin m → ℝ),
        (ζ : ℝ) ^ 2 * ∑ k ∈ Finset.range N, (u k ⬝ᵥ u k) ≤
          ∑ k ∈ Finset.range N, (outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k) := by
  constructor
  · intro hinf N u
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · obtain ⟨τ, rfl⟩ := Nat.exists_eq_add_of_le hN
      rw [Nat.add_comm 1 τ]
      have hmin : (ζ : ℝ≥0∞) ≤ minGain (truncL2Op sys (τ + 1)) :=
        hinf.trans (iInf_le (fun t ↦ minGain (truncL2Op sys (t + 1))) τ)
      obtain ⟨uℂ, hu_norm, hy_norm⟩ := exists_truncL2Op_of_real sys τ u
      have hle_norm : (ζ : ℝ) * ‖(uℂ : L2Seqℂ m)‖ ≤ ‖truncL2Op sys (τ + 1) uℂ‖ := by
        by_cases hu0 : (uℂ : L2Seqℂ m) = 0
        · simp [hu0]
        · have hle_of : ENNReal.ofReal (ζ : ℝ) ≤
              ENNReal.ofReal (‖truncL2Op sys (τ + 1) uℂ‖ / ‖(uℂ : L2Seqℂ m)‖) := by
            rw [ENNReal.ofReal_coe_nnreal]
            exact hmin.trans (minGain_le hu0)
          exact (le_div_iff₀ (norm_pos_iff.mpr hu0)).mp
            ((ENNReal.ofReal_le_ofReal_iff (div_nonneg (norm_nonneg _) (norm_nonneg _))).mp hle_of)
      have hsq : ((ζ : ℝ) * ‖(uℂ : L2Seqℂ m)‖) ^ 2 ≤ ‖truncL2Op sys (τ + 1) uℂ‖ ^ 2 :=
        (sq_le_sq₀ (mul_nonneg ζ.coe_nonneg (norm_nonneg _)) (norm_nonneg _)).mpr hle_norm
      rw [mul_pow, hy_norm, hu_norm] at hsq
      exact hsq
  · intro hreal
    refine le_iInf fun τ ↦ le_minGain_iff.mpr fun u hu ↦ ?_
    have hpos : 0 < ‖(u : L2Seqℂ m)‖ := norm_pos_iff.mpr hu
    rw [← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff (div_nonneg (norm_nonneg _) (norm_nonneg _)),
      le_div_iff₀ hpos, ← sq_le_sq₀ (mul_nonneg ζ.coe_nonneg (norm_nonneg _)) (norm_nonneg _),
      mul_pow]
    obtain ⟨hy_eq, hu_eq⟩ := truncL2Op_norm_sq_re_im sys τ u
    rw [hy_eq, hu_eq, mul_add]
    exact add_le_add (hreal (τ + 1) _) (hreal (τ + 1) _)

/-- Real–complex reduction for `maxGain (l2Op sys) ≤ γ`. -/
theorem maxGain_l2Op_le_iff (sys : StateSpaceSystem n m) (γ : ℝ≥0) :
    maxGain (l2Op sys) ≤ (γ : ℝ≥0∞) ↔
      ∀ u : ℕ → Fin m → ℝ,
        Summable (fun k ↦ u k ⬝ᵥ u k) →
        Summable (fun k ↦ outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k) →
        ∑' k, (outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k) ≤ (γ : ℝ) ^ 2 * ∑' k, (u k ⬝ᵥ u k) := by
  constructor
  · intro hmax u hu hy
    obtain ⟨uℂ, hu_norm, hy_norm⟩ := exists_l2Op_of_real sys u hu hy
    have hle_norm : ‖l2Op sys uℂ‖ ≤ (γ : ℝ) * ‖(uℂ : L2Seqℂ m)‖ := by
      by_cases hu0 : (uℂ : L2Seqℂ m) = 0
      · have hu' : uℂ = 0 := Subtype.ext hu0
        rw [hu', (l2Op sys).map_zero, norm_zero]
        exact mul_nonneg γ.coe_nonneg (norm_nonneg _)
      · have hle_of : ENNReal.ofReal (‖l2Op sys uℂ‖ / ‖(uℂ : L2Seqℂ m)‖) ≤
            ENNReal.ofReal (γ : ℝ) := by
          rw [ENNReal.ofReal_coe_nnreal]
          exact (le_maxGain hu0).trans hmax
        exact (div_le_iff₀ (norm_pos_iff.mpr hu0)).mp
          ((ENNReal.ofReal_le_ofReal_iff γ.coe_nonneg).mp hle_of)
    have hsq : ‖l2Op sys uℂ‖ ^ 2 ≤ ((γ : ℝ) * ‖(uℂ : L2Seqℂ m)‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg γ.coe_nonneg (norm_nonneg _))).mpr hle_norm
    rw [mul_pow, hy_norm, hu_norm] at hsq
    exact hsq
  · intro hreal
    rw [maxGain_le_iff]
    intro u hu
    have hpos : 0 < ‖(u : L2Seqℂ m)‖ := norm_pos_iff.mpr hu
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff γ.coe_nonneg, div_le_iff₀ hpos,
      ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg γ.coe_nonneg (norm_nonneg _)), mul_pow]
    obtain ⟨huRe, huIm, hyRe, hyIm, hy_eq, hu_eq⟩ := l2Op_norm_sq_re_im sys u
    rw [hy_eq, hu_eq, mul_add]
    exact add_le_add (hreal _ huRe hyRe) (hreal _ huIm hyIm)

/-- Real–complex reduction for `ζ ≤ minGain (l2Op sys)`. -/
theorem le_minGain_l2Op_iff (sys : StateSpaceSystem n m) (ζ : ℝ≥0) :
    (ζ : ℝ≥0∞) ≤ minGain (l2Op sys) ↔
      ∀ u : ℕ → Fin m → ℝ,
        Summable (fun k ↦ u k ⬝ᵥ u k) →
        Summable (fun k ↦ outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k) →
        (ζ : ℝ) ^ 2 * ∑' k, (u k ⬝ᵥ u k) ≤ ∑' k, (outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k) := by
  constructor
  · intro hmin u hu hy
    obtain ⟨uℂ, hu_norm, hy_norm⟩ := exists_l2Op_of_real sys u hu hy
    have hle_norm : (ζ : ℝ) * ‖(uℂ : L2Seqℂ m)‖ ≤ ‖l2Op sys uℂ‖ := by
      by_cases hu0 : (uℂ : L2Seqℂ m) = 0
      · simp [hu0]
      · have hle_of : ENNReal.ofReal (ζ : ℝ) ≤
            ENNReal.ofReal (‖l2Op sys uℂ‖ / ‖(uℂ : L2Seqℂ m)‖) := by
          rw [ENNReal.ofReal_coe_nnreal]
          exact hmin.trans (minGain_le hu0)
        exact (le_div_iff₀ (norm_pos_iff.mpr hu0)).mp
          ((ENNReal.ofReal_le_ofReal_iff (div_nonneg (norm_nonneg _) (norm_nonneg _))).mp hle_of)
    have hsq : ((ζ : ℝ) * ‖(uℂ : L2Seqℂ m)‖) ^ 2 ≤ ‖l2Op sys uℂ‖ ^ 2 :=
      (sq_le_sq₀ (mul_nonneg ζ.coe_nonneg (norm_nonneg _)) (norm_nonneg _)).mpr hle_norm
    rw [mul_pow, hy_norm, hu_norm] at hsq
    exact hsq
  · intro hreal
    rw [le_minGain_iff]
    intro u hu
    have hpos : 0 < ‖(u : L2Seqℂ m)‖ := norm_pos_iff.mpr hu
    rw [← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff (div_nonneg (norm_nonneg _) (norm_nonneg _)),
      le_div_iff₀ hpos, ← sq_le_sq₀ (mul_nonneg ζ.coe_nonneg (norm_nonneg _)) (norm_nonneg _),
      mul_pow]
    obtain ⟨huRe, huIm, hyRe, hyIm, hy_eq, hu_eq⟩ := l2Op_norm_sq_re_im sys u
    rw [hy_eq, hu_eq, mul_add]
    exact add_le_add (hreal _ huRe hyRe) (hreal _ huIm hyIm)

end GainReductions

end Papers.arxiv_2603_05239
