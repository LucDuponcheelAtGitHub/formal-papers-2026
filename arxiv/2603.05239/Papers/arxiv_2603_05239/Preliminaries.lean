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

public import PaperLib.Optimization.ScaledRelativeGraph.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Preliminaries on Sequence Hilbert Spaces, Linear SRGs, and the Circle Theorem

Foundational definitions and theorems for the Scaled Relative Graph (SRG) analysis of linear
operators on complex Hilbert spaces in `arXiv:2603.05239v2`:

- Sequential set limits `setLimit` in the extended complex plane `OnePoint ℂ`, including
  monotonicity, closedness, and monotone-union characterization.
- Square-summable complex vector sequences `L2Seqℂ m` and finite-horizon truncated subspaces
  `TruncatedL2Seqℂ m τ` with completeness and isometric inclusion maps `truncIncl` and
  `truncInclMono`.
- Maximum and minimum operator gains `maxGain` and `minGain` for partially defined complex
  linear operators `H →ₗ.[ℂ] H`, including unboundedness and inversion identities.
- Operator phase angles `opAngle` and Scaled Relative Graphs `linearSRG` for complex linear
  operators, together with real-centered extended complex annuli `srgAnnulus`.
- Full Circle Theorem in Lean with standard axioms: containment
  `closure_linearSRG_subset_iInter_annuli`, exact equality `closure_linearSRG_eq_iInter_annuli`
  (for domain dimension at least `2` or infinite-dimensional domains, as well as 1D complex
  operators), and the sequential limit Circle Theorem `setLimit_linearSRG_eq_iInter_annuli`.

## Main declarations

- `setLimit`, `setLimit_def`, `mem_setLimit_iff`, `setLimit_mono`, `isClosed_setLimit`,
  `mem_setLimit_of_const`
- `L2Seqℂ`, `L2Seqℂ_def`, `summable_l2Seqℂ_inner`, `l2Seqℂ_inner_eq_tsum`,
  `l2Seqℂ_norm_sq_eq_tsum`
- `TruncatedL2Seqℂ`, `truncatedL2Seqℂ_def`, `mem_truncatedL2Seqℂ_iff`,
  `isClosed_truncatedL2Seqℂ`, `instCompleteSpaceTruncatedL2Seqℂ`, `truncIncl`,
  `norm_truncIncl_apply`, `truncInclMono`, `norm_truncInclMono_apply`
- `maxGain`, `maxGain_def`, `le_maxGain`, `maxGain_le_iff`, `maxGain_eq_top_iff`,
  `minGain`, `minGain_def`, `minGain_le`, `le_minGain_iff`,
  `minGain_eq_maxGain_inv_of_bijective`
- `opAngle`, `opAngle_def`, `cos_opAngle_mul_norm`, `opAngle_zero_right`,
  `linearSRG`, `linearSRG_def`, `coe_mem_linearSRG_iff`, `coe_mem_linearSRG_iff_unit`
- `srgAnnulus`, `srgAnnulus_def`, `coe_mem_srgAnnulus_iff`, `infty_mem_srgAnnulus_iff`,
  `isClosed_srgAnnulus`, `srgAnnulus_mono`
- `closure_linearSRG_subset_iInter_annuli`, `closure_linearSRG_eq_iInter_annuli_of_ne_bot`,
  `closure_linearSRG_eq_iInter_annuli`, `closure_linearSRG_eq_iInter_annuli_of_finrank_eq_one`,
  `linearSRG_eq_iInter_annuli_of_finrank_eq_one`, `linearSRG_smul_id_of_finrank_eq_one`,
  `closure_linearSRG_smul_id_eq_iInter_annuli`, `setLimit_linearSRG_eq_iInter_annuli`,
  `setLimit_linearSRG_eq_iInter_annuli_of_isometry`

## Source correspondence

Anchored to `sections/preliminaries.tex` and
`sections/results.tex`:

- `sections/preliminaries.tex`: `setLimit`, `L2Seqℂ`, `TruncatedL2Seqℂ`, `maxGain`, `minGain`,
  `opAngle`, `linearSRG`.
- `sections/results.tex`: `srgAnnulus`, `closure_linearSRG_subset_iInter_annuli`,
  `closure_linearSRG_eq_iInter_annuli`, `setLimit_linearSRG_eq_iInter_annuli`.

## Formalization Notes

None.
-/

public section

open Bornology ComplexConjugate Filter Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2603_05239

/-! ### Sequential Set Limits in the Extended Complex Plane -/

section SetLimit

/-- Sequential limit `lim_{k → ∞} S k` of a sequence of subsets `S : ℕ → Set (OnePoint ℂ)`,
consisting of all limits of sequences `(f k)` with `f k ∈ S k` for every `k`. -/
def setLimit (S : ℕ → Set (OnePoint ℂ)) : Set (OnePoint ℂ) :=
  {z | ∃ f : ℕ → OnePoint ℂ, (∀ k, f k ∈ S k) ∧ Tendsto f atTop (𝓝 z)}

theorem setLimit_def (S : ℕ → Set (OnePoint ℂ)) :
    setLimit S =
      {z | ∃ f : ℕ → OnePoint ℂ, (∀ k, f k ∈ S k) ∧ Tendsto f atTop (𝓝 z)} := by rw [setLimit]

@[simp, grind =]
theorem mem_setLimit_iff {S : ℕ → Set (OnePoint ℂ)} {z : OnePoint ℂ} :
    z ∈ setLimit S ↔
      ∃ f : ℕ → OnePoint ℂ, (∀ k, f k ∈ S k) ∧ Tendsto f atTop (𝓝 z) := by
  rw [setLimit]; rfl

/-- Monotonicity of `setLimit` under pointwise inclusion of set sequences. -/
theorem setLimit_mono {S T : ℕ → Set (OnePoint ℂ)} (h : ∀ k, S k ⊆ T k) :
    setLimit S ⊆ setLimit T := by
  rintro z ⟨f, hf, hlim⟩
  exact ⟨f, fun k ↦ h k (hf k), hlim⟩

/-- A point belonging to every term of a set sequence belongs to its `setLimit`. -/
theorem mem_setLimit_of_const {S : ℕ → Set (OnePoint ℂ)} {z : OnePoint ℂ}
    (hz : ∀ k, z ∈ S k) : z ∈ setLimit S :=
  ⟨fun _ ↦ z, hz, tendsto_const_nhds⟩

private lemma isCountablyGenerated_nhds_onePoint (z : OnePoint ℂ) :
    (𝓝 z).IsCountablyGenerated := by
  induction z using OnePoint.rec with
  | infty =>
    rw [OnePoint.nhds_infty_eq, coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    have hbasis : (cobounded ℂ).HasCountableBasis (fun _ : ℕ ↦ True)
        (fun n : ℕ ↦ (closedBall (0 : ℂ) n)ᶜ) := by
      refine ⟨(hasBasis_cobounded_compl_closedBall (0 : ℂ)).to_hasBasis
        (fun r _ ↦ ?_) (fun n _ ↦ ⟨n, trivial, Subset.rfl⟩), countable_univ⟩
      obtain ⟨n, hn⟩ := exists_nat_ge r
      exact ⟨n, trivial, compl_subset_compl.mpr (closedBall_subset_closedBall hn)⟩
    have _ := hbasis.isCountablyGenerated
    infer_instance
  | coe w =>
    rw [OnePoint.nhds_coe_eq]
    infer_instance

/-- The sequential limit `setLimit S` is always closed in `OnePoint ℂ`. -/
theorem isClosed_setLimit (S : ℕ → Set (OnePoint ℂ)) : IsClosed (setLimit S) := by
  let _ : FirstCountableTopology (OnePoint ℂ) := ⟨isCountablyGenerated_nhds_onePoint⟩
  rw [← closure_subset_iff_isClosed]
  intro z hz
  obtain ⟨w, hw_mem, hw_lim⟩ := mem_closure_iff_seq_limit.mp hz
  obtain ⟨U, hU_basis, hU_anti⟩ := Filter.exists_antitone_basis (𝓝 z)
  choose f hf_mem hf_lim using hw_mem
  have hstep : ∀ n b : ℕ, ∃ p : ℕ × ℕ, b ≤ p.2 ∧ ∀ k ≥ p.2, f p.1 k ∈ U n := by
    intro n b
    have hint : interior (U n) ∈ 𝓝 z :=
      interior_mem_nhds.mpr (hU_basis.mem_iff.mpr ⟨n, trivial, Subset.rfl⟩)
    obtain ⟨m, hm⟩ := (hw_lim.eventually hint).exists
    obtain ⟨K, hK⟩ := eventually_atTop.mp ((hf_lim m).eventually (isOpen_interior.mem_nhds hm))
    exact ⟨(m, max b K), le_max_left b K, fun k hk ↦
      interior_subset (hK k ((le_max_right b K).trans hk))⟩
  let seq : ℕ → ℕ × ℕ := Nat.rec (Classical.choose (hstep 0 0))
    (fun n prev ↦ Classical.choose (hstep (n + 1) (prev.2 + 1)))
  have hm_spec : ∀ n k, (seq n).2 ≤ k → f (seq n).1 k ∈ U n := by
    intro n
    induction n with
    | zero => exact (Classical.choose_spec (hstep 0 0)).2
    | succ n _ => exact (Classical.choose_spec (hstep (n + 1) ((seq n).2 + 1))).2
  have hK_strict : StrictMono (fun n ↦ (seq n).2) := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hstep (n + 1) ((seq n).2 + 1))).1
  have hex_lt : ∀ k : ℕ, ∃ n : ℕ, k < (seq (n + 1)).2 :=
    fun k ↦ ⟨k, lt_of_le_of_lt (hK_strict.id_le k) (hK_strict (Nat.lt_succ_self k))⟩
  classical
  let g : ℕ → OnePoint ℂ := fun k ↦
    if k < (seq 0).2 then f (seq 0).1 k else f (seq (Nat.find (hex_lt k))).1 k
  refine ⟨g, fun k ↦ ?_, hU_basis.tendsto_right_iff.mpr fun N _ ↦ ?_⟩
  · dsimp only [g]; split_ifs <;> exact hf_mem _ k
  · refine eventually_atTop.mpr ⟨(seq N).2, fun k hk ↦ ?_⟩
    have hnot : ¬ k < (seq 0).2 := not_lt.mpr ((hK_strict.monotone (Nat.zero_le N)).trans hk)
    dsimp only [g]
    rw [ite_eq_right (fun h ↦ absurd h hnot)]
    set n := Nat.find (hex_lt k)
    have hnk : (seq n).2 ≤ k := by
      cases hn : n with
      | zero => exact not_lt.mp hnot
      | succ n' =>
        exact not_lt.mp (Nat.find_min (hex_lt k) (Nat.lt_of_lt_of_eq (Nat.lt_succ_self n') hn.symm))
    exact hU_anti
      (Nat.lt_succ_iff.mp (hK_strict.lt_iff_lt.mp (hk.trans_lt (Nat.find_spec (hex_lt k)))))
      (hm_spec n k hnk)

/-- For a monotone increasing sequence of subsets in `OnePoint ℂ` with nonempty initial term,
`setLimit S` coincides with the closure of `⋃ k, S k`. -/
theorem setLimit_eq_closure_iUnion_of_monotone {S : ℕ → Set (OnePoint ℂ)}
    (hMono : ∀ k, S k ⊆ S (k + 1)) (hne : (S 0).Nonempty) :
    setLimit S = closure (⋃ k, S k) := by
  refine Subset.antisymm ?_ (closure_minimal (iUnion_subset fun k₀ z hz ↦ ?_)
    (isClosed_setLimit S))
  · rintro z ⟨f, hf, hlim⟩
    exact mem_closure_of_tendsto hlim (Eventually.of_forall fun k ↦ mem_iUnion.mpr ⟨k, hf k⟩)
  · obtain ⟨z₀, hz₀⟩ := hne
    have hS : Monotone S := monotone_nat_of_le_succ hMono
    classical
    refine ⟨fun k ↦ if k < k₀ then z₀ else z, fun k ↦ ?_,
      tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦
        ite_eq_right (fun h ↦ absurd h (not_lt.mpr hk))⟩
    dsimp only
    split_ifs with hk
    · exact hS (Nat.zero_le k) hz₀
    · exact hS (not_lt.mp hk) hz

end SetLimit

/-! ### Square-Summable Complex Sequences and Truncated Subspaces -/

section SequenceSpaces

/-- The complex Hilbert space `ℓ₂^m` of square-summable sequences `ℕ → EuclideanSpace ℂ (Fin m)`. -/
abbrev L2Seqℂ (m : ℕ) : Type := lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin m)) 2

theorem L2Seqℂ_def (m : ℕ) :
    L2Seqℂ m = lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin m)) 2 := rfl

/-- Pointwise inner products of elements in `L2Seqℂ m` are summable. -/
theorem summable_l2Seqℂ_inner {m : ℕ} (f g : L2Seqℂ m) :
    Summable fun k : ℕ ↦ ⟪f k, g k⟫_ℂ :=
  lp.summable_inner f g

/-- The inner product on `L2Seqℂ m` is the infinite sum of pointwise inner products. -/
theorem l2Seqℂ_inner_eq_tsum {m : ℕ} (f g : L2Seqℂ m) :
    ⟪f, g⟫_ℂ = ∑' k : ℕ, ⟪f k, g k⟫_ℂ :=
  lp.inner_eq_tsum f g

/-- The squared norm on `L2Seqℂ m` is the infinite sum of pointwise squared norms. -/
theorem l2Seqℂ_norm_sq_eq_tsum {m : ℕ} (f : L2Seqℂ m) :
    ‖f‖ ^ 2 = ∑' k : ℕ, ‖f k‖ ^ 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  calc ‖f‖ ^ 2 = ‖f‖ ^ (2 : ℝ≥0∞).toReal := by norm_num
    _ = ∑' k : ℕ, ‖f k‖ ^ (2 : ℝ≥0∞).toReal := lp.norm_rpow_eq_tsum h2 f
    _ = ∑' k : ℕ, ‖f k‖ ^ 2 := by norm_num

/-- The finite-horizon truncated subspace `ℓ_{2,τ}^m` of sequences vanishing from index `τ`. -/
@[expose] def TruncatedL2Seqℂ (m τ : ℕ) : Submodule ℂ (L2Seqℂ m) where
  carrier := {f : L2Seqℂ m | ∀ k, τ ≤ k → f k = 0}
  zero_mem' _ _ := rfl
  add_mem' hf hg k hk := by simp [hf k hk, hg k hk]
  smul_mem' c _ hf k hk := by simp [hf k hk]

theorem truncatedL2Seqℂ_def (m τ : ℕ) :
    (TruncatedL2Seqℂ m τ : Set (L2Seqℂ m)) = {f | ∀ k, τ ≤ k → f k = 0} := rfl

@[simp, grind =]
theorem mem_truncatedL2Seqℂ_iff {m τ : ℕ} {f : L2Seqℂ m} :
    f ∈ TruncatedL2Seqℂ m τ ↔ ∀ k, τ ≤ k → f k = 0 := Iff.rfl

/-- `TruncatedL2Seqℂ m τ` is a closed subspace of `L2Seqℂ m`. -/
theorem isClosed_truncatedL2Seqℂ (m τ : ℕ) :
    IsClosed (TruncatedL2Seqℂ m τ : Set (L2Seqℂ m)) := by
  have heval : ∀ k : ℕ, Continuous (fun f : L2Seqℂ m ↦ f k) := fun k ↦
    Metric.continuous_iff.mpr fun f ε hε ↦ ⟨ε, hε, fun g hg ↦ by
      rw [dist_eq_norm] at hg ⊢
      exact (lp.norm_apply_le_norm (p := 2) (by norm_num) (g - f) k).trans_lt hg⟩
  have hset : (TruncatedL2Seqℂ m τ : Set (L2Seqℂ m)) =
      ⋂ (k : ℕ) (_ : τ ≤ k), (fun f : L2Seqℂ m ↦ f k) ⁻¹' {0} := by
    ext f; simp
  rw [hset]
  exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (heval k)

/-- `TruncatedL2Seqℂ m τ` is a complete metric space (hence a complex Hilbert space). -/
@[expose] instance instCompleteSpaceTruncatedL2Seqℂ (m τ : ℕ) :
    CompleteSpace (TruncatedL2Seqℂ m τ) :=
  (isClosed_truncatedL2Seqℂ m τ).completeSpace_coe

/-- Continuous linear inclusion of `TruncatedL2Seqℂ m τ` into `L2Seqℂ m`. -/
noncomputable def truncIncl (m τ : ℕ) : TruncatedL2Seqℂ m τ →L[ℂ] L2Seqℂ m :=
  (TruncatedL2Seqℂ m τ).subtypeL

theorem truncIncl_def (m τ : ℕ) :
    truncIncl m τ = (TruncatedL2Seqℂ m τ).subtypeL := by rw [truncIncl]

@[simp, grind =]
theorem truncIncl_apply (m τ : ℕ) (f : TruncatedL2Seqℂ m τ) :
    truncIncl m τ f = (f : L2Seqℂ m) := by rw [truncIncl_def]; rfl

theorem norm_truncIncl_apply (m τ : ℕ) (f : TruncatedL2Seqℂ m τ) :
    ‖truncIncl m τ f‖ = ‖f‖ := by rw [truncIncl_def]; rfl

/-- Monotonicity of `TruncatedL2Seqℂ m τ` with respect to the horizon `τ`. -/
theorem truncatedL2Seqℂ_mono (m : ℕ) {τ₁ τ₂ : ℕ} (h : τ₁ ≤ τ₂) :
    TruncatedL2Seqℂ m τ₁ ≤ TruncatedL2Seqℂ m τ₂ :=
  fun _ hf k hk ↦ hf k (h.trans hk)

/-- Isometric continuous linear inclusion `TruncatedL2Seqℂ m τ₁ →L[ℂ] TruncatedL2Seqℂ m τ₂`
for `τ₁ ≤ τ₂`. -/
noncomputable def truncInclMono (m : ℕ) {τ₁ τ₂ : ℕ} (h : τ₁ ≤ τ₂) :
    TruncatedL2Seqℂ m τ₁ →L[ℂ] TruncatedL2Seqℂ m τ₂ :=
  (Submodule.inclusion (truncatedL2Seqℂ_mono m h)).mkContinuous 1 fun f ↦ by
    rw [one_mul]; exact le_rfl

@[simp, grind =]
theorem coe_truncInclMono_apply (m : ℕ) {τ₁ τ₂ : ℕ} (h : τ₁ ≤ τ₂)
    (f : TruncatedL2Seqℂ m τ₁) :
    ((truncInclMono m h f : TruncatedL2Seqℂ m τ₂) : L2Seqℂ m) = (f : L2Seqℂ m) := by
  rw [truncInclMono]; rfl

theorem norm_truncInclMono_apply (m : ℕ) {τ₁ τ₂ : ℕ} (h : τ₁ ≤ τ₂)
    (f : TruncatedL2Seqℂ m τ₁) :
    ‖truncInclMono m h f‖ = ‖f‖ := by rw [truncInclMono]; rfl

end SequenceSpaces

/-! ### Maximum and Minimum Operator Gains -/

section Gains

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Maximum gain `sup_{u ∈ D_L \ {0}} ‖L u‖ / ‖u‖` in `ℝ≥0∞`. -/
noncomputable def maxGain (L : H →ₗ.[ℂ] H) : ℝ≥0∞ :=
  ⨆ (u : L.domain) (_ : (u : H) ≠ 0), ENNReal.ofReal (‖L u‖ / ‖(u : H)‖)

theorem maxGain_def (L : H →ₗ.[ℂ] H) :
    maxGain L =
      ⨆ (u : L.domain) (_ : (u : H) ≠ 0), ENNReal.ofReal (‖L u‖ / ‖(u : H)‖) := by rw [maxGain]

/-- Minimum gain `inf_{u ∈ D_L \ {0}} ‖L u‖ / ‖u‖` in `ℝ≥0∞`. -/
noncomputable def minGain (L : H →ₗ.[ℂ] H) : ℝ≥0∞ :=
  ⨅ (u : L.domain) (_ : (u : H) ≠ 0), ENNReal.ofReal (‖L u‖ / ‖(u : H)‖)

theorem minGain_def (L : H →ₗ.[ℂ] H) :
    minGain L =
      ⨅ (u : L.domain) (_ : (u : H) ≠ 0), ENNReal.ofReal (‖L u‖ / ‖(u : H)‖) := by rw [minGain]

/-- Upper bound on a single nonzero ratio by `maxGain L`. -/
theorem le_maxGain {L : H →ₗ.[ℂ] H} {u : L.domain} (hu : (u : H) ≠ 0) :
    ENNReal.ofReal (‖L u‖ / ‖(u : H)‖) ≤ maxGain L :=
  le_trans (le_iSup (fun _ : (u : H) ≠ 0 ↦ ENNReal.ofReal (‖L u‖ / ‖(u : H)‖)) hu)
    (le_iSup (fun v : L.domain ↦ ⨆ (_ : (v : H) ≠ 0), ENNReal.ofReal (‖L v‖ / ‖(v : H)‖)) u)

/-- Characterization of `maxGain L ≤ r`. -/
theorem maxGain_le_iff {L : H →ₗ.[ℂ] H} {r : ℝ≥0∞} :
    maxGain L ≤ r ↔
      ∀ u : L.domain, (u : H) ≠ 0 → ENNReal.ofReal (‖L u‖ / ‖(u : H)‖) ≤ r := by
  simp only [maxGain, iSup_le_iff]

/-- Lower bound on a single nonzero ratio by `minGain L`. -/
theorem minGain_le {L : H →ₗ.[ℂ] H} {u : L.domain} (hu : (u : H) ≠ 0) :
    minGain L ≤ ENNReal.ofReal (‖L u‖ / ‖(u : H)‖) :=
  (iInf_le _ u).trans
    (iInf_le (fun _ : (u : H) ≠ 0 ↦ ENNReal.ofReal (‖L u‖ / ‖(u : H)‖)) hu)

/-- Characterization of `r ≤ minGain L`. -/
theorem le_minGain_iff {L : H →ₗ.[ℂ] H} {r : ℝ≥0∞} :
    r ≤ minGain L ↔
      ∀ u : L.domain, (u : H) ≠ 0 → r ≤ ENNReal.ofReal (‖L u‖ / ‖(u : H)‖) := by
  simp only [minGain, le_iInf_iff]

/-- `maxGain L = ⊤` iff `‖L u‖ / ‖u‖` is unbounded above on nonzero vectors in `L.domain`. -/
theorem maxGain_eq_top_iff {L : H →ₗ.[ℂ] H} :
    maxGain L = ⊤ ↔ ∀ C : ℝ, ∃ u : L.domain, (u : H) ≠ 0 ∧ C < ‖L u‖ / ‖(u : H)‖ := by
  refine ⟨fun h C ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hle
    have hbound : maxGain L ≤ ENNReal.ofReal C :=
      maxGain_le_iff.mpr fun u hu ↦ ENNReal.ofReal_le_ofReal (hle u hu)
    exact (h ▸ hbound).not_gt ENNReal.ofReal_lt_top
  · by_contra hne
    obtain ⟨r, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_top_iff_ne_top.mpr hne)
    obtain ⟨u, hu, hlt⟩ := h (r : ℝ)
    have hle : (r : ℝ≥0∞) ≤ maxGain L :=
      le_trans (by simp) (le_trans (ENNReal.ofReal_le_ofReal hlt.le) (le_maxGain hu))
    exact hr.1.not_ge hle

/-- For a bijective partial linear operator `L`, `minGain L = (maxGain L.inverse)⁻¹`. -/
theorem minGain_eq_maxGain_inv_of_bijective {L : H →ₗ.[ℂ] H}
    (hL : Function.Bijective L) :
    minGain L = (maxGain L.inverse)⁻¹ := by
  have hker : L.ker = ⊥ := (LinearPMap.ker_eq_bot (f := L)).mpr hL.injective
  have hinv_ratio : ∀ (u : L.domain) (y : L.inverse.domain),
      (u : H) ≠ 0 → (y : H) ≠ 0 → L u = y →
      ENNReal.ofReal (‖L.inverse y‖ / ‖(y : H)‖) =
        (ENNReal.ofReal (‖L u‖ / ‖(u : H)‖))⁻¹ := by
    intro u y hu hy hu_app
    have hinv_u : L.inverse y = u := LinearPMap.inverse_apply_eq hker hu_app
    have hratio_pos : 0 < ‖L u‖ / ‖(u : H)‖ := by
      rw [hu_app]; exact div_pos (norm_pos_iff.mpr hy) (norm_pos_iff.mpr hu)
    rw [hinv_u, ← hu_app, ← ENNReal.ofReal_inv_of_pos hratio_pos, inv_div]
  refine le_antisymm ?_ ?_
  · rw [ENNReal.le_inv_iff_le_inv, maxGain_le_iff]
    intro y hy
    have hy_mem : (y : H) ∈ LinearMap.range (L.toFun : L.domain →ₗ[ℂ] H) :=
      LinearPMap.inverse_domain (f := L) ▸ y.2
    obtain ⟨u, hu_eq⟩ := hy_mem
    have hu : (u : H) ≠ 0 := fun hu0 ↦ by
      have hu_zero : u = 0 := Subtype.ext hu0
      have hy0 : (y : H) = 0 := by rw [← hu_eq, hu_zero]; exact L.map_zero
      exact hy hy0
    rw [hinv_ratio u y hu hy hu_eq]
    exact ENNReal.inv_le_inv.mpr (minGain_le hu)
  · rw [le_minGain_iff]
    intro u hu
    let y : L.inverse.domain :=
      ⟨L u, (LinearPMap.inverse_domain (f := L)).symm ▸
        LinearMap.mem_range_self (L.toFun : L.domain →ₗ[ℂ] H) u⟩
    have hy : (y : H) ≠ 0 := fun hy0 ↦
      hu (congrArg Subtype.val (hL.injective (show L u = L 0 by simpa [y] using hy0)))
    have h_eq : ENNReal.ofReal (‖L u‖ / ‖(u : H)‖) =
        (ENNReal.ofReal (‖L.inverse y‖ / ‖(y : H)‖))⁻¹ := by
      rw [hinv_ratio u y hu hy rfl, inv_inv]
    rw [h_eq]
    exact ENNReal.inv_le_inv.mpr (le_maxGain hy)

end Gains

/-! ### Operator Phase Angle, Linear SRGs, and Annuli -/

section LinearSRG

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Phase angle `∠(u, y) ∈ [0, π]` between two vectors in a complex inner product space, defined
via `MonotoneOperator.zeroedAngle` on the induced real inner product space `Re ⟪·, ·⟫`. -/
noncomputable def opAngle (u y : H) : ℝ :=
  @MonotoneOperator.zeroedAngle H _ (InnerProductSpace.rclikeToReal ℂ H) u y

theorem opAngle_def (u y : H) :
    opAngle u y =
      @MonotoneOperator.zeroedAngle H _ (InnerProductSpace.rclikeToReal ℂ H) u y := by
  rw [opAngle]

@[simp, grind =]
theorem opAngle_zero_right (u : H) : opAngle u 0 = 0 :=
  @MonotoneOperator.zeroedAngle_zero_right H _ (InnerProductSpace.rclikeToReal ℂ H) u

@[simp, grind =]
theorem opAngle_zero_left (y : H) : opAngle 0 y = 0 :=
  @MonotoneOperator.zeroedAngle_zero_left H _ (InnerProductSpace.rclikeToReal ℂ H) y

theorem opAngle_comm (u y : H) : opAngle u y = opAngle y u :=
  @MonotoneOperator.zeroedAngle_comm H _ (InnerProductSpace.rclikeToReal ℂ H) u y

theorem opAngle_nonneg (u y : H) : 0 ≤ opAngle u y :=
  @MonotoneOperator.zeroedAngle_nonneg H _ (InnerProductSpace.rclikeToReal ℂ H) u y

theorem opAngle_le_pi (u y : H) : opAngle u y ≤ π :=
  @MonotoneOperator.zeroedAngle_le_pi H _ (InnerProductSpace.rclikeToReal ℂ H) u y

/-- Cosine identity `cos(∠(u, y)) * (‖u‖ * ‖y‖) = Re ⟪y, u⟫`. -/
theorem cos_opAngle_mul_norm (u y : H) :
    Real.cos (opAngle u y) * (‖u‖ * ‖y‖) = Complex.re ⟪y, u⟫_ℂ := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  rw [mul_comm, opAngle_def, MonotoneOperator.norm_mul_norm_mul_cos_zeroedAngle,
    real_inner_eq_re_inner ℂ u y, inner_re_symm]
  rfl

private lemma opAngle_smul_pos {r : ℝ} (hr : 0 < r) (u y : H) :
    opAngle ((r : ℂ) • u) ((r : ℂ) • y) = opAngle u y := by
  rcases eq_or_ne u 0 with rfl | hu; · simp
  rcases eq_or_ne y 0 with rfl | hy; · simp
  have hnorm_pos : 0 < ‖(r : ℂ) • u‖ * ‖(r : ℂ) • y‖ :=
    mul_pos (norm_pos_iff.mpr (smul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hu))
      (norm_pos_iff.mpr (smul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hy))
  have hcos : Real.cos (opAngle ((r : ℂ) • u) ((r : ℂ) • y)) = Real.cos (opAngle u y) := by
    have h1 := cos_opAngle_mul_norm ((r : ℂ) • u) ((r : ℂ) • y)
    have hnorm_eq : ‖(r : ℂ) • u‖ * ‖(r : ℂ) • y‖ = r * r * (‖u‖ * ‖y‖) := by
      rw [norm_smul, norm_smul, Complex.norm_of_nonneg hr.le]; ring
    have hinner_eq : Complex.re ⟪(r : ℂ) • y, (r : ℂ) • u⟫_ℂ = r * r * Complex.re ⟪y, u⟫_ℂ := by
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    rw [hnorm_eq, hinner_eq, ← cos_opAngle_mul_norm u y] at h1
    have hrr : r * r * (‖u‖ * ‖y‖) ≠ 0 := hnorm_eq ▸ hnorm_pos.ne'
    exact mul_right_cancel₀ hrr (by linear_combination h1)
  exact Real.injOn_cos ⟨opAngle_nonneg _ _, opAngle_le_pi _ _⟩
    ⟨opAngle_nonneg _ _, opAngle_le_pi _ _⟩ hcos

private lemma opAngle_map_isometry (ι : H →ₗᵢ[ℂ] H) (u y : H) :
    opAngle (ι u) (ι y) = opAngle u y := by
  rcases eq_or_ne u 0 with rfl | hu; · simp
  rcases eq_or_ne y 0 with rfl | hy; · simp
  have hnorm_pos : 0 < ‖ι u‖ * ‖ι y‖ :=
    mul_pos (norm_pos_iff.mpr (by simpa using ι.injective.ne hu))
      (norm_pos_iff.mpr (by simpa using ι.injective.ne hy))
  have hcos : Real.cos (opAngle (ι u) (ι y)) = Real.cos (opAngle u y) := by
    have h1 := cos_opAngle_mul_norm (ι u) (ι y)
    rw [ι.norm_map, ι.norm_map, ι.inner_map_map, ← cos_opAngle_mul_norm u y] at h1
    have huy : ‖u‖ * ‖y‖ ≠ 0 := by simpa only [ι.norm_map] using hnorm_pos.ne'
    exact mul_right_cancel₀ huy (by linear_combination h1)
  exact Real.injOn_cos ⟨opAngle_nonneg _ _, opAngle_le_pi _ _⟩
    ⟨opAngle_nonneg _ _, opAngle_le_pi _ _⟩ hcos

/-- Scaled Relative Graph `SRG(L) ⊆ OnePoint ℂ` of a complex linear operator `L`. -/
noncomputable def linearSRG (L : H →ₗ.[ℂ] H) : Set (OnePoint ℂ) :=
  {z | ∃ (u : L.domain) (sgn : Bool), (u : H) ≠ 0 ∧
    z = (((‖L u‖ / ‖(u : H)‖ : ℝ) : ℂ) *
      Complex.exp ((if sgn then 1 else -1) *
        (opAngle (u : H) (L u) : ℂ) * Complex.I) : OnePoint ℂ)}

theorem linearSRG_def (L : H →ₗ.[ℂ] H) :
    linearSRG L =
      {z | ∃ (u : L.domain) (sgn : Bool), (u : H) ≠ 0 ∧
        z = (((‖L u‖ / ‖(u : H)‖ : ℝ) : ℂ) *
          Complex.exp ((if sgn then 1 else -1) *
            (opAngle (u : H) (L u) : ℂ) * Complex.I) : OnePoint ℂ)} := by
  rw [linearSRG]

@[simp]
theorem infty_notMem_linearSRG (L : H →ₗ.[ℂ] H) : OnePoint.infty ∉ linearSRG L := by
  rintro ⟨_, _, _, h⟩
  exact OnePoint.infty_ne_coe _ h

@[simp, grind =]
theorem coe_mem_linearSRG_iff {L : H →ₗ.[ℂ] H} {w : ℂ} :
    (w : OnePoint ℂ) ∈ linearSRG L ↔
      ∃ (u : L.domain) (sgn : Bool), (u : H) ≠ 0 ∧
        w = ((‖L u‖ / ‖(u : H)‖ : ℝ) : ℂ) *
          Complex.exp ((if sgn then 1 else -1) *
            (opAngle (u : H) (L u) : ℂ) * Complex.I) := by
  simp [linearSRG_def]

/-- Characterization of finite points in `linearSRG L` via unit vectors `‖u‖ = 1`. -/
theorem coe_mem_linearSRG_iff_unit {L : H →ₗ.[ℂ] H} {w : ℂ} :
    (w : OnePoint ℂ) ∈ linearSRG L ↔
      ∃ (u : L.domain) (sgn : Bool), ‖(u : H)‖ = 1 ∧
        w = ((‖L u‖ : ℝ) : ℂ) *
          Complex.exp ((if sgn then 1 else -1) *
            (opAngle (u : H) (L u) : ℂ) * Complex.I) := by
  rw [coe_mem_linearSRG_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, sgn, hu, rfl⟩
    have hpos : 0 < ‖(u : H)‖ := norm_pos_iff.mpr hu
    refine ⟨(‖(u : H)‖⁻¹ : ℂ) • u, sgn, ?_, ?_⟩
    · rw [Submodule.coe_smul, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']
    · have hLu : L ((‖(u : H)‖⁻¹ : ℂ) • u) = (‖(u : H)‖⁻¹ : ℂ) • L u := L.map_smul _ _
      rw [Submodule.coe_smul, hLu, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, ← Complex.ofReal_inv, opAngle_smul_pos (inv_pos.mpr hpos),
        inv_mul_eq_div]
  · rintro ⟨u, sgn, hu, rfl⟩
    exact ⟨u, sgn, fun h ↦ by simp [h] at hu, by simp [hu]⟩

private lemma conj_mem_linearSRG_iff {L : H →ₗ.[ℂ] H} {w : ℂ} :
    ((starRingEnd ℂ w : ℂ) : OnePoint ℂ) ∈ linearSRG L ↔ (w : OnePoint ℂ) ∈ linearSRG L := by
  suffices h : ∀ z : ℂ, (z : OnePoint ℂ) ∈ linearSRG L →
      ((starRingEnd ℂ z : ℂ) : OnePoint ℂ) ∈ linearSRG L from
    ⟨fun hz ↦ by simpa using h _ hz, h w⟩
  intro z hz
  obtain ⟨u, sgn, hu, rfl⟩ := coe_mem_linearSRG_iff_unit.mp hz
  refine coe_mem_linearSRG_iff_unit.mpr ⟨u, !sgn, hu, ?_⟩
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  cases sgn <;> simp

/-- Extended complex annulus `{z | rMin ≤ |z - α| ≤ rMax}` centered at `α : ℝ` (including `∞`
when `rMax = ⊤`). -/
noncomputable def srgAnnulus (α : ℝ) (rMin rMax : ℝ≥0∞) : Set (OnePoint ℂ) :=
  {z | match z with
    | OnePoint.infty => rMax = ⊤
    | OnePoint.some w =>
      rMin ≤ ENNReal.ofReal ‖w - (α : ℂ)‖ ∧ ENNReal.ofReal ‖w - (α : ℂ)‖ ≤ rMax}

theorem srgAnnulus_def (α : ℝ) (rMin rMax : ℝ≥0∞) :
    srgAnnulus α rMin rMax =
      {z | match z with
        | OnePoint.infty => rMax = ⊤
        | OnePoint.some w =>
          rMin ≤ ENNReal.ofReal ‖w - (α : ℂ)‖ ∧ ENNReal.ofReal ‖w - (α : ℂ)‖ ≤ rMax} := by
  rw [srgAnnulus]; rfl

@[grind =]
theorem coe_mem_srgAnnulus_iff {α : ℝ} {rMin rMax : ℝ≥0∞} {w : ℂ} :
    (w : OnePoint ℂ) ∈ srgAnnulus α rMin rMax ↔
      rMin ≤ ENNReal.ofReal ‖w - (α : ℂ)‖ ∧ ENNReal.ofReal ‖w - (α : ℂ)‖ ≤ rMax := by
  rw [srgAnnulus_def]; rfl

@[simp, grind =]
theorem infty_mem_srgAnnulus_iff {α : ℝ} {rMin rMax : ℝ≥0∞} :
    OnePoint.infty ∈ srgAnnulus α rMin rMax ↔ rMax = ⊤ := by
  rw [srgAnnulus_def]; rfl

/-- Monotonicity of `srgAnnulus` in its radial bounds. -/
theorem srgAnnulus_mono {α : ℝ} {rMin₁ rMin₂ rMax₁ rMax₂ : ℝ≥0∞}
    (hMin : rMin₂ ≤ rMin₁) (hMax : rMax₁ ≤ rMax₂) :
    srgAnnulus α rMin₁ rMax₁ ⊆ srgAnnulus α rMin₂ rMax₂ := by
  intro z hz
  induction z using OnePoint.rec with
  | infty =>
    rw [infty_mem_srgAnnulus_iff] at hz ⊢
    exact top_unique (hz ▸ hMax)
  | coe w =>
    rw [coe_mem_srgAnnulus_iff] at hz ⊢
    exact ⟨hMin.trans hz.1, hz.2.trans hMax⟩

/-- Every `srgAnnulus α rMin rMax` is closed in `OnePoint ℂ`. -/
theorem isClosed_srgAnnulus (α : ℝ) (rMin rMax : ℝ≥0∞) :
    IsClosed (srgAnnulus α rMin rMax) := by
  have hpre : IsClosed (((↑) : ℂ → OnePoint ℂ) ⁻¹' srgAnnulus α rMin rMax) := by
    have hcont : Continuous (fun w : ℂ ↦ ENNReal.ofReal ‖w - (α : ℂ)‖) :=
      ENNReal.continuous_ofReal.comp (continuous_norm.comp (continuous_id.sub continuous_const))
    exact isClosed_Icc.preimage hcont
  by_cases hrMax : rMax = ⊤
  · exact (OnePoint.isClosed_iff_of_mem (infty_mem_srgAnnulus_iff.mpr hrMax)).mpr hpre
  · rw [OnePoint.isClosed_iff_of_notMem (by simp [hrMax])]
    refine ⟨hpre, (isCompact_closedBall (α : ℂ) rMax.toReal).of_isClosed_subset hpre ?_⟩
    intro w hw
    rw [mem_preimage, coe_mem_srgAnnulus_iff] at hw
    rw [mem_closedBall_iff_norm, ← ENNReal.ofReal_le_iff_le_toReal hrMax]
    exact hw.2

end LinearSRG

/-! ### The Circle Theorem for Linear Operators -/

section CircleTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable def upperSRGPoint (u y : H) : ℂ :=
  ((‖y‖ : ℝ) : ℂ) * Complex.exp ((opAngle u y : ℂ) * Complex.I)

private lemma upperSRGPoint_eq_re_add_sqrt {u y : H} (hu : ‖u‖ = 1) :
    upperSRGPoint u y =
      ((Complex.re ⟪u, y⟫_ℂ : ℝ) : ℂ) +
        ((Real.sqrt (‖y‖ ^ 2 - (Complex.re ⟪u, y⟫_ℂ) ^ 2) : ℝ) : ℂ) * Complex.I := by
  have hcos : ‖y‖ * Real.cos (opAngle u y) = Complex.re ⟪u, y⟫_ℂ := by
    have h := cos_opAngle_mul_norm u y
    rw [hu, one_mul, mul_comm, ← inner_conj_symm y u, Complex.conj_re] at h
    exact h
  have hsin_nonneg : 0 ≤ ‖y‖ * Real.sin (opAngle u y) :=
    mul_nonneg (norm_nonneg y)
      (Real.sin_nonneg_of_nonneg_of_le_pi (opAngle_nonneg u y) (opAngle_le_pi u y))
  have hsin_sq : (‖y‖ * Real.sin (opAngle u y)) ^ 2 = ‖y‖ ^ 2 - (Complex.re ⟪u, y⟫_ℂ) ^ 2 := by
    rw [← hcos]
    linear_combination ‖y‖ ^ 2 * (Real.sin_sq_add_cos_sq (opAngle u y))
  have hsin : ‖y‖ * Real.sin (opAngle u y) = Real.sqrt (‖y‖ ^ 2 - (Complex.re ⟪u, y⟫_ℂ) ^ 2) := by
    rw [← hsin_sq, Real.sqrt_sq hsin_nonneg]
  rw [upperSRGPoint, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    mul_add, ← Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul, hcos, hsin]

private lemma norm_sub_sq_eq_pair {u y : H} (hu : ‖u‖ = 1) (α : ℝ) :
    ‖y - (α : ℂ) • u‖ ^ 2 = ‖y‖ ^ 2 - 2 * α * Complex.re ⟪u, y⟫_ℂ + α ^ 2 := by
  rw [@norm_sub_sq ℂ H _ _ _ y ((α : ℂ) • u), norm_smul, Complex.norm_real,
    Real.norm_eq_abs, hu, mul_one, sq_abs, inner_smul_right]
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
  rw [← inner_conj_symm y u, Complex.conj_re]
  ring

private lemma norm_srgPoint_sub_ofReal {u y : H} (hu : ‖u‖ = 1) (sgn : Bool) (α : ℝ) :
    ‖((‖y‖ : ℝ) : ℂ) *
        Complex.exp ((if sgn then 1 else -1) * (opAngle u y : ℂ) * Complex.I) - (α : ℂ)‖ =
      ‖y - (α : ℂ) • u‖ := by
  let s : ℝ := if sgn then 1 else -1
  have hs_coe : (if sgn then (1 : ℂ) else -1) = (s : ℂ) := by cases sgn <;> simp [s]
  have hs_sq : s ^ 2 = 1 := by cases sgn <;> simp [s]
  have hcos : ‖y‖ * Real.cos (opAngle u y) = Complex.re ⟪u, y⟫_ℂ := by
    have h := cos_opAngle_mul_norm u y
    rw [hu, one_mul, mul_comm, ← inner_conj_symm y u, Complex.conj_re] at h
    exact h
  have h1 : ‖((‖y‖ : ℝ) : ℂ) * Complex.exp (↑(s * opAngle u y) * Complex.I) - (α : ℂ)‖ ^ 2 =
      ‖y‖ ^ 2 - 2 * α * Complex.re ⟪u, y⟫_ℂ + α ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hcs : Real.cos (s * opAngle u y) = Real.cos (opAngle u y) := by cases sgn <;> simp [s]
    have hsn : Real.sin (s * opAngle u y) = s * Real.sin (opAngle u y) := by cases sgn <;> simp [s]
    rw [hcs, hsn, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (((‖y‖ : ℝ) : ℂ) *
        ((Real.cos (opAngle u y) : ℂ) + ((s * Real.sin (opAngle u y) : ℝ) : ℂ) * Complex.I) -
        (α : ℂ)).re = ‖y‖ * Real.cos (opAngle u y) - α := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have him : (((‖y‖ : ℝ) : ℂ) *
        ((Real.cos (opAngle u y) : ℂ) + ((s * Real.sin (opAngle u y) : ℝ) : ℂ) * Complex.I) -
        (α : ℂ)).im = ‖y‖ * (s * Real.sin (opAngle u y)) := by
      simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre, him]
    calc (‖y‖ * Real.cos (opAngle u y) - α) * (‖y‖ * Real.cos (opAngle u y) - α) +
          (‖y‖ * (s * Real.sin (opAngle u y))) * (‖y‖ * (s * Real.sin (opAngle u y)))
        = ‖y‖ ^ 2 * (s ^ 2 * Real.sin (opAngle u y) ^ 2 + Real.cos (opAngle u y) ^ 2) -
            2 * α * (‖y‖ * Real.cos (opAngle u y)) + α ^ 2 := by ring
      _ = ‖y‖ ^ 2 - 2 * α * Complex.re ⟪u, y⟫_ℂ + α ^ 2 := by
            rw [hs_sq, one_mul, Real.sin_sq_add_cos_sq, hcos]; ring
  have hcoe : ((‖y‖ : ℝ) : ℂ) *
      Complex.exp ((if sgn then 1 else -1) * (opAngle u y : ℂ) * Complex.I) =
      ((‖y‖ : ℝ) : ℂ) * Complex.exp (↑(s * opAngle u y) * Complex.I) := by
    rw [hs_coe, ← Complex.ofReal_mul]
  rw [hcoe, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h1, norm_sub_sq_eq_pair hu α]

private lemma sub_smul_id_apply {L : H →ₗ.[ℂ] H} (α : ℝ) (u : L.domain) :
    (L - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤) ⟨u, u.2, trivial⟩ =
      L u - (α : ℂ) • (u : H) := rfl

private lemma mem_linearSRG_sub_norm_eq {L : H →ₗ.[ℂ] H} {u : L.domain}
    (hu : ‖(u : H)‖ = 1) (sgn : Bool) (α : ℝ) :
    ENNReal.ofReal ‖((‖L u‖ : ℝ) : ℂ) *
        Complex.exp ((if sgn then 1 else -1) * (opAngle (u : H) (L u) : ℂ) * Complex.I) -
        (α : ℂ)‖ =
      ENNReal.ofReal (‖(L - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤)
        ⟨u, u.2, trivial⟩‖ / ‖((⟨u, u.2, trivial⟩ :
        (L - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤).domain) : H)‖) := by
  have hnorm1 : ‖((⟨u, u.2, trivial⟩ :
      (L - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤).domain) : H)‖ = 1 := hu
  rw [hnorm1, div_one, sub_smul_id_apply, norm_srgPoint_sub_ofReal hu sgn α]

/-- Forward inclusion of the Circle Theorem: `closure (linearSRG L)` is contained in the
intersection over `α : ℝ` of the extended complex annuli `srgAnnulus α (minGain (L - α I))
(maxGain (L - α I))`. -/
theorem closure_linearSRG_subset_iInter_annuli (L : H →ₗ.[ℂ] H) :
    closure (linearSRG L) ⊆
      ⋂ α : ℝ, srgAnnulus α
        (minGain (L - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤))
        (maxGain (L - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤)) := by
  refine closure_minimal ?_ (isClosed_iInter fun α ↦ isClosed_srgAnnulus α _ _)
  intro z hz
  induction z using OnePoint.rec with
  | infty => exact absurd hz (infty_notMem_linearSRG L)
  | coe w =>
    obtain ⟨u, sgn, hu, rfl⟩ := coe_mem_linearSRG_iff_unit.mp hz
    rw [mem_iInter]
    intro α
    rw [coe_mem_srgAnnulus_iff, mem_linearSRG_sub_norm_eq hu sgn α]
    have hu' : (((⟨u, u.2, trivial⟩ :
        (L - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤).domain) : H)) ≠ 0 := by
      intro h0
      have hnorm : ‖(u : H)‖ = 0 := by simpa using congrArg norm h0
      linarith
    exact ⟨minGain_le hu', le_maxGain hu'⟩

private def srgPairSet (L : H →ₗ.[ℂ] H) : Set (ℝ × ℝ) :=
  {p | ∃ u : L.domain, ‖(u : H)‖ = 1 ∧ p = (Complex.re ⟪(u : H), L u⟫_ℂ, ‖L u‖ ^ 2)}

private lemma exists_unit_of_ne_bot {p : Submodule ℂ H} (hp : p ≠ ⊥) :
    ∃ u : p, ‖(u : H)‖ = 1 := by
  let _ : Nontrivial p := Submodule.nontrivial_iff_ne_bot.mpr hp
  obtain ⟨v, hv⟩ := exists_ne (0 : p)
  have hpos : 0 < ‖(v : H)‖ := norm_pos_iff.mpr fun h ↦ hv (Subtype.ext h)
  refine ⟨(‖(v : H)‖⁻¹ : ℂ) • v, ?_⟩
  rw [Submodule.coe_smul, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']

private lemma srgPairSet_nonempty_of_ne_bot {L : H →ₗ.[ℂ] H} (hL : L.domain ≠ ⊥) :
    (srgPairSet L).Nonempty := by
  obtain ⟨u, hu⟩ := exists_unit_of_ne_bot hL
  exact ⟨_, u, hu, rfl⟩

private lemma ne_bot_of_finrank_ge_two_or_not_fd {p : Submodule ℂ H}
    (h : 2 ≤ Module.finrank ℂ p ∨ ¬ FiniteDimensional ℂ p) : p ≠ ⊥ := by
  rcases h with h2 | hnfd
  · let _ : Nontrivial p := Module.nontrivial_of_finrank_pos (Nat.lt_of_lt_of_le (by decide) h2)
    exact Submodule.nontrivial_iff_ne_bot.mp inferInstance
  · intro hp
    apply hnfd
    rw [hp]
    infer_instance

private lemma two_dim_sphere_param (x y z : ℝ) (hxyz : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ∃ z₁ z₂ : ℂ, ‖z₁‖ ^ 2 = (1 + x) / 2 ∧ ‖z₂‖ ^ 2 = (1 - x) / 2 ∧
      starRingEnd ℂ z₁ * z₂ = ((y : ℂ) + (z : ℂ) * Complex.I) / 2 := by
  by_cases hx : x = -1
  · subst hx
    have hy : y = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
    exact ⟨0, 1, by norm_num, by norm_num, by simp [hy, hz]⟩
  · have h1x_nn : 0 ≤ 1 + x := by nlinarith [sq_nonneg (1 + x), sq_nonneg y, sq_nonneg z]
    have h1x_pos : 0 < 1 + x := lt_of_le_of_ne h1x_nn (fun h ↦ hx (by linarith))
    have h1x_half : 0 ≤ (1 + x) / 2 := by linarith
    let z₁ : ℂ := (Real.sqrt ((1 + x) / 2) : ℝ)
    let z₂ : ℂ := ((y : ℂ) + (z : ℂ) * Complex.I) / (Real.sqrt (2 * (1 + x)) : ℝ)
    refine ⟨z₁, z₂, ?_, ?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h1x_half]
    · have hnum : ‖(y : ℂ) + (z : ℂ) * Complex.I‖ ^ 2 = 1 - x ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]; linarith
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, hnum,
        Real.sq_sqrt (by positivity)]
      field_simp [h1x_pos.ne']
      ring
    · have hz₁_conj : starRingEnd ℂ z₁ = (Real.sqrt ((1 + x) / 2) : ℝ) := Complex.conj_ofReal _
      have hsqrt_ratio : Real.sqrt ((1 + x) / 2) / Real.sqrt (2 * (1 + x)) = 1 / 2 := by
        rw [← Real.sqrt_div h1x_half,
          show ((1 + x) / 2) / (2 * (1 + x)) = (1 / 2) ^ 2 by field_simp [h1x_pos.ne'],
          Real.sqrt_sq (by norm_num)]
      rw [hz₁_conj]
      dsimp only [z₂]
      rw [← mul_div_assoc, mul_comm (↑(Real.sqrt ((1 + x) / 2)) : ℂ),
        mul_div_assoc, ← Complex.ofReal_div, hsqrt_ratio]
      push_cast
      ring

private lemma convex_srgPairSet (L : H →ₗ.[ℂ] H) : Convex ℝ (srgPairSet L) := by
  rintro p₁ ⟨u₁, hu₁, rfl⟩ p₂ ⟨u₂, hu₂, rfl⟩ a b ha hb hab
  let e₁ : L.domain := u₁
  let c : ℂ := ⟪(e₁ : H), (u₂ : H)⟫_ℂ
  let w : L.domain := u₂ - c • e₁
  have hew : ⟪(e₁ : H), (w : H)⟫_ℂ = 0 := by
    rw [Submodule.coe_sub, Submodule.coe_smul, inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hu₁]
    simp [c]
  by_cases hw : (w : H) = 0
  · have hu₂_eq : u₂ = c • e₁ := Subtype.ext (sub_eq_zero.mp hw)
    have hc_norm : ‖c‖ = 1 := by
      have h1 : ‖(u₂ : H)‖ = ‖c‖ * ‖(e₁ : H)‖ := by rw [hu₂_eq, Submodule.coe_smul, norm_smul]
      rwa [hu₂, hu₁, mul_one, eq_comm] at h1
    have hp_eq : (Complex.re ⟪(u₂ : H), L u₂⟫_ℂ, ‖L u₂‖ ^ 2) =
        (Complex.re ⟪(u₁ : H), L u₁⟫_ℂ, ‖L u₁‖ ^ 2) := by
      have hLu₂ : L u₂ = c • L e₁ := by rw [hu₂_eq, L.map_smul]
      have hu₂_coe : (u₂ : H) = c • (e₁ : H) := by rw [hu₂_eq, Submodule.coe_smul]
      ext
      · change Complex.re ⟪(u₂ : H), L u₂⟫_ℂ = Complex.re ⟪(u₁ : H), L u₁⟫_ℂ
        rw [hu₂_coe, hLu₂, inner_smul_left, inner_smul_right,
          ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, hc_norm, one_pow,
          Complex.ofReal_one, one_mul]
      · change ‖L u₂‖ ^ 2 = ‖L u₁‖ ^ 2
        rw [hLu₂, norm_smul, hc_norm, one_mul]
    rw [hp_eq, ← add_smul, hab, one_smul]
    exact ⟨u₁, hu₁, rfl⟩
  · have hw_pos : 0 < ‖(w : H)‖ := norm_pos_iff.mpr hw
    let e₂ : L.domain := (‖(w : H)‖⁻¹ : ℂ) • w
    have he₂_norm : ‖(e₂ : H)‖ = 1 := by
      rw [Submodule.coe_smul, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hw_pos.le, inv_mul_cancel₀ hw_pos.ne']
    have he₁₂ : ⟪(e₁ : H), (e₂ : H)⟫_ℂ = 0 := by
      rw [Submodule.coe_smul, inner_smul_right, hew, mul_zero]
    have hunit_comb : ∀ z₁ z₂ : ℂ, ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 = 1 →
        ‖((z₁ • e₁ + z₂ • e₂ : L.domain) : H)‖ = 1 := by
      intro z₁ z₂ hz
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, Submodule.coe_add,
        Submodule.coe_smul, Submodule.coe_smul,
        @norm_add_sq ℂ H _ _ _ (z₁ • (e₁ : H)) (z₂ • (e₂ : H)),
        norm_smul, norm_smul, hu₁, he₂_norm, mul_one, mul_one, inner_smul_left, inner_smul_right,
        he₁₂, mul_zero, mul_zero]
      simp only [RCLike.re_to_complex, Complex.zero_re]
      linarith
    let a₁ : ℝ := Complex.re ⟪(e₁ : H), L e₁⟫_ℂ
    let a₂ : ℝ := Complex.re ⟪(e₂ : H), L e₂⟫_ℂ
    let β : ℂ := ⟪(e₁ : H), L e₂⟫_ℂ + starRingEnd ℂ ⟪(e₂ : H), L e₁⟫_ℂ
    let b₁ : ℝ := ‖L e₁‖ ^ 2
    let b₂ : ℝ := ‖L e₂‖ ^ 2
    let γ : ℂ := ((2 : ℝ) : ℂ) * ⟪L e₁, L e₂⟫_ℂ
    have hre_formula : ∀ z₁ z₂ : ℂ,
        Complex.re ⟪((z₁ • e₁ + z₂ • e₂ : L.domain) : H), L (z₁ • e₁ + z₂ • e₂)⟫_ℂ =
          a₁ * ‖z₁‖ ^ 2 + a₂ * ‖z₂‖ ^ 2 + Complex.re ((starRingEnd ℂ z₁ * z₂) * β) := by
      intro z₁ z₂
      rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, L.map_add, L.map_smul,
        L.map_smul, inner_add_left, inner_add_right, inner_add_right]
      simp only [a₁, a₂, β, inner_smul_left, inner_smul_right, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hnorm_formula : ∀ z₁ z₂ : ℂ, ‖L (z₁ • e₁ + z₂ • e₂)‖ ^ 2 =
        b₁ * ‖z₁‖ ^ 2 + b₂ * ‖z₂‖ ^ 2 + Complex.re ((starRingEnd ℂ z₁ * z₂) * γ) := by
      intro z₁ z₂
      rw [L.map_add, L.map_smul, L.map_smul,
        @norm_add_sq ℂ H _ _ _ (z₁ • L e₁) (z₂ • L e₂), norm_smul, norm_smul, mul_pow, mul_pow,
        inner_smul_left, inner_smul_right]
      simp only [b₁, b₂, γ, RCLike.re_to_complex, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    let T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℝ :=
      { toFun := fun p ↦ ((a₁ - a₂) / 2 * p 0 + (β.re / 2) * p 1 - (β.im / 2) * p 2,
          (b₁ - b₂) / 2 * p 0 + (γ.re / 2) * p 1 - (γ.im / 2) * p 2)
        map_add' := fun p q ↦ by ext <;> simp <;> ring
        map_smul' := fun r p ↦ by ext <;> simp <;> ring }
    let c₀ : ℝ × ℝ := ((a₁ + a₂) / 2, (b₁ + b₂) / 2)
    have hT_sphere : ∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ = 1 →
        ∃ u : L.domain, ‖(u : H)‖ = 1 ∧
          (Complex.re ⟪(u : H), L u⟫_ℂ, ‖L u‖ ^ 2) = c₀ + T p := by
      intro p hp
      have hp_sq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq p
        rw [hp, one_pow, Fin.sum_univ_three] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      obtain ⟨z₁, z₂, hz₁, hz₂, hzw⟩ := two_dim_sphere_param (p 0) (p 1) (p 2) hp_sq
      refine ⟨z₁ • e₁ + z₂ • e₂, hunit_comb z₁ z₂ (by linarith), ?_⟩
      ext
      · rw [hre_formula, hz₁, hz₂, hzw]; simp [c₀, T, Complex.mul_re]; ring
      · rw [hnorm_formula, hz₁, hz₂, hzw]; simp [c₀, T, Complex.mul_re]; ring
    let vecOf : ℂ → ℂ → EuclideanSpace ℝ (Fin 3) := fun α₁ α₂ ↦
      !₂[‖α₁‖ ^ 2 - ‖α₂‖ ^ 2, 2 * (starRingEnd ℂ α₁ * α₂).re, 2 * (starRingEnd ℂ α₁ * α₂).im]
    have hvecOf : ∀ α₁ α₂ : ℂ, ‖α₁‖ ^ 2 + ‖α₂‖ ^ 2 = 1 → ‖vecOf α₁ α₂‖ = 1 ∧
        (Complex.re ⟪((α₁ • e₁ + α₂ • e₂ : L.domain) : H), L (α₁ • e₁ + α₂ • e₂)⟫_ℂ,
         ‖L (α₁ • e₁ + α₂ • e₂)‖ ^ 2) = c₀ + T (vecOf α₁ α₂) := by
      intro α₁ α₂ hα
      refine ⟨?_, ?_⟩
      · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_three]
        simp only [vecOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.norm_eq_abs, sq_abs]
        have hprod : (starRingEnd ℂ α₁ * α₂).re ^ 2 + (starRingEnd ℂ α₁ * α₂).im ^ 2 =
            ‖α₁‖ ^ 2 * ‖α₂‖ ^ 2 := by
          have hns := Complex.normSq_eq_norm_sq (starRingEnd ℂ α₁ * α₂)
          rw [Complex.normSq_apply, norm_mul, Complex.norm_conj, mul_pow] at hns
          linarith
        linear_combination 4 * hprod + (‖α₁‖ ^ 2 + ‖α₂‖ ^ 2 + 1) * hα
      · ext
        · rw [hre_formula]
          simp only [Prod.fst_add, c₀, T, LinearMap.coe_mk, AddHom.coe_mk, vecOf,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.mul_re]
          linear_combination (a₁ + a₂) / 2 * hα
        · rw [hnorm_formula]
          simp only [Prod.snd_add, c₀, T, LinearMap.coe_mk, AddHom.coe_mk, vecOf,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.mul_re]
          linear_combination (b₁ + b₂) / 2 * hα
    have hu₁_eq : u₁ = (1 : ℂ) • e₁ + (0 : ℂ) • e₂ := by simp [e₁]
    have hu₂_eq : u₂ = c • e₁ + (‖(w : H)‖ : ℂ) • e₂ := by
      apply Subtype.ext
      rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, Submodule.coe_smul,
        smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hw_pos.ne'), one_smul]
      simp [w, e₁]
    have hc_sq : ‖c‖ ^ 2 + ‖(‖(w : H)‖ : ℂ)‖ ^ 2 = 1 := by
      have hinner : ‖(u₂ : H)‖ ^ 2 = ‖c • (e₁ : H) + (w : H)‖ ^ 2 := by congr 2; simp [w, e₁]
      rw [hu₂, one_pow, @norm_add_sq ℂ H _ _ _ (c • (e₁ : H)) (w : H), norm_smul, hu₁,
        mul_one, inner_smul_left, hew, mul_zero] at hinner
      simp only [RCLike.re_to_complex, Complex.zero_re] at hinner
      rw [Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
      linarith
    obtain ⟨hp₁_norm, hp₁_eq⟩ := hvecOf 1 0 (by norm_num)
    obtain ⟨hp₂_norm, hp₂_eq⟩ := hvecOf c (‖(w : H)‖ : ℂ) hc_sq
    let p₁ := vecOf 1 0
    let p₂ := vecOf c (‖(w : H)‖ : ℂ)
    let p₀ := a • p₁ + b • p₂
    have hp₀_le : ‖p₀‖ ≤ 1 := by
      calc ‖a • p₁ + b • p₂‖ ≤ ‖a • p₁‖ + ‖b • p₂‖ := norm_add_le _ _
        _ = a * ‖p₁‖ + b * ‖p₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ = 1 := by rw [hp₁_norm, hp₂_norm]; linarith
    have hker : LinearMap.ker T ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      simp only [finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_self]
      norm_num
    let _ : Nontrivial (LinearMap.ker T) := Submodule.nontrivial_iff_ne_bot.mpr hker
    obtain ⟨k, hk_ne⟩ := exists_ne (0 : LinearMap.ker T)
    have hk_norm_sq : 0 < ‖(k : EuclideanSpace ℝ (Fin 3))‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hk_ne))
    let disc : ℝ := ⟪p₀, (k : EuclideanSpace ℝ (Fin 3))⟫_ℝ ^ 2 +
      ‖(k : EuclideanSpace ℝ (Fin 3))‖ ^ 2 * (1 - ‖p₀‖ ^ 2)
    have hdisc : 0 ≤ disc := add_nonneg (sq_nonneg _)
      (mul_nonneg hk_norm_sq.le (sub_nonneg.mpr (by nlinarith [norm_nonneg p₀])))
    let r : ℝ := (-⟪p₀, (k : EuclideanSpace ℝ (Fin 3))⟫_ℝ + Real.sqrt disc) /
      ‖(k : EuclideanSpace ℝ (Fin 3))‖ ^ 2
    have hpk_norm : ‖p₀ + r • (k : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_add_sq_real, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
      have hsqrt : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc
      have hk0 : ‖(k : EuclideanSpace ℝ (Fin 3))‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (Subtype.coe_ne_coe.mpr hk_ne)
      dsimp only [r]
      field_simp [hk0]
      linear_combination hsqrt
    obtain ⟨u, hu, hu_eq⟩ := hT_sphere (p₀ + r • (k : EuclideanSpace ℝ (Fin 3))) hpk_norm
    refine ⟨u, hu, ?_⟩
    rw [hu_eq, map_add, map_smul, LinearMap.mem_ker.mp k.2, smul_zero, add_zero]
    have hc₀_comb : a • c₀ + b • c₀ = c₀ := by rw [← add_smul, hab, one_smul]
    have hcomb : a • (c₀ + T p₁) + b • (c₀ + T p₂) = c₀ + T p₀ := by
      conv_rhs => rw [← hc₀_comb]
      rw [smul_add, smul_add, map_add, map_smul, map_smul]
      abel
    rw [← hcomb, ← hp₁_eq, ← hp₂_eq, ← hu₁_eq, ← hu₂_eq]

private lemma srgPairSet_fst_sq_le_snd {L : H →ₗ.[ℂ] H} {p : ℝ × ℝ} (hp : p ∈ srgPairSet L) :
    p.1 ^ 2 ≤ p.2 := by
  obtain ⟨u, hu, rfl⟩ := hp
  have h1 : (Complex.re ⟪(u : H), L u⟫_ℂ) ^ 2 ≤ ‖⟪(u : H), L u⟫_ℂ‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_nonneg (Complex.im ⟪(u : H), L u⟫_ℂ)]
  have h2 : ‖⟪(u : H), L u⟫_ℂ‖ ^ 2 ≤ ‖L u‖ ^ 2 := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (u : H) (L u)
    rw [hu, one_mul] at hcs
    exact sq_le_sq' (by linarith [norm_nonneg ⟪(u : H), L u⟫_ℂ]) hcs
  exact h1.trans h2

private lemma convex_srgPairSet_iUnion (L : ℕ → H →ₗ.[ℂ] H)
    (hPairMono : ∀ τ, srgPairSet (L (τ + 1)) ⊆ srgPairSet (L (τ + 2))) :
    Convex ℝ (⋃ τ : ℕ, srgPairSet (L (τ + 1))) := by
  have hMono : Monotone (fun τ ↦ srgPairSet (L (τ + 1))) := monotone_nat_of_le_succ hPairMono
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  obtain ⟨τ₁, hp₁⟩ := mem_iUnion.mp hp₁
  obtain ⟨τ₂, hp₂⟩ := mem_iUnion.mp hp₂
  exact mem_iUnion.mpr ⟨max τ₁ τ₂, convex_srgPairSet (L (max τ₁ τ₂ + 1))
    (hMono (le_max_left τ₁ τ₂) hp₁) (hMono (le_max_right τ₁ τ₂) hp₂) ha hb hab⟩

private lemma mem_closure_srgPairSet_of_bounds {K : Set (ℝ × ℝ)}
    (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty)
    (hK_ge : ∀ p : ℝ × ℝ, p ∈ K → p.1 ^ 2 ≤ p.2) (w₀ : ℂ)
    (hMin : ∀ α c : ℝ,
      (∀ p : ℝ × ℝ, p ∈ K → c ≤ Real.sqrt (p.2 - 2 * α * p.1 + α ^ 2)) →
      c ≤ ‖w₀ - (α : ℂ)‖)
    (hMax : ∀ α c : ℝ, 0 ≤ c →
      (∀ p : ℝ × ℝ, p ∈ K → Real.sqrt (p.2 - 2 * α * p.1 + α ^ 2) ≤ c) →
      ‖w₀ - (α : ℂ)‖ ≤ c) :
    (w₀.re, ‖w₀‖ ^ 2) ∈ closure K := by
  by_contra hnot
  obtain ⟨f, u, hfK, hfu⟩ :=
    geometric_hahn_banach_closed_point (E := ℝ × ℝ) hK_conv.closure isClosed_closure hnot
  let a : ℝ := f (1, 0)
  let b : ℝ := f (0, 1)
  have hf_eq : ∀ p : ℝ × ℝ, f p = a * p.1 + b * p.2 := fun p ↦ by
    have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  let δ : ℝ := f (w₀.re, ‖w₀‖ ^ 2) - u
  have hδ : 0 < δ := sub_pos.mpr hfu
  have hsep : ∀ p : ℝ × ℝ, p ∈ K → a * p.1 + b * p.2 ≤ a * w₀.re + b * ‖w₀‖ ^ 2 - δ := by
    intro p hp
    have hlt := hfK p (subset_closure hp)
    rw [hf_eq p] at hlt
    have hfq : f (w₀.re, ‖w₀‖ ^ 2) = a * w₀.re + b * ‖w₀‖ ^ 2 := hf_eq _
    linarith
  have hw₀_sq : ∀ α : ℝ, ‖w₀ - (α : ℂ)‖ ^ 2 = ‖w₀‖ ^ 2 - 2 * α * w₀.re + α ^ 2 := by
    intro α
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
      Complex.ofReal_im, sub_zero]
    ring
  rcases lt_trichotomy b 0 with hb_neg | hb_zero | hb_pos
  · let α : ℝ := -(a / (2 * b))
    have hα_eq : a = -2 * α * b := by dsimp only [α]; field_simp [hb_neg.ne]
    let c : ℝ := Real.sqrt (‖w₀ - (α : ℂ)‖ ^ 2 + δ / (-b))
    have hmin_ge : c ≤ ‖w₀ - (α : ℂ)‖ := by
      refine hMin α c fun p hp ↦ Real.sqrt_le_sqrt ?_
      have hs := hsep p hp
      rw [hα_eq] at hs
      have hnb_pos : 0 < -b := neg_pos.mpr hb_neg
      have h1 : (-b) * (‖w₀ - (α : ℂ)‖ ^ 2 + δ / (-b)) ≤
          (-b) * (p.2 - 2 * α * p.1 + α ^ 2) := by
        rw [mul_add, mul_div_cancel₀ _ hnb_pos.ne', hw₀_sq α]; linarith
      exact le_of_mul_le_mul_left h1 hnb_pos
    have hc_lt : ‖w₀ - (α : ℂ)‖ < c :=
      Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (div_pos hδ (neg_pos.mpr hb_neg)))
    linarith
  · obtain ⟨p₀, hp₀⟩ := hK_ne
    have ha_ne : a ≠ 0 := by
      intro ha0
      have hs := hsep p₀ hp₀
      rw [ha0, hb_zero, zero_mul, zero_mul, add_zero] at hs
      linarith
    let α : ℝ := a * (‖w₀‖ ^ 2 + 1) / (2 * δ)
    let c : ℝ := Real.sqrt (‖w₀ - (α : ℂ)‖ ^ 2 + 1)
    have hmin_ge : c ≤ ‖w₀ - (α : ℂ)‖ := by
      refine hMin α c fun p hp ↦ Real.sqrt_le_sqrt ?_
      have hs := hsep p hp
      rw [hb_zero, zero_mul, zero_mul, add_zero, add_zero] at hs
      have hp2_nn : 0 ≤ p.2 := (sq_nonneg p.1).trans (hK_ge p hp)
      have hdiff : δ ≤ a * (w₀.re - p.1) := by linarith
      have hmul : ‖w₀‖ ^ 2 + 1 ≤ 2 * α * (w₀.re - p.1) := by
        have h1 : 2 * α * (w₀.re - p.1) = ((‖w₀‖ ^ 2 + 1) / δ) * (a * (w₀.re - p.1)) := by
          dsimp only [α]; field_simp [hδ.ne']
        rw [h1]
        calc ‖w₀‖ ^ 2 + 1 = ((‖w₀‖ ^ 2 + 1) / δ) * δ := by field_simp [hδ.ne']
          _ ≤ ((‖w₀‖ ^ 2 + 1) / δ) * (a * (w₀.re - p.1)) :=
            mul_le_mul_of_nonneg_left hdiff (by positivity)
      rw [hw₀_sq α]
      linarith
    have hc_lt : ‖w₀ - (α : ℂ)‖ < c :=
      Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ zero_lt_one)
    linarith
  · let α : ℝ := -(a / (2 * b))
    have hα_eq : a = -2 * α * b := by dsimp only [α]; field_simp [hb_pos.ne']
    have hle_max : ∀ p : ℝ × ℝ, p ∈ K →
        p.2 - 2 * α * p.1 + α ^ 2 ≤ ‖w₀ - (α : ℂ)‖ ^ 2 - δ / b := by
      intro p hp
      have hs := hsep p hp
      rw [hα_eq] at hs
      have h1 : b * (p.2 - 2 * α * p.1 + α ^ 2) ≤ b * (‖w₀ - (α : ℂ)‖ ^ 2 - δ / b) := by
        rw [mul_sub, mul_div_cancel₀ _ hb_pos.ne', hw₀_sq α]; linarith
      exact le_of_mul_le_mul_left h1 hb_pos
    obtain ⟨p₀, hp₀⟩ := hK_ne
    have hp₀_nn : 0 ≤ p₀.2 - 2 * α * p₀.1 + α ^ 2 := by
      have hge := hK_ge p₀ hp₀; nlinarith [sq_nonneg (p₀.1 - α)]
    have hrad_nn : 0 ≤ ‖w₀ - (α : ℂ)‖ ^ 2 - δ / b := hp₀_nn.trans (hle_max p₀ hp₀)
    let c : ℝ := Real.sqrt (‖w₀ - (α : ℂ)‖ ^ 2 - δ / b)
    have hmax_le : ‖w₀ - (α : ℂ)‖ ≤ c :=
      hMax α c (Real.sqrt_nonneg _) fun p hp ↦ Real.sqrt_le_sqrt (hle_max p hp)
    have hc_lt : c < ‖w₀ - (α : ℂ)‖ := by
      rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _), Real.sq_sqrt hrad_nn]
      exact sub_lt_self _ (div_pos hδ hb_pos)
    linarith

private noncomputable def pairToComplex (p : ℝ × ℝ) : ℂ :=
  ((p.1 : ℝ) : ℂ) + ((Real.sqrt (p.2 - p.1 ^ 2) : ℝ) : ℂ) * Complex.I

private lemma continuous_pairToComplex : Continuous pairToComplex := by
  unfold pairToComplex; fun_prop

private lemma pairToComplex_self_of_im_nonneg {w : ℂ} (hw : 0 ≤ w.im) :
    pairToComplex (w.re, ‖w‖ ^ 2) = w := by
  have hnorm : ‖w‖ ^ 2 - w.re ^ 2 = w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [pairToComplex, hnorm, Real.sqrt_sq hw]
  exact Complex.re_add_im w

private lemma ratio_sub_smul_eq_sqrt_pair (L : H →ₗ.[ℂ] H) (α : ℝ)
    (u : (L - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤).domain) (hu : (u : H) ≠ 0) :
    ∃ v : L.domain, ‖(v : H)‖ = 1 ∧
      ‖(L - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤) u‖ / ‖(u : H)‖ =
        Real.sqrt (‖L v‖ ^ 2 - 2 * α * Complex.re ⟪(v : H), L v⟫_ℂ + α ^ 2) := by
  have hpos : 0 < ‖(u : H)‖ := norm_pos_iff.mpr hu
  let v : L.domain := (‖(u : H)‖⁻¹ : ℂ) • ⟨u, u.2.1⟩
  have hv_norm : ‖(v : H)‖ = 1 := by
    rw [Submodule.coe_smul, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']
  refine ⟨v, hv_norm, ?_⟩
  have hLv : L v = (‖(u : H)‖⁻¹ : ℂ) • L ⟨u, u.2.1⟩ := L.map_smul _ _
  have hsub : L v - (α : ℂ) • (v : H) =
      (‖(u : H)‖⁻¹ : ℂ) • (L ⟨u, u.2.1⟩ - (α : ℂ) • (u : H)) := by
    rw [hLv, Submodule.coe_smul, smul_sub, smul_comm]
  rw [← norm_sub_sq_eq_pair hv_norm α, hsub, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hpos.le, Real.sqrt_sq (by positivity), inv_mul_eq_div]
  rfl

private lemma tendsto_infty_of_unbounded_srg {S : Set (OnePoint ℂ)}
    (hUnb : ∀ n : ℕ, ∃ w : ℂ, (w : OnePoint ℂ) ∈ S ∧ (n : ℝ) < ‖w‖) :
    OnePoint.infty ∈ closure S := by
  choose w hw_mem hw_norm using hUnb
  have hcob : Tendsto w atTop (cobounded ℂ) := by
    rw [(hasBasis_cobounded_compl_closedBall (0 : ℂ)).tendsto_right_iff]
    intro r _
    obtain ⟨N, hN⟩ := exists_nat_ge r
    refine eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
    simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    exact lt_of_le_of_lt (hN.trans (Nat.cast_le.mpr (Nat.le_of_succ_le hn))) (hw_norm n)
  have hlim : Tendsto (fun n ↦ (w n : OnePoint ℂ)) atTop (𝓝 OnePoint.infty) := by
    rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at hcob
    exact OnePoint.tendsto_coe_infty.comp hcob
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hw_mem)

private lemma mem_closure_srg_of_mem_closure_pairSet
    {K : Set (ℝ × ℝ)} {S : Set (OnePoint ℂ)}
    (hMap : ∀ p ∈ K, (pairToComplex p : OnePoint ℂ) ∈ S)
    (hConj : ∀ w : ℂ, ((starRingEnd ℂ w : ℂ) : OnePoint ℂ) ∈ S ↔ (w : OnePoint ℂ) ∈ S)
    {w₀ : ℂ} (hcl : (w₀.re, ‖w₀‖ ^ 2) ∈ closure K)
    (hcl_conj : ((starRingEnd ℂ w₀).re, ‖starRingEnd ℂ w₀‖ ^ 2) ∈ closure K) :
    (w₀ : OnePoint ℂ) ∈ closure S := by
  by_cases him : 0 ≤ w₀.im
  · have himg : (pairToComplex (w₀.re, ‖w₀‖ ^ 2) : OnePoint ℂ) ∈
        (fun p : ℝ × ℝ ↦ (pairToComplex p : OnePoint ℂ)) '' closure K := mem_image_of_mem _ hcl
    rw [pairToComplex_self_of_im_nonneg him] at himg
    exact closure_mono (image_subset_iff.mpr hMap)
      (image_closure_subset_closure_image
        (OnePoint.continuous_coe.comp continuous_pairToComplex) himg)
  · have him_conj : 0 ≤ (starRingEnd ℂ w₀).im := by simp only [Complex.conj_im]; linarith
    let fNeg : ℝ × ℝ → OnePoint ℂ := fun p ↦ ((starRingEnd ℂ (pairToComplex p) : ℂ) : OnePoint ℂ)
    have himg : (w₀ : OnePoint ℂ) ∈ fNeg '' closure K :=
      ⟨((starRingEnd ℂ w₀).re, ‖starRingEnd ℂ w₀‖ ^ 2), hcl_conj, by
        dsimp only [fNeg]; rw [pairToComplex_self_of_im_nonneg him_conj, Complex.conj_conj]⟩
    exact closure_mono (by rintro _ ⟨p, hp, rfl⟩; exact (hConj _).mpr (hMap p hp))
      (image_closure_subset_closure_image
        (OnePoint.continuous_coe.comp (Complex.continuous_conj.comp continuous_pairToComplex))
        himg)

private lemma iInter_annuli_subset_closure_iUnion
    (L : ℕ → H →ₗ.[ℂ] H)
    (hPairMono : ∀ τ, srgPairSet (L (τ + 1)) ⊆ srgPairSet (L (τ + 2)))
    (hDom : (L 1).domain ≠ ⊥) :
    (⋂ α : ℝ, srgAnnulus α
        (⨅ τ : ℕ, minGain (L (τ + 1) - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤))
        (⨆ τ : ℕ, maxGain (L (τ + 1) - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤))) ⊆
      closure (⋃ τ : ℕ, linearSRG (L (τ + 1))) := by
  intro z hz
  rw [mem_iInter] at hz
  induction z using OnePoint.rec with
  | infty =>
    have h0 := infty_mem_srgAnnulus_iff.mp (hz 0)
    have hUnb : ∀ n : ℕ, ∃ τ : ℕ, ∃ u : (L (τ + 1)).domain,
        (u : H) ≠ 0 ∧ (n : ℝ) < ‖L (τ + 1) u‖ / ‖(u : H)‖ := by
      intro n
      by_contra! hle
      have hbound : ∀ τ : ℕ,
          maxGain (L (τ + 1) - ((0 : ℝ) : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤) ≤
            ENNReal.ofReal n := by
        intro τ
        rw [maxGain_le_iff]
        intro u hu
        have hu0 : (L (τ + 1) - ((0 : ℝ) : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤) u =
            L (τ + 1) ⟨u, u.2.1⟩ := by
          change L (τ + 1) ⟨u, u.2.1⟩ - ((0 : ℝ) : ℂ) • (u : H) = _; simp
        rw [hu0]
        exact ENNReal.ofReal_le_ofReal (hle τ ⟨u, u.2.1⟩ hu)
      exact (h0 ▸ iSup_le hbound).not_gt ENNReal.ofReal_lt_top
    refine tendsto_infty_of_unbounded_srg fun n ↦ ?_
    obtain ⟨τ, u, hu, hlt⟩ := hUnb n
    refine ⟨((‖L (τ + 1) u‖ / ‖(u : H)‖ : ℝ) : ℂ) *
        Complex.exp ((opAngle (u : H) (L (τ + 1) u) : ℂ) * Complex.I),
      mem_iUnion.mpr ⟨τ, coe_mem_linearSRG_iff.mpr ⟨u, true, hu, by simp⟩⟩, ?_⟩
    rw [norm_mul, Complex.norm_of_nonneg (by positivity), Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hlt
  | coe w₀ =>
    let K_inf : Set (ℝ × ℝ) := ⋃ τ : ℕ, srgPairSet (L (τ + 1))
    have hK_conv : Convex ℝ K_inf := convex_srgPairSet_iUnion L hPairMono
    have hK_ne : K_inf.Nonempty := by
      obtain ⟨p, hp⟩ := srgPairSet_nonempty_of_ne_bot hDom; exact ⟨p, mem_iUnion.mpr ⟨0, hp⟩⟩
    have hK_ge : ∀ p : ℝ × ℝ, p ∈ K_inf → p.1 ^ 2 ≤ p.2 := by
      rintro p hp; obtain ⟨τ, hp⟩ := mem_iUnion.mp hp; exact srgPairSet_fst_sq_le_snd hp
    have hratio_mem : ∀ (τ : ℕ) (α : ℝ)
        (u : (L (τ + 1) - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤).domain),
        (u : H) ≠ 0 → ∃ p ∈ K_inf,
          ‖(L (τ + 1) - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤) u‖ / ‖(u : H)‖ =
            Real.sqrt (p.2 - 2 * α * p.1 + α ^ 2) := fun τ α u hu ↦
      let ⟨v, hv_norm, hratio⟩ := ratio_sub_smul_eq_sqrt_pair (L (τ + 1)) α u hu
      ⟨_, mem_iUnion.mpr ⟨τ, v, hv_norm, rfl⟩, hratio⟩
    have hAnn : ∀ w : ℂ, (∀ α : ℝ, (w : OnePoint ℂ) ∈ srgAnnulus α
          (⨅ τ : ℕ, minGain (L (τ + 1) - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤))
          (⨆ τ : ℕ, maxGain (L (τ + 1) - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤))) →
        (w.re, ‖w‖ ^ 2) ∈ closure K_inf := fun w hw ↦
      mem_closure_srgPairSet_of_bounds hK_conv hK_ne hK_ge w
        (fun α c hc ↦ by
          by_cases hc_le : c ≤ 0
          · exact hc_le.trans (norm_nonneg _)
          · refine (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp
              ((le_iInf fun τ ↦ le_minGain_iff.mpr fun u hu ↦ ?_).trans
                (coe_mem_srgAnnulus_iff.mp (hw α)).1)
            obtain ⟨p, hp, hratio⟩ := hratio_mem τ α u hu
            rw [hratio]; exact ENNReal.ofReal_le_ofReal (hc p hp))
        (fun α c hc_nn hc ↦ by
          refine (ENNReal.ofReal_le_ofReal_iff hc_nn).mp
            ((coe_mem_srgAnnulus_iff.mp (hw α)).2.trans
              (iSup_le fun τ ↦ maxGain_le_iff.mpr fun u hu ↦ ?_))
          obtain ⟨p, hp, hratio⟩ := hratio_mem τ α u hu
          rw [hratio]; exact ENNReal.ofReal_le_ofReal (hc p hp))
    have hMap : ∀ p ∈ K_inf,
        (pairToComplex p : OnePoint ℂ) ∈ ⋃ τ : ℕ, linearSRG (L (τ + 1)) := by
      rintro p hp
      obtain ⟨τ, ⟨u, hu, rfl⟩⟩ := mem_iUnion.mp hp
      dsimp only [pairToComplex]
      rw [← upperSRGPoint_eq_re_add_sqrt hu]
      exact mem_iUnion.mpr ⟨τ, coe_mem_linearSRG_iff_unit.mpr
        ⟨u, true, hu, by simp [upperSRGPoint]⟩⟩
    have hConj : ∀ w : ℂ,
        ((starRingEnd ℂ w : ℂ) : OnePoint ℂ) ∈ (⋃ τ : ℕ, linearSRG (L (τ + 1))) ↔
          (w : OnePoint ℂ) ∈ (⋃ τ : ℕ, linearSRG (L (τ + 1))) := fun w ↦ by
      simp only [mem_iUnion, conj_mem_linearSRG_iff]
    have hz_conj : ∀ α : ℝ, ((starRingEnd ℂ w₀ : ℂ) : OnePoint ℂ) ∈ srgAnnulus α
        (⨅ τ : ℕ, minGain (L (τ + 1) - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤))
        (⨆ τ : ℕ, maxGain (L (τ + 1) - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤)) := by
      intro α
      have hnorm : ‖starRingEnd ℂ w₀ - (α : ℂ)‖ = ‖w₀ - (α : ℂ)‖ := by
        rw [← Complex.norm_conj (w₀ - (α : ℂ)), RingHom.map_sub, Complex.conj_ofReal]
      simpa [coe_mem_srgAnnulus_iff, hnorm] using hz α
    exact mem_closure_srg_of_mem_closure_pairSet hMap hConj
      (hAnn w₀ hz) (hAnn (starRingEnd ℂ w₀) hz_conj)

private lemma isClosed_linearSRG_of_finiteDimensional (L : H →ₗ.[ℂ] H)
    (hFin : FiniteDimensional ℂ L.domain) : IsClosed (linearSRG L) := by
  have _ : FiniteDimensional ℂ L.domain := hFin
  have _ : ProperSpace L.domain := FiniteDimensional.proper ℂ L.domain
  have hcomp : IsCompact (Metric.sphere (0 : L.domain) 1) := isCompact_sphere (0 : L.domain) 1
  have hL_cont : Continuous L.toFun := LinearMap.continuous_of_finiteDimensional L.toFun
  let ψ : L.domain → ℂ := fun u ↦ pairToComplex (Complex.re ⟪(u : H), L u⟫_ℂ, ‖L u‖ ^ 2)
  have hψ_cont : Continuous ψ := continuous_pairToComplex.comp
    ((Complex.continuous_re.comp (continuous_subtype_val.inner hL_cont)).prodMk
      (continuous_norm.comp hL_cont |>.pow 2))
  let fPos : L.domain → OnePoint ℂ := fun u ↦ (ψ u : OnePoint ℂ)
  let fNeg : L.domain → OnePoint ℂ := fun u ↦ ((starRingEnd ℂ (ψ u) : ℂ) : OnePoint ℂ)
  have hpt : ∀ (u : L.domain) (sgn : Bool), ‖(u : H)‖ = 1 →
      (if sgn then fPos u else fNeg u) =
        (((‖L u‖ : ℝ) : ℂ) * Complex.exp ((if sgn then 1 else -1) *
          (opAngle (u : H) (L u) : ℂ) * Complex.I) : OnePoint ℂ) := by
    intro u sgn hu
    dsimp only [fPos, fNeg, ψ, pairToComplex]
    rw [← upperSRGPoint_eq_re_add_sqrt hu]
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte, upperSRGPoint, map_mul, Complex.conj_ofReal,
        ← Complex.exp_conj]
      simp
    · simp [upperSRGPoint]
  have himg : fPos '' Metric.sphere (0 : L.domain) 1 ∪
      fNeg '' Metric.sphere (0 : L.domain) 1 = linearSRG L := by
    ext z
    induction z using OnePoint.rec with
    | infty => simp [infty_notMem_linearSRG, fPos, fNeg]
    | coe w =>
      rw [coe_mem_linearSRG_iff_unit]
      simp only [mem_union, mem_image, mem_sphere_zero_iff_norm, fPos, fNeg, OnePoint.coe_eq_coe]
      refine ⟨?_, ?_⟩
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · exact ⟨u, true, hu, OnePoint.coe_eq_coe.mp (hpt u true hu)⟩
        · exact ⟨u, false, hu, OnePoint.coe_eq_coe.mp (hpt u false hu)⟩
      · rintro ⟨u, sgn, hu, rfl⟩
        cases sgn
        · exact Or.inr ⟨u, hu, OnePoint.coe_eq_coe.mp (hpt u false hu)⟩
        · exact Or.inl ⟨u, hu, OnePoint.coe_eq_coe.mp (hpt u true hu)⟩
  rw [← himg]
  exact (hcomp.image (OnePoint.continuous_coe.comp hψ_cont)).isClosed.union
    (hcomp.image (OnePoint.continuous_coe.comp (Complex.continuous_conj.comp hψ_cont))).isClosed

/-- Every partially defined complex linear operator with finite-dimensional domain has closed
graph (`L.IsClosed`). -/
theorem isClosed_of_finiteDimensional (L : H →ₗ.[ℂ] H)
    (hFin : FiniteDimensional ℂ L.domain) : L.IsClosed := by
  have _ : FiniteDimensional ℂ L.domain := hFin
  let φ : L.domain →ₗ[ℂ] H × H :=
    { toFun := fun u ↦ (u, L u)
      map_add' := fun u v ↦ Prod.ext rfl (L.map_add u v)
      map_smul' := fun c u ↦ Prod.ext rfl (L.map_smul c u) }
  have hgraph : (L.graph : Submodule ℂ (H × H)) = LinearMap.range φ := by
    ext ⟨x, y⟩
    simp [LinearPMap.mem_graph_iff, φ, eq_comm]
  rw [LinearPMap.IsClosed, hgraph]
  exact Submodule.isClosed_of_finiteDimensional _

/-- **Circle Theorem** for complex linear operators with nontrivial domain `L.domain ≠ ⊥`. -/
theorem closure_linearSRG_eq_iInter_annuli_of_ne_bot
    (L : H →ₗ.[ℂ] H) (hL : L.domain ≠ ⊥) :
    closure (linearSRG L) =
      ⋂ α : ℝ, srgAnnulus α
        (minGain (L - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤))
        (maxGain (L - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤)) := by
  refine Subset.antisymm (closure_linearSRG_subset_iInter_annuli L) ?_
  have hsub := iInter_annuli_subset_closure_iUnion (fun _ : ℕ ↦ L) (fun _ ↦ Subset.rfl) hL
  simpa only [iInf_const, iSup_const, iUnion_const] using hsub

/-- **Circle Theorem** for complex linear operators: on any complex inner product space `H`, if
`L : H →ₗ.[ℂ] H` has domain dimension at least `2` or an infinite-dimensional domain, then
`closure (linearSRG L)` equals the intersection over `α : ℝ` of `srgAnnulus α
(minGain (L - α I)) (maxGain (L - α I))`. -/
theorem closure_linearSRG_eq_iInter_annuli
    (L : H →ₗ.[ℂ] H)
    (hdim : 2 ≤ Module.finrank ℂ L.domain ∨ ¬ FiniteDimensional ℂ L.domain) :
    closure (linearSRG L) =
      ⋂ α : ℝ, srgAnnulus α
        (minGain (L - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤))
        (maxGain (L - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤)) :=
  closure_linearSRG_eq_iInter_annuli_of_ne_bot L (ne_bot_of_finrank_ge_two_or_not_fd hdim)

/-- Circle Theorem for 1-dimensional complex linear operators (`Module.finrank ℂ L.domain = 1`). -/
theorem closure_linearSRG_eq_iInter_annuli_of_finrank_eq_one
    (L : H →ₗ.[ℂ] H) (hdim : Module.finrank ℂ L.domain = 1) :
    closure (linearSRG L) =
      ⋂ α : ℝ, srgAnnulus α
        (minGain (L - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤))
        (maxGain (L - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤)) := by
  let _ : Nontrivial L.domain := Module.nontrivial_of_finrank_pos (by rw [hdim]; exact zero_lt_one)
  exact closure_linearSRG_eq_iInter_annuli_of_ne_bot L
    (Submodule.nontrivial_iff_ne_bot.mp inferInstance)

/-- Exact (unclosed) Circle Theorem for 1-dimensional complex linear operators, since
`linearSRG L` is compact and closed when `Module.finrank ℂ L.domain = 1`. -/
theorem linearSRG_eq_iInter_annuli_of_finrank_eq_one
    (L : H →ₗ.[ℂ] H) (hdim : Module.finrank ℂ L.domain = 1) :
    linearSRG L =
      ⋂ α : ℝ, srgAnnulus α
        (minGain (L - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤))
        (maxGain (L - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤)) := by
  have hfd : FiniteDimensional ℂ L.domain :=
    FiniteDimensional.of_finrank_pos (by rw [hdim]; exact zero_lt_one)
  rw [← (isClosed_linearSRG_of_finiteDimensional L hfd).closure_eq]
  exact closure_linearSRG_eq_iInter_annuli_of_finrank_eq_one L hdim

/-- Exact characterization of `linearSRG (c • Id)` for a 1-dimensional complex Hilbert space. -/
theorem linearSRG_smul_id_of_finrank_eq_one
    (hdim : Module.finrank ℂ H = 1) (c : ℂ) :
    linearSRG (c • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤) =
      {((c : ℂ) : OnePoint ℂ), ((starRingEnd ℂ c : ℂ) : OnePoint ℂ)} := by
  let L : H →ₗ.[ℂ] H := c • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤
  have hL_ne : L.domain ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank ℂ (⊤ : Submodule ℂ H) = 0 := by
      change Module.finrank ℂ L.domain = 0
      rw [hbot, finrank_bot]
    rw [finrank_top, hdim] at h0
    omega
  obtain ⟨e, he⟩ := exists_unit_of_ne_bot hL_ne
  have hnorm_eq : ∀ w : ℂ, (w : OnePoint ℂ) ∈ linearSRG L → w = c ∨ w = starRingEnd ℂ c := by
    intro w hw
    have hann := mem_iInter.mp (closure_linearSRG_subset_iInter_annuli L (subset_closure hw))
    have h_at : ∀ α : ℝ, ‖w - (α : ℂ)‖ = ‖c - (α : ℂ)‖ := fun α ↦ by
      have hα := coe_mem_srgAnnulus_iff.mp (hann α)
      have hu_eq : ∀ u : (L - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤).domain,
          (L - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤) u = (c - (α : ℂ)) • (u : H) :=
        fun u ↦ (sub_smul c (α : ℂ) (u : H)).symm
      have hmin : ENNReal.ofReal ‖c - (α : ℂ)‖ ≤
          minGain (L - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤) :=
        le_minGain_iff.mpr fun u hu ↦ by
          rw [hu_eq u, norm_smul, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hu)]
      have hmax : maxGain (L - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤) ≤
          ENNReal.ofReal ‖c - (α : ℂ)‖ :=
        maxGain_le_iff.mpr fun u hu ↦ by
          rw [hu_eq u, norm_smul, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hu)]
      exact le_antisymm ((ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp (hα.2.trans hmax))
        ((ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp (hmin.trans hα.1))
    have h0 : w.re ^ 2 + w.im ^ 2 = c.re ^ 2 + c.im ^ 2 := by
      have hsq := congrArg (· ^ 2) (h_at 0)
      simpa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq] using hsq
    have h1 : (w.re - 1) ^ 2 + w.im ^ 2 = (c.re - 1) ^ 2 + c.im ^ 2 := by
      have hsq := congrArg (· ^ 2) (h_at 1)
      simpa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq] using hsq
    have hre : w.re = c.re := by nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show w.im ^ 2 = c.im ^ 2 by rw [hre] at h0; nlinarith)
      with him | him
    · exact Or.inl (Complex.ext hre him)
    · exact Or.inr (Complex.ext hre (by simp [him]))
  let w₀ : ℂ := ((‖L e‖ : ℝ) : ℂ) * Complex.exp ((opAngle (e : H) (L e) : ℂ) * Complex.I)
  have hw₀_mem : (w₀ : OnePoint ℂ) ∈ linearSRG L :=
    coe_mem_linearSRG_iff_unit.mpr ⟨e, true, he, by simp [w₀]⟩
  have hw₀_conj_mem : ((starRingEnd ℂ w₀ : ℂ) : OnePoint ℂ) ∈ linearSRG L :=
    conj_mem_linearSRG_iff.mpr hw₀_mem
  have hc_mem : (c : OnePoint ℂ) ∈ linearSRG L := by
    rcases hnorm_eq w₀ hw₀_mem with h | h
    · rwa [h] at hw₀_mem
    · have hconj : starRingEnd ℂ w₀ = c := by rw [h, Complex.conj_conj]
      rwa [hconj] at hw₀_conj_mem
  have hc_conj_mem : ((starRingEnd ℂ c : ℂ) : OnePoint ℂ) ∈ linearSRG L :=
    conj_mem_linearSRG_iff.mpr hc_mem
  ext z
  induction z using OnePoint.rec with
  | infty => simp [infty_notMem_linearSRG]
  | coe w =>
    simp only [mem_insert_iff, mem_singleton_iff, OnePoint.coe_eq_coe]
    refine ⟨hnorm_eq w, ?_⟩
    rintro (rfl | rfl)
    · exact hc_mem
    · exact hc_conj_mem

/-- Circle Theorem for 1-dimensional complex scalar operators `c • Id`. -/
theorem closure_linearSRG_smul_id_eq_iInter_annuli
    (hdim : Module.finrank ℂ H = 1) (c : ℂ) :
    closure (linearSRG (c • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤)) =
      ⋂ α : ℝ, srgAnnulus α
        (minGain (c • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤ -
          (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤))
        (maxGain (c • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤ -
          (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤)) := by
  apply closure_linearSRG_eq_iInter_annuli_of_finrank_eq_one
  rw [LinearPMap.smul_domain, LinearMap.toPMap_domain, finrank_top]
  exact hdim

private lemma setLimit_linearSRG_eq_iInter_annuli_aux
    (L : ℕ → H →ₗ.[ℂ] H) (ι : ∀ _τ : ℕ, H →ₗᵢ[ℂ] H)
    (hDomMap : ∀ τ, ∀ u ∈ (L (τ + 1)).domain, ι τ u ∈ (L (τ + 2)).domain)
    (hIntertwine : ∀ τ (u : (L (τ + 1)).domain) (hu : ι τ u ∈ (L (τ + 2)).domain),
      L (τ + 2) ⟨ι τ u, hu⟩ = ι τ (L (τ + 1) u))
    (hClosedSRG : ∀ τ, IsClosed (linearSRG (L (τ + 1)))) (hDom : (L 1).domain ≠ ⊥) :
    setLimit (fun τ ↦ linearSRG (L (τ + 1))) =
      ⋂ α : ℝ, srgAnnulus α
        (⨅ τ : ℕ, minGain (L (τ + 1) - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤))
        (⨆ τ : ℕ, maxGain (L (τ + 1) - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤)) := by
  have hSRGMono : ∀ τ : ℕ, linearSRG (L (τ + 1)) ⊆ linearSRG (L (τ + 2)) := by
    intro τ z hz
    induction z using OnePoint.rec with
    | infty => exact absurd hz (infty_notMem_linearSRG _)
    | coe w =>
      obtain ⟨u, sgn, hu, rfl⟩ := coe_mem_linearSRG_iff_unit.mp hz
      let u' : (L (τ + 2)).domain := ⟨ι τ u, hDomMap τ u u.2⟩
      have hu' : ‖(u' : H)‖ = 1 := by simpa [u'] using hu
      refine coe_mem_linearSRG_iff_unit.mpr ⟨u', sgn, hu', ?_⟩
      rw [hIntertwine τ u u'.2, (ι τ).norm_map, show (u' : H) = ι τ (u : H) from rfl,
        opAngle_map_isometry (ι τ)]
  have hPairMono : ∀ τ : ℕ, srgPairSet (L (τ + 1)) ⊆ srgPairSet (L (τ + 2)) := by
    rintro τ _ ⟨u, hu, rfl⟩
    let u' : (L (τ + 2)).domain := ⟨ι τ u, hDomMap τ u u.2⟩
    refine ⟨u', by simpa [u'] using hu, ?_⟩
    rw [hIntertwine τ u u'.2, show (u' : H) = ι τ (u : H) from rfl,
      (ι τ).inner_map_map, (ι τ).norm_map]
  obtain ⟨u₀, hu₀⟩ := exists_unit_of_ne_bot hDom
  rw [setLimit_eq_closure_iUnion_of_monotone hSRGMono
    ⟨_, coe_mem_linearSRG_iff_unit.mpr ⟨u₀, true, hu₀, rfl⟩⟩]
  refine Subset.antisymm ?_ (iInter_annuli_subset_closure_iUnion L hPairMono hDom)
  refine closure_minimal (iUnion_subset fun τ z hz ↦ ?_)
    (isClosed_iInter fun α ↦ isClosed_srgAnnulus α _ _)
  rw [← (hClosedSRG τ).closure_eq] at hz
  have hz_ann := closure_linearSRG_subset_iInter_annuli (L (τ + 1)) hz
  rw [mem_iInter] at hz_ann ⊢
  exact fun α ↦ srgAnnulus_mono (iInf_le _ τ) (le_iSup _ τ) (hz_ann α)

/-- Sequential limit Circle Theorem for a family of finite-dimensional operators `L (τ + 1)`
intertwined by linear isometries `ι τ : H →ₗᵢ[ℂ] H` with nontrivial initial domain
`(L 1).domain ≠ ⊥`. -/
theorem setLimit_linearSRG_eq_iInter_annuli_of_isometry
    (L : ℕ → H →ₗ.[ℂ] H) (ι : ∀ _τ : ℕ, H →ₗᵢ[ℂ] H)
    (hDomMap : ∀ τ, ∀ u ∈ (L (τ + 1)).domain, ι τ u ∈ (L (τ + 2)).domain)
    (hIntertwine : ∀ τ (u : (L (τ + 1)).domain) (hu : ι τ u ∈ (L (τ + 2)).domain),
      L (τ + 2) ⟨ι τ u, hu⟩ = ι τ (L (τ + 1) u))
    (hFin : ∀ τ, FiniteDimensional ℂ (L (τ + 1)).domain) (hDom : (L 1).domain ≠ ⊥) :
    setLimit (fun τ ↦ linearSRG (L (τ + 1))) =
      ⋂ α : ℝ, srgAnnulus α
        (⨅ τ : ℕ, minGain (L (τ + 1) - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤))
        (⨆ τ : ℕ, maxGain (L (τ + 1) - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤)) :=
  setLimit_linearSRG_eq_iInter_annuli_aux L ι hDomMap hIntertwine
    (fun τ ↦ isClosed_linearSRG_of_finiteDimensional (L (τ + 1)) (hFin τ)) hDom

/-- Sequential limit Circle Theorem for a monotone family of finite-dimensional closed operators
`L (τ + 1)` with nontrivial initial domain `(L 1).domain ≠ ⊥`. -/
theorem setLimit_linearSRG_eq_iInter_annuli
    (L : ℕ → H →ₗ.[ℂ] H) (hMono : Monotone (fun τ ↦ L (τ + 1)))
    (hFin : ∀ τ, FiniteDimensional ℂ (L (τ + 1)).domain) (hDom : (L 1).domain ≠ ⊥) :
    setLimit (fun τ ↦ linearSRG (L (τ + 1))) =
      ⋂ α : ℝ, srgAnnulus α
        (⨅ τ : ℕ, minGain (L (τ + 1) - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤))
        (⨆ τ : ℕ, maxGain (L (τ + 1) - (α : ℂ) • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤)) :=
  setLimit_linearSRG_eq_iInter_annuli_aux L (fun _ ↦ LinearIsometry.id)
    (fun _ _ hu ↦ (hMono (Nat.le_succ _)).1 hu)
    (fun _ _u _ ↦ ((hMono (Nat.le_succ _)).2 rfl).symm)
    (fun τ ↦ isClosed_linearSRG_of_finiteDimensional (L (τ + 1)) (hFin τ)) hDom

end CircleTheorem

end Papers.arxiv_2603_05239
