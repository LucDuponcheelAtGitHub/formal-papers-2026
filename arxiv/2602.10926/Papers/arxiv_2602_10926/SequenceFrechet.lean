module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Linear Operators on
   Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra and back",
   arXiv:2602.10926 (v1), https://arxiv.org/abs/2602.10926. Original paper copyright (c) 2026
   Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Papers.arxiv_2602_10926.ClassicalMoments

import Mathlib.Logic.Equiv.Embedding

/-!
# The Fréchet Space of Multi-Indexed Sequences and Closedness of the Moment Cone

Formalization of Chapter 4, Section 4.1 ("The Fréchet Space $\mathbb{C}^{\mathbb{N}_0^n}$") of
Philipp J. di Dio, *Linear Operators on Polynomials and $K$-Positivity Preserver -- A journey from
analysis to algebra and back* (`arXiv:2602.10926v1`), proved under standard Lean axioms:

1. **Seminorms and Fréchet structure on $\mathbb{K}^{\mathbb{N}_0^n}$**: bounded-degree supremum
   seminorms `seqSeminorm`, `withSeminorms_seqSeminorm`, `isFrechetSpace_pi_finsupp`,
   `isFrechetSpace_complex_seq`, `isFrechetSpace_real_seq`, coordinate-wise convergence, weighted
   Fréchet metric `seqDist` (`tendsto_nhds_iff_seqDist_tendsto`), topological linear isomorphism
   `seqEquivMvPowerSeries` with formal power series, and non-normability `not_isNormableSpace_seq`
   for $n > 0$.
2. **Closedness of the $K$-moment sequence cone**: `mvMomentSeqCone`, `mvMomentSeqConeComplex`,
   `isClosed_mvMomentSeqCone`, and `isClosed_mvMomentSeqConeComplex`.

## Main declarations

* `Papers.«arxiv-2602.10926».seqSeminorm`, `Papers.«arxiv-2602.10926».withSeminorms_seqSeminorm`,
  `Papers.«arxiv-2602.10926».isFrechetSpace_pi_finsupp`,
  `Papers.«arxiv-2602.10926».isFrechetSpace_complex_seq`,
  `Papers.«arxiv-2602.10926».isFrechetSpace_real_seq`
* `Papers.«arxiv-2602.10926».seqDist`, `Papers.«arxiv-2602.10926».tendsto_nhds_iff_seqDist_tendsto`,
  `Papers.«arxiv-2602.10926».seqEquivMvPowerSeries`,
  `Papers.«arxiv-2602.10926».not_isNormableSpace_seq`
* `Papers.«arxiv-2602.10926».mvMomentSeqCone`, `Papers.«arxiv-2602.10926».mvMomentSeqConeComplex`,
  `Papers.«arxiv-2602.10926».isClosed_mvMomentSeqCone`,
  `Papers.«arxiv-2602.10926».isClosed_mvMomentSeqConeComplex`

## Source correspondence

* `2026-02-10_MomenteOperators.tex` (`arXiv:2602.10926v1`,
  Ch. 4, §4.1, lines 1794–1903):
  Example 37, Remark 38, non-normability remark (lines 1879–1882),
  Lemma 41.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_10926

open Bornology Filter Function Metric Set TopologicalSpace Topology UniformSpace
open scoped NNReal

section SequenceFrechet

private def seqIndexLe (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  let _ := Classical.propDecidable
  have hfin : {α : Fin n →₀ ℕ | (α.sum fun _ e ↦ e) ≤ d}.Finite := by
    have hsub : {α : Fin n →₀ ℕ | (α.sum fun _ e ↦ e) ≤ d} ⊆
        DFunLike.coe ⁻¹' {f : Fin n → ℕ | ∀ i, f i ∈ Set.Iic d} := fun α hα i ↦ by
      by_cases hi : i ∈ α.support
      · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi).trans hα
      · simp [Finsupp.notMem_support_iff.mp hi]
    exact ((Set.Finite.pi' fun _ ↦ Set.finite_le_nat d).preimage
      DFunLike.coe_injective.injOn).subset hsub
  hfin.toFinset

private lemma mem_seqIndexLe_iff {n d : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ seqIndexLe n d ↔ (α.sum fun _ e ↦ e) ≤ d := by
  classical
  simp [seqIndexLe]

private lemma seqIndexLe_mono {n d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    seqIndexLe n d₁ ⊆ seqIndexLe n d₂ := fun _ hα ↦
  mem_seqIndexLe_iff.mpr ((mem_seqIndexLe_iff.mp hα).trans h)

/-- The degree-$d$ supremum seminorm $|s|_d = \sup_{|\alpha| \le d} \|s_\alpha\|$ on
`(Fin n →₀ ℕ) → 𝕜`. -/
@[nolint defsWithUnderscore]
def seqSeminorm (n : ℕ) (𝕜 : Type*) [NormedField 𝕜] (d : ℕ) :
    Seminorm 𝕜 ((Fin n →₀ ℕ) → 𝕜) :=
  (seqIndexLe n d).sup fun α ↦ (normSeminorm 𝕜 𝕜).comp (LinearMap.proj α)

/-- Each coordinate norm with $|\alpha| \le d$ is bounded by `seqSeminorm n 𝕜 d s`. -/
theorem norm_apply_le_seqSeminorm {n : ℕ} {𝕜 : Type*} [NormedField 𝕜] {d : ℕ}
    {α : Fin n →₀ ℕ} (hα : (α.sum fun _ e ↦ e) ≤ d) (s : (Fin n →₀ ℕ) → 𝕜) :
    ‖s α‖ ≤ seqSeminorm n 𝕜 d s := by
  have h := Seminorm.le_finset_sup_apply
    (p := fun β ↦ (normSeminorm 𝕜 𝕜).comp (LinearMap.proj (R := 𝕜) (φ := fun _ ↦ 𝕜) β))
    (x := s) (mem_seqIndexLe_iff.mpr hα)
  simpa [seqSeminorm] using h

/-- Monotonicity of `seqSeminorm` in the degree cutoff $d$. -/
theorem seqSeminorm_mono {n : ℕ} {𝕜 : Type*} [NormedField 𝕜] {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    seqSeminorm n 𝕜 d₁ ≤ seqSeminorm n 𝕜 d₂ :=
  Finset.sup_mono (seqIndexLe_mono h)

/-- Characterization of `seqSeminorm n 𝕜 d s ≤ C` via coordinate bounds for $|\alpha| \le d$. -/
theorem seqSeminorm_le_iff {n : ℕ} {𝕜 : Type*} [NormedField 𝕜] {d : ℕ}
    {s : (Fin n →₀ ℕ) → 𝕜} {C : ℝ} :
    seqSeminorm n 𝕜 d s ≤ C ↔
      0 ≤ C ∧ ∀ α : Fin n →₀ ℕ, (α.sum fun _ e ↦ e) ≤ d → ‖s α‖ ≤ C :=
  ⟨fun h ↦ ⟨(apply_nonneg _ s).trans h, fun _ hα ↦ (norm_apply_le_seqSeminorm hα s).trans h⟩,
    fun ⟨hC, h⟩ ↦ Seminorm.finset_sup_apply_le hC fun α hα ↦ h α (mem_seqIndexLe_iff.mp hα)⟩

/-- The family `seqSeminorm n 𝕜` generates the product topology on `(Fin n →₀ ℕ) → 𝕜`. -/
theorem withSeminorms_seqSeminorm (n : ℕ) (𝕜 : Type*) [NormedField 𝕜] :
    WithSeminorms (seqSeminorm n 𝕜) := by
  let fam : SeminormFamily 𝕜 ((Fin n →₀ ℕ) → 𝕜) ((α : Fin n →₀ ℕ) × Unit) :=
    SeminormFamily.sigma fun α ↦
      SeminormFamily.comp (fun _ : Unit ↦ normSeminorm 𝕜 𝕜) (LinearMap.proj α)
  refine (withSeminorms_pi (𝕜 := 𝕜) (E := fun _ : Fin n →₀ ℕ ↦ 𝕜)
    fun _ ↦ norm_withSeminorms 𝕜 𝕜).congr
    (fun d ↦ ⟨(seqIndexLe n d).image fun α ↦ ⟨α, ()⟩, 1, fun s ↦ ?_⟩) ?_
  · rw [one_smul]
    exact Seminorm.finset_sup_apply_le (apply_nonneg _ s) fun α hα ↦
      Seminorm.le_finset_sup_apply (p := fam) (i := ⟨α, ()⟩) (Finset.mem_image_of_mem _ hα)
  · rintro ⟨α, _⟩
    exact ⟨{α.sum fun _ e ↦ e}, 1, fun s ↦ by
      rw [Finset.sup_singleton, one_smul]; exact norm_apply_le_seqSeminorm le_rfl s⟩

/-- For any complete nontrivially normed field $\mathbb{K}$, `(Fin n →₀ ℕ) → 𝕜` is a Fréchet
space. -/
theorem isFrechetSpace_pi_finsupp (n : ℕ) (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] : IsFrechetSpace 𝕜 ((Fin n →₀ ℕ) → 𝕜) :=
  @IsFrechetSpace.pi 𝕜 (Fin n →₀ ℕ) _ _ (fun _ ↦ 𝕜) _ _ _ (fun _ ↦ IsFrechetSpace.of_normed)

/-- The sequence space `(Fin n →₀ ℕ) → ℂ` is a complex Fréchet space. -/
theorem isFrechetSpace_complex_seq (n : ℕ) : IsFrechetSpace ℂ ((Fin n →₀ ℕ) → ℂ) :=
  isFrechetSpace_pi_finsupp n ℂ

/-- The sequence space `(Fin n →₀ ℕ) → ℝ` is a real Fréchet space. -/
theorem isFrechetSpace_real_seq (n : ℕ) : IsFrechetSpace ℝ ((Fin n →₀ ℕ) → ℝ) :=
  isFrechetSpace_pi_finsupp n ℝ

/-- Convergence in `(Fin n →₀ ℕ) → 𝕜` is equivalent to coordinate-wise convergence. -/
theorem seq_tendsto_iff_coord_tendsto {n : ℕ} {𝕜 ι : Type*} [TopologicalSpace 𝕜]
    {s : ι → (Fin n →₀ ℕ) → 𝕜} {f : Filter ι} {t : (Fin n →₀ ℕ) → 𝕜} :
    Tendsto s f (𝓝 t) ↔ ∀ α : Fin n →₀ ℕ, Tendsto (fun k ↦ s k α) f (𝓝 (t α)) :=
  tendsto_pi_nhds

/-- Sequential convergence in `(Fin n →₀ ℕ) → 𝕜` is equivalent to convergence in every
`seqSeminorm`. -/
theorem seq_tendsto_atTop_iff_seqSeminorm {n : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {s : ℕ → (Fin n →₀ ℕ) → 𝕜} {t : (Fin n →₀ ℕ) → 𝕜} :
    Tendsto s atTop (𝓝 t) ↔
      ∀ d : ℕ, Tendsto (fun k ↦ seqSeminorm n 𝕜 d (s k - t)) atTop (𝓝 0) := by
  rw [(withSeminorms_seqSeminorm n 𝕜).tendsto_nhds_atTop s t]
  simp_rw [Metric.tendsto_atTop, Real.dist_eq, sub_zero]
  refine forall_congr' fun d ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  simp only [abs_of_nonneg (apply_nonneg (seqSeminorm n 𝕜 d) _)]

/-- Weighted Fréchet metric
$m(s, t) = \sum_\alpha 2^{-\iota(\alpha)} \frac{d(s_\alpha, t_\alpha)}{1 + d(s_\alpha, t_\alpha)}$
on `(Fin n →₀ ℕ) → 𝕜`. -/
@[nolint defsWithUnderscore]
def seqDist {n : ℕ} {𝕜 : Type*} [PseudoMetricSpace 𝕜] (ι : (Fin n →₀ ℕ) ↪ ℕ)
    (s t : (Fin n →₀ ℕ) → 𝕜) : ℝ :=
  ∑' α : Fin n →₀ ℕ, (2 : ℝ)⁻¹ ^ (ι α) * (dist (s α) (t α) / (1 + dist (s α) (t α)))

theorem seqDist_def {n : ℕ} {𝕜 : Type*} [PseudoMetricSpace 𝕜] (ι : (Fin n →₀ ℕ) ↪ ℕ)
    (s t : (Fin n →₀ ℕ) → 𝕜) :
    seqDist ι s t =
      ∑' α : Fin n →₀ ℕ, (2 : ℝ)⁻¹ ^ (ι α) * (dist (s α) (t α) / (1 + dist (s α) (t α))) := by rfl

private lemma summable_seqDist_weights {n : ℕ} (ι : (Fin n →₀ ℕ) ↪ ℕ) :
    Summable fun α : Fin n →₀ ℕ ↦ (2 : ℝ)⁻¹ ^ (ι α) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective ι.injective

private lemma summable_seqDist_terms {n : ℕ} {𝕜 : Type*} [PseudoMetricSpace 𝕜]
    (ι : (Fin n →₀ ℕ) ↪ ℕ) (s t : (Fin n →₀ ℕ) → 𝕜) :
    Summable fun α : Fin n →₀ ℕ ↦
      (2 : ℝ)⁻¹ ^ (ι α) * (dist (s α) (t α) / (1 + dist (s α) (t α))) :=
  (summable_seqDist_weights ι).of_nonneg_of_le (fun _ ↦ by positivity) fun α ↦
    mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith [dist_nonneg (x := s α) (y := t α)]))

private lemma div_one_add_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (1 + a) ≤ b / (1 + b) := by
  have hb : 0 ≤ b := ha.trans hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- Nonnegativity of `seqDist`. -/
theorem seqDist_nonneg {n : ℕ} {𝕜 : Type*} [PseudoMetricSpace 𝕜] (ι : (Fin n →₀ ℕ) ↪ ℕ)
    (s t : (Fin n →₀ ℕ) → 𝕜) : 0 ≤ seqDist ι s t :=
  tsum_nonneg fun _ ↦ by positivity

@[simp]
theorem seqDist_self {n : ℕ} {𝕜 : Type*} [PseudoMetricSpace 𝕜] (ι : (Fin n →₀ ℕ) ↪ ℕ)
    (s : (Fin n →₀ ℕ) → 𝕜) : seqDist ι s s = 0 := by
  simp [seqDist_def]

/-- Symmetry of `seqDist`. -/
theorem seqDist_comm {n : ℕ} {𝕜 : Type*} [PseudoMetricSpace 𝕜] (ι : (Fin n →₀ ℕ) ↪ ℕ)
    (s t : (Fin n →₀ ℕ) → 𝕜) : seqDist ι s t = seqDist ι t s := by
  simp only [seqDist_def, dist_comm]

/-- Triangle inequality for `seqDist`. -/
theorem seqDist_triangle {n : ℕ} {𝕜 : Type*} [PseudoMetricSpace 𝕜] (ι : (Fin n →₀ ℕ) ↪ ℕ)
    (s t u : (Fin n →₀ ℕ) → 𝕜) : seqDist ι s u ≤ seqDist ι s t + seqDist ι t u := by
  simp only [seqDist_def]
  rw [← (summable_seqDist_terms ι s t).tsum_add (summable_seqDist_terms ι t u)]
  refine (summable_seqDist_terms ι s u).tsum_le_tsum (fun α ↦ ?_)
    ((summable_seqDist_terms ι s t).add (summable_seqDist_terms ι t u))
  have ha := dist_nonneg (x := s α) (y := t α)
  have hb := dist_nonneg (x := t α) (y := u α)
  have h1 : dist (s α) (u α) / (1 + dist (s α) (u α)) ≤
      dist (s α) (t α) / (1 + dist (s α) (t α)) + dist (t α) (u α) / (1 + dist (t α) (u α)) := by
    calc dist (s α) (u α) / (1 + dist (s α) (u α))
        ≤ (dist (s α) (t α) + dist (t α) (u α)) /
            (1 + (dist (s α) (t α) + dist (t α) (u α))) :=
          div_one_add_mono dist_nonneg (dist_triangle (s α) (t α) (u α))
      _ = dist (s α) (t α) / (1 + (dist (s α) (t α) + dist (t α) (u α))) +
            dist (t α) (u α) / (1 + (dist (s α) (t α) + dist (t α) (u α))) := add_div _ _ _
      _ ≤ dist (s α) (t α) / (1 + dist (s α) (t α)) +
            dist (t α) (u α) / (1 + dist (t α) (u α)) :=
          add_le_add (div_le_div_of_nonneg_left ha (by linarith) (by linarith))
            (div_le_div_of_nonneg_left hb (by linarith) (by linarith))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Point separation of `seqDist` over a `MetricSpace`. -/
theorem eq_of_seqDist_eq_zero {n : ℕ} {𝕜 : Type*} [MetricSpace 𝕜] (ι : (Fin n →₀ ℕ) ↪ ℕ)
    {s t : (Fin n →₀ ℕ) → 𝕜} (h : seqDist ι s t = 0) : s = t := by
  funext α
  have hterm : (2 : ℝ)⁻¹ ^ (ι α) * (dist (s α) (t α) / (1 + dist (s α) (t α))) ≤ 0 := by
    rw [← h, seqDist_def]
    exact (summable_seqDist_terms ι s t).le_tsum α fun _ _ ↦ by positivity
  have hdiv0 := (mul_eq_zero.mp (le_antisymm hterm (by positivity))).resolve_left (by positivity)
  have hden : 1 + dist (s α) (t α) ≠ 0 := by linarith [dist_nonneg (x := s α) (y := t α)]
  exact dist_eq_zero.mp ((div_eq_zero_iff.mp hdiv0).resolve_right hden)

/-- For $n > 0$, there exists a bijection `(Fin n →₀ ℕ) ≃ ℕ`. -/
theorem nonempty_equiv_nat_multiIndex (n : ℕ) [NeZero n] : Nonempty ((Fin n →₀ ℕ) ≃ ℕ) := by
  have _ : Infinite (Fin n →₀ ℕ) :=
    Infinite.of_injective (fun k : ℕ ↦ Finsupp.single (0 : Fin n) k) fun _ _ h ↦ by
      simpa using congrArg (fun f : Fin n →₀ ℕ ↦ f 0) h
  exact Function.Embedding.antisymm ⟨Encodable.encode, Encodable.encode_injective⟩
    (Infinite.natEmbedding (Fin n →₀ ℕ))

private lemma seqDist_tail_le {n : ℕ} {𝕜 : Type*} [PseudoMetricSpace 𝕜]
    (ι : (Fin n →₀ ℕ) ↪ ℕ) (s t : (Fin n →₀ ℕ) → 𝕜) {N : ℕ} (F : Finset (Fin n →₀ ℕ))
    (hF : ∀ α, α ∈ F ↔ ι α < N) :
    (∑' α : (↑(F : Set (Fin n →₀ ℕ))ᶜ : Set (Fin n →₀ ℕ)),
      (2 : ℝ)⁻¹ ^ (ι α.1) * (dist (s α.1) (t α.1) / (1 + dist (s α.1) (t α.1)))) ≤
      2 * (2 : ℝ)⁻¹ ^ N := by
  have hsub := (summable_seqDist_weights ι).comp_injective
    (Subtype.coe_injective : Injective (Subtype.val : (↑(F : Set _)ᶜ) → (Fin n →₀ ℕ)))
  have hterm := (summable_seqDist_terms ι s t).comp_injective
    (Subtype.coe_injective : Injective (Subtype.val : (↑(F : Set _)ᶜ) → (Fin n →₀ ℕ)))
  have h1 := hterm.tsum_le_tsum (fun α ↦ by
    dsimp only [Function.comp_def]
    exact mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith [dist_nonneg (x := s α.1) (y := t α.1)]))) hsub
  have hge : ∀ α : (↑(F : Set (Fin n →₀ ℕ))ᶜ : Set (Fin n →₀ ℕ)), N ≤ ι α.1 := fun α ↦
    Nat.le_of_not_lt fun hlt ↦ α.2 ((hF α.1).mpr hlt)
  have hemb_inj :
      Injective (fun α : (↑(F : Set (Fin n →₀ ℕ))ᶜ : Set (Fin n →₀ ℕ)) ↦ ι α.1 - N) :=
    fun a b hab ↦ by
      have h1' : ι a.1 - N + N = ι b.1 - N + N := congrArg (· + N) hab
      rw [Nat.sub_add_cancel (hge a), Nat.sub_add_cancel (hge b)] at h1'
      exact Subtype.ext (ι.injective h1')
  have hgeom : Summable fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (N + m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_right_injective N)
  have h2 := hsub.tsum_le_tsum_of_inj _ hemb_inj (fun _ _ ↦ by positivity) (fun α ↦ by
    change (2 : ℝ)⁻¹ ^ ι α.1 ≤ (2 : ℝ)⁻¹ ^ (N + (ι α.1 - N))
    rw [Nat.add_sub_cancel' (hge α)]) hgeom
  have hsum_geom : ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (N + m) = 2 * (2 : ℝ)⁻¹ ^ N := by
    simp_rw [pow_add, tsum_mul_left, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, tsum_geometric_two]
    ring
  exact h1.trans (h2.trans_eq hsum_geom)

/-- The weighted metric `seqDist` induces the product (Fréchet) convergence on
`(Fin n →₀ ℕ) → 𝕜`. -/
theorem tendsto_nhds_iff_seqDist_tendsto {n : ℕ} {𝕜 ι' : Type*} [MetricSpace 𝕜]
    (ι : (Fin n →₀ ℕ) ↪ ℕ) {s : ι' → (Fin n →₀ ℕ) → 𝕜} {f : Filter ι'}
    {t : (Fin n →₀ ℕ) → 𝕜} :
    Tendsto s f (𝓝 t) ↔ Tendsto (fun k ↦ seqDist ι (s k) t) f (𝓝 0) := by
  rw [seq_tendsto_iff_coord_tendsto]
  refine ⟨fun h ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_,
    fun h α ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  · have hpow : Tendsto (fun N : ℕ ↦ 2 * (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1))
    obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp hpow (ε / 2) (half_pos hε)).exists
    have hN_bound : 2 * (2 : ℝ)⁻¹ ^ N < ε / 2 := by
      simpa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ 2 * (2 : ℝ)⁻¹ ^ N)] using hN
    classical
    let F : Finset (Fin n →₀ ℕ) := ((Set.finite_lt_nat N).preimage ι.injective.injOn).toFinset
    have hF : ∀ α, α ∈ F ↔ ι α < N := fun α ↦ by simp [F]
    let rF : ℝ := ε / (2 * ((F.card : ℝ) + 1))
    have hrF : 0 < rF := div_pos hε (by positivity)
    refine (F.eventually_all.mpr fun α _ ↦
      Metric.tendsto_nhds.mp (h α) rF hrF).mono fun k hk ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (seqDist_nonneg ι (s k) t), seqDist_def,
      ← (summable_seqDist_terms ι (s k) t).sum_add_tsum_compl (s := F)]
    have hsum_le : ∑ α ∈ F,
        (2 : ℝ)⁻¹ ^ (ι α) * (dist (s k α) (t α) / (1 + dist (s k α) (t α))) < ε / 2 := by
      have hterm : ∀ α ∈ F, (2 : ℝ)⁻¹ ^ (ι α) * (dist (s k α) (t α) / (1 + dist (s k α) (t α))) ≤
          rF := fun α hα ↦ by
        have h12 : (2 : ℝ)⁻¹ ^ (ι α) * (dist (s k α) (t α) / (1 + dist (s k α) (t α))) ≤
            1 * dist (s k α) (t α) :=
          mul_le_mul (pow_le_one₀ (by positivity) (by norm_num))
            (div_le_self dist_nonneg (by linarith [dist_nonneg (x := s k α) (y := t α)]))
            (by positivity) (by positivity)
        rw [one_mul] at h12
        exact h12.trans (hk α hα).le
      calc ∑ α ∈ F, (2 : ℝ)⁻¹ ^ (ι α) * (dist (s k α) (t α) / (1 + dist (s k α) (t α)))
        _ ≤ (F.card : ℝ) * rF := by
            simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
        _ < ((F.card : ℝ) + 1) * rF := by gcongr; exact lt_add_one _
        _ = ε / 2 := by dsimp only [rF]; field_simp
    linarith [seqDist_tail_le ι (s k) t F hF]
  · let δ : ℝ := (2 : ℝ)⁻¹ ^ (ι α) * (min ε 1 / (1 + min ε 1))
    filter_upwards [Metric.tendsto_nhds.mp h δ (by positivity)] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (seqDist_nonneg ι (s k) t)] at hk
    have hdiv := lt_of_mul_lt_mul_left (((summable_seqDist_terms ι (s k) t).le_tsum α
      fun _ _ ↦ by positivity).trans_lt hk) (by positivity)
    have hdist_lt : dist (s k α) (t α) < min ε 1 := by
      by_contra! hge; linarith [div_one_add_mono (lt_min hε zero_lt_one).le hge]
    exact hdist_lt.trans_le (min_le_left ε 1)

section MvPowerSeriesIso

open scoped MvPowerSeries.WithPiTopology

/-- Topological $\mathbb{K}$-linear equivalence between `(Fin n →₀ ℕ) → 𝕜` and formal multivariate
power series `MvPowerSeries (Fin n) 𝕜` equipped with the coefficient-wise product topology. -/
@[nolint defsWithUnderscore]
def seqEquivMvPowerSeries (n : ℕ) (𝕜 : Type*) [Semiring 𝕜] [TopologicalSpace 𝕜] :
    ((Fin n →₀ ℕ) → 𝕜) ≃L[𝕜] MvPowerSeries (Fin n) 𝕜 where
  toFun s := s
  invFun f := f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

@[simp, grind =]
theorem seqEquivMvPowerSeries_apply (n : ℕ) (𝕜 : Type*) [Semiring 𝕜]
    [TopologicalSpace 𝕜] (s : (Fin n →₀ ℕ) → 𝕜) (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α (seqEquivMvPowerSeries n 𝕜 s) = s α := by rfl

@[simp, grind =]
theorem seqEquivMvPowerSeries_symm_apply (n : ℕ) (𝕜 : Type*) [Semiring 𝕜]
    [TopologicalSpace 𝕜] (f : MvPowerSeries (Fin n) 𝕜) (α : Fin n →₀ ℕ) :
    (seqEquivMvPowerSeries n 𝕜).symm f α = MvPowerSeries.coeff α f := by rfl

/-- `MvPowerSeries (Fin n) 𝕜` equipped with `MvPowerSeries.WithPiTopology` is a Fréchet space. -/
theorem isFrechetSpace_mvPowerSeries (n : ℕ) (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] : IsFrechetSpace 𝕜 (MvPowerSeries (Fin n) 𝕜) :=
  isFrechetSpace_pi_finsupp n 𝕜

end MvPowerSeriesIso

/-- For $n > 0$, the Fréchet sequence space `(Fin n →₀ ℕ) → 𝕜` is not normable (hence not a Banach
space). -/
theorem not_isNormableSpace_seq (n : ℕ) [NeZero n] (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    ¬ IsNormableSpace 𝕜 ((Fin n →₀ ℕ) → 𝕜) := by
  intro hnorm; obtain ⟨p, hp⟩ := hnorm.withSeminorms'
  have hp_single := withSeminorms_iff_mem_nhds_isVonNBounded.mp hp
  obtain ⟨s, r, hr, hsub⟩ :=
    (withSeminorms_seqSeminorm n 𝕜).mem_nhds_iff 0 (p.ball 0 1) |>.mp hp_single.1
  let d : ℕ := s.sup id; let α₀ : Fin n →₀ ℕ := Finsupp.single (0 : Fin n) (d + 1)
  have hdeg : ∀ k ∈ s, k < (α₀.sum fun _ e ↦ e) := fun k hk ↦ by
    have hkd : k ≤ d := Finset.le_sup (f := id) hk
    have hα : (α₀.sum fun _ e ↦ e) = d + 1 := by dsimp only [α₀]; rw [Finsupp.sum_single_index rfl]
    omega
  have hball_mem : ∀ c : 𝕜, (fun β : Fin n →₀ ℕ ↦ if β = α₀ then c else 0) ∈ p.ball 0 1 :=
    fun c ↦ hsub <| by
      rw [Seminorm.mem_ball_zero]
      have hsup_zero : (s.sup (seqSeminorm n 𝕜))
          (fun β : Fin n →₀ ℕ ↦ if β = α₀ then c else 0) = 0 := by
        refine le_antisymm (Seminorm.finset_sup_apply_le le_rfl fun k hk ↦ ?_) (apply_nonneg _ _)
        rw [seqSeminorm_le_iff]; refine ⟨le_rfl, fun β hβ ↦ ?_⟩
        have hne : β ≠ α₀ := fun heq ↦ by have hlt := hdeg k hk; rw [← heq] at hlt; omega
        simp [hne]
      simpa using hsup_zero.trans_lt hr
  have hproj_bnd := hp_single.2.image
    (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin n →₀ ℕ ↦ 𝕜) α₀)
  obtain ⟨M, hM⟩ :=
    isBounded_iff_forall_norm_le.mp ((NormedSpace.isVonNBounded_iff 𝕜).mp hproj_bnd)
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 (max M 0)
  linarith [hM c ⟨_, hball_mem c, by simp⟩, le_max_left M 0]

end SequenceFrechet

section MomentConeClosed

/-- The cone of $K$-moment sequences in `(Fin n →₀ ℕ) → ℝ`. -/
@[nolint defsWithUnderscore]
def mvMomentSeqCone {n : ℕ} (K : Set (Fin n → ℝ)) : Set ((Fin n →₀ ℕ) → ℝ) :=
  {s | IsMvMomentSeq K s}

theorem mvMomentSeqCone_def {n : ℕ} (K : Set (Fin n → ℝ)) :
    mvMomentSeqCone K = {s | IsMvMomentSeq K s} := by rfl

@[simp, grind =]
theorem mem_mvMomentSeqCone_iff {n : ℕ} {K : Set (Fin n → ℝ)} {s : (Fin n →₀ ℕ) → ℝ} :
    s ∈ mvMomentSeqCone K ↔ IsMvMomentSeq K s := by rfl

/-- The image of the real $K$-moment sequence cone inside the complex Fréchet space
`(Fin n →₀ ℕ) → ℂ` via coordinate-wise inclusion $\mathbb{R} \hookrightarrow \mathbb{C}$. -/
@[nolint defsWithUnderscore]
def mvMomentSeqConeComplex {n : ℕ} (K : Set (Fin n → ℝ)) : Set ((Fin n →₀ ℕ) → ℂ) :=
  (fun (s : (Fin n →₀ ℕ) → ℝ) α ↦ (s α : ℂ)) '' mvMomentSeqCone K

theorem mvMomentSeqConeComplex_def {n : ℕ} (K : Set (Fin n → ℝ)) :
    mvMomentSeqConeComplex K =
      (fun (s : (Fin n →₀ ℕ) → ℝ) α ↦ (s α : ℂ)) '' mvMomentSeqCone K := by rfl

@[simp, grind =]
theorem mem_mvMomentSeqConeComplex_iff {n : ℕ} {K : Set (Fin n → ℝ)}
    {z : (Fin n →₀ ℕ) → ℂ} :
    z ∈ mvMomentSeqConeComplex K ↔
      ∃ s ∈ mvMomentSeqCone K, (fun α ↦ (s α : ℂ)) = z := by rfl

/-- For any closed subset $K \subseteq \mathbb{R}^n$, the cone `mvMomentSeqCone K` of $K$-moment
sequences is closed in the Fréchet space `(Fin n →₀ ℕ) → ℝ`. -/
theorem isClosed_mvMomentSeqCone {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsClosed K) :
    IsClosed (mvMomentSeqCone K) := by
  have heq : mvMomentSeqCone K =
      ⋂ p ∈ MvPolynomial.posCone K, {s : (Fin n →₀ ℕ) → ℝ | 0 ≤ mvRieszFunctional s p} := by
    ext s
    simp only [mem_mvMomentSeqCone_iff, haviland_iff hK, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact isClosed_biInter fun p _ ↦
    isClosed_le continuous_const (continuous_mvRieszFunctional_eval p)

/-- For any closed subset $K \subseteq \mathbb{R}^n$, the embedded cone `mvMomentSeqConeComplex K`
of $K$-moment sequences is closed in the complex Fréchet space `(Fin n →₀ ℕ) → ℂ`. -/
theorem isClosed_mvMomentSeqConeComplex {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsClosed K) :
    IsClosed (mvMomentSeqConeComplex K) := by
  have heq : mvMomentSeqConeComplex K =
      (⋂ α : Fin n →₀ ℕ, {z : (Fin n →₀ ℕ) → ℂ | (z α).im = 0}) ∩
        (fun (z : (Fin n →₀ ℕ) → ℂ) α ↦ (z α).re) ⁻¹' mvMomentSeqCone K := by
    ext z
    simp only [mem_mvMomentSeqConeComplex_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Set.mem_preimage]
    refine ⟨?_, fun ⟨him, hre⟩ ↦ ⟨fun α ↦ (z α).re, hre, funext fun α ↦ ?_⟩⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨fun _ ↦ Complex.ofReal_im _, hs⟩
    · exact Complex.ext rfl (by simp [him α])
  rw [heq]
  refine IsClosed.inter
    (isClosed_iInter fun α ↦
      isClosed_eq (Complex.continuous_im.comp (continuous_apply α)) continuous_const)
    ((isClosed_mvMomentSeqCone hK).preimage
      (continuous_pi fun α ↦ Complex.continuous_re.comp (continuous_apply α)))

end MomentConeClosed

end Papers.arxiv_2602_10926

end
