module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Bolte, Edouard Pauwels, Cheik
   Traoré, "The adjoint state method for parametric definable optimization without smoothness
   or uniqueness", arXiv:2603.26503, https://arxiv.org/abs/2603.26503. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2603_26503.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sequences

/-!
# Failure of the Adjoint State Method Without Definability

Constructs the non-definable four-corner Cantor fractal $S \subset \mathbb{R}^2$, proves the
accumulation-point lemma (Lemma A.6, `paper.tex:1114–1116`) and the smooth-outside-$S$
Clarke-thickened counterexample function (Claim A.7, `paper.tex:1144–1147`), and establishes
Claim 5.1 (`paper.tex:966–985`) showing that without o-minimal definability, the adjoint state
method output map $D_f$ can fail to be a conservative field for the value function $f$ even when
$F$ is everywhere differentiable, locally Lipschitz, and path differentiable and $G$ is smooth
and satisfies MFCQ/RCQ with compact nonempty feasible and solution sets.

## Main declarations

- `exists_seq_compl_accum_eq`, `not_exists_seq_compl_accum_eq_zero`: every closed set
  $A \subset \mathbb{R}^M$ ($M \ge 1$) with empty interior is the exact set of accumulation
  points of an injective sequence in $\mathbb{R}^M \setminus A$, and necessity of $M \ge 1$
  (Lemma A.6, `paper.tex:1114–1116`).
- `fractalStage`, `fractalSet`: recursive four-corner Cantor square stages $S_\ell$ and fractal
  $S = \bigcap_{\ell \in \mathbb{N}} S_\ell \subset \mathbb{R}^2$ (Section 5,
  `paper.tex:949–964`, Figure 1).
- `fractalSet_nonempty_closed_emptyInterior_compact`, `fractalSet_proj_fst`,
  `fractalSet_proj_snd`, `volume_rotProj₁_fractalSet`, `volume_rotProj₂_fractalSet`,
  `not_isDefinableIn_fractalSet`, `ae_deriv_eq_zero_on_fractalSet`: topological, projection,
  non-definability, and zero-measure curve-derivative properties of `fractalSet`.
- `exists_counterex_fn_of_closed_emptyInterior`, `exists_fractalSet_counterex_fn`: differentiable,
  locally Lipschitz bump-series objective vanishing precisely on $S$ with unit ball inside
  $\partial^c \bar{g}$ on $S$ and path differentiability on `fractalSet` (Claim A.7,
  `paper.tex:1144–1147`).
- `exists_nondefinable_asm_counterexample`: full failure of conservativity of $D_f$ without
  definability (Claim 5.1, `paper.tex:966–985`).

## Source correspondence

- `paper.tex` (`arXiv:2603.26503`, 2026-04-22 snapshot):
  - Section 5 (`paper.tex:946–1026`), Figure 1 (`paper.tex:959–964`), Claim 5.1
    (`paper.tex:966–985`).
  - Appendix Lemma A.6 (`paper.tex:1114–1116`) and Claim A.7 (`paper.tex:1144–1147`).
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology InnerProductSpace ContDiff BigOperators NNReal ENNReal Pointwise

namespace Papers.arxiv_2603_26503

section AccumulationSequence

/-- Every nonempty open subset of a nontrivial real normed space is infinite. -/
private theorem infinite_of_isOpen_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {U : Set E} (hU_open : IsOpen U) (hU_ne : U.Nonempty) : U.Infinite := by
  obtain ⟨u₀, hu₀⟩ := hU_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open u₀ hu₀
  obtain ⟨v, hv_ne⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let f : ℕ → E := fun n ↦ u₀ + (r / ((n : ℝ) + 2) / ‖v‖) • v
  have hf_inj : Function.Injective f := fun m n hmn ↦ by
    have hsc := smul_left_injective ℝ hv_ne (add_left_cancel hmn)
    have hdiv : r / ((m : ℝ) + 2) = r / ((n : ℝ) + 2) := by
      simpa [div_mul_cancel₀ _ hv_pos.ne'] using congrArg (· * ‖v‖) hsc
    have h1 := (div_eq_div_iff (by positivity) (by positivity)).mp hdiv
    exact Nat.cast_injective (by nlinarith [hr_pos] : (m : ℝ) = (n : ℝ))
  refine Set.infinite_of_injective_forall_mem hf_inj fun n ↦ hr_sub ?_
  rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity), div_mul_cancel₀ _ hv_pos.ne']
  exact div_lt_self hr_pos (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

/-- In a first-countable space, `MapClusterPt w atTop z` coincides with sequential accumulation. -/
private theorem mapClusterPt_atTop_iff_subseq {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {z : ℕ → X} {w : X} :
    MapClusterPt w atTop z ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 w) := by
  refine ⟨MapClusterPt.tendsto_subseq, ?_⟩
  rintro ⟨φ, hφ, hlim⟩
  rw [mapClusterPt_iff_frequently]
  intro U hU
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlim hU)
  exact ⟨φ (max N M), (hφ.id_le _).trans' (le_max_left N M), hM (max N M) (le_max_right N M)⟩

/-- General normed-space version of Lemma A.6 (`paper.tex:1114–1116`). -/
private theorem exists_seq_compl_accum_eq_space {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {A : Set E} (hA_closed : IsClosed A) (hA_int : interior A = ∅) :
    ∃ z : ℕ → E,
      (∀ k : ℕ, z k ∉ A) ∧ Function.Injective z ∧
      {w : E | MapClusterPt w atTop z} = A ∧
      {w : E | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 w)} = A := by
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · obtain ⟨v, hv_ne⟩ := exists_ne (0 : E)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let z : ℕ → E := fun k ↦ ((k : ℝ) / ‖v‖) • v
    have hz_inj : Function.Injective z := fun i j hij ↦ by
      have := congrArg (· * ‖v‖) (smul_left_injective ℝ hv_ne hij)
      simp only [div_mul_cancel₀ _ hv_pos.ne'] at this; exact Nat.cast_injective this
    have hz_cl : {w : E | MapClusterPt w atTop z} = ∅ := by
      ext w; simp only [mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro hcl
      have hfreq := Filter.frequently_atTop.mp <|
        (mapClusterPt_iff_frequently.mp hcl) (Metric.ball w 1) (Metric.ball_mem_nhds w zero_lt_one)
      obtain ⟨N, hN⟩ := exists_nat_gt (‖w‖ + 1)
      obtain ⟨k, hkN, hkw⟩ := hfreq N
      rw [Metric.mem_ball, dist_eq_norm] at hkw
      have hznorm : ‖z k‖ = (k : ℝ) := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg k) hv_pos.le),
          div_mul_cancel₀ _ hv_pos.ne']
      linarith [Nat.cast_le (α := ℝ).mpr hkN, norm_sub_norm_le (z k) w]
    refine ⟨z, fun _ ↦ Set.notMem_empty _, hz_inj, hz_cl, ?_⟩
    ext w; simp [← mapClusterPt_atTop_iff_subseq, hz_cl]
  · have : Nonempty ↥A := hA_ne.to_subtype
    obtain ⟨c₀, hc₀⟩ := TopologicalSpace.exists_dense_seq ↥A
    let c : ℕ → E := fun r ↦ (c₀ r).1
    have hc_mem : ∀ r : ℕ, c r ∈ A := fun r ↦ (c₀ r).2
    have hc_dense : ∀ a ∈ A, ∀ ε > 0, ∃ r : ℕ, dist (c r) a < ε := fun a ha ε hε ↦ by
      obtain ⟨r, hr⟩ := Metric.denseRange_iff.mp hc₀ ⟨a, ha⟩ ε hε
      exact ⟨r, by simpa [c, Subtype.dist_eq, dist_comm] using hr⟩
    have hstep : ∀ (x : E) (δ : ℝ), 0 < δ → ∀ {B : Set E}, B.Finite →
        ((Aᶜ ∩ Metric.ball x δ) \ B).Nonempty := fun x δ hδ _ hB ↦ by
      have hne : (Aᶜ ∩ Metric.ball x δ).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hsub : Metric.ball x δ ⊆ A := fun y hy ↦ by
          by_contra hyA; exact Set.eq_empty_iff_forall_notMem.mp hemp y ⟨hyA, hy⟩
        have hx_int : x ∈ interior A :=
          interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self hδ)
        rw [hA_int] at hx_int; exact hx_int
      exact ((infinite_of_isOpen_nonempty
        (hA_closed.isOpen_compl.inter Metric.isOpen_ball) hne).sdiff hB).nonempty
    let rad : ℕ → ℝ := fun k ↦ 1 / (((Nat.unpair k).1 + (Nat.unpair k).2 + 1 : ℕ) : ℝ)
    have hrad_pos : ∀ k : ℕ, 0 < rad k := fun _ ↦ by positivity
    let zList : ℕ → List E := fun k ↦ Nat.rec [] (fun n prev ↦
      prev ++ [(hstep (c (Nat.unpair n).1) (rad n) (hrad_pos n)
        (List.finite_toSet prev)).choose]) k
    let z : ℕ → E := fun k ↦
      (hstep (c (Nat.unpair k).1) (rad k) (hrad_pos k) (List.finite_toSet (zList k))).choose
    have hmem_zList : ∀ k j : ℕ, j < k → z j ∈ zList k := by
      intro k; induction k with
      | zero => intro j hj; exact (Nat.not_lt_zero j hj).elim
      | succ k ih =>
        intro j hj; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact List.mem_append_left _ (ih j hlt)
        · exact List.mem_append_right _ (List.mem_singleton_self _)
    have hz_spec : ∀ k : ℕ,
        (z k ∈ Aᶜ ∧ z k ∈ Metric.ball (c (Nat.unpair k).1) (rad k)) ∧ ∀ j < k, z k ≠ z j := by
      intro k
      have hspec := (hstep (c (Nat.unpair k).1) (rad k) (hrad_pos k)
        (List.finite_toSet (zList k))).choose_spec
      refine ⟨hspec.1, fun j hjk hzj ↦ ?_⟩
      have hmem : z j ∈ zList k := hmem_zList k j hjk
      rw [← hzj] at hmem; exact hspec.2 hmem
    have hz_inj : Function.Injective z := fun i j hij ↦ by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact False.elim ((hz_spec j).2 i hlt hij.symm)
      · rfl
      · exact False.elim ((hz_spec i).2 j hgt hij)
    have hz_cl : {w : E | MapClusterPt w atTop z} = A := by
      ext w; simp only [mem_ofPred_eq]; constructor
      · intro hcl; by_contra hwA
        have hd_pos : 0 < Metric.infDist w A := (hA_closed.notMem_iff_infDist_pos hA_ne).mp hwA
        obtain ⟨L, hL⟩ := exists_nat_gt (2 / Metric.infDist w A)
        have hL_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
        have hinv_lt : 1 / ((L : ℝ) + 1) < Metric.infDist w A / 2 := by
          rw [div_lt_div_iff₀ hL_pos zero_lt_two]
          have := (div_lt_iff₀ hd_pos).mp hL; nlinarith [hd_pos]
        let bad : Finset ℕ :=
          (Finset.range (L + 1) ×ˢ Finset.range (L + 1)).image fun p ↦ Nat.pair p.1 p.2
        have hfreq := Filter.frequently_atTop.mp <|
          (mapClusterPt_iff_frequently.mp hcl) (Metric.ball w (1 / ((L : ℝ) + 1)))
            (Metric.ball_mem_nhds w (by positivity))
        obtain ⟨k, hk_ge, hkw⟩ := hfreq (bad.sup id + 1)
        have hsum_ge : L < (Nat.unpair k).1 + (Nat.unpair k).2 + 1 := by
          by_contra hle
          have hk_bad : k ∈ bad := Finset.mem_image.mpr ⟨Nat.unpair k,
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
              Finset.mem_range.mpr (by omega)⟩, Nat.pair_unpair k⟩
          have hsup : k ≤ bad.sup id := Finset.le_sup (f := id) hk_bad; omega
        have hrad_le : rad k ≤ 1 / ((L : ℝ) + 1) :=
          one_div_le_one_div_of_le hL_pos (by exact_mod_cast hsum_ge)
        have hdist_zk : dist (z k) (c (Nat.unpair k).1) < 1 / ((L : ℝ) + 1) :=
          (Metric.mem_ball.mp (hz_spec k).1.2).trans_le hrad_le
        have hdist_w : dist w (z k) < 1 / ((L : ℝ) + 1) := by
          simpa [Metric.mem_ball, dist_comm] using hkw
        linarith [Metric.infDist_le_dist_of_mem (x := w) (hc_mem (Nat.unpair k).1),
          dist_triangle w (z k) (c (Nat.unpair k).1)]
      · intro hwA; rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]; intro ε hε
        rw [Filter.frequently_atTop]; intro N
        obtain ⟨r, hr⟩ := hc_dense w hwA (ε / 2) (half_pos hε)
        obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
        let m := max N M; let k := Nat.pair r m
        refine ⟨k, (le_max_left N M).trans (Nat.right_le_pair r m), Metric.mem_ball.mpr ?_⟩
        have hunp : Nat.unpair k = (r, m) := Nat.unpair_pair r m
        have hrad_lt : rad k < ε / 2 := by
          dsimp only [rad]; rw [hunp]
          have hm_gt : 2 / ε < (m : ℝ) := hM.trans_le (Nat.cast_le.mpr (le_max_right N M))
          rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < ((r + m + 1 : ℕ) : ℝ)) zero_lt_two]
          have := (div_lt_iff₀ hε).mp hm_gt; push_cast; nlinarith [hε]
        have hzk : dist (z k) (c r) < ε / 2 := by
          have hmem := (hz_spec k).1.2; rw [hunp, Metric.mem_ball] at hmem; exact hmem.trans hrad_lt
        exact (dist_triangle (z k) (c r) w).trans_lt (by linarith)
    refine ⟨z, fun k ↦ (hz_spec k).1.1, hz_inj, hz_cl, ?_⟩
    ext w; simp [← mapClusterPt_atTop_iff_subseq, hz_cl]

/-- Every closed subset $A \subset \mathbb{R}^M$ ($M \ge 1$) with empty interior is the exact set
of accumulation points of an injective sequence in $\mathbb{R}^M \setminus A$
(Lemma A.6, `paper.tex:1114–1116`). -/
theorem exists_seq_compl_accum_eq {M : ℕ} (hM : 0 < M)
    {A : Set (EuclideanSpace ℝ (Fin M))} (hA_closed : IsClosed A) (hA_int : interior A = ∅) :
    ∃ z : ℕ → EuclideanSpace ℝ (Fin M),
      (∀ k : ℕ, z k ∉ A) ∧ Function.Injective z ∧
      {w : EuclideanSpace ℝ (Fin M) | MapClusterPt w atTop z} = A ∧
      {w : EuclideanSpace ℝ (Fin M) |
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 w)} = A := by
  have : Nontrivial (EuclideanSpace ℝ (Fin M)) := ⟨⟨0, EuclideanSpace.single ⟨0, hM⟩ 1, fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin M) ↦ v.ofLp ⟨0, hM⟩) h
    norm_num at this⟩⟩
  exact exists_seq_compl_accum_eq_space hA_closed hA_int

/-- For `M = 0`, `A = ∅ ⊂ ℝ^0` is closed with empty interior, yet `ℝ^0` has cardinality `1` and
admits no injective sequence, justifying `0 < M` in `exists_seq_compl_accum_eq`
(Lemma A.6, `paper.tex:1114–1116`). -/
theorem not_exists_seq_compl_accum_eq_zero :
    IsClosed (∅ : Set (EuclideanSpace ℝ (Fin 0))) ∧
      interior (∅ : Set (EuclideanSpace ℝ (Fin 0))) = ∅ ∧
      ¬ ∃ z : ℕ → EuclideanSpace ℝ (Fin 0), Function.Injective z := by
  refine ⟨isClosed_empty, interior_empty, ?_⟩
  rintro ⟨z, hz⟩
  have h01 : z 0 = z 1 := by ext i; exact Fin.elim0 i
  exact absurd (hz h01) (by decide)

end AccumulationSequence

section FractalConstruction

private noncomputable def fstCoordCLM : JointSpace 1 1 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 1)).comp
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap)

private noncomputable def sndCoordCLM : JointSpace 1 1 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 1)).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap)

private noncomputable def singleZeroCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

@[simp] private lemma fstCoordCLM_apply (z : JointSpace 1 1) :
    fstCoordCLM z = z.fst.ofLp 0 := rfl

@[simp] private lemma sndCoordCLM_apply (z : JointSpace 1 1) :
    sndCoordCLM z = z.snd.ofLp 0 := rfl

@[simp] private lemma singleZeroCLM_apply (t : ℝ) :
    singleZeroCLM t = EuclideanSpace.single 0 t := by
  ext i; fin_cases i; simp [singleZeroCLM]

private lemma eucl1_ext {x y : EuclideanSpace ℝ (Fin 1)} (h : x.ofLp 0 = y.ofLp 0) : x = y := by
  ext i; fin_cases i; exact h

private lemma joint11_ext {z w : JointSpace 1 1}
    (h1 : z.fst.ofLp 0 = w.fst.ofLp 0) (h2 : z.snd.ofLp 0 = w.snd.ofLp 0) : z = w := by
  rw [← toJoint_fst_snd z, ← toJoint_fst_snd w, eucl1_ext h1, eucl1_ext h2]

private lemma norm_eucl1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x.ofLp 0| := by
  have hsq : ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  have := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at this

/-- The four-corner affine contractions generating the Cantor fractal in `JointSpace 1 1`. -/
private noncomputable def fractalBranch (i : Fin 4) (z : JointSpace 1 1) : JointSpace 1 1 :=
  toJoint
    (EuclideanSpace.single 0 ((((i : ℕ) : ℝ) + z.fst.ofLp 0) / 4))
    (EuclideanSpace.single 0 (((((![2, 0, 3, 1] : Fin 4 → Fin 4) i : ℕ) : ℝ) + z.snd.ofLp 0) / 4))

/-- Stage $\ell$ of the four-corner Cantor square construction $S_\ell \subset \mathbb{R}^2$
(Section 5, `paper.tex:949–964`, Figure 1), consisting of $4^\ell$ squares of side length
$4^{-\ell}$ with permutation $\sigma = (2, 0, 3, 1)$. -/
noncomputable def fractalStage : ℕ → Set (JointSpace 1 1)
  | 0 => {z : JointSpace 1 1 | z.fst.ofLp 0 ∈ Set.Icc 0 1 ∧ z.snd.ofLp 0 ∈ Set.Icc 0 1}
  | ℓ + 1 =>
      ⋃ i : Fin 4,
        (fun z : JointSpace 1 1 ↦
          toJoint
            (EuclideanSpace.single 0 ((((i : ℕ) : ℝ) + z.fst.ofLp 0) / 4))
            (EuclideanSpace.single 0
              (((((![2, 0, 3, 1] : Fin 4 → Fin 4) i : ℕ) : ℝ) + z.snd.ofLp 0) / 4))) ''
          fractalStage ℓ

@[simp] lemma fractalStage_zero :
    fractalStage 0 =
      {z : JointSpace 1 1 | z.fst.ofLp 0 ∈ Set.Icc 0 1 ∧ z.snd.ofLp 0 ∈ Set.Icc 0 1} := by rfl

@[simp] lemma fractalStage_succ (ℓ : ℕ) :
    fractalStage (ℓ + 1) =
      ⋃ i : Fin 4,
        (fun z : JointSpace 1 1 ↦
          toJoint
            (EuclideanSpace.single 0 ((((i : ℕ) : ℝ) + z.fst.ofLp 0) / 4))
            (EuclideanSpace.single 0
              (((((![2, 0, 3, 1] : Fin 4 → Fin 4) i : ℕ) : ℝ) + z.snd.ofLp 0) / 4))) ''
          fractalStage ℓ := by rfl

private lemma fractalStage_succ_branch (ℓ : ℕ) :
    fractalStage (ℓ + 1) = ⋃ i : Fin 4, fractalBranch i '' fractalStage ℓ := by rfl

/-- The four-corner Cantor fractal set $S = \bigcap_{\ell \in \mathbb{N}} S_\ell \subset
\mathbb{R}^2$ (Section 5, `paper.tex:949–956`). -/
noncomputable def fractalSet : Set (JointSpace 1 1) := ⋂ ℓ : ℕ, fractalStage ℓ

lemma fractalSet_def : fractalSet = ⋂ ℓ : ℕ, fractalStage ℓ := by rfl

@[simp] lemma mem_fractalSet_iff {z : JointSpace 1 1} :
    z ∈ fractalSet ↔ ∀ ℓ : ℕ, z ∈ fractalStage ℓ := by
  rw [fractalSet_def, Set.mem_iInter]

private lemma continuous_fractalBranch (i : Fin 4) : Continuous (fractalBranch i) := by
  have heq : fractalBranch i = fun z ↦
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm
        (singleZeroCLM ((((i : ℕ) : ℝ) + fstCoordCLM z) / 4),
          singleZeroCLM (((((![2, 0, 3, 1] : Fin 4 → Fin 4) i : ℕ) : ℝ) + sndCoordCLM z) / 4)) := by
    ext z : 1; simp [fractalBranch, toJoint_def]
  rw [heq]; fun_prop

/-- The fractal stages form a nested decreasing sequence $S_{\ell+1} \subseteq S_\ell$. -/
theorem antitone_fractalStage : Antitone fractalStage := by
  refine antitone_nat_of_succ_le fun ℓ ↦ ?_
  induction ℓ with
  | zero =>
    rw [fractalStage_succ_branch]
    refine Set.iUnion_subset fun i ↦ ?_
    rintro _ ⟨z, ⟨⟨hx0, hx1⟩, ⟨hθ0, hθ1⟩⟩, rfl⟩
    have hi_le : ((i : ℕ) : ℝ) ≤ 3 := by fin_cases i <;> norm_num
    have hi_nn : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have hσ_le : (((![2, 0, 3, 1] : Fin 4 → Fin 4) i : ℕ) : ℝ) ≤ 3 := by fin_cases i <;> norm_num
    have hσ_nn : (0 : ℝ) ≤ ((![2, 0, 3, 1] : Fin 4 → Fin 4) i : ℕ) := Nat.cast_nonneg _
    simp only [fractalStage_zero, mem_ofPred_eq, fractalBranch, toJoint_fst, toJoint_snd,
      PiLp.single_apply, ite_true, Set.mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  | succ ℓ ih =>
    rw [fractalStage_succ_branch, fractalStage_succ_branch]
    exact Set.iUnion_mono fun i ↦ Set.image_mono ih

private lemma fractalStage_nonempty (ℓ : ℕ) : (fractalStage ℓ).Nonempty := by
  induction ℓ with
  | zero => exact ⟨0, by simp⟩
  | succ ℓ ih =>
    obtain ⟨z, hz⟩ := ih
    exact ⟨fractalBranch 0 z, Set.mem_iUnion.mpr ⟨0, z, hz, rfl⟩⟩

private lemma isCompact_fractalStage (ℓ : ℕ) : IsCompact (fractalStage ℓ) := by
  induction ℓ with
  | zero =>
    let f : ℝ × ℝ → JointSpace 1 1 := fun p ↦
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm (singleZeroCLM p.1, singleZeroCLM p.2)
    have hf : Continuous f :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
        ((singleZeroCLM.continuous.comp continuous_fst).prodMk
          (singleZeroCLM.continuous.comp continuous_snd))
    have heq : fractalStage 0 = f '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      ext z
      refine ⟨fun ⟨hx, hθ⟩ ↦ ⟨(z.fst.ofLp 0, z.snd.ofLp 0), ⟨hx, hθ⟩, ?_⟩, ?_⟩
      · apply joint11_ext <;> simp [f]
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; simpa [f] using ⟨ha, hb⟩
    exact heq ▸ (isCompact_Icc.prod isCompact_Icc).image hf
  | succ ℓ ih =>
    rw [fractalStage_succ_branch]
    exact isCompact_iUnion fun i ↦ ih.image (continuous_fractalBranch i)

private lemma fractalBranch_mem_fractalSet (i : Fin 4) {z : JointSpace 1 1}
    (hz : z ∈ fractalSet) : fractalBranch i z ∈ fractalSet := by
  rw [mem_fractalSet_iff] at hz ⊢
  rintro (_ | m)
  · exact antitone_fractalStage (Nat.zero_le 1) (Set.mem_iUnion.mpr ⟨i, z, hz 0, rfl⟩)
  · exact Set.mem_iUnion.mpr ⟨i, z, hz m, rfl⟩

/-- Any projection mapping `fractalStage 0` into `[a₀, a₀ + 3]` and satisfying a two-branch
quarter-contraction identity maps `fractalSet` to a set of Lebesgue measure zero. -/
private lemma volume_linearProj_fractalSet (π : JointSpace 1 1 → ℝ) (a₀ c₁ c₂ : ℝ)
    (h0 : ∀ z ∈ fractalStage 0, π z ∈ Set.Icc a₀ (a₀ + 3))
    (hbr : ∀ (i : Fin 4) (z : JointSpace 1 1),
      π (fractalBranch i z) = (c₁ + π z) / 4 ∨ π (fractalBranch i z) = (c₂ + π z) / 4) :
    volume (π '' fractalSet) = 0 := by
  have hstage : ∀ ℓ : ℕ, ∃ S : Finset ℝ, S.card ≤ 2 ^ ℓ ∧
      π '' fractalStage ℓ ⊆ ⋃ a ∈ S, Set.Icc a (a + 3 * (1 / 4 : ℝ) ^ ℓ) := by
    intro ℓ
    induction ℓ with
    | zero =>
      refine ⟨{a₀}, by simp, ?_⟩
      rintro _ ⟨z, hz, rfl⟩; simpa using h0 z hz
    | succ ℓ ih =>
      obtain ⟨S, hcard, hsub⟩ := ih
      let S' : Finset ℝ := S.image (fun a ↦ (c₁ + a) / 4) ∪ S.image (fun a ↦ (c₂ + a) / 4)
      refine ⟨S', ?_, ?_⟩
      · calc
          S'.card ≤ (S.image (fun a ↦ (c₁ + a) / 4)).card +
              (S.image (fun a ↦ (c₂ + a) / 4)).card := Finset.card_union_le _ _
          _ ≤ S.card + S.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ ≤ 2 ^ ℓ + 2 ^ ℓ := Nat.add_le_add hcard hcard
          _ = 2 ^ (ℓ + 1) := by ring
      · rw [fractalStage_succ_branch]
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.mp hw
        have hz' := hsub ⟨z, hz, rfl⟩
        simp only [Set.mem_iUnion, Set.mem_Icc] at hz' ⊢
        obtain ⟨a, haS, ha1, ha2⟩ := hz'
        rcases hbr i z with h_left | h_right
        · refine ⟨(c₁ + a) / 4, Finset.mem_union_left _ (Finset.mem_image_of_mem _ haS),
            by linarith, ?_⟩
          rw [pow_succ]; linarith
        · refine ⟨(c₂ + a) / 4, Finset.mem_union_right _ (Finset.mem_image_of_mem _ haS),
            by linarith, ?_⟩
          rw [pow_succ]; linarith
  have hle : ∀ ℓ : ℕ, volume (π '' fractalSet) ≤ ENNReal.ofReal (3 * (1 / 2 : ℝ) ^ ℓ) := by
    intro ℓ
    obtain ⟨S, hcard, hsub⟩ := hstage ℓ
    have hsub' : π '' fractalSet ⊆ ⋃ a ∈ S, Set.Icc a (a + 3 * (1 / 4 : ℝ) ^ ℓ) :=
      (Set.image_mono (fractalSet_def ▸ Set.iInter_subset fractalStage ℓ)).trans hsub
    calc
      volume (π '' fractalSet)
        ≤ volume (⋃ a ∈ S, Set.Icc a (a + 3 * (1 / 4 : ℝ) ^ ℓ)) := measure_mono hsub'
      _ ≤ ∑ a ∈ S, volume (Set.Icc a (a + 3 * (1 / 4 : ℝ) ^ ℓ)) := measure_biUnion_finset_le S _
      _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (3 * (1 / 4 : ℝ) ^ ℓ) := by simp [Real.volume_Icc]
      _ ≤ ((2 ^ ℓ : ℕ) : ℝ≥0∞) * ENNReal.ofReal (3 * (1 / 4 : ℝ) ^ ℓ) := by gcongr
      _ = ENNReal.ofReal (3 * (1 / 2 : ℝ) ^ ℓ) := by
        rw [← ENNReal.ofReal_natCast, Nat.cast_pow, Nat.cast_two,
          ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ℓ)]
        congr 1; rw [← mul_left_comm, ← mul_pow]; norm_num
  have hreal : Tendsto (fun ℓ : ℕ ↦ 3 * (1 / 2 : ℝ) ^ ℓ) atTop (𝓝 (3 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul 3
  rw [mul_zero] at hreal
  have htend : Tendsto (fun ℓ : ℕ ↦ ENNReal.ofReal (3 * (1 / 2 : ℝ) ^ ℓ)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend hle)

/-- The first rotated projection $\pi_1(x, \theta) = 2x + \theta$ maps `fractalSet` to a set of
Lebesgue measure zero (Figure 1, `paper.tex:959–964`). -/
theorem volume_rotProj₁_fractalSet :
    volume ((fun z : JointSpace 1 1 ↦ 2 * z.fst.ofLp 0 + z.snd.ofLp 0) '' fractalSet) = 0 := by
  refine volume_linearProj_fractalSet _ 0 2 7 ?_ ?_
  · rintro z ⟨⟨hx0, hx1⟩, ⟨hθ0, hθ1⟩⟩; exact ⟨by linarith, by linarith⟩
  · intro i z; fin_cases i <;> [left; left; right; right] <;> (simp [fractalBranch]; ring)

/-- The second rotated projection $\pi_2(x, \theta) = x - 2\theta$ maps `fractalSet` to a set of
Lebesgue measure zero (Figure 1, `paper.tex:959–964`). -/
theorem volume_rotProj₂_fractalSet :
    volume ((fun z : JointSpace 1 1 ↦ z.fst.ofLp 0 - 2 * z.snd.ofLp 0) '' fractalSet) = 0 := by
  refine volume_linearProj_fractalSet _ (-2) (-4) 1 ?_ ?_
  · rintro z ⟨⟨hx0, hx1⟩, ⟨hθ0, hθ1⟩⟩; exact ⟨by linarith, by linarith⟩
  · intro i z; fin_cases i <;> [left; right; left; right] <;> (simp [fractalBranch]; ring)

/-- Topological properties of `fractalSet` (Section 5, `paper.tex:952`): nonempty, closed, empty
interior, contained in $[0, 1] \times [0, 1]$, and compact. -/
theorem fractalSet_nonempty_closed_emptyInterior_compact :
    fractalSet.Nonempty ∧
      IsClosed fractalSet ∧
      interior fractalSet = ∅ ∧
      fractalSet ⊆ {z : JointSpace 1 1 | z.fst.ofLp 0 ∈ Set.Icc 0 1 ∧ z.snd.ofLp 0 ∈ Set.Icc 0 1} ∧
      IsCompact fractalSet := by
  have hclosed : IsClosed fractalSet := by
    rw [fractalSet_def]; exact isClosed_iInter fun ℓ ↦ (isCompact_fractalStage ℓ).isClosed
  have hsub : fractalSet ⊆ fractalStage 0 := fractalSet_def ▸ Set.iInter_subset fractalStage 0
  have hcompact : IsCompact fractalSet :=
    (isCompact_fractalStage 0).of_isClosed_subset hclosed hsub
  have hne : fractalSet.Nonempty := by
    rw [fractalSet_def]
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed fractalStage
      (fun ℓ ↦ antitone_fractalStage (Nat.le_succ ℓ)) fractalStage_nonempty
      (isCompact_fractalStage 0) fun ℓ ↦ (isCompact_fractalStage ℓ).isClosed
  have hint : interior fractalSet = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro z₀ hz₀
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz₀)
    let π₁ : JointSpace 1 1 → ℝ := fun z ↦ 2 * z.fst.ofLp 0 + z.snd.ofLp 0
    have hIoo : Set.Ioo (π₁ z₀ - 2 * r) (π₁ z₀ + 2 * r) ⊆ π₁ '' fractalSet := by
      intro u hu
      let t := (u - π₁ z₀) / 2
      let w : JointSpace 1 1 := z₀ + toJoint (EuclideanSpace.single 0 t) 0
      have hw_mem : w ∈ fractalSet := by
        apply hr_sub
        rw [Metric.mem_ball, dist_self_add_left]
        have hnorm_sq : ‖toJoint (EuclideanSpace.single (0 : Fin 1) t)
            (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = t ^ 2 := by
          rw [norm_toJoint_sq, norm_zero, norm_eucl1]; simp [sq_abs]
        have hnorm : ‖toJoint (EuclideanSpace.single (0 : Fin 1) t)
            (0 : EuclideanSpace ℝ (Fin 1))‖ = |t| := by
          have h := congrArg Real.sqrt hnorm_sq
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at h
        rw [hnorm, abs_lt]
        exact ⟨by dsimp [t]; linarith [hu.1], by dsimp [t]; linarith [hu.2]⟩
      refine ⟨w, hw_mem, ?_⟩
      have hfst : w.fst.ofLp 0 = z₀.fst.ofLp 0 + t := by
        change (z₀.fst + EuclideanSpace.single 0 t).ofLp 0 = _; simp
      have hsnd : w.snd.ofLp 0 = z₀.snd.ofLp 0 := by
        change (z₀.snd + 0).ofLp 0 = _; simp
      dsimp [π₁, t] at hfst hsnd ⊢; linarith
    have hvol_le := measure_mono (μ := volume) hIoo
    rw [volume_rotProj₁_fractalSet, Real.volume_Ioo] at hvol_le
    exact (ENNReal.ofReal_pos.mpr (by linarith)).not_ge hvol_le
  exact ⟨hne, hclosed, hint, hsub, hcompact⟩

/-- Fiber Cantor intersection helper for continuous projections on `fractalSet`. -/
private lemma proj_fractalSet_eq_Icc (π : JointSpace 1 1 →L[ℝ] ℝ)
    (hsub : ∀ z ∈ fractalSet, π z ∈ Set.Icc (0 : ℝ) 1)
    (hstage : ∀ (ℓ : ℕ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∃ z ∈ fractalStage ℓ, π z = t) :
    π '' fractalSet = Set.Icc 0 1 := by
  refine Set.Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hsub z hz) fun t ht ↦ ?_
  let F : ℕ → Set (JointSpace 1 1) := fun ℓ ↦ fractalStage ℓ ∩ {z | π z = t}
  have hF_cl : IsClosed {z : JointSpace 1 1 | π z = t} := isClosed_eq π.continuous continuous_const
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    (fun ℓ ↦ Set.inter_subset_inter_left _ (antitone_fractalStage (Nat.le_succ ℓ)))
    (fun ℓ ↦ let ⟨z, hz1, hz2⟩ := hstage ℓ t ht; ⟨z, hz1, hz2⟩)
    ((isCompact_fractalStage 0).inter_right hF_cl)
    (fun ℓ ↦ (isCompact_fractalStage ℓ).isClosed.inter hF_cl)
  exact ⟨z, mem_fractalSet_iff.mpr fun ℓ ↦ (Set.mem_iInter.mp hz ℓ).1,
    (Set.mem_iInter.mp hz 0).2⟩

/-- Projection of `fractalSet` onto the first coordinate equals $[0, 1]$ (Section 5,
`paper.tex:954`). -/
theorem fractalSet_proj_fst :
    (fun z : JointSpace 1 1 ↦ z.fst.ofLp 0) '' fractalSet = Set.Icc 0 1 := by
  refine proj_fractalSet_eq_Icc fstCoordCLM
    (fun z hz ↦ (fractalSet_nonempty_closed_emptyInterior_compact.2.2.2.1 hz).1) fun ℓ ↦ ?_
  induction ℓ with
  | zero =>
    intro x hx; refine ⟨toJoint (EuclideanSpace.single 0 x) 0, ?_, by simp⟩
    simp only [fractalStage_zero, mem_ofPred_eq, toJoint_fst, toJoint_snd,
      PiLp.single_apply, ite_true, PiLp.zero_apply]
    exact ⟨hx, ⟨le_rfl, zero_le_one⟩⟩
  | succ ℓ ih =>
    intro x hx
    rcases le_total x (1 / 4) with h1 | h1
    · obtain ⟨z, hz, hzx⟩ := ih (4 * x) ⟨by linarith [hx.1], by linarith⟩
      rw [fstCoordCLM_apply] at hzx
      exact ⟨fractalBranch 0 z, Set.mem_iUnion.mpr ⟨0, z, hz, rfl⟩,
        by simp [fractalBranch]; linarith⟩
    · rcases le_total x (2 / 4) with h2 | h2
      · obtain ⟨z, hz, hzx⟩ := ih (4 * x - 1) ⟨by linarith, by linarith⟩
        rw [fstCoordCLM_apply] at hzx
        exact ⟨fractalBranch 1 z, Set.mem_iUnion.mpr ⟨1, z, hz, rfl⟩,
          by simp [fractalBranch]; linarith⟩
      · rcases le_total x (3 / 4) with h3 | h3
        · obtain ⟨z, hz, hzx⟩ := ih (4 * x - 2) ⟨by linarith, by linarith⟩
          rw [fstCoordCLM_apply] at hzx
          exact ⟨fractalBranch 2 z, Set.mem_iUnion.mpr ⟨2, z, hz, rfl⟩,
            by simp [fractalBranch]; linarith⟩
        · obtain ⟨z, hz, hzx⟩ := ih (4 * x - 3) ⟨by linarith, by linarith [hx.2]⟩
          rw [fstCoordCLM_apply] at hzx
          exact ⟨fractalBranch 3 z, Set.mem_iUnion.mpr ⟨3, z, hz, rfl⟩,
            by simp [fractalBranch]; linarith⟩

/-- Projection of `fractalSet` onto the second coordinate equals $[0, 1]$ (Section 5,
`paper.tex:954`). -/
theorem fractalSet_proj_snd :
    (fun z : JointSpace 1 1 ↦ z.snd.ofLp 0) '' fractalSet = Set.Icc 0 1 := by
  refine proj_fractalSet_eq_Icc sndCoordCLM
    (fun z hz ↦ (fractalSet_nonempty_closed_emptyInterior_compact.2.2.2.1 hz).2) fun ℓ ↦ ?_
  induction ℓ with
  | zero =>
    intro θ hθ; refine ⟨toJoint 0 (EuclideanSpace.single 0 θ), ?_, by simp⟩
    simp only [fractalStage_zero, mem_ofPred_eq, toJoint_fst, toJoint_snd,
      PiLp.single_apply, ite_true, PiLp.zero_apply]
    exact ⟨⟨le_rfl, zero_le_one⟩, hθ⟩
  | succ ℓ ih =>
    intro θ hθ
    rcases le_total θ (1 / 4) with h1 | h1
    · obtain ⟨z, hz, hzθ⟩ := ih (4 * θ) ⟨by linarith [hθ.1], by linarith⟩
      rw [sndCoordCLM_apply] at hzθ
      exact ⟨fractalBranch 1 z, Set.mem_iUnion.mpr ⟨1, z, hz, rfl⟩,
        by simp [fractalBranch]; linarith⟩
    · rcases le_total θ (2 / 4) with h2 | h2
      · obtain ⟨z, hz, hzθ⟩ := ih (4 * θ - 1) ⟨by linarith, by linarith⟩
        rw [sndCoordCLM_apply] at hzθ
        exact ⟨fractalBranch 3 z, Set.mem_iUnion.mpr ⟨3, z, hz, rfl⟩,
          by simp [fractalBranch]; linarith⟩
      · rcases le_total θ (3 / 4) with h3 | h3
        · obtain ⟨z, hz, hzθ⟩ := ih (4 * θ - 2) ⟨by linarith, by linarith⟩
          rw [sndCoordCLM_apply] at hzθ
          exact ⟨fractalBranch 0 z, Set.mem_iUnion.mpr ⟨0, z, hz, rfl⟩,
            by simp [fractalBranch]; linarith⟩
        · obtain ⟨z, hz, hzθ⟩ := ih (4 * θ - 3) ⟨by linarith, by linarith [hθ.2]⟩
          rw [sndCoordCLM_apply] at hzθ
          exact ⟨fractalBranch 2 z, Set.mem_iUnion.mpr ⟨2, z, hz, rfl⟩,
            by simp [fractalBranch]; linarith⟩

/-- `fractalSet` is not definable in any o-minimal structure on $\mathbb{R}$. -/
theorem not_isDefinableIn_fractalSet (O : Real.OMinimalStructure) :
    ¬ IsDefinableIn O (jointToFin 1 1) fractalSet := by
  intro hdef; rw [isDefinableIn_iff] at hdef
  let π₁ : JointSpace 1 1 → ℝ := fun z ↦ 2 * z.fst.ofLp 0 + z.snd.ofLp 0
  have hπ₁_inf : (π₁ '' fractalSet).Infinite := by
    obtain ⟨p₀, hp₀⟩ := fractalSet_nonempty_closed_emptyInterior_compact.1
    let q₀ := fractalBranch 0 p₀
    have hp₀_st : p₀ ∈ fractalStage 0 := (mem_fractalSet_iff.mp hp₀) 0
    have hq₀_lt : π₁ q₀ < 7 / 3 := by
      have hπp₀ : π₁ p₀ ≤ 3 := by dsimp [π₁]; linarith [hp₀_st.1.2, hp₀_st.2.2]
      have hπq₀ : π₁ q₀ = (2 + π₁ p₀) / 4 := by dsimp [π₁, q₀, fractalBranch]; simp; ring
      linarith
    let w : ℕ → JointSpace 1 1 := fun m ↦ (fractalBranch 2)^[m] q₀
    have hw_step_pt : ∀ m : ℕ, w (m + 1) = fractalBranch 2 (w m) := fun m ↦
      Function.iterate_succ_apply' (fractalBranch 2) m q₀
    have hw_mem : ∀ m : ℕ, w m ∈ fractalSet := fun m ↦ by
      induction m with
      | zero => exact fractalBranch_mem_fractalSet 0 hp₀
      | succ m ih => rw [hw_step_pt m]; exact fractalBranch_mem_fractalSet 2 ih
    have hw_step : ∀ m : ℕ, π₁ (w (m + 1)) = (7 + π₁ (w m)) / 4 := fun m ↦ by
      rw [hw_step_pt m]; dsimp [π₁, fractalBranch]; simp; ring
    have hw_lt : ∀ m : ℕ, π₁ (w m) < 7 / 3 := fun m ↦ by
      induction m with | zero => exact hq₀_lt | succ m ih => rw [hw_step]; linarith
    have hmono : StrictMono (fun m : ℕ ↦ π₁ (w m)) :=
      strictMono_nat_of_lt_succ fun m ↦ by rw [hw_step]; linarith [hw_lt m]
    exact Set.infinite_of_injective_forall_mem hmono.injective fun m ↦ ⟨w m, hw_mem m, rfl⟩
  let P : MvPolynomial (Fin (1 + 2)) ℝ :=
    MvPolynomial.X 0 - (MvPolynomial.C 2 * MvPolynomial.X 1 + MvPolynomial.X 2)
  have hproj_def : O.IsDefinable {x : Fin 1 → ℝ | x 0 ∈ π₁ '' fractalSet} := by
    refine ((hdef.preimage_coord (Fin.natAdd 1)).inter
      (Real.OMinimalStructure.IsDefinable.poly_zero O P)).exists_append.of_eq ?_
    ext x; simp only [mem_ofPred_eq, Set.mem_inter_iff, Set.mem_image, P, map_sub, map_add,
      map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero]
    constructor
    · rintro ⟨y, ⟨z, hz, hzy⟩, hx0⟩
      have hz0 : y 0 = z.fst.ofLp 0 := by
        have h := congrFun hzy 0; rw [Function.comp_apply, Fin.append_right] at h
        rw [← h, ← toJoint_fst_snd z, jointToFin_toJoint]
        exact Fin.append_left z.fst.ofLp z.snd.ofLp 0
      have hz1 : y 1 = z.snd.ofLp 0 := by
        have h := congrFun hzy 1; rw [Function.comp_apply, Fin.append_right] at h
        rw [← h, ← toJoint_fst_snd z, jointToFin_toJoint]
        exact Fin.append_right z.fst.ofLp z.snd.ofLp 0
      have h0 : Fin.append x y (0 : Fin 3) = x 0 := Fin.append_left x y (0 : Fin 1)
      have h1 : Fin.append x y (1 : Fin 3) = y 0 := Fin.append_right x y (0 : Fin 2)
      have h2 : Fin.append x y (2 : Fin 3) = y 1 := Fin.append_right x y (1 : Fin 2)
      rw [h0, h1, h2, hz0, hz1] at hx0; exact ⟨z, hz, hx0.symm⟩
    · rintro ⟨z, hz, hxz⟩
      refine ⟨jointToFin 1 1 z, ⟨⟨z, hz, funext fun i ↦ (Fin.append_right x _ i).symm⟩, ?_⟩⟩
      have h0 : Fin.append x (jointToFin 1 1 z) (0 : Fin 3) = x 0 :=
        Fin.append_left x (jointToFin 1 1 z) (0 : Fin 1)
      have h1 : Fin.append x (jointToFin 1 1 z) (1 : Fin 3) = z.fst.ofLp 0 := by
        rw [show (1 : Fin 3) = Fin.natAdd 1 (0 : Fin 2) from rfl, Fin.append_right,
          ← toJoint_fst_snd z, jointToFin_toJoint]; exact Fin.append_left z.fst.ofLp z.snd.ofLp 0
      have h2 : Fin.append x (jointToFin 1 1 z) (2 : Fin 3) = z.snd.ofLp 0 := by
        rw [show (2 : Fin 3) = Fin.natAdd 1 (1 : Fin 2) from rfl, Fin.append_right,
          ← toJoint_fst_snd z, jointToFin_toJoint]; exact Fin.append_right z.fst.ofLp z.snd.ofLp 0
      rw [h0, h1, h2, ← hxz]
  have hfin : (π₁ '' fractalSet).IsFiniteUnionOfPointsAndIntervals := by
    convert hproj_def.isFiniteUnionOfPointsAndIntervals_fin_one using 1; ext t; simp
  obtain ⟨u, v, huv, hsub⟩ := hfin.infinite_iff_exists_Ioo_subset.mp hπ₁_inf
  have hvol_le := measure_mono (μ := volume) hsub
  rw [volume_rotProj₁_fractalSet, Real.volume_Ioo] at hvol_le
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)).not_ge hvol_le

/-- Scalar preimage-derivative lemma: if $N \subset \mathbb{R}$ has Lebesgue measure zero, then
along any scalar function $h : \mathbb{R} \to \mathbb{R}$, the set of points $t$ with $h(t) \in N$,
$h$ differentiable at $t$, and $h'(t) \neq 0$ has Lebesgue measure zero. -/
private theorem volume_preimage_null_deriv_ne_zero {N : Set ℝ} (hN : volume N = 0) (h : ℝ → ℝ) :
    volume {t : ℝ | h t ∈ N ∧ DifferentiableAt ℝ h t ∧ deriv h t ≠ 0} = 0 := by
  let E : ℕ × ℚ × ℚ → Set ℝ := fun ⟨m, a, b⟩ ↦
    {t ∈ Set.Ioo (a : ℝ) (b : ℝ) |
      h t ∈ N ∧ ∀ s ∈ Set.Ioo (a : ℝ) (b : ℝ), |t - s| ≤ ((m + 1 : ℕ) : ℝ) * |h t - h s|}
  have hcover : {t : ℝ | h t ∈ N ∧ DifferentiableAt ℝ h t ∧ deriv h t ≠ 0} ⊆
      ⋃ idx : ℕ × ℚ × ℚ, E idx := by
    rintro t ⟨htN, hdiff, hne⟩
    have hd_pos : 0 < |deriv h t| := abs_pos.mpr hne
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / |deriv h t|)
    have hm1_gt : 2 / |deriv h t| < ((m + 1 : ℕ) : ℝ) :=
      hm.trans (by exact_mod_cast Nat.lt_succ_self m)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp <|
      (hasDerivAt_iff_isLittleO.mp hdiff.hasDerivAt).bound (half_pos hd_pos)
    obtain ⟨a, _, ha_hi⟩ := exists_rat_btwn (sub_lt_self t hr_pos)
    obtain ⟨b, hb_lo, _⟩ := exists_rat_btwn (lt_add_of_pos_right t hr_pos)
    refine Set.mem_iUnion.mpr ⟨⟨m, a, b⟩, ⟨⟨ha_hi, hb_lo⟩, htN, fun s hs ↦ ?_⟩⟩
    have hs_ball : s ∈ Metric.ball t r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hest : |h s - h t - (s - t) * deriv h t| ≤ (|deriv h t| / 2) * |s - t| := by
      simpa only [mem_ofPred_eq, Real.norm_eq_abs, smul_eq_mul] using hr_sub hs_ball
    have htri : |deriv h t| * |s - t| ≤ |h s - h t| + (|deriv h t| / 2) * |s - t| := calc
      |deriv h t| * |s - t| = |(s - t) * deriv h t| := by rw [abs_mul, mul_comm]
      _ = |(h s - h t) - (h s - h t - (s - t) * deriv h t)| := by ring_nf
      _ ≤ |h s - h t| + |h s - h t - (s - t) * deriv h t| := abs_sub _ _
      _ ≤ |h s - h t| + (|deriv h t| / 2) * |s - t| := by gcongr
    have hhalf : (|deriv h t| / 2) * |t - s| ≤ |h t - h s| := by
      rw [abs_sub_comm t s, abs_sub_comm (h t) (h s)]; linarith
    have hle1 : |t - s| ≤ (2 / |deriv h t|) * |h t - h s| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd_pos]; linarith
    exact hle1.trans (mul_le_mul_of_nonneg_right hm1_gt.le (abs_nonneg _))
  have hE_null : ∀ idx : ℕ × ℚ × ℚ, volume (E idx) = 0 := by
    rintro ⟨m, a, b⟩
    let S := h '' E (m, a, b)
    have hS_null : volume S = 0 := measure_mono_null (by rintro _ ⟨t, ht, rfl⟩; exact ht.2.1) hN
    classical
    let g : ℝ → ℝ := fun y ↦ if hy : y ∈ S then hy.choose else 0
    have hg_mem : ∀ {y : ℝ} (hy : y ∈ S), g y ∈ E (m, a, b) ∧ h (g y) = y := fun hy ↦ by
      simp only [g, hy, ↓reduceDIte]; exact hy.choose_spec
    have hE_inj : Set.InjOn h (E (m, a, b)) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
      have hle := ht₁.2.2 t₂ ht₂.1
      rwa [heq, sub_self, abs_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at hle
    have hE_sub : E (m, a, b) ⊆ g '' S := fun t ht ↦
      ⟨h t, ⟨t, ht, rfl⟩, hE_inj (hg_mem ⟨t, ht, rfl⟩).1 ht (hg_mem ⟨t, ht, rfl⟩).2⟩
    have hlip : LipschitzOnWith ((m + 1 : ℕ) : ℝ≥0) g S := by
      rw [lipschitzOnWith_iff_dist_le_mul]; intro y₁ hy₁ y₂ hy₂
      obtain ⟨hg₁, hh₁⟩ := hg_mem hy₁; obtain ⟨hg₂, hh₂⟩ := hg_mem hy₂
      simpa [Real.dist_eq, hh₁, hh₂] using hg₁.2.2 (g y₂) hg₂.1
    have himg_le : volume (g '' S) ≤ (((m + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) * volume S := by
      rw [← hausdorffMeasure_real]; exact hlip.hausdorffMeasure_image_le zero_le_one
    rw [hS_null, mul_zero] at himg_le
    exact measure_mono_null hE_sub (nonpos_iff_eq_zero.mp himg_le)
  exact measure_mono_null hcover (measure_iUnion_null hE_null)

/-- Along any curve $u : \mathbb{R} \to \mathbb{R}^2$, the set of parameters $t \in [0, 1]$ where
$u(t) \in S$, $u$ is differentiable at $t$, and $\dot{u}(t) \neq 0$ has Lebesgue measure zero
(`[Pauwels 2023, Lemma 6]`, `paper.tex:1179`). -/
theorem ae_deriv_eq_zero_on_fractalSet (u : ℝ → JointSpace 1 1) :
    volume {t ∈ Set.Icc (0 : ℝ) 1 |
      u t ∈ fractalSet ∧ DifferentiableAt ℝ u t ∧ deriv u t ≠ 0} = 0 := by
  let π₁L : JointSpace 1 1 →L[ℝ] ℝ := (2 : ℝ) • fstCoordCLM + sndCoordCLM
  let π₂L : JointSpace 1 1 →L[ℝ] ℝ := fstCoordCLM - (2 : ℝ) • sndCoordCLM
  have hπ₁_eq : (π₁L : JointSpace 1 1 → ℝ) = fun z ↦ 2 * z.fst.ofLp 0 + z.snd.ofLp 0 := rfl
  have hπ₂_eq : (π₂L : JointSpace 1 1 → ℝ) = fun z ↦ z.fst.ofLp 0 - 2 * z.snd.ofLp 0 := rfl
  have hnull₁ := volume_preimage_null_deriv_ne_zero (hπ₁_eq ▸ volume_rotProj₁_fractalSet) (π₁L ∘ u)
  have hnull₂ := volume_preimage_null_deriv_ne_zero (hπ₂_eq ▸ volume_rotProj₂_fractalSet) (π₂L ∘ u)
  refine measure_mono_null ?_ (measure_union_null hnull₁ hnull₂)
  rintro t ⟨_, hut, hdiff, hne⟩
  have hd₁ := π₁L.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
  have hd₂ := π₂L.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
  have hor : π₁L (deriv u t) ≠ 0 ∨ π₂L (deriv u t) ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have h1 : 2 * (deriv u t).fst.ofLp 0 + (deriv u t).snd.ofLp 0 = 0 := hboth.1
    have h2 : (deriv u t).fst.ofLp 0 - 2 * (deriv u t).snd.ofLp 0 = 0 := hboth.2
    rw [← toJoint_zero] at hne
    exact hne (joint11_ext (by simp; linarith) (by simp; linarith))
  rcases hor with h1 | h2
  · exact Or.inl ⟨⟨u t, hut, rfl⟩, hd₁.differentiableAt, hd₁.deriv.symm ▸ h1⟩
  · exact Or.inr ⟨⟨u t, hut, rfl⟩, hd₂.differentiableAt, hd₂.deriv.symm ▸ h2⟩

end FractalConstruction

section CounterexampleObjective

/-- Smooth radial cutoff profile $u \mapsto \mathrm{smoothTransition}(2(1 - u))$. -/
private noncomputable def radialProfile (u : ℝ) : ℝ :=
  Real.smoothTransition (2 * (1 - u))

private lemma contDiff_radialProfile : ContDiff ℝ 2 radialProfile :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))

private lemma radialProfile_nonneg (u : ℝ) : 0 ≤ radialProfile u :=
  Real.smoothTransition.nonneg _

private lemma radialProfile_le_one (u : ℝ) : radialProfile u ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma radialProfile_eq_zero_of_one_le {u : ℝ} (hu : 1 ≤ u) : radialProfile u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma exists_radialProfile_slope :
    ∃ tStar : ℝ, 0 < tStar ∧ tStar < 1 ∧ deriv radialProfile (tStar ^ 2) = -2 := by
  have hdiff : Differentiable ℝ radialProfile := contDiff_radialProfile.differentiable two_ne_zero
  obtain ⟨uStar, ⟨hu_lo, hu_hi⟩, hderiv⟩ :=
    exists_deriv_eq_slope radialProfile (by norm_num : (1 / 2 : ℝ) < 1)
      hdiff.continuous.continuousOn hdiff.differentiableOn
  have hh : radialProfile (1 / 2) = 1 := by dsimp [radialProfile]; norm_num
  have h1 : radialProfile 1 = 0 := by dsimp [radialProfile]; norm_num
  rw [h1, hh] at hderiv
  have hu_pos : 0 < uStar := by linarith
  refine ⟨Real.sqrt uStar, Real.sqrt_pos.mpr hu_pos, ?_, ?_⟩
  · rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt hu_pos.le hu_hi
  · rw [Real.sq_sqrt hu_pos.le]; linarith

private lemma exists_deriv_radialProfile_bound :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ u : ℝ, |deriv radialProfile u| ≤ M₀ := by
  have hcont : Continuous (deriv radialProfile) :=
    contDiff_radialProfile.continuous_deriv one_le_two
  obtain ⟨xMax, _, hxMax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hcont.norm.continuousOn
  refine ⟨|deriv radialProfile xMax|, abs_nonneg _, fun u ↦ ?_⟩
  rcases lt_or_ge u 0 with hu0 | hu0
  · have hev : radialProfile =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) := by
      filter_upwards [gt_mem_nhds hu0] with y hy
      exact Real.smoothTransition.one_of_one_le (by linarith)
    rw [hev.deriv_eq, deriv_const, abs_zero]; exact abs_nonneg _
  · rcases le_or_gt u 1 with hu1 | hu1
    · exact isMaxOn_iff.mp hxMax u ⟨hu0, hu1⟩
    · have hev : radialProfile =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
        filter_upwards [lt_mem_nhds hu1] with y hy
        exact radialProfile_eq_zero_of_one_le hy.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact abs_nonneg _

/-- General Hilbert-space construction of $\bar{g}$ for Claim A.7. -/
private theorem exists_counterex_fn_hilbert {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {S : Set E} (hS_closed : IsClosed S) (hS_int : interior S = ∅) :
    ∃ gBar : E → ℝ,
      Differentiable ℝ gBar ∧ LocallyLipschitz gBar ∧
      (∀ z ∈ S, gBar z = 0) ∧ (∀ z : E, z ∉ S → 0 < gBar z) ∧
      ContDiffOn ℝ 1 gBar Sᶜ ∧ (∀ z ∈ S, gradient gBar z = 0) ∧
      ∀ z ∈ S, Metric.closedBall (0 : E) 1 ⊆ VariationalAnalysis.clarkeGradSubdiff gBar z := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · exact ⟨fun _ ↦ 1, differentiable_const 1, (LipschitzWith.const 1).locallyLipschitz,
      fun _ hz ↦ hz.elim, fun _ _ ↦ zero_lt_one, contDiffOn_const,
      fun _ hz ↦ hz.elim, fun _ hz ↦ hz.elim⟩
  · obtain ⟨f₀, hf₀_supp, hf₀_smooth, _⟩ :=
      (hS_closed.isOpen_compl).exists_contDiff_support_eq (n := 2)
    have hf₀_zero_iff : ∀ z : E, f₀ z = 0 ↔ z ∈ S := fun z ↦ by
      rw [← Function.notMem_support, hf₀_supp, notMem_compl_iff]
    let f₁ : E → ℝ := fun z ↦ (f₀ z) ^ 2
    have hf₁_smooth : ContDiff ℝ 2 f₁ := hf₀_smooth.pow 2
    have hf₁_c1 : ContDiff ℝ 1 f₁ := hf₁_smooth.of_le one_le_two
    have hf₁_diff : Differentiable ℝ f₁ := hf₁_c1.differentiable one_ne_zero
    have hf₁_lip : LocallyLipschitz f₁ := hf₁_c1.locallyLipschitz
    have hf₁_zero : ∀ z ∈ S, f₁ z = 0 := fun z hz ↦ by simp [f₁, (hf₀_zero_iff z).mpr hz]
    have hf₁_pos : ∀ z : E, z ∉ S → 0 < f₁ z := fun z hz ↦
      sq_pos_of_ne_zero (mt (hf₀_zero_iff z).mp hz)
    have hf₁_fderiv_zero : ∀ z ∈ S, HasFDerivAt f₁ 0 z := fun z hz ↦ by
      have hd₀ := (hf₀_smooth.differentiable two_ne_zero z).hasFDerivAt
      simpa [f₁, (hf₀_zero_iff z).mpr hz] using hd₀.pow 2
    obtain ⟨tStar, ht_pos, ht_lt, ht_deriv⟩ := exists_radialProfile_slope
    obtain ⟨M₀, _, hM₀_bound⟩ := exists_deriv_radialProfile_bound
    let cScale : ℝ := 1 / (4 * tStar)
    have hc_pos : 0 < cScale := by positivity
    let B : E → ℝ → E → ℝ := fun c r z ↦ cScale * r * radialProfile (‖z - c‖ ^ 2 / r ^ 2)
    have hB_smooth : ∀ (c : E) {r : ℝ}, 0 < r → ContDiff ℝ 2 (B c r) := fun _ _ _ ↦
      contDiff_const.mul
        (contDiff_radialProfile.comp (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _))
    have hB_nonneg : ∀ (c : E) {r : ℝ}, 0 < r → ∀ z : E, 0 ≤ B c r z := fun _ _ hr _ ↦
      mul_nonneg (mul_nonneg hc_pos.le hr.le) (radialProfile_nonneg _)
    have hB_le : ∀ (c : E) {r : ℝ}, 0 < r → ∀ z : E, B c r z ≤ cScale * r := fun c r hr z ↦ by
      simpa using mul_le_mul_of_nonneg_left (radialProfile_le_one (‖z - c‖ ^ 2 / r ^ 2))
        (mul_nonneg hc_pos.le hr.le)
    have hB_zero_outside : ∀ (c : E) {r : ℝ}, 0 < r → ∀ z : E,
        r ≤ dist z c → B c r z = 0 := fun c r hr z hdist ↦ by
      rw [dist_eq_norm] at hdist
      have h1 : 1 ≤ ‖z - c‖ ^ 2 / r ^ 2 :=
        (one_le_div (sq_pos_of_pos hr)).mpr (pow_le_pow_left₀ hr.le hdist 2)
      simp [B, radialProfile_eq_zero_of_one_le h1]
    have hB_hasFDeriv : ∀ (c : E) {r : ℝ}, 0 < r → ∀ z : E,
        HasFDerivAt (B c r)
          (innerSL ℝ ((cScale * r * deriv radialProfile (‖z - c‖ ^ 2 / r ^ 2) *
            (2 / r ^ 2)) • (z - c))) z := fun c r _ z ↦ by
      have hnsq : HasFDerivAt (fun w : E ↦ ‖w - c‖ ^ 2) ((2 : ℝ) • innerSL ℝ (z - c)) z := by
        simpa [two_smul] using ((hasFDerivAt_id z).sub_const c).norm_sq
      have hquot : HasFDerivAt (fun w : E ↦ ‖w - c‖ ^ 2 / r ^ 2)
          ((2 / r ^ 2) • innerSL ℝ (z - c)) z := by
        simp only [div_eq_inv_mul]; simpa [smul_smul] using hnsq.const_mul (r ^ 2)⁻¹
      have hprof :=
        (contDiff_radialProfile.differentiable two_ne_zero _).hasDerivAt.comp_hasFDerivAt z hquot
      refine (hprof.const_mul (cScale * r)).congr_fderiv ?_
      ext v; simp only [smul_apply, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real]; ring
    have hB_fderiv_bound : ∀ (c : E) {r : ℝ}, 0 < r → ∀ z : E,
        ‖fderiv ℝ (B c r) z‖ ≤ 2 * cScale * M₀ := fun c r hr z ↦ by
      rcases lt_or_ge r ‖z - c‖ with hgt | hle
      · have hopen : IsOpen {w : E | r < ‖w - c‖} :=
          isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
        have hev : B c r =ᶠ[𝓝 z] 0 := by
          filter_upwards [hopen.mem_nhds hgt] with w hw
          exact hB_zero_outside c hr w (dist_eq_norm w c ▸ hw.le)
        rw [hev.fderiv_eq]; simp only [fderiv_zero, Pi.zero_apply, norm_zero]; positivity
      · rw [(hB_hasFDeriv c hr z).fderiv, innerSL_apply_norm, norm_smul, Real.norm_eq_abs]
        calc
          |cScale * r * deriv radialProfile (‖z - c‖ ^ 2 / r ^ 2) * (2 / r ^ 2)| * ‖z - c‖
            = cScale * r * |deriv radialProfile (‖z - c‖ ^ 2 / r ^ 2)| *
                (2 / r ^ 2) * ‖z - c‖ := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc_pos, abs_of_pos hr,
                abs_of_pos (by positivity : 0 < 2 / r ^ 2)]
          _ ≤ cScale * r * M₀ * (2 / r ^ 2) * r := by gcongr; exact hM₀_bound _
          _ = 2 * cScale * M₀ := by field_simp [hr.ne']
    have hB_unit_grad : ∀ (c : E) {r : ℝ}, 0 < r → ∀ v : E, ‖v‖ = 1 →
        HasGradientAt (B c r) v (c - (tStar * r) • v) := fun c r hr v hv ↦ by
      let z := c - (tStar * r) • v
      have hzc : z - c = -(tStar * r) • v := by simp [z]
      have hquot_eq : ‖z - c‖ ^ 2 / r ^ 2 = tStar ^ 2 := by
        rw [hzc, neg_smul, norm_neg, norm_smul, hv, mul_one, Real.norm_of_nonneg (by positivity)]
        field_simp [hr.ne']
      have hg : (cScale * r * deriv radialProfile (‖z - c‖ ^ 2 / r ^ 2) * (2 / r ^ 2)) •
          (z - c) = v := by
        rw [hquot_eq, ht_deriv, hzc, neg_smul, smul_neg, smul_smul, ← neg_smul]
        have hsc : -(cScale * r * (-2) * (2 / r ^ 2) * (tStar * r)) = (1 : ℝ) := by
          dsimp [cScale]; field_simp [hr.ne', ht_pos.ne']; ring
        rw [hsc, one_smul]
      have hfderiv := hB_hasFDeriv c hr z
      rw [hg] at hfderiv; exact hasGradientAt_iff_hasFDerivAt.mpr hfderiv
    obtain ⟨zSeq, hz_notMem, hz_inj, hz_cl, hz_subseq⟩ :=
      exists_seq_compl_accum_eq_space hS_closed hS_int
    have hsep_exists : ∀ k : ℕ, ∃ ε > 0, ∀ j : ℕ, j ≠ k → ε ≤ dist (zSeq k) (zSeq j) := fun k ↦ by
      have hncl : ¬ MapClusterPt (zSeq k) atTop zSeq := fun hcl ↦ hz_notMem k (hz_cl ▸ hcl)
      rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently] at hncl; push Not at hncl
      obtain ⟨δ₀, hδ₀_pos, h_ev⟩ := hncl
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h_ev
      let Sfin := (Finset.range N).erase k
      by_cases hSfin : Sfin.Nonempty
      · let m := Sfin.inf' hSfin fun j ↦ dist (zSeq k) (zSeq j)
        have hm_pos : 0 < m := (Finset.lt_inf'_iff hSfin).mpr fun j hj ↦
          dist_pos.mpr (hz_inj.ne (Finset.ne_of_mem_erase hj).symm)
        refine ⟨min δ₀ m, lt_min hδ₀_pos hm_pos, fun j hjk ↦ ?_⟩
        by_cases hjN : j < N
        · exact (min_le_right _ _).trans
            (Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hjk, Finset.mem_range.mpr hjN⟩))
        · have hge := hN j (Nat.le_of_not_lt hjN)
          rw [Metric.mem_ball, not_lt, dist_comm] at hge; exact (min_le_left _ _).trans hge
      · refine ⟨δ₀, hδ₀_pos, fun j hjk ↦ ?_⟩
        have hjN : N ≤ j := by
          by_contra hlt
          exact hSfin ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_range.mpr (Nat.lt_of_not_ge hlt)⟩⟩
        have hge := hN j hjN; rwa [Metric.mem_ball, not_lt, dist_comm] at hge
    let sep : ℕ → ℝ := fun k ↦ (hsep_exists k).choose
    have hsep_pos : ∀ k : ℕ, 0 < sep k := fun k ↦ (hsep_exists k).choose_spec.1
    have hsep_le : ∀ k j : ℕ, j ≠ k → sep k ≤ dist (zSeq k) (zSeq j) :=
      fun k j hjk ↦ (hsep_exists k).choose_spec.2 j hjk
    let dS : ℕ → ℝ := fun k ↦ Metric.infDist (zSeq k) S
    have hdS_pos : ∀ k : ℕ, 0 < dS k := fun k ↦
      (hS_closed.notMem_iff_infDist_pos hS_ne).mp (hz_notMem k)
    let r : ℕ → ℝ := fun k ↦
      min (min (sep k / 5) (dS k / 4)) (min (dS k ^ 2) (1 / ((k : ℝ) + 1)))
    have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by have := hsep_pos k; have := hdS_pos k; positivity
    have hr_sep : ∀ k : ℕ, r k ≤ sep k / 5 := fun _ ↦ (min_le_left _ _).trans (min_le_left _ _)
    have hr_dS : ∀ k : ℕ, r k ≤ dS k / 4 := fun _ ↦ (min_le_left _ _).trans (min_le_right _ _)
    have hr_dS_sq : ∀ k : ℕ, r k ≤ dS k ^ 2 := fun _ ↦ (min_le_right _ _).trans (min_le_left _ _)
    have hr_inv : ∀ k : ℕ, r k ≤ 1 / ((k : ℝ) + 1) :=
      fun _ ↦ (min_le_right _ _).trans (min_le_right _ _)
    have hdisj_two : ∀ {j k : ℕ}, j ≠ k →
        Disjoint (Metric.closedBall (zSeq j) (2 * r j))
          (Metric.closedBall (zSeq k) (2 * r k)) := fun {j k} hjk ↦ by
      rw [Set.disjoint_left]; intro w hwj hwk; rw [Metric.mem_closedBall] at hwj hwk
      have h1 : 2 * r j ≤ (2 / 5) * dist (zSeq j) (zSeq k) := by
        linarith [hr_sep j, hsep_le j k hjk.symm]
      have h2 : 2 * r k ≤ (2 / 5) * dist (zSeq j) (zSeq k) := by
        have := hsep_le k j hjk; rw [dist_comm] at this; linarith [hr_sep k]
      rw [dist_comm w (zSeq j)] at hwj
      linarith [dist_pos.mpr (hz_inj.ne hjk), dist_triangle (zSeq j) w (zSeq k)]
    let bumpSum : E → ℝ := fun z ↦ ∑' k : ℕ, B (zSeq k) (r k) z
    have hbump_single : ∀ (k : ℕ) {z : E}, z ∈ Metric.closedBall (zSeq k) (2 * r k) →
        bumpSum z = B (zSeq k) (r k) z := fun k {z} hzk ↦
      tsum_eq_single k fun j hjk ↦ hB_zero_outside (zSeq j) (hr_pos j) z <| by
        by_contra hlt; push Not at hlt
        exact Set.disjoint_left.mp (hdisj_two hjk)
          (Metric.mem_closedBall.mpr (by linarith [hr_pos j])) hzk
    have hbump_nonneg : ∀ z : E, 0 ≤ bumpSum z := fun z ↦ by
      by_cases hex : ∃ k : ℕ, z ∈ Metric.closedBall (zSeq k) (2 * r k)
      · obtain ⟨k, hk⟩ := hex; rw [hbump_single k hk]; exact hB_nonneg (zSeq k) (hr_pos k) z
      · push Not at hex
        have hzero : ∀ k : ℕ, B (zSeq k) (r k) z = 0 := fun k ↦ by
          apply hB_zero_outside (zSeq k) (hr_pos k) z
          have hk := hex k; rw [Metric.mem_closedBall, not_le] at hk; linarith [hr_pos k]
        simp [bumpSum, hzero]
    have hbump_zero_on_S : ∀ z ∈ S, bumpSum z = 0 := fun z hz ↦ by
      have hzero : ∀ k : ℕ, B (zSeq k) (r k) z = 0 := fun k ↦ by
        apply hB_zero_outside (zSeq k) (hr_pos k) z
        have hd : dS k ≤ dist (zSeq k) z := Metric.infDist_le_dist_of_mem hz
        rw [dist_comm]; linarith [hr_dS k, hdS_pos k]
      simp [bumpSum, hzero]
    have hbump_fderiv_on_S : ∀ z₀ ∈ S, HasFDerivAt bumpSum (0 : E →L[ℝ] ℝ) z₀ := fun z₀ hz₀ ↦ by
      have hsq_bound : ∀ w : E, |bumpSum w - bumpSum z₀| ≤ (4 * cScale) * ‖w - z₀‖ ^ 2 := fun w ↦ by
        rw [hbump_zero_on_S z₀ hz₀, sub_zero, abs_of_nonneg (hbump_nonneg w)]
        by_cases hex : ∃ k : ℕ, B (zSeq k) (r k) w ≠ 0
        · obtain ⟨k, hk_ne⟩ := hex
          have hdist_lt : dist w (zSeq k) < r k := by
            by_contra hge; push Not at hge; exact hk_ne (hB_zero_outside (zSeq k) (hr_pos k) w hge)
          rw [hbump_single k (Metric.mem_closedBall.mpr (by linarith [hr_pos k]))]
          have hd_le : dS k ≤ 2 * ‖w - z₀‖ := by
            have h1 : dS k ≤ dist (zSeq k) z₀ := Metric.infDist_le_dist_of_mem hz₀
            have h2 := dist_triangle (zSeq k) w z₀
            rw [dist_comm (zSeq k) w, dist_eq_norm w z₀] at h2
            have h3 : r k ≤ dS k / 4 := hr_dS k
            have h4 : 0 < dS k := hdS_pos k
            linarith [hdist_lt]
          calc
            B (zSeq k) (r k) w ≤ cScale * r k := hB_le (zSeq k) (hr_pos k) w
            _ ≤ cScale * dS k ^ 2 := mul_le_mul_of_nonneg_left (hr_dS_sq k) hc_pos.le
            _ ≤ cScale * (2 * ‖w - z₀‖) ^ 2 := by gcongr; exact (hdS_pos k).le
            _ = (4 * cScale) * ‖w - z₀‖ ^ 2 := by ring
        · push Not at hex; simp only [bumpSum, hex, tsum_zero]; positivity
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
      filter_upwards [Metric.ball_mem_nhds (0 : E) (div_pos hε (by positivity : 0 < 4 * cScale))]
        with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      simp only [zero_apply, sub_zero, Real.norm_eq_abs]
      have h1 := hsq_bound (z₀ + h); rw [add_sub_cancel_left] at h1
      have h2 := ((lt_div_iff₀' (by positivity : 0 < 4 * cScale)).mp hh).le
      exact h1.trans (by calc
        (4 * cScale) * ‖h‖ ^ 2 = ((4 * cScale) * ‖h‖) * ‖h‖ := by ring
        _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg h))
    have hbump_local_compl : ∀ z₀ : E, z₀ ∉ S →
        (∃ k₀ : ℕ, bumpSum =ᶠ[𝓝 z₀] B (zSeq k₀) (r k₀)) ∨ bumpSum =ᶠ[𝓝 z₀] 0 := by
      intro z₀ hz₀
      by_cases hex : ∃ k₀ : ℕ, z₀ ∈ Metric.closedBall (zSeq k₀) (r k₀)
      · obtain ⟨k₀, hk₀⟩ := hex; left; refine ⟨k₀, ?_⟩
        filter_upwards [Metric.ball_mem_nhds z₀ (hr_pos k₀)] with w hw
        apply hbump_single k₀; rw [Metric.mem_closedBall] at hk₀ ⊢; rw [Metric.mem_ball] at hw
        exact (dist_triangle w z₀ (zSeq k₀)).trans (by linarith)
      · push Not at hex; right
        have hex_ball : ∃ η > 0, ∀ k : ℕ, ∀ w ∈ Metric.ball z₀ η,
            B (zSeq k) (r k) w = 0 := by
          by_contra hno; push Not at hno
          have hcl : MapClusterPt z₀ atTop zSeq := by
            rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]; intro ε hε
            rw [Filter.frequently_atTop]; intro N
            obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
            let K := max (max N M) 1
            have hne_K : (Finset.range K).Nonempty :=
              ⟨0, Finset.mem_range.mpr (Nat.lt_of_lt_of_le zero_lt_one (le_max_right _ _))⟩
            let gap := (Finset.range K).inf' hne_K fun j ↦ dist z₀ (zSeq j) - r j
            have hgap_pos : 0 < gap := (Finset.lt_inf'_iff hne_K).mpr fun j _ ↦ by
              have hj := hex j; rw [Metric.mem_closedBall, not_le] at hj; linarith
            let η := min (ε / 2) gap
            obtain ⟨k, w, hw_η, hw_ne⟩ := hno η (lt_min (half_pos hε) hgap_pos)
            have hw_rk : dist w (zSeq k) < r k := by
              by_contra hge; push Not at hge
              exact hw_ne (hB_zero_outside (zSeq k) (hr_pos k) w hge)
            have hk_ge_K : K ≤ k := by
              by_contra hlt
              have hgap_le := Finset.inf'_le (fun j ↦ dist z₀ (zSeq j) - r j)
                (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))
              rw [Metric.mem_ball, dist_comm] at hw_η
              linarith [dist_triangle z₀ w (zSeq k), min_le_right (ε / 2) gap]
            have hk_ge_N : N ≤ k := ((le_max_left N M).trans (le_max_left _ 1)).trans hk_ge_K
            have hk_ge_M : M ≤ k := ((le_max_right N M).trans (le_max_left _ 1)).trans hk_ge_K
            have hrk_lt : r k < ε / 2 := by
              have hM_lt : 2 / ε < ((k : ℝ) + 1) :=
                hM.trans_le ((Nat.cast_le.mpr hk_ge_M).trans (by linarith))
              have hinv : 1 / ((k : ℝ) + 1) < ε / 2 := by
                rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1) zero_lt_two]
                have := (div_lt_iff₀ hε).mp hM_lt; nlinarith [hε]
              exact (hr_inv k).trans_lt hinv
            refine ⟨k, hk_ge_N, Metric.mem_ball.mpr ?_⟩
            rw [Metric.mem_ball] at hw_η; rw [dist_comm w (zSeq k)] at hw_rk
            linarith [dist_triangle (zSeq k) w z₀, min_le_left (ε / 2) gap]
          exact hz₀ (hz_cl ▸ hcl)
        obtain ⟨η, hη_pos, hη_zero⟩ := hex_ball
        filter_upwards [Metric.ball_mem_nhds z₀ hη_pos] with w hw; simp [bumpSum, hη_zero _ w hw]
    have hbump_diff : Differentiable ℝ bumpSum := fun z ↦ by
      by_cases hz : z ∈ S
      · exact (hbump_fderiv_on_S z hz).differentiableAt
      · rcases hbump_local_compl z hz with ⟨k₀, hev⟩ | hev
        · exact ((hB_smooth (zSeq k₀) (hr_pos k₀)).differentiable
            two_ne_zero z).congr_of_eventuallyEq hev
        · exact (differentiableAt_const 0).congr_of_eventuallyEq hev
    have hbump_lip : LocallyLipschitz bumpSum := by
      let K : ℝ≥0 := ⟨2 * cScale * M₀, by positivity⟩
      refine (lipschitzWith_of_nnNorm_fderiv_le (C := K) hbump_diff fun z ↦ ?_).locallyLipschitz
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      by_cases hz : z ∈ S
      · rw [(hbump_fderiv_on_S z hz).fderiv, norm_zero]; exact K.2
      · rcases hbump_local_compl z hz with ⟨k₀, hev⟩ | hev
        · rw [hev.fderiv_eq]; exact hB_fderiv_bound (zSeq k₀) (hr_pos k₀) z
        · rw [hev.fderiv_eq]; simp only [fderiv_zero, Pi.zero_apply, norm_zero]; exact K.2
    let gBar : E → ℝ := fun z ↦ f₁ z + bumpSum z
    have hg_diff : Differentiable ℝ gBar := hf₁_diff.add hbump_diff
    have hg_lip : LocallyLipschitz gBar := hf₁_lip.add hbump_lip
    have hg_zero : ∀ z ∈ S, gBar z = 0 := fun z hz ↦ by
      simp [gBar, hf₁_zero z hz, hbump_zero_on_S z hz]
    have hg_pos : ∀ z : E, z ∉ S → 0 < gBar z := fun z hz ↦
      add_pos_of_pos_of_nonneg (hf₁_pos z hz) (hbump_nonneg z)
    have hg_c1 : ContDiffOn ℝ 1 gBar Sᶜ := hf₁_c1.contDiffOn.add fun z hz ↦ by
      apply ContDiffAt.contDiffWithinAt
      rcases hbump_local_compl z hz with ⟨k₀, hev⟩ | hev
      · exact ((hB_smooth (zSeq k₀) (hr_pos k₀)).contDiffAt.of_le
          one_le_two).congr_of_eventuallyEq hev
      · exact contDiffAt_const.congr_of_eventuallyEq hev
    have hg_grad_zero : ∀ z ∈ S, gradient gBar z = 0 := fun z hz ↦ by
      have hfderiv : HasFDerivAt gBar (innerSL ℝ (0 : E)) z := by
        convert (hf₁_fderiv_zero z hz).add (hbump_fderiv_on_S z hz) using 1
        simp only [add_zero, map_zero]
      simpa using (hasGradientAt_iff_hasFDerivAt.mpr hfderiv).gradient
    have hf₁_grad_cont : Continuous (gradient f₁) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf₁_c1.continuous_fderiv one_ne_zero)
    have hf₁_grad_zero : ∀ z ∈ S, gradient f₁ z = 0 := fun z hz ↦ by
      have hfderiv : HasFDerivAt f₁ (innerSL ℝ (0 : E)) z := by simpa using hf₁_fderiv_zero z hz
      simpa using (hasGradientAt_iff_hasFDerivAt.mpr hfderiv).gradient
    have hg_clarke_sphere : ∀ z₀ ∈ S, ∀ v : E, ‖v‖ = 1 →
        v ∈ VariationalAnalysis.clarkeGradSubdiff gBar z₀ := by
      intro z₀ hz₀ v hv
      obtain ⟨φ, hφ_mono, hφ_lim⟩ :
          ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (zSeq ∘ φ) atTop (𝓝 z₀) := by
        rw [← hz_subseq] at hz₀; exact hz₀
      let wSeq : ℕ → E := fun m ↦ zSeq (φ m) - (tStar * r (φ m)) • v
      have hr_tend : Tendsto (fun m : ℕ ↦ r (φ m)) atTop (𝓝 0) :=
        squeeze_zero (fun m ↦ (hr_pos (φ m)).le) (fun m ↦ hr_inv (φ m))
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
      have hw_tend : Tendsto wSeq atTop (𝓝 z₀) := by
        have hsmul : Tendsto (fun m : ℕ ↦ (tStar * r (φ m)) • v) atTop (𝓝 0) := by
          simpa using (hr_tend.const_mul tStar).smul_const v
        simpa [wSeq] using hφ_lim.sub hsmul
      let gSeq : ℕ → E := fun m ↦ gradient f₁ (wSeq m) + v
      have hgSeq_tend : Tendsto gSeq atTop (𝓝 v) := by
        have h1 := hf₁_grad_cont.continuousAt.tendsto.comp hw_tend
        rw [hf₁_grad_zero z₀ hz₀] at h1; simpa [gSeq] using h1.add tendsto_const_nhds
      have hmem : ∀ m : ℕ,
          gSeq m ∈ VariationalAnalysis.clarkeGradSubdiff gBar (wSeq m) := fun m ↦ by
        have hw_in_ball : wSeq m ∈ Metric.ball (zSeq (φ m)) (r (φ m)) := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub_eq : wSeq m - zSeq (φ m) = -(tStar * r (φ m)) • v := by simp [wSeq]
          rw [hsub_eq, neg_smul, norm_neg, norm_smul, hv, mul_one,
            Real.norm_of_nonneg (mul_pos ht_pos (hr_pos (φ m))).le]
          exact mul_lt_of_lt_one_left (hr_pos (φ m)) ht_lt
        let hLoc : E → ℝ := fun z ↦ f₁ z + B (zSeq (φ m)) (r (φ m)) z
        have hev : hLoc =ᶠ[𝓝 (wSeq m)] gBar := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hw_in_ball] with z hz
          rw [Metric.mem_ball] at hz
          simp [gBar, hLoc, hbump_single (φ m)
            (Metric.mem_closedBall.mpr (by linarith [hr_pos (φ m)]))]
        have hhLoc_c1 : ContDiff ℝ 1 hLoc :=
          hf₁_c1.add ((hB_smooth (zSeq (φ m)) (hr_pos (φ m))).of_le one_le_two)
        have hd_sum : HasGradientAt hLoc (gSeq m) (wSeq m) := by
          rw [hasGradientAt_iff_hasFDerivAt, map_add]
          exact (hf₁_diff (wSeq m)).hasGradientAt.hasFDerivAt.add
            (hB_unit_grad (zSeq (φ m)) (hr_pos (φ m)) v hv).hasFDerivAt
        have hstrict := (hhLoc_c1.contDiffAt.hasStrictFDerivAt
          hd_sum.hasFDerivAt one_ne_zero).congr_of_eventuallyEq hev
        rw [hstrict.clarkeGradSubdiff_eq_singleton]; exact Set.mem_singleton _
      exact VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto
        (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp hg_lip z₀)
        hw_tend hgSeq_tend (Filter.Eventually.of_forall hmem)
    refine ⟨gBar, hg_diff, hg_lip, hg_zero, hg_pos, hg_c1, hg_grad_zero, fun z₀ hz₀ u hu ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have hconv := VariationalAnalysis.convex_clarkeGradSubdiff gBar z₀
    rcases eq_or_ne u 0 with rfl | hu_ne
    · obtain ⟨e, he_ne⟩ := exists_ne (0 : E)
      let v := ‖e‖⁻¹ • e
      have hv1 : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr he_ne)]
      simpa using hconv (hg_clarke_sphere z₀ hz₀ v hv1)
        (hg_clarke_sphere z₀ hz₀ (-v) (by rw [norm_neg, hv1]))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    · have hunorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      let v := ‖u‖⁻¹ • u
      have hv1 : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hunorm_pos.ne']
      have hcomb := hconv (hg_clarke_sphere z₀ hz₀ v hv1)
        (hg_clarke_sphere z₀ hz₀ (-v) (by rw [norm_neg, hv1]))
        (by linarith : 0 ≤ (1 + ‖u‖) / 2) (by linarith : 0 ≤ (1 - ‖u‖) / 2) (by ring)
      have heq : ((1 + ‖u‖) / 2) • v + ((1 - ‖u‖) / 2) • (-v) = u := by
        rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
        have hcoef : (1 + ‖u‖) / 2 - (1 - ‖u‖) / 2 = ‖u‖ := by ring
        rw [hcoef, smul_smul, mul_inv_cancel₀ hunorm_pos.ne', one_smul]
      rwa [heq] at hcomb

/-- For every closed set $S \subset \mathbb{R}^\ell$ with empty interior, there exists an
everywhere differentiable, locally Lipschitz function $\bar{g} : \mathbb{R}^\ell \to \mathbb{R}$
vanishing precisely on $S$, positive outside $S$, $C^1$ on $\mathbb{R}^\ell \setminus S$, and
satisfying $\mathcal{B}_c(0, 1) \subseteq \partial^c \bar{g}(z)$ for all $z \in S$
(Claim A.7, `paper.tex:1144–1147`). -/
theorem exists_counterex_fn_of_closed_emptyInterior {ℓ : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin ℓ))} (hS_closed : IsClosed S) (hS_int : interior S = ∅) :
    ∃ gBar : EuclideanSpace ℝ (Fin ℓ) → ℝ,
      Differentiable ℝ gBar ∧ LocallyLipschitz gBar ∧
      (∀ z ∈ S, gBar z = 0) ∧ (∀ z : EuclideanSpace ℝ (Fin ℓ), z ∉ S → 0 < gBar z) ∧
      ContDiffOn ℝ 1 gBar Sᶜ ∧ (∀ z ∈ S, gradient gBar z = 0) ∧
      ∀ z ∈ S, Metric.closedBall (0 : EuclideanSpace ℝ (Fin ℓ)) 1 ⊆
        VariationalAnalysis.clarkeGradSubdiff gBar z := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have hS_empty : S = ∅ := by
      by_contra hne
      obtain ⟨z₀, hz₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have hS_univ : S = Set.univ := Set.eq_univ_iff_forall.mpr fun z ↦ by
        have : z = z₀ := by ext i; exact Fin.elim0 i
        rwa [this]
      have hz₀_mem : z₀ ∈ (∅ : Set (EuclideanSpace ℝ (Fin 0))) := by
        rw [← hS_int, hS_univ, interior_univ]
        exact Set.mem_univ z₀
      exact hz₀_mem.elim
    subst hS_empty
    refine ⟨fun _ ↦ 1, differentiable_const 1,
      fun _ ↦ ⟨0, Set.univ, Filter.univ_mem, fun _ _ _ _ ↦ by simp⟩,
      fun _ h ↦ h.elim, fun _ _ ↦ one_pos, contDiffOn_const, fun _ h ↦ h.elim,
      fun _ h ↦ h.elim⟩
  · have : Nontrivial (EuclideanSpace ℝ (Fin ℓ)) := ⟨⟨0, EuclideanSpace.single ⟨0, hℓ⟩ 1, fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin ℓ) ↦ v.ofLp ⟨0, hℓ⟩) h
      norm_num at this⟩⟩
    exact exists_counterex_fn_hilbert hS_closed hS_int

/-- Specialization of Claim A.7 (`paper.tex:1144–1147`) to `fractalSet` in `JointSpace 1 1`,
yielding an everywhere differentiable, locally Lipschitz, path differentiable objective $F$ with
unit ball inside $\partial^c F(z)$ at every $z \in S$. -/
theorem exists_fractalSet_counterex_fn :
    ∃ F : JointSpace 1 1 → ℝ,
      Differentiable ℝ F ∧ LocallyLipschitz F ∧
      (∀ z ∈ fractalSet, F z = 0) ∧ (∀ z : JointSpace 1 1, z ∉ fractalSet → 0 < F z) ∧
      ContDiffOn ℝ 1 F fractalSetᶜ ∧ (∀ z ∈ fractalSet, gradient F z = 0) ∧
      (∀ z ∈ fractalSet, Metric.closedBall (0 : JointSpace 1 1) 1 ⊆
        VariationalAnalysis.clarkeGradSubdiff F z) ∧
      IsPaperConservativeField F (VariationalAnalysis.clarkeGradSubdiff F) := by
  have : Nontrivial (JointSpace 1 1) := ⟨⟨0, toJoint (EuclideanSpace.single 0 1) 0, fun h ↦ by
    have := congrArg (fun z : JointSpace 1 1 ↦ z.fst.ofLp 0) h; norm_num at this⟩⟩
  obtain ⟨_, hS_closed, hS_int, _, _⟩ := fractalSet_nonempty_closed_emptyInterior_compact
  obtain ⟨F, hF_diff, hF_lip, hF_zero, hF_pos, hF_c1, hF_grad, hF_ball⟩ :=
    exists_counterex_fn_hilbert hS_closed hS_int
  refine ⟨F, hF_diff, hF_lip, hF_zero, hF_pos, hF_c1, hF_grad, hF_ball, ?_⟩
  rw [isPaperConservativeField_iff]
  have hloc_bdd : IsLocallyBoundedMap (VariationalAnalysis.clarkeGradSubdiff F) := by
    rw [isLocallyBoundedMap_iff]
    intro x
    obtain ⟨K, hK⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.mp
      (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp hF_lip x)
    obtain ⟨hK_nn, U₀, hU₀_nhds, hU₀_lip⟩ := VariationalAnalysis.isLocallyLipschitzWithAt_iff.mp hK
    refine ⟨interior U₀, interior_mem_nhds.mpr hU₀_nhds, K, hK_nn, fun y hy d hd ↦ ?_⟩
    exact (VariationalAnalysis.isLocallyLipschitzWithAt_iff.mpr
      ⟨hK_nn, interior U₀, isOpen_interior.mem_nhds hy,
        fun a ha b hb ↦ hU₀_lip a (interior_subset ha) b (interior_subset hb)⟩
      ).norm_le_of_mem_clarkeGradSubdiff hd
  have hgraph : HasClosedGraphMap (VariationalAnalysis.clarkeGradSubdiff F) := by
    rw [hasClosedGraphMap_iff, ← isSeqClosed_iff_isClosed]
    intro pSeq p hp_mem hp_tend
    exact VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto
      (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp hF_lip p.1)
      (continuous_fst.continuousAt.tendsto.comp hp_tend)
      (continuous_snd.continuousAt.tendsto.comp hp_tend)
      (Filter.Eventually.of_forall hp_mem)
  have hne : ∀ x : JointSpace 1 1, (VariationalAnalysis.clarkeGradSubdiff F x).Nonempty :=
    fun x ↦ (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp
      hF_lip x).nonempty_clarkeGradSubdiff
  refine ⟨hF_lip, hloc_bdd, hgraph, hne, fun u v hv hrep ↦ ?_⟩
  have hae_deriv := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt (by norm_num : (0 : ℝ) ≤ 1) hv hrep
  have hbad_null : (volume.restrict (Set.Icc (0 : ℝ) 1))
      {t : ℝ | u t ∈ fractalSet ∧ DifferentiableAt ℝ u t ∧ deriv u t ≠ 0} = 0 := by
    rw [Measure.restrict_apply' measurableSet_Icc]
    have heq : {t : ℝ | u t ∈ fractalSet ∧ DifferentiableAt ℝ u t ∧ deriv u t ≠ 0} ∩
        Set.Icc (0 : ℝ) 1 =
        {t ∈ Set.Icc (0 : ℝ) 1 | u t ∈ fractalSet ∧ DifferentiableAt ℝ u t ∧ deriv u t ≠ 0} := by
      ext t; simp [and_comm]
    exact heq ▸ ae_deriv_eq_zero_on_fractalSet u
  have hae_good : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ¬ (u t ∈ fractalSet ∧ DifferentiableAt ℝ u t ∧ deriv u t ≠ 0) :=
    ae_iff.mpr (by simpa using hbad_null)
  filter_upwards [hae_deriv, hae_good] with t ht_deriv ht_good d hd
  by_cases hut : u t ∈ fractalSet
  · have hv0 : v t = 0 := by
      by_contra hv_ne
      exact ht_good ⟨hut, ht_deriv.differentiableAt, ht_deriv.deriv.symm ▸ hv_ne⟩
    have hcomp := (hF_diff (u t)).hasFDerivAt.comp_hasDerivAt t ht_deriv
    rw [hv0, map_zero] at hcomp; rw [hv0, inner_zero_left]; exact hcomp
  · have hc1_at : ContDiffAt ℝ 1 F (u t) := hF_c1.contDiffAt (hS_closed.isOpen_compl.mem_nhds hut)
    have hstrict := hc1_at.hasStrictFDerivAt
      (hF_diff (u t)).hasGradientAt.hasFDerivAt one_ne_zero
    rw [hstrict.clarkeGradSubdiff_eq_singleton, Set.mem_singleton_iff] at hd; rw [hd]
    have hcomp := hstrict.hasFDerivAt.comp_hasDerivAt t ht_deriv
    simpa [innerSL_apply_apply, real_inner_comm] using hcomp

end CounterexampleObjective

section MainCounterexample

/-- Failure of conservativity of the adjoint state method output map $D_f$ without o-minimal
definability (Claim 5.1): there exists a locally Lipschitz, everywhere differentiable,
path differentiable objective $F : \mathbb{R}^2 \to \mathbb{R}$ ($C^1$ outside `fractalSet`), not
definable in any o-minimal structure, such that with smooth constraint $G(x, \theta) = x^2 - 4$,
Assumptions 4.4(ii) (RCQ/MFCQ) and 4.4(iii) (nonempty locally bounded primal solutions) hold, yet
$D_f$ is not a conservative field for the value function $f$. -/
theorem exists_nondefinable_asm_counterexample :
    ∃ F : JointSpace 1 1 → ℝ,
      let G : JointSpace 1 1 → EuclideanSpace ℝ (Fin 1) :=
        fun z ↦ EuclideanSpace.single 0 ((z.fst.ofLp 0) ^ 2 - 4)
      let P : ParamConicProgram 1 1 1 :=
        { objF := F, conC := G, coneK := nonposOrthant 1 }
      let P_nlp : ParamNLP 1 1 1 0 :=
        { objF := F, ineqG := G, eqH := 0 }
      LocallyLipschitz F ∧
      (∀ O : Real.OMinimalStructure, ¬ IsDefinableFunIn O (jointToFin 1 1) F) ∧
      Differentiable ℝ F ∧
      IsPaperConservativeField F (VariationalAnalysis.clarkeGradSubdiff F) ∧
      ContDiffOn ℝ 1 F fractalSetᶜ ∧
      ContDiff ℝ 1 G ∧
      ¬ IsPaperConservativeField P.valueFun
          (P.asmOutputSet (VariationalAnalysis.clarkeGradSubdiff F)) ∧
      (∀ θ x, x ∈ P.feasibleSet θ → P.HasRCQ x θ) ∧
      (∀ θ x, P_nlp.IsFeasible x θ → P_nlp.HasMFCQ x θ) ∧
      (∀ θ, (P.primalSol θ).Nonempty) ∧
      IsLocallyBoundedMap P.primalSol := by
  obtain ⟨F, hF_diff, hF_lip, hF_zero, hF_pos, hF_c1, _, hF_ball, hF_cons⟩ :=
    exists_fractalSet_counterex_fn
  have hF_nonneg : ∀ z : JointSpace 1 1, 0 ≤ F z := fun z ↦ by
    by_cases hz : z ∈ fractalSet
    · exact (hF_zero z hz).ge
    · exact (hF_pos z hz).le
  have hF_zero_iff : ∀ z : JointSpace 1 1, F z = 0 ↔ z ∈ fractalSet := fun z ↦
    ⟨fun h ↦ by by_contra hz; exact (hF_pos z hz).ne' h, hF_zero z⟩
  refine ⟨F, ?_⟩
  intro G P P_nlp
  have hnot_def : ∀ O : Real.OMinimalStructure, ¬ IsDefinableFunIn O (jointToFin 1 1) F := by
    intro O hdef
    rw [isDefinableFunIn_iff] at hdef
    have hzero_set : O.IsDefinable {v : Fin 2 → ℝ | F ((jointToFin 1 1).symm v) = 0} := by
      refine (hdef.inter (Real.OMinimalStructure.IsDefinable.poly_zero O
        (MvPolynomial.X (Fin.last 2)))).exists_snoc.of_eq ?_
      ext v
      simp only [mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ, true_and, Fin.init_snoc,
        Fin.snoc_last, MvPolynomial.eval_X]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ h1.symm.trans h2, fun h ↦ ⟨0, h.symm, rfl⟩⟩
    have himg : {v : Fin 2 → ℝ | F ((jointToFin 1 1).symm v) = 0} =
        jointToFin 1 1 '' fractalSet := by
      ext v
      simp only [mem_ofPred_eq, hF_zero_iff, Set.mem_image]
      exact ⟨fun hv ↦ ⟨(jointToFin 1 1).symm v, hv, (jointToFin 1 1).apply_symm_apply v⟩,
        by rintro ⟨z, hz, rfl⟩; simpa using hz⟩
    rw [himg, ← isDefinableIn_iff] at hzero_set
    exact not_isDefinableIn_fractalSet O hzero_set
  have hG_eq : G = fun z ↦ singleZeroCLM ((fstCoordCLM z) ^ 2 - 4) := by
    ext z i; fin_cases i; simp [G]
  have hG_c1 : ContDiff ℝ 1 G :=
    hG_eq ▸ singleZeroCLM.contDiff.comp ((fstCoordCLM.contDiff.pow 2).sub contDiff_const)
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hsq_fderiv : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 1) ↦ (x'.ofLp 0) ^ 2 - 4)
        ((2 * x.ofLp 0) • proj0) x := fun x ↦ by
    have hm : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 1) ↦ (proj0 x') ^ 2 - 4)
        (((2 : ℕ) • proj0 x ^ (2 - 1)) • proj0) x := (proj0.hasFDerivAt.pow 2).sub_const 4
    exact hm.congr_fderiv (by ext u; simp [proj0])
  have hpartX : ∀ (x θ : EuclideanSpace ℝ (Fin 1)),
      partialFDerivX G x θ =
        (2 * x.ofLp 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    intro x θ
    rw [partialFDerivX_def]
    have heq : (fun x' ↦ G (toJoint x' θ)) =
        singleZeroCLM ∘ fun x' : EuclideanSpace ℝ (Fin 1) ↦ (x'.ofLp 0) ^ 2 - 4 := by
      ext x' i; fin_cases i; simp [G]
    rw [heq, (singleZeroCLM.hasFDerivAt.comp x (hsq_fderiv x)).fderiv]
    ext u i; fin_cases i; simp [proj0]
  have hfeas_iff : ∀ (θ x : EuclideanSpace ℝ (Fin 1)),
      x ∈ P.feasibleSet θ ↔ x.ofLp 0 ∈ Set.Icc (-2 : ℝ) 2 := by
    intro θ x
    rw [ParamConicProgram.mem_feasibleSet_iff]
    change G (toJoint x θ) ∈ nonposOrthant 1 ↔ _
    rw [mem_nonposOrthant_iff]
    refine ⟨fun h ↦ ?_, fun ⟨hlo, hhi⟩ i ↦ ?_⟩
    · have h0 := h 0; simp only [G, toJoint_fst, PiLp.single_apply, ite_true] at h0
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [Subsingleton.elim i 0]; simp only [G, toJoint_fst, PiLp.single_apply, ite_true]; nlinarith
  have hrcq : ∀ θ x, x ∈ P.feasibleSet θ → P.HasRCQ x θ := by
    intro θ x hx; rw [ParamConicProgram.hasRCQ_iff]
    refine ⟨ParamConicProgram.mem_feasibleSet_iff.mp hx, fun lam hlam hcomp hadj ↦ ?_⟩
    rw [hpartX x θ, map_smulₛₗ, ContinuousLinearMap.adjoint_id,
      RCLike.conj_to_real, smul_apply, ContinuousLinearMap.id_apply] at hadj
    have hcomp0 : ((x.ofLp 0) ^ 2 - 4) * lam.ofLp 0 = 0 := by
      change ⟪G (toJoint x θ), lam⟫_ℝ = 0 at hcomp
      rw [PiLp.inner_apply] at hcomp; simpa [G, mul_comm] using hcomp
    have hadj0 : 2 * x.ofLp 0 * lam.ofLp 0 = 0 := by
      simpa [mul_assoc] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hadj
    exact eucl1_ext (by
      rcases mul_eq_zero.mp hadj0 with hx0 | hl0
      · have hx_zero : x.ofLp 0 = 0 := by linarith
        rw [hx_zero] at hcomp0; norm_num at hcomp0; exact hcomp0
      · exact hl0)
  have hmfcq : ∀ θ x, P_nlp.IsFeasible x θ → P_nlp.HasMFCQ x θ := by
    intro θ x hx; rw [ParamNLP.hasMFCQ_iff]
    refine ⟨hx, fun lam mu _ hsum ↦ ⟨Subsingleton.elim mu 0, fun i hi ↦ ?_⟩⟩
    rw [Subsingleton.elim i 0] at hi ⊢; rw [ParamNLP.mem_activeSet_iff] at hi
    have hx_sq : (x.ofLp 0) ^ 2 - 4 = 0 := by
      change (G (toJoint x θ)).ofLp 0 = 0 at hi; simpa [G] using hi
    have hgrad_i : partialGradX (fun z ↦ (P_nlp.ineqG z).ofLp 0) x θ =
        EuclideanSpace.single 0 (2 * x.ofLp 0) := by
      rw [partialGradX_def]
      have hfd : HasFDerivAt (fun x' ↦ (P_nlp.ineqG (toJoint x' θ)).ofLp 0)
          (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (2 * x.ofLp 0))) x := by
        have heq : (fun x' : EuclideanSpace ℝ (Fin 1) ↦ (P_nlp.ineqG (toJoint x' θ)).ofLp 0) =
            fun x' ↦ (x'.ofLp 0) ^ 2 - 4 := by
          ext x'; change (G (toJoint x' θ)).ofLp 0 = _; simp [G]
        rw [heq]
        exact (hsq_fderiv x).congr_fderiv (by ext u; simp [proj0, PiLp.inner_apply]; ring)
      exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
    have hadj_mu : (partialFDerivX P_nlp.eqH x θ).adjoint mu = 0 := by
      rw [Subsingleton.elim mu 0, map_zero]
    have hact0 : (0 : Fin 1) ∈ P_nlp.activeSet x θ := ParamNLP.mem_activeSet_iff.mpr hi
    rw [hadj_mu, add_zero, Fin.sum_univ_one] at hsum; simp only [hact0, ↓reduceIte, hgrad_i] at hsum
    have hsum0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hsum
    simp only [PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, PiLp.zero_apply] at hsum0
    have hx_ne : 2 * x.ofLp 0 ≠ 0 := fun h0 ↦ by nlinarith [hx_sq]
    exact (mul_eq_zero.mp hsum0).resolve_right hx_ne
  have hprimal_ne : ∀ θ : EuclideanSpace ℝ (Fin 1), (P.primalSol θ).Nonempty := fun θ ↦ by
    have hfeas_eq : P.feasibleSet θ = singleZeroCLM '' Set.Icc (-2 : ℝ) 2 := by
      ext x; rw [hfeas_iff]
      exact ⟨fun hx ↦ ⟨x.ofLp 0, hx, eucl1_ext (by simp)⟩,
        by rintro ⟨t, ht, rfl⟩; simpa using ht⟩
    have hcomp_feas : IsCompact (P.feasibleSet θ) :=
      hfeas_eq ▸ isCompact_Icc.image singleZeroCLM.continuous
    have hne_feas : (P.feasibleSet θ).Nonempty :=
      hfeas_eq ▸ ⟨0, 0, ⟨by norm_num, by norm_num⟩, by simp⟩
    have hobj_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ F (toJoint x θ)) :=
      hF_lip.continuous.comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
          (continuous_id.prodMk continuous_const))
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hcomp_feas.exists_isMinOn hne_feas hobj_cont.continuousOn
    exact ⟨x₀, ParamConicProgram.mem_primalSol_iff.mpr ⟨hx₀_mem, isMinOn_iff.mp hx₀_min⟩⟩
  have hprimal_bdd : IsLocallyBoundedMap P.primalSol := by
    rw [isLocallyBoundedMap_iff]
    refine fun _ ↦ ⟨Set.univ, Filter.univ_mem, 2, by norm_num, fun _ _ x hx ↦ ?_⟩
    rw [norm_eucl1, abs_le]; exact (hfeas_iff _ x).mp (ParamConicProgram.mem_primalSol_iff.mp hx).1
  have hval_and_asm : ∀ θ : EuclideanSpace ℝ (Fin 1), θ.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 →
      P.valueFun θ = 0 ∧
        ∀ u : EuclideanSpace ℝ (Fin 1), u.ofLp 0 ∈ Set.Icc (-1 : ℝ) 1 →
          u ∈ P.asmOutputSet (VariationalAnalysis.clarkeGradSubdiff F) θ := by
    intro θ hθ
    have hθ_mem : θ.ofLp 0 ∈ (fun z : JointSpace 1 1 ↦ z.snd.ofLp 0) '' fractalSet :=
      fractalSet_proj_snd.symm ▸ hθ
    obtain ⟨z₀, hz₀_S, hz₀_snd⟩ := hθ_mem
    have htoJ : toJoint z₀.fst θ = z₀ := joint11_ext rfl hz₀_snd.symm
    have hx₀_Icc := (fractalSet_nonempty_closed_emptyInterior_compact.2.2.2.1 hz₀_S).1
    have hx₀_feas : z₀.fst ∈ P.feasibleSet θ :=
      (hfeas_iff θ z₀.fst).mpr ⟨by linarith [hx₀_Icc.1], by linarith [hx₀_Icc.2]⟩
    have hx₀_sol : z₀.fst ∈ P.primalSol θ := ParamConicProgram.mem_primalSol_iff.mpr
      ⟨hx₀_feas, fun x' _ ↦ by
        change F (toJoint z₀.fst θ) ≤ F (toJoint x' θ)
        rw [htoJ, hF_zero z₀ hz₀_S]; exact hF_nonneg _⟩
    have hval0 : P.valueFun θ = 0 := by
      rw [P.valueFun_eq_of_mem_primalSol hx₀_sol]
      change F (toJoint z₀.fst θ) = 0; rw [htoJ]; exact hF_zero z₀ hz₀_S
    refine ⟨hval0, fun u hu ↦ ParamConicProgram.mem_asmOutputSet_iff.mpr ⟨z₀.fst, 0, ?_, ?_⟩⟩
    · rw [ParamConicProgram.mem_primalDualSol_iff]
      refine ⟨hx₀_sol, ParamConicProgram.mem_multMap_iff.mpr ⟨zero_mem _, inner_zero_left _, ?_⟩⟩
      have h0_part : (0 : EuclideanSpace ℝ (Fin 1)) ∈
          partialField (VariationalAnalysis.clarkeGradSubdiff F) z₀.fst θ :=
        mem_partialField_iff.mpr ⟨0, by
          rw [toJoint_zero, htoJ]
          exact hF_ball z₀ hz₀_S (Metric.mem_closedBall_self zero_le_one)⟩
      change (0 : EuclideanSpace ℝ (Fin 1)) ∈
        convexHull ℝ (partialField (VariationalAnalysis.clarkeGradSubdiff F) z₀.fst θ) +
          {(partialFDerivX P.conC z₀.fst θ).adjoint 0}
      rw [map_zero]; exact ⟨0, subset_convexHull ℝ _ h0_part, 0, Set.mem_singleton 0, add_zero 0⟩
    · rw [map_zero]
      have hu_ball : toJoint (0 : EuclideanSpace ℝ (Fin 1)) u ∈
          Metric.closedBall (0 : JointSpace 1 1) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖toJoint (0 : EuclideanSpace ℝ (Fin 1)) u‖ ^ 2 ≤ 1 := by
          rw [norm_toJoint_sq, norm_zero, norm_eucl1]
          nlinarith [sq_abs (u.ofLp 0), hu.1, hu.2]
        exact nonneg_le_nonneg_of_sq_le_sq zero_le_one (by nlinarith [hsq])
      have hu_clarke : toJoint (0 : EuclideanSpace ℝ (Fin 1)) u ∈
          VariationalAnalysis.clarkeGradSubdiff F (toJoint z₀.fst θ) :=
        htoJ.symm ▸ hF_ball z₀ hz₀_S hu_ball
      exact ⟨toJoint 0 u, subset_convexHull ℝ _ hu_clarke, 0, Set.mem_singleton 0, add_zero _⟩
  have hnot_cons : ¬ IsPaperConservativeField P.valueFun
      (P.asmOutputSet (VariationalAnalysis.clarkeGradSubdiff F)) := by
    intro hcons; rw [isPaperConservativeField_iff] at hcons
    let γ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ EuclideanSpace.single 0 t
    let v : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
    have hrep : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = γ 0 + ∫ s in (0 : ℝ)..t, v s := fun t _ ↦ by
      dsimp only [v]; rw [intervalIntegral.integral_const]; exact eucl1_ext (by simp [γ])
    have hae := hcons.2.2.2.2 γ v intervalIntegrable_const hrep
    have hpos_meas : (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Ioo (0 : ℝ) 1) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_self_of_subset_left Set.Ioo_subset_Icc_self, Real.volume_Ioo]
      norm_num
    have hex_t : ∃ t ∈ Set.Ioo (0 : ℝ) 1,
        ∀ d ∈ P.asmOutputSet (VariationalAnalysis.clarkeGradSubdiff F) (γ t),
          HasDerivAt (P.valueFun ∘ γ) ⟪v t, d⟫_ℝ t := by
      by_contra hno; push Not at hno
      refine hpos_meas (measure_mono_null (fun t ht ↦ ?_) (ae_iff.mp hae))
      intro h_all; obtain ⟨d, hd_mem, hd_not⟩ := hno t ht; exact hd_not (h_all d hd_mem)
    obtain ⟨t₀, ht₀, hd_at⟩ := hex_t
    have hev0 : P.valueFun ∘ γ =ᶠ[𝓝 t₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht₀] with s hs
      exact (hval_and_asm (γ s) (by simpa [γ] using Set.Ioo_subset_Icc_self hs)).1
    have hderiv0 := (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hev0
    let d₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hd₁_mem := (hval_and_asm (γ t₀) (by simpa [γ] using Set.Ioo_subset_Icc_self ht₀)).2 d₁
      (by simp [d₁])
    have hderiv1 : HasDerivAt (P.valueFun ∘ γ) 1 t₀ := by
      have h := hd_at d₁ hd₁_mem
      have hinn : ⟪v t₀, d₁⟫_ℝ = 1 := by simp [v, d₁]
      rwa [hinn] at h
    exact one_ne_zero (hderiv1.unique hderiv0)
  exact ⟨hF_lip, hnot_def, hF_diff, hF_cons, hF_c1, hG_c1, hnot_cons, hrcq, hmfcq,
    hprimal_ne, hprimal_bdd⟩

end MainCounterexample

end Papers.arxiv_2603_26503
