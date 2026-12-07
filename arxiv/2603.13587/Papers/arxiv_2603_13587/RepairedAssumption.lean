module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Feng, Jianfeng Lu, "State-space models
   through the lens of ensemble control", arXiv:2603.13587v1, https://arxiv.org/abs/2603.13587.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13587.Defs

/-!
# Repaired Structural Assumptions for Problem $(\mathbf{PS})$ (Assumption 2.1)

Defines `SSMRepairedAssumption`, the sharp repaired version of Assumption 2.1 (`main.tex:269-305`)
that closes the Section 2.3 regularity gap (`main.tex:362, 368, 464`):
1. In Assumption 2.1(6c), equicontinuity of `D_u A` and `D_u B` in `t` is restricted from the
   open ambient neighborhood `ΩTilde × U` to the compact ensemble set `ΩSet × U`.
2. In Assumption 2.1(7), operator-norm continuity of `∂_ω A` and `∂_ω B` in `(t, ω, u)` is
   replaced by strong joint continuity `(t, ω, u, h) ↦ ∂_ω[h]`, local uniform operator-norm
   bounds on `ΩTilde`, and uniform operator-norm bounds on `ΩSet`.

Literal `SSMMainAssumption` embeds into `SSMRepairedAssumption` via `SSMMainAssumption.toRepaired`,
and current-value models satisfying `IsCurrentValRegular` (including `linearSSMProblem` and `s6`)
also satisfy `SSMRepairedAssumption`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2603.13587v1`):
Assumption 2.1 (`main.tex:269-305`) and Section 2.3 (`main.tex:358-465`).
-/

public section

namespace Papers.arxiv_2603_13587

open Filter Function MeasureTheory Set
open scoped Topology NNReal ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

/-- Sharp repaired structural and regularity assumptions (1)–(8) on problem $(\mathbf{PS})$:
restricts Assumption 2.1(6c) (`equicont_du`) to compact `ΩSet × U` and replaces Assumption 2.1(7)'s
operator-norm continuity in `t` with strong directional continuity `(t, ω, u, h) ↦ ∂_ω[h]`,
local uniform operator-norm boundedness on `ΩTilde`, and `BddAbove` on `ΩSet`. -/
structure SSMRepairedAssumption {n m d d' : ℕ} (S : SSMProblem n m d d')
    (M_out M_A M_B : ℝ) : Prop where
  /-- (1) $\tilde{\Omega}$ is bounded and open, and $\Omega$ is compact and convex. -/
  isOpen_tilde : IsOpen S.ΩTilde
  isBounded_tilde : Bornology.IsBounded S.ΩTilde
  isCompact_omega : IsCompact S.ΩSet
  convex_omega : Convex ℝ S.ΩSet
  /-- (2) $\Omega'$ is compact and bounded by $M_{\Omega'} > 0$. -/
  isCompact_out : IsCompact S.ΩOut
  hM_out_pos : 0 < M_out
  bound_out : ∀ ω' ∈ S.ΩOut, ‖ω'‖ ≤ M_out
  /-- (3) $\mathcal{F}$ and $x_0$ are $C^1$ Fréchet differentiable on $\tilde{\Omega}$. -/
  contDiff_F : ContDiffOn ℝ 1 S.FTarget S.ΩTilde
  contDiff_x0 : ContDiffOn ℝ 1 S.x₀ S.ΩTilde
  /-- (4) $U$ is nonempty, convex, and compact in $\mathbb{R}^m$. -/
  nonempty_U : S.U.Nonempty
  convex_U : Convex ℝ S.U
  isCompact_U : IsCompact S.U
  /-- (5) $A$ and $B$ are jointly continuous on $[0, T] \times \tilde{\Omega} \times U$ and bounded
  by $M_A, M_B > 0$. -/
  continuous_A : ContinuousOn
    (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
      S.A p.1 p.2.1 p.2.2)
    (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)
  continuous_B : ContinuousOn
    (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
      S.B p.1 p.2.1 p.2.2)
    (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)
  hM_A_pos : 0 < M_A
  hM_B_pos : 0 < M_B
  bound_A : ∀ t ∈ Icc 0 S.T, ∀ ω ∈ S.ΩTilde, ∀ u ∈ S.U, ‖S.A t ω u‖ ≤ M_A
  bound_B : ∀ t ∈ Icc 0 S.T, ∀ ω ∈ S.ΩTilde, ∀ u ∈ S.U, ‖S.B t ω u‖ ≤ M_B
  /-- (6a) $A(t, \omega; \cdot)$ and $B(t, \omega; \cdot)$ are $C^2$ on an open neighborhood of $U$
  with jointly continuous first and second $u$-derivatives on $[0, T] \times \tilde{\Omega} \times
  U$. -/
  exists_open_contDiff_u : ∃ V_U : Set (EuclideanSpace ℝ (Fin m)),
    IsOpen V_U ∧ S.U ⊆ V_U ∧
      ∀ t ∈ Icc 0 S.T, ∀ ω ∈ S.ΩTilde,
        ContDiffOn ℝ 2 (fun u ↦ S.A t ω u) V_U ∧ ContDiffOn ℝ 2 (fun u ↦ S.B t ω u) V_U
  continuous_duA : ContinuousOn
    (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
      fderiv ℝ (fun u ↦ S.A p.1 p.2.1 u) p.2.2)
    (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)
  continuous_duB : ContinuousOn
    (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
      fderiv ℝ (fun u ↦ S.B p.1 p.2.1 u) p.2.2)
    (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)
  continuous_d2uA : ContinuousOn
    (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
      iteratedFDeriv ℝ 2 (fun u ↦ S.A p.1 p.2.1 u) p.2.2)
    (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)
  continuous_d2uB : ContinuousOn
    (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
      iteratedFDeriv ℝ 2 (fun u ↦ S.B p.1 p.2.1 u) p.2.2)
    (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)
  /-- (6b) Finiteness of the operator-norm suprema $G_A, G_B, H_A, H_B$. -/
  bddAbove_duA : BddAbove
    ((fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
      ‖fderiv ℝ (fun u ↦ S.A p.1 p.2.1 u) p.2.2‖) '' (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U))
  bddAbove_duB : BddAbove
    ((fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
      ‖fderiv ℝ (fun u ↦ S.B p.1 p.2.1 u) p.2.2‖) '' (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U))
  bddAbove_d2uA : BddAbove
    ((fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
      ‖iteratedFDeriv ℝ 2 (fun u ↦ S.A p.1 p.2.1 u) p.2.2‖) '' (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U))
  bddAbove_d2uB : BddAbove
    ((fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
      ‖iteratedFDeriv ℝ 2 (fun u ↦ S.B p.1 p.2.1 u) p.2.2‖) '' (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U))
  /-- (6c') Equicontinuity of $D_u A$ and $D_u B$ in $t \in [0, T]$ uniformly over the compact
  ensemble set $\Omega \times U$. -/
  equicont_du : ∃ θ_A θ_B : ℝ → ℝ,
    IsModulusOfContinuity θ_A ∧ IsModulusOfContinuity θ_B ∧
      (∀ t ∈ Icc 0 S.T, ∀ s ∈ Icc 0 S.T, ∀ ω ∈ S.ΩSet, ∀ u ∈ S.U,
        ‖fderiv ℝ (fun v ↦ S.A t ω v) u - fderiv ℝ (fun v ↦ S.A s ω v) u‖ ≤ θ_A |t - s|) ∧
      (∀ t ∈ Icc 0 S.T, ∀ s ∈ Icc 0 S.T, ∀ ω ∈ S.ΩSet, ∀ u ∈ S.U,
        ‖fderiv ℝ (fun v ↦ S.B t ω v) u - fderiv ℝ (fun v ↦ S.B s ω v) u‖ ≤ θ_B |t - s|)
  /-- (7') Fréchet differentiability of $A$ and $B$ in $\omega \in \tilde{\Omega}$ with strong
  joint directional continuity `(t, ω, u) ↦ ∂_ω[h]`, local operator-norm bounds on $\tilde{\Omega}$,
  and uniform operator-norm bounds on $\Omega$. -/
  differentiable_omega_A : ∀ t ∈ Icc 0 S.T, ∀ ω ∈ S.ΩTilde, ∀ u ∈ S.U,
    DifferentiableAt ℝ (fun ω' ↦ S.A t ω' u) ω
  differentiable_omega_B : ∀ t ∈ Icc 0 S.T, ∀ ω ∈ S.ΩTilde, ∀ u ∈ S.U,
    DifferentiableAt ℝ (fun ω' ↦ S.B t ω' u) ω
  continuous_domega_apply_A :
    ∀ h_dir : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)),
      ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin m) ↦ fderiv ℝ (fun ω' ↦ S.A p.1 ω' p.2.2) p.2.1 h_dir)
        (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)
  continuous_domega_apply_B :
    ∀ h_dir : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)),
      ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin m) ↦ fderiv ℝ (fun ω' ↦ S.B p.1 ω' p.2.2) p.2.1 h_dir)
        (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)
  locally_bdd_domega_A : ∀ ω ∈ S.ΩTilde, ∃ δ > 0, Metric.ball ω δ ⊆ S.ΩTilde ∧
    ∃ C ≥ 0, ∀ t ∈ Icc 0 S.T, ∀ ω' ∈ Metric.ball ω δ, ∀ u ∈ S.U,
      ‖fderiv ℝ (fun η ↦ S.A t η u) ω'‖ ≤ C
  locally_bdd_domega_B : ∀ ω ∈ S.ΩTilde, ∃ δ > 0, Metric.ball ω δ ⊆ S.ΩTilde ∧
    ∃ C ≥ 0, ∀ t ∈ Icc 0 S.T, ∀ ω' ∈ Metric.ball ω δ, ∀ u ∈ S.U,
      ‖fderiv ℝ (fun η ↦ S.B t η u) ω'‖ ≤ C
  bddAbove_domega_omega_A : BddAbove
    ((fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
      ‖fderiv ℝ (fun ω' ↦ S.A p.1 ω' p.2.2) p.2.1‖) '' (Icc 0 S.T ×ˢ S.ΩSet ×ˢ S.U))
  bddAbove_domega_omega_B : BddAbove
    ((fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
      ‖fderiv ℝ (fun ω' ↦ S.B p.1 ω' p.2.2) p.2.1‖) '' (Icc 0 S.T ×ˢ S.ΩSet ×ˢ S.U))
  /-- (8) Full column rank of the readout matrix $C \in \mathbb{R}^{d' \times n}$ ($d' \ge n$). -/
  dim_le_out : n ≤ d'
  injective_C : Function.Injective (Matrix.toEuclideanLin S.C)

private lemma exists_ball_bound_of_continuousOn {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {E : Type*} [NormedAddCommGroup E]
    (hOpen : IsOpen S.ΩTilde) (hU : IsCompact S.U)
    {F : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) → E}
    (hF : ContinuousOn F (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)) {ω} (hω : ω ∈ S.ΩTilde) :
    ∃ δ > 0, Metric.ball ω δ ⊆ S.ΩTilde ∧
      ∃ C ≥ 0, ∀ t ∈ Icc 0 S.T, ∀ ω' ∈ Metric.ball ω δ, ∀ v ∈ S.U, ‖F (t, ω', v)‖ ≤ C := by
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hOpen ω hω
  let K : Set (ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m)) :=
    Icc 0 S.T ×ˢ {ω} ×ˢ S.U
  have hK_cmp : IsCompact K := isCompact_Icc.prod (isCompact_singleton.prod hU)
  have hK_sub : K ⊆ Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U := by
    rintro ⟨t, η, v⟩ ⟨ht, hη, hv⟩; rw [mem_singleton_iff] at hη; exact ⟨ht, hη ▸ hω, hv⟩
  obtain ⟨M, hM⟩ := hK_cmp.exists_bound_of_continuousOn (hF.mono hK_sub)
  let C := max M 0 + 1
  have hC : 0 ≤ C := by linarith [le_max_right M 0]
  have hopen_cover : ∀ p ∈ K, ∃ δ_p > 0,
      ∀ q ∈ Metric.ball p δ_p ∩ (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U), ‖F q‖ ≤ C := by
    intro p hp
    have hcont_p := (hF p (hK_sub hp)).norm
    rw [Metric.continuousWithinAt_iff] at hcont_p
    obtain ⟨δ_p, hδ_p, hδ_bd⟩ := hcont_p 1 one_pos
    refine ⟨δ_p, hδ_p, fun q ⟨hq_ball, hq_mem⟩ ↦ ?_⟩
    have hdist : |‖F q‖ - ‖F p‖| < 1 := by
      simpa only [Real.dist_eq] using hδ_bd hq_mem hq_ball
    linarith [(abs_lt.mp hdist).2, hM p hp, le_max_left M 0]
  choose δ_p hδ_pos hδ_bd using fun p (hp : p ∈ K) ↦ hopen_cover p hp
  have hcov : K ⊆ ⋃ p : K, Metric.ball p.1 (δ_p p.1 p.2 / 2) := fun p hp ↦
    mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (half_pos (hδ_pos p hp))⟩
  obtain ⟨s, hs⟩ := hK_cmp.elim_finite_subcover (fun p : K ↦ Metric.ball p.1 (δ_p p.1 p.2 / 2))
    (fun _ ↦ Metric.isOpen_ball) hcov
  let δ₀ := min r (if hs_ne : s.Nonempty then s.inf' hs_ne (fun p ↦ δ_p p.1 p.2 / 2) else r)
  have hδ₀ : 0 < δ₀ := by
    refine lt_min hr ?_
    split_ifs with hs_ne
    · exact (Finset.lt_inf'_iff hs_ne).mpr fun p _ ↦ half_pos (hδ_pos p.1 p.2)
    · exact hr
  refine ⟨δ₀, hδ₀, (Metric.ball_subset_ball (min_le_left _ _)).trans hr_sub, C, hC, ?_⟩
  intro t ht ω' hω' v hv
  have hmemK : (t, ω, v) ∈ K := ⟨ht, rfl, hv⟩
  obtain ⟨p, hp_s, hp_ball⟩ := mem_iUnion₂.mp (hs hmemK)
  have hq_mem : (t, ω', v) ∈ Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U :=
    ⟨ht, hr_sub (Metric.ball_subset_ball (min_le_left _ _) hω'), hv⟩
  have hδ_le : δ₀ ≤ δ_p p.1 p.2 / 2 := by
    refine (min_le_right _ _).trans ?_
    have hs_ne : s.Nonempty := ⟨p, hp_s⟩
    simp only [hs_ne, ↓reduceDIte]
    exact Finset.inf'_le _ hp_s
  have hdist_q_p : dist (t, ω', v) p.1 < δ_p p.1 p.2 := by
    have h1 : dist (t, ω', v) (t, ω, v) < δ₀ := by
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self]
      exact max_lt hδ₀ (max_lt hω' hδ₀)
    calc dist (t, ω', v) p.1
        ≤ dist (t, ω', v) (t, ω, v) + dist (t, ω, v) p.1 := dist_triangle _ _ _
      _ < δ₀ + δ_p p.1 p.2 / 2 := add_lt_add h1 hp_ball
      _ ≤ δ_p p.1 p.2 / 2 + δ_p p.1 p.2 / 2 := add_le_add hδ_le le_rfl
      _ = δ_p p.1 p.2 := add_halves _
  exact hδ_bd p.1 p.2 (t, ω', v) ⟨hdist_q_p, hq_mem⟩

/-- Literal Assumption 2.1 (`SSMMainAssumption`) implies the repaired structural assumption
`SSMRepairedAssumption`. -/
theorem SSMMainAssumption.toRepaired {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {M_out M_A M_B : ℝ} (h : SSMMainAssumption S M_out M_A M_B) :
    SSMRepairedAssumption S M_out M_A M_B where
  isOpen_tilde := h.isOpen_tilde
  isBounded_tilde := h.isBounded_tilde
  isCompact_omega := h.isCompact_omega
  convex_omega := h.convex_omega
  isCompact_out := h.isCompact_out
  hM_out_pos := h.hM_out_pos
  bound_out := h.bound_out
  contDiff_F := h.contDiff_F
  contDiff_x0 := h.contDiff_x0
  nonempty_U := h.nonempty_U
  convex_U := h.convex_U
  isCompact_U := h.isCompact_U
  continuous_A := h.continuous_A
  continuous_B := h.continuous_B
  hM_A_pos := h.hM_A_pos
  hM_B_pos := h.hM_B_pos
  bound_A := h.bound_A
  bound_B := h.bound_B
  exists_open_contDiff_u := h.exists_open_contDiff_u
  continuous_duA := h.continuous_duA
  continuous_duB := h.continuous_duB
  continuous_d2uA := h.continuous_d2uA
  continuous_d2uB := h.continuous_d2uB
  bddAbove_duA := h.bddAbove_duA
  bddAbove_duB := h.bddAbove_duB
  bddAbove_d2uA := h.bddAbove_d2uA
  bddAbove_d2uB := h.bddAbove_d2uB
  equicont_du := by
    obtain ⟨θ_A, θ_B, hθA, hθB, hA, hB⟩ := h.equicont_du
    exact ⟨θ_A, θ_B, hθA, hθB,
      fun t ht s hs ω hω u hu ↦ hA t ht s hs ω (S.hΩ_sub hω) u hu,
      fun t ht s hs ω hω u hu ↦ hB t ht s hs ω (S.hΩ_sub hω) u hu⟩
  differentiable_omega_A := h.differentiable_omega_A
  differentiable_omega_B := h.differentiable_omega_B
  continuous_domega_apply_A := fun h_dir ↦
    (ContinuousLinearMap.apply ℝ (Matrix (Fin n) (Fin n) ℝ) h_dir).continuous.comp_continuousOn
      h.continuous_domega_A
  continuous_domega_apply_B := fun h_dir ↦
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) h_dir).continuous.comp_continuousOn
      h.continuous_domega_B
  locally_bdd_domega_A := fun _ hω ↦
    exists_ball_bound_of_continuousOn h.isOpen_tilde h.isCompact_U h.continuous_domega_A hω
  locally_bdd_domega_B := fun _ hω ↦
    exists_ball_bound_of_continuousOn h.isOpen_tilde h.isCompact_U h.continuous_domega_B hω
  bddAbove_domega_omega_A := by
    have hK_cmp : IsCompact (Icc 0 S.T ×ˢ S.ΩSet ×ˢ S.U) :=
      isCompact_Icc.prod (h.isCompact_omega.prod h.isCompact_U)
    have hK_sub : Icc 0 S.T ×ˢ S.ΩSet ×ˢ S.U ⊆ Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U :=
      fun _ hp ↦ ⟨hp.1, S.hΩ_sub hp.2.1, hp.2.2⟩
    exact (hK_cmp.image_of_continuousOn (h.continuous_domega_A.mono hK_sub).norm).bddAbove
  bddAbove_domega_omega_B := by
    have hK_cmp : IsCompact (Icc 0 S.T ×ˢ S.ΩSet ×ˢ S.U) :=
      isCompact_Icc.prod (h.isCompact_omega.prod h.isCompact_U)
    have hK_sub : Icc 0 S.T ×ˢ S.ΩSet ×ˢ S.U ⊆ Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U :=
      fun _ hp ↦ ⟨hp.1, S.hΩ_sub hp.2.1, hp.2.2⟩
    exact (hK_cmp.image_of_continuousOn (h.continuous_domega_B.mono hK_sub).norm).bddAbove
  dim_le_out := h.dim_le_out
  injective_C := h.injective_C

section RepairedBounds

variable {n m d d' : ℕ} {S : SSMProblem n m d d'} {M_out M_A M_B : ℝ}

/-- Under `SSMRepairedAssumption`, the product domain `[0, T] × ΩTilde × U` is nonempty. -/
theorem SSMRepairedAssumption.nonempty_domain (h : SSMRepairedAssumption S M_out M_A M_B) :
    (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U).Nonempty := by
  obtain ⟨ω⟩ := S.nonempty_omega
  obtain ⟨u, hu⟩ := h.nonempty_U
  exact ⟨(0, ω.val, u), left_mem_Icc.mpr S.hT.le, S.hΩ_sub ω.prop, hu⟩

/-- Pointwise bound `‖D_u A(t, ω; u)‖ ≤ constGA S` under `SSMRepairedAssumption`. -/
theorem SSMRepairedAssumption.norm_fderiv_A_le (h : SSMRepairedAssumption S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T)
    {ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))} (hω : ω ∈ S.ΩTilde)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ S.U) :
    ‖fderiv ℝ (fun v ↦ S.A t ω v) u‖ ≤ constGA S := by
  rw [constGA_def]
  exact le_csSup h.bddAbove_duA ⟨(t, ω, u), ⟨ht, hω, hu⟩, rfl⟩

/-- Pointwise bound `‖D_u B(t, ω; u)‖ ≤ constGB S` under `SSMRepairedAssumption`. -/
theorem SSMRepairedAssumption.norm_fderiv_B_le (h : SSMRepairedAssumption S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T)
    {ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))} (hω : ω ∈ S.ΩTilde)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ S.U) :
    ‖fderiv ℝ (fun v ↦ S.B t ω v) u‖ ≤ constGB S := by
  rw [constGB_def]
  exact le_csSup h.bddAbove_duB ⟨(t, ω, u), ⟨ht, hω, hu⟩, rfl⟩

/-- Pointwise bound `‖D_u² A(t, ω; u)‖ ≤ constHA S` under `SSMRepairedAssumption`. -/
theorem SSMRepairedAssumption.norm_iteratedFDeriv_two_A_le
    (h : SSMRepairedAssumption S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T)
    {ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))} (hω : ω ∈ S.ΩTilde)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ S.U) :
    ‖iteratedFDeriv ℝ 2 (fun v ↦ S.A t ω v) u‖ ≤ constHA S := by
  rw [constHA_def]
  exact le_csSup h.bddAbove_d2uA ⟨(t, ω, u), ⟨ht, hω, hu⟩, rfl⟩

/-- Pointwise bound `‖D_u² B(t, ω; u)‖ ≤ constHB S` under `SSMRepairedAssumption`. -/
theorem SSMRepairedAssumption.norm_iteratedFDeriv_two_B_le
    (h : SSMRepairedAssumption S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T)
    {ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))} (hω : ω ∈ S.ΩTilde)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ S.U) :
    ‖iteratedFDeriv ℝ 2 (fun v ↦ S.B t ω v) u‖ ≤ constHB S := by
  rw [constHB_def]
  exact le_csSup h.bddAbove_d2uB ⟨(t, ω, u), ⟨ht, hω, hu⟩, rfl⟩

theorem SSMRepairedAssumption.constGA_nonneg (h : SSMRepairedAssumption S M_out M_A M_B) :
    0 ≤ constGA S := by
  obtain ⟨⟨t, ω, u⟩, ht, hω, hu⟩ := h.nonempty_domain
  exact (norm_nonneg _).trans (h.norm_fderiv_A_le ht hω hu)

theorem SSMRepairedAssumption.constGB_nonneg (h : SSMRepairedAssumption S M_out M_A M_B) :
    0 ≤ constGB S := by
  obtain ⟨⟨t, ω, u⟩, ht, hω, hu⟩ := h.nonempty_domain
  exact (norm_nonneg _).trans (h.norm_fderiv_B_le ht hω hu)

theorem SSMRepairedAssumption.constHA_nonneg (h : SSMRepairedAssumption S M_out M_A M_B) :
    0 ≤ constHA S := by
  obtain ⟨⟨t, ω, u⟩, ht, hω, hu⟩ := h.nonempty_domain
  exact (norm_nonneg _).trans (h.norm_iteratedFDeriv_two_A_le ht hω hu)

theorem SSMRepairedAssumption.constHB_nonneg (h : SSMRepairedAssumption S M_out M_A M_B) :
    0 ≤ constHB S := by
  obtain ⟨⟨t, ω, u⟩, ht, hω, hu⟩ := h.nonempty_domain
  exact (norm_nonneg _).trans (h.norm_iteratedFDeriv_two_B_le ht hω hu)

/-- Pointwise bound `‖x₀(ω)‖ ≤ supNormX0 S` for every `ω ∈ Ω` under `SSMRepairedAssumption`. -/
theorem SSMRepairedAssumption.norm_x0_le (h : SSMRepairedAssumption S M_out M_A M_B)
    (ω : ↥S.ΩSet) : ‖S.x₀ ω.val‖ ≤ supNormX0 S := by
  rw [supNormX0_def]
  have hcomp : IsCompact (Set.univ : Set ↥S.ΩSet) :=
    isCompact_iff_isCompact_univ.mp h.isCompact_omega
  have hcont : ContinuousOn (fun η : ↥S.ΩSet ↦ ‖S.x₀ η.val‖) Set.univ :=
    (S.hx₀_cont.comp continuous_subtype_val.continuousOn fun η _ ↦ η.prop).norm
  exact le_csSup (hcomp.image_of_continuousOn hcont).bddAbove ⟨ω, mem_univ _, rfl⟩

theorem SSMRepairedAssumption.supNormX0_nonneg (h : SSMRepairedAssumption S M_out M_A M_B) :
    0 ≤ supNormX0 S := by
  obtain ⟨ω⟩ := S.nonempty_omega
  exact (norm_nonneg _).trans (h.norm_x0_le ω)

theorem SSMRepairedAssumption.constMX_pos (h : SSMRepairedAssumption S M_out M_A M_B) :
    0 < constMX S M_A M_B := by
  rw [constMX_def]
  have hx0 := h.supNormX0_nonneg; have hT := S.hT; have hMB := h.hM_B_pos
  exact mul_pos (by positivity) (Real.exp_pos _)

theorem SSMRepairedAssumption.constMP_nonneg (h : SSMRepairedAssumption S M_out M_A M_B) :
    0 ≤ constMP S M_out M_A M_B := by
  rw [constMP_def]
  have hα := S.hα.le; have hT := S.hT.le; have hMX := h.constMX_pos.le
  have hMout := h.hM_out_pos.le
  positivity

theorem SSMRepairedAssumption.constCX_nonneg (h : SSMRepairedAssumption S M_out M_A M_B) :
    0 ≤ constCX S M_A M_B := by
  rw [constCX_def]
  have hGA := h.constGA_nonneg; have hGB := h.constGB_nonneg; have hMX := h.constMX_pos.le
  positivity

theorem SSMRepairedAssumption.constCE_nonneg (h : SSMRepairedAssumption S M_out M_A M_B) :
    0 ≤ constCE S M_out M_A M_B := by
  rw [constCE_def]
  have hCX := h.constCX_nonneg; have hT := S.hT.le; have hMP := h.constMP_nonneg
  have hGA := h.constGA_nonneg; have hα := S.hα.le
  positivity

/-- Uniform bound on `‖∂_ω A‖` over `[0, T] × S.ΩSet × S.U` under `SSMRepairedAssumption`. -/
theorem SSMRepairedAssumption.exists_omega_bound_domega_A
    (h : SSMRepairedAssumption S M_out M_A M_B) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 S.T, ∀ ω ∈ S.ΩSet, ∀ u ∈ S.U,
      ‖fderiv ℝ (fun η ↦ S.A t η u) ω‖ ≤ C := by
  let S_img := (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin m) ↦ ‖fderiv ℝ (fun ω' ↦ S.A p.1 ω' p.2.2) p.2.1‖) ''
    (Icc 0 S.T ×ˢ S.ΩSet ×ˢ S.U)
  refine ⟨max (sSup S_img) 0, le_max_right _ _, fun t ht ω hω u hu ↦ ?_⟩
  exact (le_csSup h.bddAbove_domega_omega_A ⟨(t, ω, u), ⟨ht, hω, hu⟩, rfl⟩).trans
    (le_max_left _ _)

/-- Uniform bound on `‖∂_ω B‖` over `[0, T] × S.ΩSet × S.U` under `SSMRepairedAssumption`. -/
theorem SSMRepairedAssumption.exists_omega_bound_domega_B
    (h : SSMRepairedAssumption S M_out M_A M_B) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 S.T, ∀ ω ∈ S.ΩSet, ∀ u ∈ S.U,
      ‖fderiv ℝ (fun η ↦ S.B t η u) ω‖ ≤ C := by
  let S_img := (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin m) ↦ ‖fderiv ℝ (fun ω' ↦ S.B p.1 ω' p.2.2) p.2.1‖) ''
    (Icc 0 S.T ×ˢ S.ΩSet ×ˢ S.U)
  refine ⟨max (sSup S_img) 0, le_max_right _ _, fun t ht ω hω u hu ↦ ?_⟩
  exact (le_csSup h.bddAbove_domega_omega_B ⟨(t, ω, u), ⟨ht, hω, hu⟩, rfl⟩).trans
    (le_max_left _ _)

end RepairedBounds

end Papers.arxiv_2603_13587
