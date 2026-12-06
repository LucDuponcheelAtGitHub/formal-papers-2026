/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frida Fejne, "On an evolutionary equation
   involving the nonlocal infinity Laplacian", arXiv:2609.11311,
   https://arxiv.org/abs/2609.11311. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11311.PerronMethod

/-!
# Regular Boundary Points and Barriers

Formalization of Section 4.1 (Definitions 4.1–4.2, Proposition 4.3)
of Fejne (`arXiv:2609.11311`):
* `IsRegularBoundaryPoint`: regular boundary points (Definition 4.1).
* `IsBarrier`: barrier functions (Definition 4.2).
* `exists_lowerClass_barrier_witness` and `exists_upperClass_barrier_witness`: barrier sub- and
  supersolution witnesses $g(\xi_0) \mp \varepsilon \mp M \psi$.
* `isRegularBoundaryPoint_of_isBarrier`: existence of a barrier implies boundary regularity
  (Proposition 4.3).
* `continuousOn_lowerPerronSol_union_reducedBoundary` and
  `continuousOn_upperPerronSol_union_reducedBoundary`: continuity up to $\partial_p \Omega$.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped Pointwise

namespace Papers.arxiv_2609_11311

section RegularBoundary

variable {n : ℕ}

/-- Definition 4.1: A boundary point $\xi_0 \in \partial \Omega$ is
regular for $g : D_\Omega \setminus \Omega \to \mathbb{R}$ if
$\lim_{\xi \in \Omega, \xi \to \xi_0} \overline{H}_g(\xi) = g(\xi_0) =
\lim_{\xi \in \Omega, \xi \to \xi_0} \underline{H}_g(\xi)$. -/
@[expose, nolint defsWithUnderscore]
def IsRegularBoundaryPoint (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (ξ₀ : EuclideanSpace ℝ (Fin n) × ℝ) : Prop :=
  ξ₀ ∈ frontier Ω ∧
    Tendsto (upperPerronSol α Ω g) (𝓝[Ω] ξ₀) (𝓝 (g ξ₀)) ∧
    Tendsto (lowerPerronSol α Ω g) (𝓝[Ω] ξ₀) (𝓝 (g ξ₀))

theorem isRegularBoundaryPoint_iff (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (ξ₀ : EuclideanSpace ℝ (Fin n) × ℝ) :
    IsRegularBoundaryPoint α Ω g ξ₀ ↔
      ξ₀ ∈ frontier Ω ∧
        Tendsto (upperPerronSol α Ω g) (𝓝[Ω] ξ₀) (𝓝 (g ξ₀)) ∧
        Tendsto (lowerPerronSol α Ω g) (𝓝[Ω] ξ₀) (𝓝 (g ξ₀)) :=
  Iff.rfl

/-- Definition 4.2: A function $\psi$ is a barrier at
$\xi_0 \in \partial \Omega$ if $\psi \ge 0$ on $D_\Omega$, $\psi$ is continuous in $\Omega$,
$\psi$ is a viscosity supersolution of $\partial_t \psi - (\mathcal{L}_\infty)^\alpha \psi = 0$ in
$\Omega$, $\psi$ has strictly positive infimum outside every ball $B_\delta(\xi_0)$ in $D_\Omega$,
$\psi(\xi_0) = 0$, and $\lim_{\xi \in \Omega, \xi \to \xi_0} \psi(\xi) = 0$. -/
@[expose, nolint defsWithUnderscore]
def IsBarrier (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (ξ₀ : EuclideanSpace ℝ (Fin n) × ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  ξ₀ ∈ frontier Ω ∧
    (∀ p ∈ parabolicDomain Ω, 0 ≤ ψ p) ∧
    ContinuousOn ψ Ω ∧
    IsViscositySupersol α Ω 0 ψ ∧
    (∀ δ > 0, ∃ c > 0, ∀ p ∈ parabolicDomain Ω, δ ≤ dist p ξ₀ → c ≤ ψ p) ∧
    ψ ξ₀ = 0 ∧
    Tendsto ψ (𝓝[Ω] ξ₀) (𝓝 0)

theorem isBarrier_iff (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (ξ₀ : EuclideanSpace ℝ (Fin n) × ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    IsBarrier α Ω ξ₀ ψ ↔
      ξ₀ ∈ frontier Ω ∧
        (∀ p ∈ parabolicDomain Ω, 0 ≤ ψ p) ∧
        ContinuousOn ψ Ω ∧
        IsViscositySupersol α Ω 0 ψ ∧
        (∀ δ > 0, ∃ c > 0, ∀ p ∈ parabolicDomain Ω, δ ≤ dist p ξ₀ → c ≤ ψ p) ∧
        ψ ξ₀ = 0 ∧
        Tendsto ψ (𝓝[Ω] ξ₀) (𝓝 0) :=
  Iff.rfl

/-- Lower-class barrier subsolution $w^-(p) = g(\xi_0) - \varepsilon - M \min(\psi(p), 1)$ used in
Proposition 4.3. -/
theorem exists_lowerClass_barrier_witness {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    {ξ₀ : EuclideanSpace ℝ (Fin n) × ℝ} {ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hbar : IsBarrier α Ω ξ₀ ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      w ∈ perronLowerClass α Ω g ∧
        ContinuousWithinAt w (Ω ∪ {ξ₀}) ξ₀ ∧
        w ξ₀ = g ξ₀ - ε := by
  obtain ⟨hξ₀_fr, hψ_nonneg, hψ_cont, hψ_sup, hψ_pos, hψ_zero, hψ_lim⟩ := hbar
  let ψ₁ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ min (ψ p) 1
  have hψ₁_nonneg : ∀ p ∈ parabolicDomain Ω, 0 ≤ ψ₁ p :=
    fun p hp ↦ le_min (hψ_nonneg p hp) zero_le_one
  have hψ₁_bnd : ∀ p ∈ parabolicDomain Ω, |ψ₁ p| ≤ 1 := fun p hp ↦ by
    rw [abs_of_nonneg (hψ₁_nonneg p hp)]; exact min_le_right _ _
  have hψ₁_cont : ContinuousOn ψ₁ Ω := hψ_cont.inf continuousOn_const
  have hψ₁_sup : IsViscositySupersol α Ω 0 ψ₁ := by
    rw [isViscositySupersol_def, neg_zero] at hψ_sup ⊢
    have heq_neg : -ψ₁ = fun p ↦ max (-ψ p) (-1) := by
      ext p; dsimp [ψ₁, Pi.neg_apply]
      rcases le_total (ψ p) 1 with h | h
      · rw [min_eq_left h, max_eq_left (neg_le_neg h)]
      · rw [min_eq_right h, max_eq_right (neg_le_neg h)]
    rw [heq_neg]
    exact isViscositySubsol_sup_of_le_one hα0 hα1 hopen hbdd hψ_sup
      (isViscositySubsol_const hα0 Ω (-1))
  have hψ₁_zero : ψ₁ ξ₀ = 0 := by dsimp [ψ₁]; rw [hψ_zero, min_eq_left zero_le_one]
  have hψ₁_lim : Tendsto ψ₁ (𝓝[Ω] ξ₀) (𝓝 0) := by
    simpa [ψ₁] using hψ_lim.min (tendsto_const_nhds (x := (1 : ℝ)))
  have hξ₀_compl : ξ₀ ∈ parabolicDomain Ω \ Ω :=
    frontier_subset_parabolicDomain_diff hopen hbdd hξ₀_fr
  have hg_nhds := (hg_cont ξ₀ hξ₀_compl).eventually (Metric.ball_mem_nhds (g ξ₀) hε)
  rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hg_nhds
  obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ := hg_nhds
  let δ₂ := δ₁ / 2
  have hδ₂ : 0 < δ₂ := half_pos hδ₁
  obtain ⟨c₁, hc₁, hψ_c₁⟩ := hψ_pos δ₂ hδ₂
  obtain ⟨c₂, hc₂, hψ_c₂⟩ := hψ_pos (δ₂ / 2) (half_pos hδ₂)
  let c := min (min c₁ c₂) 1
  have hc : 0 < c := lt_min (lt_min hc₁ hc₂) zero_lt_one
  let M := (2 * max M_g 1 + 1) / c
  have hM : 0 < M := div_pos (by positivity) hc
  let w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ g ξ₀ - ε - M * ψ₁ p
  have hw_eq : w = fun p ↦ (g ξ₀ - ε) + M * (-ψ₁ p) := by
    ext p; dsimp [w]; ring
  have hw_sub : IsViscositySubsol α Ω 0 w := by
    rw [hw_eq]
    refine isViscositySubsol_const_add_smul ?_ (g ξ₀ - ε) hM
    rw [isViscositySupersol_def, neg_zero] at hψ₁_sup
    exact hψ₁_sup
  have hw_cont_Ω : ContinuousOn w Ω :=
    (continuousOn_const.sub continuousOn_const).sub (continuousOn_const.mul hψ₁_cont)
  have hw_bnd : ∃ Mw : ℝ, ∀ p ∈ parabolicDomain Ω, |w p| ≤ Mw := by
    refine ⟨|g ξ₀ - ε| + M * 1, fun p hp ↦ ?_⟩
    dsimp [w]
    have h1 : |g ξ₀ - ε - M * ψ₁ p| ≤ |g ξ₀ - ε| + |M * ψ₁ p| := abs_sub _ _
    rw [abs_mul, abs_of_pos hM] at h1
    linarith [mul_le_mul_of_nonneg_left (hψ₁_bnd p hp) hM.le]
  have hw_far : ∀ p ∈ parabolicDomain Ω, δ₂ / 2 ≤ dist p ξ₀ → w p ≤ -M_g := by
    intro p hp hdist
    have hψ_ge : c ≤ ψ₁ p :=
      min_le_min ((min_le_right c₁ c₂).trans (hψ_c₂ p hp hdist)) le_rfl
    have hMc : 2 * max M_g 1 + 1 ≤ M * ψ₁ p := by
      calc 2 * max M_g 1 + 1 = M * c := by dsimp [M]; field_simp [hc.ne']
        _ ≤ M * ψ₁ p := mul_le_mul_of_nonneg_left hψ_ge hM.le
    have hg₀_le : g ξ₀ ≤ M_g := (abs_le.1 (hg_bdd ξ₀ hξ₀_compl)).2
    dsimp [w]
    linarith [le_max_left M_g 1]
  have hw_compl : ∀ p ∈ parabolicDomain Ω \ Ω, w p ≤ g p := by
    intro p hp
    by_cases hnear : dist p ξ₀ < δ₂
    · have hp_ball : p ∈ Metric.ball ξ₀ δ₁ ∩ (parabolicDomain Ω \ Ω) :=
        ⟨by rw [Metric.mem_ball]; linarith [show δ₂ = δ₁ / 2 from rfl], hp⟩
      have hgp : dist (g p) (g ξ₀) < ε := hδ₁_ball hp_ball
      rw [Real.dist_eq, abs_sub_lt_iff] at hgp
      have hMp : 0 ≤ M * ψ₁ p := mul_nonneg hM.le (hψ₁_nonneg p hp.1)
      dsimp [w]
      linarith
    · push Not at hnear
      have hfar_p : w p ≤ -M_g := hw_far p hp.1 (by linarith)
      have hgp : -M_g ≤ g p := (abs_le.1 (hg_bdd p hp)).1
      linarith
  have hw_bdy : ∀ ξ₁ ∈ frontier Ω, Filter.limsup w (𝓝[Ω] ξ₁) ≤ g ξ₁ := by
    intro ξ₁ hξ₁
    have : (𝓝[Ω] ξ₁).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hξ₁.1
    have hξ₁_compl : ξ₁ ∈ parabolicDomain Ω \ Ω :=
      frontier_subset_parabolicDomain_diff hopen hbdd hξ₁
    have hw_bdd_below : Filter.IsBoundedUnder (· ≥ ·) (𝓝[Ω] ξ₁) w :=
      ⟨-hw_bnd.choose, Filter.eventually_map.2
        (eventually_nhdsWithin_of_forall fun p hpΩ ↦
          (abs_le.1 (hw_bnd.choose_spec p (subset_parabolicDomain hopen hbdd hpΩ))).1)⟩
    by_cases hnear : dist ξ₁ ξ₀ < δ₂
    · have hξ₁_ball : ξ₁ ∈ Metric.ball ξ₀ δ₁ ∩ (parabolicDomain Ω \ Ω) :=
        ⟨by rw [Metric.mem_ball]; linarith [show δ₂ = δ₁ / 2 from rfl], hξ₁_compl⟩
      have hg₁ : dist (g ξ₁) (g ξ₀) < ε := hδ₁_ball hξ₁_ball
      rw [Real.dist_eq, abs_sub_lt_iff] at hg₁
      refine Filter.limsup_le_of_le hw_bdd_below.isCoboundedUnder_le ?_
      refine eventually_nhdsWithin_of_forall fun p hpΩ ↦ ?_
      have hMp : 0 ≤ M * ψ₁ p := mul_nonneg hM.le
        (hψ₁_nonneg p (subset_parabolicDomain hopen hbdd hpΩ))
      dsimp [w]
      linarith
    · push Not at hnear
      refine Filter.limsup_le_of_le hw_bdd_below.isCoboundedUnder_le ?_
      rw [eventually_nhdsWithin_iff]
      refine Filter.Eventually.mono (Metric.ball_mem_nhds ξ₁ (half_pos hδ₂))
        fun p hp_ball hpΩ ↦ ?_
      have hp_ball' : dist p ξ₁ < δ₂ / 2 := hp_ball
      have hdist_tri : δ₂ ≤ dist p ξ₀ + dist p ξ₁ := by
        calc δ₂ ≤ dist ξ₁ ξ₀ := hnear
          _ ≤ dist ξ₁ p + dist p ξ₀ := dist_triangle _ _ _
          _ = dist p ξ₀ + dist p ξ₁ := by rw [dist_comm ξ₁ p]; ring
      have hfar_p : w p ≤ -M_g :=
        hw_far p (subset_parabolicDomain hopen hbdd hpΩ) (by linarith)
      have hg₁ : -M_g ≤ g ξ₁ := (abs_le.1 (hg_bdd ξ₁ hξ₁_compl)).1
      linarith
  have hw_eq0 : w ξ₀ = g ξ₀ - ε := by dsimp [w]; rw [hψ₁_zero]; ring
  have hw_lim : Tendsto w (𝓝[Ω] ξ₀) (𝓝 (g ξ₀ - ε)) := by
    have h := (tendsto_const_nhds (x := g ξ₀ - ε)).sub (hψ₁_lim.const_mul M)
    simpa [w] using h
  have hw_cwa : ContinuousWithinAt w (Ω ∪ {ξ₀}) ξ₀ := by
    rw [ContinuousWithinAt, hw_eq0, Metric.tendsto_nhds]
    intro η hη
    rw [eventually_nhdsWithin_iff]
    refine (eventually_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 hw_lim η hη)).mono
      fun p hp hp_un ↦ ?_
    rcases hp_un with hpΩ | hp0
    · exact hp hpΩ
    · rw [Set.mem_singleton_iff.1 hp0, hw_eq0, dist_self]; exact hη
  exact ⟨w, mem_perronLowerClass_iff.2 ⟨hw_bnd, hw_sub, hw_cont_Ω, hw_bdy, hw_compl⟩,
    hw_cwa, hw_eq0⟩

/-- Upper-class barrier supersolution $w^+(p) = g(\xi_0) + \varepsilon + M \min(\psi(p), 1)$ used
in Proposition 4.3. -/
theorem exists_upperClass_barrier_witness {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    {ξ₀ : EuclideanSpace ℝ (Fin n) × ℝ} {ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hbar : IsBarrier α Ω ξ₀ ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      w ∈ perronUpperClass α Ω g ∧
        ContinuousWithinAt w (Ω ∪ {ξ₀}) ξ₀ ∧
        w ξ₀ = g ξ₀ + ε := by
  have hneg_g_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |(-g) p| ≤ M_g := fun p hp ↦ by
    simpa using hg_bdd p hp
  obtain ⟨u, hu, hu_cont, hu_eq⟩ := exists_lowerClass_barrier_witness hα0 hα1 hopen hbdd
    hg_cont.neg hneg_g_bdd hbar hε
  obtain ⟨⟨Mu, hMu⟩, hsub_u, hcont_u, hbdy_u, hcompl_u⟩ := mem_perronLowerClass_iff.1 hu
  refine ⟨-u, mem_perronUpperClass_iff.2 ⟨⟨Mu, fun p hp ↦ by simpa using hMu p hp⟩,
    ?_, hcont_u.neg, fun ξ₁ hξ₁ ↦ ?_, fun p hp ↦ ?_⟩, hu_cont.neg, ?_⟩
  · rw [isViscositySupersol_def, neg_zero, neg_neg]; exact hsub_u
  · have hb := hbdy_u ξ₁ hξ₁
    rw [Filter.limsup_eq] at hb
    rw [Filter.liminf_eq]
    have h := Real.sInf_neg {a : ℝ | ∀ᶠ q in 𝓝[Ω] ξ₁, a ≤ (-u) q}
    have heq_set : {a : ℝ | ∀ᶠ q in 𝓝[Ω] ξ₁, u q ≤ a} =
        -{a : ℝ | ∀ᶠ q in 𝓝[Ω] ξ₁, a ≤ (-u) q} := by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_neg, Pi.neg_apply, neg_le_neg_iff]
    rw [heq_set, h] at hb
    simp only [Pi.neg_apply] at hb ⊢
    linarith [neg_le_neg hb]
  · have h1 := hcompl_u p hp
    simp only [Pi.neg_apply] at h1 ⊢
    linarith
  · simp only [Pi.neg_apply] at hu_eq ⊢
    linarith

/-- Proposition 4.3: If $0 < \alpha < 1$ and there exists a barrier $\psi$
at $\xi_0 \in \partial \Omega$, then $\xi_0$ is a regular boundary point for $g$. -/
theorem isRegularBoundaryPoint_of_isBarrier {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g L : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L))
    {ξ₀ : EuclideanSpace ℝ (Fin n) × ℝ} {ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hbar : IsBarrier α Ω ξ₀ ψ) :
    IsRegularBoundaryPoint α Ω g ξ₀ := by
  have htend_both : ∀ ε > 0, ∀ᶠ p in 𝓝[Ω] ξ₀,
      g ξ₀ - ε < lowerPerronSol α Ω g p ∧ upperPerronSol α Ω g p < g ξ₀ + ε := by
    intro ε hε
    obtain ⟨w_lo, hw_lo, hcont_lo, hlo_eq⟩ := exists_lowerClass_barrier_witness hα0 hα1.le
      hopen hbdd hg_cont hg_bdd hbar (half_pos hε)
    obtain ⟨w_hi, hw_hi, hcont_hi, hhi_eq⟩ := exists_upperClass_barrier_witness hα0 hα1.le
      hopen hbdd hg_cont hg_bdd hbar (half_pos hε)
    have hcont_lo_0 : ContinuousWithinAt w_lo Ω ξ₀ := hcont_lo.mono Set.subset_union_left
    have hcont_hi_0 : ContinuousWithinAt w_hi Ω ξ₀ := hcont_hi.mono Set.subset_union_left
    have h1 : ∀ᶠ p in 𝓝[Ω] ξ₀, g ξ₀ - ε < w_lo p := by
      have h := Metric.tendsto_nhds.1 hcont_lo_0 (ε / 2) (half_pos hε)
      refine h.mono fun p hp ↦ ?_
      rw [Real.dist_eq, abs_sub_lt_iff, hlo_eq] at hp
      linarith
    have h2 : ∀ᶠ p in 𝓝[Ω] ξ₀, w_hi p < g ξ₀ + ε := by
      have h := Metric.tendsto_nhds.1 hcont_hi_0 (ε / 2) (half_pos hε)
      refine h.mono fun p hp ↦ ?_
      rw [Real.dist_eq, abs_sub_lt_iff, hhi_eq] at hp
      linarith
    rw [eventually_nhdsWithin_iff] at h1 h2 ⊢
    refine (h1.and h2).mono fun p ⟨hp1, hp2⟩ hpΩ ↦ ?_
    have hp_parab : p ∈ parabolicDomain Ω := subset_parabolicDomain hopen hbdd hpΩ
    have hlo_le : w_lo p ≤ lowerPerronSol α Ω g p := by
      rw [lowerPerronSol_def, pointwiseSupFun_def]
      exact le_csSup ⟨M_g, by
        rintro _ ⟨u, hu, rfl⟩
        exact mem_perronLowerClass_le hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hu hp_parab⟩
        ⟨w_lo, hw_lo, rfl⟩
    have hupp_hi : upperPerronSol α Ω g p ≤ w_hi p := by
      rw [upperPerronSol_def, pointwiseInfFun_def]
      exact csInf_le ⟨-M_g, by
        rintro _ ⟨v, hv, rfl⟩
        exact mem_perronUpperClass_ge hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hv hp_parab⟩
        ⟨w_hi, hw_hi, rfl⟩
    exact ⟨lt_of_lt_of_le (hp1 hpΩ) hlo_le, lt_of_le_of_lt hupp_hi (hp2 hpΩ)⟩
  refine ⟨hbar.1, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_nhdsWithin_iff]
    refine (eventually_nhdsWithin_iff.1 (htend_both ε hε)).mono fun p hp hpΩ ↦ ?_
    have hlow_upp := lowerPerronSol_le_upperPerronSol hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim
      (subset_parabolicDomain hopen hbdd hpΩ)
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [(hp hpΩ).2, hlow_upp], by linarith [(hp hpΩ).1]⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_nhdsWithin_iff]
    refine (eventually_nhdsWithin_iff.1 (htend_both ε hε)).mono fun p hp hpΩ ↦ ?_
    have hlow_upp := lowerPerronSol_le_upperPerronSol hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim
      (subset_parabolicDomain hopen hbdd hpΩ)
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [(hp hpΩ).2], by linarith [(hp hpΩ).1, hlow_upp]⟩

/-- Continuity of `lowerPerronSol α Ω g` on `Ω ∪ reducedBoundary Ω` when `lowerPerronSol` is
continuous in `Ω` and every point of `reducedBoundary Ω` is regular. -/
theorem continuousOn_lowerPerronSol_union_reducedBoundary {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g L : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L))
    (hlow_cont : ContinuousOn (lowerPerronSol α Ω g) Ω)
    (hreg : ∀ ξ₀ ∈ reducedBoundary Ω, IsRegularBoundaryPoint α Ω g ξ₀) :
    ContinuousOn (lowerPerronSol α Ω g) (Ω ∪ reducedBoundary Ω) := by
  intro p₀ hp₀
  by_cases hp₀Ω : p₀ ∈ Ω
  · exact (hlow_cont.continuousAt (hopen.mem_nhds hp₀Ω)).continuousWithinAt
  · have hp₀_red : p₀ ∈ reducedBoundary Ω := hp₀.resolve_left hp₀Ω
    have hp₀_compl : p₀ ∈ parabolicDomain Ω \ Ω :=
      frontier_subset_parabolicDomain_diff hopen hbdd hp₀_red.1
    have hval : lowerPerronSol α Ω g p₀ = g p₀ :=
      lowerPerronSol_eq_on_compl hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp₀_compl
    rw [ContinuousWithinAt, hval, Metric.tendsto_nhds]
    intro ε hε
    have hlim_Ω : ∀ᶠ p in 𝓝[Ω] p₀, dist (lowerPerronSol α Ω g p) (g p₀) < ε :=
      Metric.tendsto_nhds.1 (hreg p₀ hp₀_red).2.2 ε hε
    have hlim_g : ∀ᶠ p in 𝓝[parabolicDomain Ω \ Ω] p₀, dist (g p) (g p₀) < ε :=
      Metric.tendsto_nhds.1 (hg_cont p₀ hp₀_compl) ε hε
    rw [eventually_nhdsWithin_iff] at hlim_Ω hlim_g ⊢
    refine (hlim_Ω.and hlim_g).mono fun p ⟨hΩp, hgp⟩ hp_un ↦ ?_
    by_cases hpΩ : p ∈ Ω
    · exact hΩp hpΩ
    · have hp_red : p ∈ reducedBoundary Ω := hp_un.resolve_left hpΩ
      have hp_compl : p ∈ parabolicDomain Ω \ Ω :=
        frontier_subset_parabolicDomain_diff hopen hbdd hp_red.1
      rw [lowerPerronSol_eq_on_compl hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp_compl]
      exact hgp hp_compl

/-- Continuity of `upperPerronSol α Ω g` on `Ω ∪ reducedBoundary Ω` when `upperPerronSol` is
continuous in `Ω` and every point of `reducedBoundary Ω` is regular. -/
theorem continuousOn_upperPerronSol_union_reducedBoundary {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g L : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L))
    (hupp_cont : ContinuousOn (upperPerronSol α Ω g) Ω)
    (hreg : ∀ ξ₀ ∈ reducedBoundary Ω, IsRegularBoundaryPoint α Ω g ξ₀) :
    ContinuousOn (upperPerronSol α Ω g) (Ω ∪ reducedBoundary Ω) := by
  intro p₀ hp₀
  by_cases hp₀Ω : p₀ ∈ Ω
  · exact (hupp_cont.continuousAt (hopen.mem_nhds hp₀Ω)).continuousWithinAt
  · have hp₀_red : p₀ ∈ reducedBoundary Ω := hp₀.resolve_left hp₀Ω
    have hp₀_compl : p₀ ∈ parabolicDomain Ω \ Ω :=
      frontier_subset_parabolicDomain_diff hopen hbdd hp₀_red.1
    have hval : upperPerronSol α Ω g p₀ = g p₀ :=
      upperPerronSol_eq_on_compl hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp₀_compl
    rw [ContinuousWithinAt, hval, Metric.tendsto_nhds]
    intro ε hε
    have hlim_Ω : ∀ᶠ p in 𝓝[Ω] p₀, dist (upperPerronSol α Ω g p) (g p₀) < ε :=
      Metric.tendsto_nhds.1 (hreg p₀ hp₀_red).2.1 ε hε
    have hlim_g : ∀ᶠ p in 𝓝[parabolicDomain Ω \ Ω] p₀, dist (g p) (g p₀) < ε :=
      Metric.tendsto_nhds.1 (hg_cont p₀ hp₀_compl) ε hε
    rw [eventually_nhdsWithin_iff] at hlim_Ω hlim_g ⊢
    refine (hlim_Ω.and hlim_g).mono fun p ⟨hΩp, hgp⟩ hp_un ↦ ?_
    by_cases hpΩ : p ∈ Ω
    · exact hΩp hpΩ
    · have hp_red : p ∈ reducedBoundary Ω := hp_un.resolve_left hpΩ
      have hp_compl : p ∈ parabolicDomain Ω \ Ω :=
        frontier_subset_parabolicDomain_diff hopen hbdd hp_red.1
      rw [upperPerronSol_eq_on_compl hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp_compl]
      exact hgp hp_compl

end RegularBoundary

end Papers.arxiv_2609_11311
