# On an evolutionary equation involving the nonlocal infinity Laplacian (`arXiv:2609.11311v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Frida Fejne, *"On an evolutionary equation involving the nonlocal infinity
Laplacian"* (`arXiv:2609.11311v1`, `math.AP`, 2026-09-10), in `namespace Papers.arxiv_2609_11311`.

## Formalization Notes

The notes below record mathematical discrepancies found in the compiled text of Frida Fejne, *"On an evolutionary equation involving the nonlocal infinity Laplacian"* (`arXiv:2609.11311v1`, `main.tex`), together with Lean 4 counterexamples on genuine domains and the amended statements formalized in `Papers/arxiv_2609_11311/`.

---

### 1. Lemma 3.4 (`lem:subissup`, `main.tex`, lines 817–872)

#### Source Statement & Discrepancy

Lemma 3.4 (`main.tex`, lines 817–872) asserts that for $0 < \alpha < 1$, a bounded open domain $\Omega \subset \mathbb{R}^{n+1}$, and continuous bounded boundary data $g : D_\Omega \setminus \Omega \to \mathbb{R}$ with a limit at spatial infinity, $\underline{H}_g$ (respectively $\overline{H}_g$) is a viscosity supersolution (respectively subsolution) of $\partial_t u - (\mathcal{L}_\infty)^\alpha u = 0$ in $\Omega$.

In the compiled proof (`main.tex`, line 848), for each $z \in \mathcal{B}_r^c(x_0, t_0) \cap \overline{\Omega}$, the proof selects $f_z \in \mathcal{L}_g \cap \tilde{\mathcal{L}}_g$ with $f_z(z) > \varphi^\epsilon(z)$ (where $\varphi^\epsilon = \underline{H}_g - \epsilon$ outside $N \times I$) and invokes *"the continuity of the functions $f_z$ and $\varphi^\epsilon$"* on all of $\overline{\Omega}$ to extract a finite subcover of the compact set $\mathcal{B}_r^c(x_0, t_0) \cap \overline{\Omega}$.

Two distinct issues arise here:
1. By Definition 3.2 (`def:upperlowerclass`), functions in $\mathcal{L}_g$ and $\tilde{\mathcal{L}}_g$ are continuous in $\Omega$ and satisfy $\limsup_{\xi \to \zeta, \xi \in \Omega} f(\xi) \le g(\zeta)$ on $\partial \Omega$; they need not be continuous on all of $\overline{\Omega}$ (`errata_lemma_3_4_discontinuous_on_closure` below).
2. More fundamentally, on a general bounded open set $\Omega \subset \mathbb{R}^{n+1}$, the statement of Lemma 3.4 itself is **false** as written: if $\Omega$ has an isolated irregular reduced boundary point $p_0 \in \partial_p \Omega$ surrounded by interior points of $\Omega$ at the same time slice $t_0$ (for example, the punctured cylinder $\Omega = (B_1(0) \times (0, 2)) \setminus \{(0, 1)\} \subset \mathbb{R}^1 \times \mathbb{R}$ with $p_0 = (0, 1) \in \partial_p \Omega$), and $g(p) = \mathbf{1}_{\{p = p_0\}}$ (continuous and bounded on $D_\Omega \setminus \Omega$, vanishing at spatial infinity), then $\underline{H}_g \equiv 0$ on $(B_1(0) \setminus \{0\}) \times \{1\}$ while $\underline{H}_g(0, 1) = g(0, 1) = 1$, violating the supersolution inequality at any $(x_0, 1) \in \Omega$ with $x_0 \neq 0$ for the constant test function $\varphi \equiv 0$.

#### Lean 4 Counterexamples

On the nonempty bounded open punctured cylinder $\Omega = (B_1(0) \times (0, 2)) \setminus \{(0, 1)\} \subset \mathbb{R}^1 \times \mathbb{R}$ with $\alpha = 1/2$ and $g(p) = \mathbf{1}_{\{p = (0, 1)\}}$, `not_isViscositySupersol_lowerPerronSol` (and dually `not_isViscositySubsol_upperPerronSol` for $-g$) in `Papers/arxiv_2609_11311/PerronRegularity.lean` refute the literal statement of Lemma 3.4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```lean
theorem Papers.arxiv_2609_11311.not_isViscositySupersol_lowerPerronSol :
    ∃ (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 1) × ℝ))
      (g : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ) (M_g L : ℝ),
      0 < α ∧ α < 1 ∧ Ω.Nonempty ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧
      ContinuousOn g (parabolicDomain Ω \ Ω) ∧
      (∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g) ∧
      Filter.Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L) ∧
      ¬ IsViscositySupersol α Ω 0 (lowerPerronSol α Ω g)
```

In addition, on the cylinder $\Omega = (-1, 1) \times (0, 1) \subset \mathbb{R}^1 \times \mathbb{R}$ with $\alpha = 1/2$ and $g \equiv 0$, the boundary modification $f = \mathrm{bdyModifyLower}(\Omega, -1, 0)$ belongs to $\tilde{\mathcal{L}}_0$ (`perronLowerClassEq (1 / 2) Ω 0`), yet is discontinuous at $(0, 0) \in \partial \Omega \subset \overline{\Omega}$:

```lean
import Papers.arxiv_2609_11311.PerronMethod

open scoped Topology
open Papers.arxiv_2609_11311

theorem errata_lemma_3_4_discontinuous_on_closure :
    let E : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let Ω := parabolicCyl E 0 1
    let f := bdyModifyLower Ω (fun _ ↦ -1) 0
    f ∈ perronLowerClassEq (1 / 2) Ω 0 ∧ ¬ ContinuousOn f (closure Ω) := by
  intro E Ω f
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hopenE : IsOpen E := Metric.isOpen_ball
  have hbddE : Bornology.IsBounded E := Metric.isBounded_ball
  have hopen : IsOpen Ω := hopenE.prod isOpen_Ioo
  have hbdd : Bornology.IsBounded Ω := hbddE.prod (Metric.isBounded_Ioo 0 1)
  have hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |(0 : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ) p| ≤ 1 :=
    fun _ _ ↦ by simp
  have hconst_mem : (fun _ : EuclideanSpace ℝ (Fin 1) × ℝ ↦ (-1 : ℝ)) ∈
      perronLowerClass (1 / 2) Ω 0 :=
    const_neg_mem_perronLowerClass hα0 hopen hbdd hg_bdd
  refine ⟨(bdyModifyLower_mem_perronLowerClassEq hα0 (by norm_num) hopen hbdd hg_bdd hconst_mem).1,
    fun hcont ↦ ?_⟩
  have h0_mem : ((0 : EuclideanSpace ℝ (Fin 1)), (0 : ℝ)) ∈ closure Ω := by
    have hcl : closure Ω = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ×ˢ Set.Icc 0 1 := by
      dsimp [Ω, parabolicCyl]
      rw [closure_prod_eq, closure_ball (0 : EuclideanSpace ℝ (Fin 1)) one_ne_zero,
        closure_Ioo zero_ne_one]
    rw [hcl]
    exact ⟨Metric.mem_closedBall_self zero_le_one, Set.left_mem_Icc.2 zero_le_one⟩
  have hseq : Filter.Tendsto (fun k : ℕ ↦ ((0 : EuclideanSpace ℝ (Fin 1)), ((k : ℝ) + 2)⁻¹))
      Filter.atTop (𝓝[closure Ω] (0, 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Filter.Eventually.of_forall fun k ↦ subset_closure ?_)
    · rw [nhds_prod_eq]
      refine (tendsto_const_nhds (x := (0 : EuclideanSpace ℝ (Fin 1)))).prodMk ?_
      have h1 : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop
      exact tendsto_inv_atTop_zero.comp h1
    · refine ⟨Metric.mem_ball_self zero_lt_one, inv_pos.2 (by positivity), ?_⟩
      rw [inv_lt_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlim1 := (hcont (0, 0) h0_mem).tendsto.comp hseq
  have hev1 : (f ∘ fun k : ℕ ↦ ((0 : EuclideanSpace ℝ (Fin 1)), ((k : ℝ) + 2)⁻¹)) =
      fun _ ↦ (-1 : ℝ) := by
    ext k
    have hk_mem : ((0 : EuclideanSpace ℝ (Fin 1)), ((k : ℝ) + 2)⁻¹) ∈ Ω :=
      ⟨Metric.mem_ball_self zero_lt_one, inv_pos.2 (by positivity), by
        rw [inv_lt_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) k]⟩
    dsimp [Function.comp, f, bdyModifyLower]
    exact ite_eq_left hk_mem
  have hf0 : f ((0 : EuclideanSpace ℝ (Fin 1)), (0 : ℝ)) = 0 := by
    have hnot : ((0 : EuclideanSpace ℝ (Fin 1)), (0 : ℝ)) ∉ Ω := fun h ↦ lt_irrefl (0 : ℝ) h.2.1
    dsimp [f, bdyModifyLower]
    exact ite_eq_right hnot
  rw [hev1, hf0] at hlim1
  have h01 : (-1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim1
  norm_num at h01
```

#### Amended Statement

In `Papers/arxiv_2609_11311/PerronRegularity.lean` (`isViscositySupersol_lowerPerronSol` and `isViscositySubsol_upperPerronSol`), the sharp repaired Lemma 3.4 assumes only `hv_cont` (that $\underline{H}_g$, respectively $\overline{H}_g$, is continuous on $\Omega \cup \partial_p \Omega$). By Crandall–Ishii–Lions self-bump regularization (`Papers/arxiv_2609_11311/PerronSelfBump.lean`), no separate boundary-attainment hypothesis (`hbdy_attain`) is required. Downstream, Theorem 4.4 (`BarriersAndExistence.lean`, `existence_uniqueness_viscositySol`), Lemma 4.6 (`Semibarriers.lean`, `exists_semibarrier_of_isRegularBoundaryPoint`), and Corollary 4.8 (`CylinderBarriers.lean`, `existence_uniqueness_viscositySol_parabolicCyl`) bypass Lemma 3.4 and are proved unconditionally without assuming a priori continuity of $\underline{H}_g$ or $\overline{H}_g$.

---

### 2. Lemma 4.7 (`lem:barrierscyl`, `main.tex`, lines 1086 & 1103)

#### Source Statement & Discrepancy

In the proof of Lemma 4.7 (`main.tex`, lines 1084–1106), for a lateral boundary point $(x_0, t_0) \in \partial E \times (T_0, T]$, `main.tex` line `1086` writes the barrier candidate without a time-damping coefficient:
$$\psi^\beta(x, t) = \varphi^\beta(x) + (t - t_0)^2, \qquad \varphi^\beta(x) = \min(|x - x_0|^\beta, R^\beta),$$
whereas line `1088` introduces $k_\beta > 0$ and `main.tex` line `1103` evaluates the supersolution inequality as if $\psi^\beta(x, t) = \varphi^\beta(x) + k_\beta (t - t_0)^2$:
$$\frac{\partial \psi^\beta}{\partial t}(x, t) - (\mathcal{L}_\infty)^\alpha \psi^\beta(x, t) \ge 2 k_\beta (t - t_0) + C(\alpha, \beta) |x - x_0|^{\beta - \alpha} \ge 0.$$
When $k_\beta = 1$ as at line `1086`, the supersolution inequality fails whenever $T - T_0$ is large enough that $2(t_0 - t) > -(\mathcal{L}_\infty)^\alpha \varphi^\beta(x)$ for $t < t_0$.

#### Lean 4 Counterexample

On $E = (-1, 1) \subset \mathbb{R}^1$, $T_0 = 0$, $T = 10$, $\alpha = 1/2$, $\beta = 1/4$, lateral boundary point $(x_0, t_0) = (1, 10) \in \partial E \times (0, 10]$, and $R = 3$, the undamped function $\psi^\beta(x, t) = \min(\|x - x_0\|^{1/4}, 3^{1/4}) + (t - 10)^2$ satisfies $\partial_t \psi^\beta(0, 1) - (\mathcal{L}_\infty)^{1/2} \psi^\beta(0, 1) \le -16 < 0$ at $(0, 1) \in E \times (0, 10)$:

```lean
import Papers.arxiv_2609_11311.CylinderBarriers
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open Papers.arxiv_2609_11311

theorem errata_lemma_4_7_undamped_barrier_fails :
    let E : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let t₀ : ℝ := 10
    let R : ℝ := 3
    let ψ : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ :=
      fun p ↦ min (‖p.1 - x₀‖ ^ ((1 : ℝ) / 4)) (R ^ ((1 : ℝ) / 4)) + (p.2 - t₀) ^ 2
    x₀ ∈ frontier E ∧
      ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ)) ∈ parabolicCyl E 0 10 ∧
      deriv (fun s ↦ ψ (0, s)) 1 - nonlocalInfLap (1 / 2) ψ 0 1 < 0 := by
  intro E x₀ t₀ R ψ
  have hx₀_norm : ‖x₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [x₀]
  have hx₀_ne0 : x₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx₀_norm
    norm_num at hx₀_norm
  refine ⟨?_, ⟨Metric.mem_ball_self zero_lt_one, by norm_num, by norm_num⟩, ?_⟩
  · dsimp [E]
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 1)) one_ne_zero, Metric.mem_sphere,
      dist_zero_right, hx₀_norm]
  · have hderiv : deriv (fun s ↦ ψ (0, s)) 1 = -18 := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ 2) (2 * (1 - t₀) ^ 1 * 1) 1 :=
        ((hasDerivAt_id (1 : ℝ)).sub_const t₀).pow 2
      have hd2 := (hasDerivAt_const (1 : ℝ)
        (min (‖(0 : EuclideanSpace ℝ (Fin 1)) - x₀‖ ^ ((1 : ℝ) / 4)) (R ^ ((1 : ℝ) / 4)))).add hd1
      have hderiv_eq : deriv (fun s ↦ ψ (0, s)) 1 =
          deriv ((fun _ : ℝ ↦
            min (‖(0 : EuclideanSpace ℝ (Fin 1)) - x₀‖ ^ ((1 : ℝ) / 4)) (R ^ ((1 : ℝ) / 4))) +
            fun s : ℝ ↦ (s - t₀) ^ 2) 1 := rfl
      rw [hderiv_eq, hd2.deriv]
      dsimp [t₀]
      norm_num
    have hval0 : min (‖(0 : EuclideanSpace ℝ (Fin 1)) - x₀‖ ^ ((1 : ℝ) / 4)) (R ^ ((1 : ℝ) / 4)) = 1 := by
      rw [zero_sub, norm_neg, hx₀_norm, Real.one_rpow, min_eq_left]
      exact Real.one_le_rpow (by dsimp [R]; norm_num) (by norm_num)
    have hlap_eq : nonlocalInfLap (1 / 2) ψ 0 1 =
        nonlocalInfLap (1 / 2)
          (fun p ↦ min (‖p.1 - x₀‖ ^ ((1 : ℝ) / 4)) (R ^ ((1 : ℝ) / 4))) 0 1 := by
      rw [nonlocalInfLap_def, nonlocalInfLap_def, nonlocalInfLapPos_def, nonlocalInfLapPos_def,
        nonlocalInfLapNeg_def, nonlocalInfLapNeg_def]
      have hdiff : ∀ y : EuclideanSpace ℝ (Fin 1),
          ψ (y, 1) - ψ (0, 1) =
            min (‖y - x₀‖ ^ ((1 : ℝ) / 4)) (R ^ ((1 : ℝ) / 4)) -
              min (‖(0 : EuclideanSpace ℝ (Fin 1)) - x₀‖ ^ ((1 : ℝ) / 4)) (R ^ ((1 : ℝ) / 4)) := by
        intro y; dsimp [ψ]; ring
      simp only [hdiff]
    have hpos_ge0 : 0 ≤ nonlocalInfLapPos (1 / 2)
        (fun p ↦ min (‖p.1 - x₀‖ ^ ((1 : ℝ) / 4)) (R ^ ((1 : ℝ) / 4))) 0 1 := by
      let y₁ : EuclideanSpace ℝ (Fin 1) := -x₀
      have hy₁_ne : y₁ ≠ 0 := neg_ne_zero.2 hx₀_ne0
      have hy₁_x₀ : ‖y₁ - x₀‖ = 2 := by
        have : y₁ - x₀ = (-2 : ℝ) • x₀ := by dsimp [y₁]; module
        rw [this, norm_smul, Real.norm_of_nonpos (by norm_num), hx₀_norm]; norm_num
      have hnum_ge0 : 0 ≤ min (‖y₁ - x₀‖ ^ ((1 : ℝ) / 4)) (R ^ ((1 : ℝ) / 4)) - 1 := by
        rw [hy₁_x₀, sub_nonneg]
        exact le_min (Real.one_le_rpow (by norm_num) (by norm_num))
          (Real.one_le_rpow (by dsimp [R]; norm_num) (by norm_num))
      have hden_ge0 : 0 ≤ ‖(0 : EuclideanSpace ℝ (Fin 1)) - y₁‖ ^ ((1 : ℝ) / 2) :=
        Real.rpow_nonneg (norm_nonneg _) _
      refine (div_nonneg hnum_ge0 hden_ge0).trans ?_
      rw [nonlocalInfLapPos_def]
      refine le_csSup ?_ ⟨y₁, hy₁_ne, by dsimp only; rw [hval0]⟩
      refine ⟨max 1 (R ^ ((1 : ℝ) / 4) / (1 / 2 : ℝ) ^ ((1 : ℝ) / 2)), ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      rw [hval0]
      have hy_pos : 0 < ‖0 - y‖ := norm_sub_pos_iff.2 (Ne.symm hy)
      by_cases hy_near : ‖y‖ < 1 / 2
      · have hy_x₀ : ‖y - x₀‖ ≤ 1 + ‖y‖ := by
          have := norm_sub_le y x₀
          linarith
        have hbern : (1 + ‖y‖) ^ ((1 : ℝ) / 4) ≤ 1 + ((1 : ℝ) / 4) * ‖y‖ :=
          rpow_one_add_le_one_add_mul_self (by linarith [norm_nonneg y]) (by norm_num) (by norm_num)
        have hnum_le : min (‖y - x₀‖ ^ ((1 : ℝ) / 4)) (R ^ ((1 : ℝ) / 4)) - 1 ≤ ‖y‖ ^ ((1 : ℝ) / 2) := by
          have hy_le1 : ‖y‖ ≤ 1 := by linarith
          have hy_rpow : ‖y‖ ≤ ‖y‖ ^ ((1 : ℝ) / 2) := by
            have h1 := Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.2 hy) hy_le1
              (by norm_num : (1 : ℝ) / 2 ≤ 1)
            rwa [Real.rpow_one] at h1
          calc min (‖y - x₀‖ ^ ((1 : ℝ) / 4)) (R ^ ((1 : ℝ) / 4)) - 1
              ≤ ‖y - x₀‖ ^ ((1 : ℝ) / 4) - 1 := sub_le_sub_right (min_le_left _ _) 1
            _ ≤ (1 + ‖y‖) ^ ((1 : ℝ) / 4) - 1 :=
                sub_le_sub_right (Real.rpow_le_rpow (norm_nonneg _) hy_x₀ (by norm_num)) 1
            _ ≤ ((1 : ℝ) / 4) * ‖y‖ := by linarith
            _ ≤ ‖y‖ ^ ((1 : ℝ) / 2) := by linarith [norm_nonneg y]
        rw [zero_sub, norm_neg] at hy_pos ⊢
        calc (min (‖y - x₀‖ ^ ((1 : ℝ) / 4)) (R ^ ((1 : ℝ) / 4)) - 1) / ‖y‖ ^ ((1 : ℝ) / 2)
            ≤ ‖y‖ ^ ((1 : ℝ) / 2) / ‖y‖ ^ ((1 : ℝ) / 2) :=
              div_le_div_of_nonneg_right hnum_le (Real.rpow_nonneg (norm_nonneg _) _)
          _ = 1 := div_self (Real.rpow_pos_of_pos hy_pos _).ne'
          _ ≤ max 1 _ := le_max_left _ _
      · push Not at hy_near
        have hden : (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) ≤ ‖0 - y‖ ^ ((1 : ℝ) / 2) := by
          rw [zero_sub, norm_neg]
          exact Real.rpow_le_rpow (by norm_num) hy_near (by norm_num)
        have hnum_le_R : min (‖y - x₀‖ ^ ((1 : ℝ) / 4)) (R ^ ((1 : ℝ) / 4)) - 1 ≤
            R ^ ((1 : ℝ) / 4) := by
          linarith [min_le_right (‖y - x₀‖ ^ ((1 : ℝ) / 4)) (R ^ ((1 : ℝ) / 4))]
        calc (min (‖y - x₀‖ ^ ((1 : ℝ) / 4)) (R ^ ((1 : ℝ) / 4)) - 1) / ‖0 - y‖ ^ ((1 : ℝ) / 2)
            ≤ R ^ ((1 : ℝ) / 4) / ‖0 - y‖ ^ ((1 : ℝ) / 2) :=
              div_le_div_of_nonneg_right hnum_le_R (Real.rpow_nonneg (norm_nonneg (0 - y)) _)
          _ ≤ R ^ ((1 : ℝ) / 4) / (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg (by dsimp [R]; norm_num) _)
                (Real.rpow_pos_of_pos (by norm_num) _) hden
          _ ≤ max 1 _ := le_max_right _ _
    have hneg_ge : -2 ≤ nonlocalInfLapNeg (1 / 2)
        (fun p ↦ min (‖p.1 - x₀‖ ^ ((1 : ℝ) / 4)) (R ^ ((1 : ℝ) / 4))) 0 1 := by
      rw [nonlocalInfLapNeg_def]
      refine le_csInf ⟨_, ⟨x₀, hx₀_ne0, rfl⟩⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      rw [hval0]
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
      by_cases hy_near : ‖y‖ < 1 / 2
      · have hyx₀_ge : 1 - ‖y‖ ≤ ‖y - x₀‖ := by
          have htri : ‖x₀‖ ≤ ‖x₀ - y‖ + ‖y‖ := by
            simpa using norm_add_le (x₀ - y) y
          rw [norm_sub_rev x₀ y] at htri
          linarith
        have h1y_pos : 0 < 1 - ‖y‖ := by linarith
        have h1y_le1 : 1 - ‖y‖ ≤ 1 := by linarith [norm_nonneg y]
        have h1y_rpow : 1 - ‖y‖ ≤ (1 - ‖y‖) ^ ((1 : ℝ) / 4) := by
          have h1 := Real.rpow_le_rpow_of_exponent_ge h1y_pos h1y_le1
            (by norm_num : (1 : ℝ) / 4 ≤ 1)
          rwa [Real.rpow_one] at h1
        have hmin_ge : 1 - ‖y‖ ≤ min (‖y - x₀‖ ^ ((1 : ℝ) / 4)) (R ^ ((1 : ℝ) / 4)) :=
          le_min (h1y_rpow.trans (Real.rpow_le_rpow h1y_pos.le hyx₀_ge (by norm_num)))
            (h1y_le1.trans (Real.one_le_rpow (by dsimp [R]; norm_num) (by norm_num)))
        have hy_le1 : ‖y‖ ≤ 1 := by linarith
        have hy_rpow : ‖y‖ ≤ ‖y‖ ^ ((1 : ℝ) / 2) := by
          have h1 := Real.rpow_le_rpow_of_exponent_ge hy_pos hy_le1
            (by norm_num : (1 : ℝ) / 2 ≤ 1)
          rwa [Real.rpow_one] at h1
        rw [zero_sub, norm_neg]
        rw [← neg_le_neg_iff, neg_neg, ← neg_div, neg_sub]
        calc (1 - min (‖y - x₀‖ ^ ((1 : ℝ) / 4)) (R ^ ((1 : ℝ) / 4))) / ‖y‖ ^ ((1 : ℝ) / 2)
            ≤ ‖y‖ / ‖y‖ ^ ((1 : ℝ) / 2) :=
              div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg y) _)
          _ ≤ ‖y‖ ^ ((1 : ℝ) / 2) / ‖y‖ ^ ((1 : ℝ) / 2) :=
              div_le_div_of_nonneg_right hy_rpow (Real.rpow_nonneg (norm_nonneg y) _)
          _ = 1 := div_self (Real.rpow_pos_of_pos hy_pos _).ne'
          _ ≤ 2 := by norm_num
      · push Not at hy_near
        have hhalf_le : (1 / 2 : ℝ) ≤ ‖y‖ ^ ((1 : ℝ) / 2) := by
          have hsq : ((1 / 2 : ℝ)) ^ 2 ≤ (‖y‖ ^ ((1 : ℝ) / 2)) ^ 2 := by
            rw [← Real.rpow_natCast (‖y‖ ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul (norm_nonneg y)]
            norm_num
            linarith
          nlinarith [Real.rpow_nonneg (norm_nonneg y) ((1 : ℝ) / 2)]
        rw [zero_sub, norm_neg]
        rw [← neg_le_neg_iff, neg_neg, ← neg_div, neg_sub]
        have hnum_le1 : 1 - min (‖y - x₀‖ ^ ((1 : ℝ) / 4)) (R ^ ((1 : ℝ) / 4)) ≤ 1 := by
          have h0 : 0 ≤ min (‖y - x₀‖ ^ ((1 : ℝ) / 4)) (R ^ ((1 : ℝ) / 4)) :=
            le_min (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (by dsimp [R]; norm_num) _)
          linarith
        calc (1 - min (‖y - x₀‖ ^ ((1 : ℝ) / 4)) (R ^ ((1 : ℝ) / 4))) / ‖y‖ ^ ((1 : ℝ) / 2)
            ≤ 1 / ‖y‖ ^ ((1 : ℝ) / 2) :=
              div_le_div_of_nonneg_right hnum_le1 (Real.rpow_nonneg (norm_nonneg y) _)
          _ ≤ 1 / (1 / 2 : ℝ) := div_le_div_of_nonneg_left zero_le_one (by norm_num) hhalf_le
          _ = 2 := by norm_num
    rw [hlap_eq, nonlocalInfLap_def]
    linarith
```

#### Amended Statement

In `Papers/arxiv_2609_11311/CylinderBarriers.lean` (`exists_lateral_barrier_on_slab` and `exists_barrier_parabolicCyl`), the lateral barrier explicitly includes the positive damping factor $k_\beta = \frac{C(\alpha, \beta) R^{\beta - \alpha}}{2(T - T_0) + 1} > 0$ in $\psi^\beta(x, t) = \varphi^\beta(x) + k_\beta (t - t_0)^2$, matching `main.tex` line `1103`.

---

### 3. Definition 4.2 & Proposition 4.3 (`def:barrier`, `prop:regular`, `main.tex`, lines 953–964)

#### Source Statement & Discrepancy

Definition 4.2 (`main.tex`, lines 953–960) defines a barrier $\psi$ for a boundary point $\xi_0 \in \partial \Omega$ by three conditions:
1. $\psi \ge 0$, $\psi \in C(\Omega)$, and $\psi$ is a viscosity supersolution to $\partial_t u - (\mathcal{L}_\infty)^\alpha u = 0$ in $\Omega$,
2. for all $\delta > 0$, $\inf_{\xi \in D_\Omega \setminus B_\delta(\xi_0)} \psi(\xi) > 0$,
3. $\psi(\xi_0) = 0$.

Proposition 4.3 (`main.tex`, lines 962–996) asserts that for $0 < \alpha < 1$ and $\xi_0 \in \partial \Omega$, if there exists a barrier at $\xi_0$, then $\xi_0$ is a regular boundary point (Definition 4.1, $\lim_{\xi \in \Omega, \xi \to \xi_0} \overline{H}_g(\xi) = g(\xi_0) = \lim_{\xi \in \Omega, \xi \to \xi_0} \underline{H}_g(\xi)$). In line `986` of the proof, the author writes that since $\psi(\xi_0) = 0$, $w^-(\xi) = g(\xi_0) - \epsilon - M \psi(\xi) \ge g(\xi_0) - 2\epsilon$ in $B_r(\xi_0) \cap \overline{\Omega}$ for small $r > 0$.

However, literal Definition 4.2 assumes continuity of $\psi$ only in the open interior $\Omega$ ($\psi \in C(\Omega)$) together with $\psi(\xi_0) = 0$, omitting the interior boundary limit $\lim_{\xi \in \Omega, \xi \to \xi_0} \psi(\xi) = 0$. Without that limit condition, $\psi$ can jump from $0$ at $\xi_0$ to $1$ everywhere else, satisfying all literal clauses of Definition 4.2 at any boundary point $\xi_0 \in \partial \Omega$ (including irregular top boundary points $t = T$ where $\underline{H}_g$ and $\overline{H}_g$ need not approach $g(\xi_0)$).

#### Lean 4 Counterexample

This counterexample is formalized and kernel-checked as the public theorem `Papers.arxiv_2609_11311.not_isRegularBoundaryPoint_of_literal_barrier` in `Papers/arxiv_2609_11311/CylinderBarriers.lean`. On the nonempty bounded open cylinder $\Omega = (-1, 1) \times (0, 1) \subset \mathbb{R}^1 \times \mathbb{R}$ with $\alpha = 1/2$, continuous bounded boundary data $g(x, t) = \max(0, 1 - \|x\|) \, t$ (vanishing at spatial infinity and on the entire parabolic boundary $\partial \tilde{Q}_1$), and top boundary point $\xi_0 = (0, 1) \in \partial \Omega$, the indicator complement $\psi(p) = 0$ if $p = \xi_0$ and $1$ otherwise satisfies all five literal clauses of Definition 4.2, whereas $\underline{H}_g = \overline{H}_g = 0$ identically on $\Omega$ and $g(\xi_0) = 1 \neq 0$, giving a counterexample to literal Proposition 4.3:

```lean
import Papers.arxiv_2609_11311.CylinderBarriers

open scoped Topology
open Papers.arxiv_2609_11311

theorem errata_prop_4_3_literal_barrier_fails :
    let E : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let Ω := parabolicCyl E 0 1
    let ξ₀ : EuclideanSpace ℝ (Fin 1) × ℝ := (0, 1)
    let g : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ := fun p ↦ max 0 (1 - ‖p.1‖) * p.2
    let ψ : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ :=
      fun p ↦ @ite _ (p = ξ₀) (Classical.propDecidable _) 0 1
    (ξ₀ ∈ frontier Ω ∧
      (∀ p ∈ parabolicDomain Ω, 0 ≤ ψ p) ∧
      ContinuousOn ψ Ω ∧
      IsViscositySupersol (1 / 2) Ω 0 ψ ∧
      (∀ δ > 0, ∃ c > 0, ∀ p ∈ parabolicDomain Ω, δ ≤ dist p ξ₀ → c ≤ ψ p) ∧
      ψ ξ₀ = 0) ∧
    ContinuousOn g (parabolicDomain Ω \ Ω) ∧
    (∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ 1) ∧
    Filter.Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 0) ∧
    (∀ p ∈ Ω, lowerPerronSol (1 / 2) Ω g p = 0 ∧ upperPerronSol (1 / 2) Ω g p = 0) ∧
    g ξ₀ = 1 ∧
    ¬ IsRegularBoundaryPoint (1 / 2) Ω g ξ₀ :=
  not_isRegularBoundaryPoint_of_literal_barrier
```

#### Amended Statement

In `Papers/arxiv_2609_11311/RegularBoundary.lean`, `IsBarrier` adds solely the sharp missing boundary limit $\lim_{\xi \in \Omega, \xi \to \xi_0} \psi(\xi) = 0$ (`Tendsto ψ (𝓝[Ω] ξ₀) (𝓝 0)`), keeping `ContinuousOn ψ Ω` without assuming global boundedness of $\psi$ or continuity along the rest of $\partial \Omega$. Proposition 4.3 (`isRegularBoundaryPoint_of_isBarrier`) and Theorem 4.4 (`BarriersAndExistence.lean`, `existence_uniqueness_viscositySol`) are proved in full under this sharp barrier definition by truncating $\psi$ to $\min(\psi, 1)$ in `exists_lowerClass_barrier_witness` and `exists_upperClass_barrier_witness`.

## Source & Attribution

- **Title**: *On an evolutionary equation involving the nonlocal infinity Laplacian*
- **Author(s)**: Frida Fejne
- **Copyright**: Copyright © 2026 Frida Fejne (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.11311 (`arXiv:2609.11311v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

This formalization covers all compiled definitions, lemmas, propositions, theorems, and corollaries in `main.tex` (excluding `\begin{comment}...\end{comment}` blocks that are not compiled into the preprint), using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Parabolic domain geometry, nonlocal $\alpha$-infinity Laplacian, and viscosity solutions** (`§2.1`–`§2.2`, `Defs.lean`).
2. **Semicontinuity on patched test functions, radial quadratic cone formula, and pointwise viscosity evaluation** (`§2.3`, `ViscosityOperators.lean`).
3. **Comparison principle on bounded open spacetime domains** (`§2.4`, Proposition 2.9, `ComparisonPrinciple.lean`).
4. **Perron's method, stability under envelopes for $0 < \alpha \le 1$, boundary value attainment, and viscosity regularity** (`§3` & `Appendix A`, Lemmas 3.1, 3.3, 3.4, A.2, `PerronEnvelopes.lean`, `PerronMethod.lean`, `PerronRegularity.lean`, `PerronSelfBump.lean`).
5. **Regular boundary points, barriers, semibarriers for $0 < \alpha \le 1$, cylindrical/slab barriers, and Perron existence & uniqueness** (`§4.1`–`§4.3`, Proposition 4.3, Theorem 4.4, Lemmas 4.6, 4.7, 4.9, Corollary 4.8, `RegularBoundary.lean`, `BarriersAndExistence.lean`, `Semibarriers.lean`, `CylinderBarriers.lean`), together with a constructive non-vacuity witness on $B_1(0) \times (0, 1) \subset \mathbb{R}^1 \times \mathbb{R}$.

Three minor statement discrepancies in the compiled source are documented with Lean counterexamples and amended statements in `## Formalization Notes`:
- **Lemma 3.4 (`lem:subissup`)**: the literal unconditional statement on general bounded open sets $\Omega \subset \mathbb{R}^{n+1}$ is false (`not_isViscositySupersol_lowerPerronSol` and `not_isViscositySubsol_upperPerronSol` in [`PerronRegularity.lean`](Papers/arxiv_2609_11311/PerronRegularity.lean)), and elements of $\tilde{\mathcal{L}}_g$ need not be continuous on $\overline{\Omega}$. The sharp repaired Lemma 3.4 (`isViscositySupersol_lowerPerronSol` and `isViscositySubsol_upperPerronSol`) assumes only `hv_cont` (continuity on $\Omega \cup \partial_p \Omega$); in [`BarriersAndExistence.lean`](Papers/arxiv_2609_11311/BarriersAndExistence.lean), [`Semibarriers.lean`](Papers/arxiv_2609_11311/Semibarriers.lean), and [`CylinderBarriers.lean`](Papers/arxiv_2609_11311/CylinderBarriers.lean), Theorem 4.4, Lemma 4.6, and Corollary 4.8 bypass Lemma 3.4 and are proved unconditionally without assuming a priori continuity of $\underline{H}_g$ or $\overline{H}_g$ via Crandall–Ishii–Lions self-bump regularization ([`PerronSelfBump.lean`](Papers/arxiv_2609_11311/PerronSelfBump.lean)).
- **Lemma 4.7 (`lem:barrierscyl`)**: `main.tex` line `1086` omits the positive damping factor $k_\beta$ on $(t - t_0)^2$ that appears at line `1103`; the formalized barrier includes $k_\beta = C(\alpha, \beta) R^{\beta - \alpha} / (2(T - T_0) + 1) > 0$.
- **Definition 4.2 & Proposition 4.3 (`def:barrier`, `prop:regular`)**: literal Definition 4.2 (`main.tex:953-960`) assumes $\psi \in C(\Omega)$ and $\psi(\xi_0) = 0$ without $\lim_{\xi \in \Omega, \xi \to \xi_0} \psi(\xi) = 0$, under which Proposition 4.3 fails at top boundary points (`Papers.arxiv_2609_11311.not_isRegularBoundaryPoint_of_literal_barrier` in [`CylinderBarriers.lean`](Papers/arxiv_2609_11311/CylinderBarriers.lean)). In [`RegularBoundary.lean`](Papers/arxiv_2609_11311/RegularBoundary.lean), `IsBarrier` adds the sharp interior limit `Tendsto ψ (𝓝[Ω] ξ₀) (𝓝 0)` (truncating $\psi$ to $\min(\psi, 1)$ so no boundedness or reduced-boundary continuity assumption on $\psi$ is needed).

Three statement-level clarifications in the Lean formalization are also noted:
- **Definitions 2.1 & 2.4 (`def:viscsol`, `def:viscsolspace`)**: `IsViscositySubsol` and `IsStationaryViscositySubsol` in [`Defs.lean`](Papers/arxiv_2609_11311/Defs.lean) include the explicit `BddAbove` guard on the nonlocal difference quotients (reflecting $+\infty$ in extended reals, since `BddBelow` holds automatically from $u \le \varphi$ and sub-$\alpha$ growth) so `nonlocalInfLap` is well-defined without hidden boundedness (paired with a non-constant witness for `IsStationaryViscositySubsol` in `Defs.lean`).
- **Lemma 2.5 (`lem:Linfusc`)**: `upperSemicontinuousOn_nonlocalInfLap_patchTestFun` and `lowerSemicontinuousOn_nonlocalInfLap_patchTestFun` in [`ViscosityOperators.lean`](Papers/arxiv_2609_11311/ViscosityOperators.lean) state $\varphi \in C^1(N \times I) \cap C(\overline{N \times I})$ (`ContDiffOn ℝ 1 φ (N ×ˢ I)` and `ContinuousOn φ (closure (N ×ˢ I))`) with explicit `HasSubAlphaGrowth α T₀ T u` and `Bornology.IsBounded (N ×ˢ I)`, which is minimal to prevent boundary blow-up of difference quotients.
- **Lemma 3.1 & Lemma A.2 (`lem:supsubissub`, `lem:strictmax`)**: `isViscositySubsol_uscEnv_sSup` and `isViscositySupersol_lscEnv_sInf` in [`PerronEnvelopes.lean`](Papers/arxiv_2609_11311/PerronEnvelopes.lean) make explicit $0 < \alpha \le 1$, `A.Nonempty`, and a uniform sub-$\alpha$ growth bound on $\mathcal{A}$ over $\mathbb{R}^n \times [T_0, T]$, while `exists_strict_max_seq` assumes local uniform boundedness of $\mathcal{A}$ on compact subsets of $N \times I$. `IsSemibarrier` in [`Semibarriers.lean`](Papers/arxiv_2609_11311/Semibarriers.lean) matches Definition 4.5 1-to-1 with no boundedness assumption.

## Module Map

| Source Section | Compiled Labels / Items | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| `§2.1`–`§2.2` | `def:viscsol`, `def:viscsolspace`, `rmk:posneg`, `rmk:strict_touching` | [`Defs.lean`](Papers/arxiv_2609_11311/Defs.lean) | `parabolicDomain`, `reducedBoundary`, `atSpatialInf`, `nonlocalInfLap`, `HasSubAlphaGrowth`, `IsViscositySubsol`, `IsViscositySupersol`, `IsViscositySol`, `isViscositySubsol_iff_strict` |
| `§2.3` | `lem:Linfusc`, `lem:simple`, `lem:mincone`, `lem:Linfpointwisespace`, `cor:Linfpointwise` | [`ViscosityOperators.lean`](Papers/arxiv_2609_11311/ViscosityOperators.lean) | `lowerSemicontinuousOn_nonlocalInfLap_patchTestFun`, `one_lt_coneAux_le_two`, `nonlocalInfLap_min_sq`, `nonlocalInfLap_ge_of_isStationaryViscositySubsol`, `dt_sub_nonlocalInfLap_le_of_isViscositySubsol` |
| `§2.4` | Proposition 2.9 (`lem:compprinc`) | [`ComparisonPrinciple.lean`](Papers/arxiv_2609_11311/ComparisonPrinciple.lean) | `comparisonPrinciple` |
| `§3` & `App. A` | Lemma 3.1 (`lem:supsubissub`), Lemma A.2 (`lem:strictmax`) | [`PerronEnvelopes.lean`](Papers/arxiv_2609_11311/PerronEnvelopes.lean) | `exists_strict_max_seq`, `isViscositySubsol_uscEnv_sSup`, `isViscositySupersol_lscEnv_sInf`, `isViscositySubsol_sup_of_le_one` |
| `§3` | Definition 3.2 (`def:upperlowerclass`), Lemma 3.3 (`lem:Perronbdy`) | [`PerronMethod.lean`](Papers/arxiv_2609_11311/PerronMethod.lean) | `perronUpperClass`, `perronLowerClass`, `upperPerronSol`, `lowerPerronSol`, `lowerPerronSol_eq_on_compl`, `upperPerronSol_eq_on_compl` |
| `§3` | Lemma 3.4 (`lem:subissup`) | [`PerronRegularity.lean`](Papers/arxiv_2609_11311/PerronRegularity.lean) | `isViscositySupersol_lowerPerronSol`, `isViscositySubsol_upperPerronSol` |
| `§3`–`§4` | Perron self-bump stability | [`PerronSelfBump.lean`](Papers/arxiv_2609_11311/PerronSelfBump.lean) | `isViscositySupersol_lscEnv_of_self_bump`, `isViscositySubsol_uscEnv_of_self_bump` |
| `§4.1` | Definition 4.1 (`def:regular`), Definition 4.2 (`def:barrier`), Proposition 4.3 (`prop:regular`) | [`RegularBoundary.lean`](Papers/arxiv_2609_11311/RegularBoundary.lean) | `IsRegularBoundaryPoint`, `IsBarrier`, `isRegularBoundaryPoint_of_isBarrier` |
| `§4.1` | Theorem 4.4 (`thm:existence`) | [`BarriersAndExistence.lean`](Papers/arxiv_2609_11311/BarriersAndExistence.lean) | `existence_uniqueness_viscositySol` |
| `§4.2` | Definition 4.5 (`def:semibarriers`), Lemma 4.6 (`lem:cones2`) | [`Semibarriers.lean`](Papers/arxiv_2609_11311/Semibarriers.lean) | `IsSemibarrier`, `exists_semibarrier_of_isRegularBoundaryPoint` |
| `§4.3` | Lemma 4.7 (`lem:barrierscyl`), Corollary 4.8, Lemma 4.9 (`lem:barriersgen`) | [`CylinderBarriers.lean`](Papers/arxiv_2609_11311/CylinderBarriers.lean) | `parabolicCylReducedBoundary`, `exists_barrier_parabolicCyl`, `existence_uniqueness_viscositySol_parabolicCyl`, `exists_barrier_general`, `nonvacuity_unit_interval_cyl`, `not_isRegularBoundaryPoint_of_literal_barrier` |
