module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ashwin, Claire Postlethwaite, Jan
   Sieber, "Local interaction of two systems with saddle-node bifurcations: mutualistic and
   mixed cases", arXiv:2605.03557 (v1), https://arxiv.org/abs/2605.03557, DOI:
   https://doi.org/10.1088/1361-6544/ae788a. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarNormalForm.HopfBifurcation
public import Papers.arxiv_2605_03557.HopfAndBautin

/-!
# Supercritical and Subcritical Hopf Periodic-Orbit Branches in the Mixed Regime

Formalization under standard Lean axioms of the Poincaré–Andronov–Hopf periodic-orbit bifurcation
branches and Floquet stability exchange along the trace-zero locus `\mu = 0` (`\lambda =
\lambda_{\mathrm{Tr}0}`) of the mixed-regime normal form (`\alpha\beta < 0`) from Section 2.3
(lines 262, 272) and Section 4.2 (lines 440–445) of `arXiv:2605.03557v1` (`main-new.tex` in
`arXiv:2605.03557`):

1. **General mixed-regime Hopf periodic-orbit branch (`exists_hopf_periodic_branch_vectorFieldMu`,
   Section 2.3, line 272)**: for any `\alpha + \beta \ne 0` and `\gamma^2 < -\alpha\beta(\alpha +
   \beta)^2`, instantiates `ODE.exists_planar_hopf_bifurcation` on `vectorFieldMu \alpha \beta` at
   `\mu_0 = 0`, `p_0 = traceZeroEq \alpha \beta \gamma`, `\omega = hopfOmega \alpha \beta \gamma`,
   producing `C^4` equilibria `x_eq` and `C^3` periodic orbits `\gamma r` of period `T r > 0` with
   exact second derivative `\mu''(0) = 2\beta\gamma / ((\alpha + \beta)\omega^2)`, unit tangent
   Floquet multiplier, and Abel–Liouville monodromy determinant
   `\det M(r) = \exp(\int_0^{T(r)} 2(\gamma_1(r, s) + \gamma_2(r, s))\,ds)`.
2. **Canonical mixed-wedge supercritical (`0 < \gamma`) and subcritical (`\gamma < 0`) periodic
   orbits (`supercritical_hopf_periodic_orbits_of_gam_pos` &
   `subcritical_hopf_periodic_orbits_of_gam_neg`, Section 2.3, line 262; Section 4.2, lines
   440–445)**: when `\beta < 0 < \alpha` and `|\beta| < \alpha` (`0 < \alpha + \beta`) with
   `\gamma_{TB-} < \gamma < \gamma_{TB+}`, proves `\gamma > 0` yields exponentially attracting
   periodic orbits (`0 < \det M(r) < 1`) bifurcating into `\mu(r) < 0` around the unstable
   equilibrium `x_eq(\mu(r))`, whereas `\gamma < 0` yields hyperbolic unstable periodic orbits
   (`1 < \det M(r)`) bifurcating into `\mu(r) > 0` coexisting with the locally asymptotically
   stable Hurwitz equilibrium `x_eq(\mu(r))`.
3. **Concrete Figure 2 benchmark witnesses (`mixed_supercritical_and_subcritical_hopf_witness`)**:
   instantiates both regimes on `(\alpha, \beta) = (31/10, -13/10)` at `\gamma = 1` and `\gamma =
   -1` with zero free assumptions.

## Main declarations

- `Papers.arxiv_2605_03557.exists_hopf_periodic_branch_vectorFieldMu`.
- `Papers.arxiv_2605_03557.canonical_mixed_wedge_iff`,
  `Papers.arxiv_2605_03557.supercritical_hopf_periodic_orbits_of_gam_pos`,
  `Papers.arxiv_2605_03557.subcritical_hopf_periodic_orbits_of_gam_neg`.
- `Papers.arxiv_2605_03557.mixed_supercritical_and_subcritical_hopf_witness`.

## Source correspondence

- Section 2.3 (`main-new.tex`, lines 262, 272): supercritical (`\gamma > 0`)
  and subcritical (`\gamma < 0`) Hopf bifurcations at `\mu = 0` across `\gamma_{TB-} < \gamma <
  \gamma_{TB+}`.
- Section 4.2 (`main-new.tex`, lines 440–445): subcritical unstable
  periodic orbit coexisting with the stable equilibrium for `\gamma < 0, \mu > 0`, and
  supercritical stable periodic orbit for `\gamma > 0, \mu < 0`.

## Formalization Notes

- Section 4.2, line 442: *"For `\mu > 0`, the Hopf bifurcation is supercritical"* is a prose typo
  for `\gamma > 0` (at `\mu = 0`, bifurcating into `\mu < 0`; see
  `README.md#formalization-notes`, Item 5).
-/

public section

open Filter Matrix Metric Set Topology
open scoped Matrix.Norms.Operator

namespace Papers.arxiv_2605_03557

/-! ### 1. General Mixed-Regime Hopf Periodic-Orbit Branch -/

section GeneralMixedHopfBranch

private lemma contDiff4_uncurry_vectorFieldMu (α β gam : ℝ) :
    ContDiff ℝ 4 (fun q : ℝ × (ℝ × ℝ) ↦ vectorFieldMu α β q.1 gam q.2) := by
  have hfun : (fun q : ℝ × (ℝ × ℝ) ↦ vectorFieldMu α β q.1 gam q.2) =
      fun q : ℝ × (ℝ × ℝ) ↦
        (q.2.1 ^ 2 - q.1 - lambdaTr0 gam α β - gam + 2 * α * q.2.2,
          q.2.2 ^ 2 - q.1 - lambdaTr0 gam α β + gam + 2 * β * q.2.1) := by
    funext ⟨mu, x, y⟩; exact vectorFieldMu_apply α β mu gam x y
  rw [hfun]
  have hp₁ : ContDiff ℝ 4 (fun q : ℝ × (ℝ × ℝ) ↦ q.1) := contDiff_fst
  have hx₁ : ContDiff ℝ 4 (fun q : ℝ × (ℝ × ℝ) ↦ q.2.1) := contDiff_fst.comp contDiff_snd
  have hy₁ : ContDiff ℝ 4 (fun q : ℝ × (ℝ × ℝ) ↦ q.2.2) := contDiff_snd.comp contDiff_snd
  refine ContDiff.prodMk ?_ ?_
  · exact (((hx₁.pow 2).sub hp₁).sub contDiff_const).sub contDiff_const |>.add
      (contDiff_const.mul hy₁)
  · exact (((hy₁.pow 2).sub hp₁).sub contDiff_const).add contDiff_const |>.add
      (contDiff_const.mul hx₁)

private lemma prodFDerivMatrix_vectorFieldMu_eq (α β mu gam : ℝ) (p : ℝ × ℝ) :
    ODE.prodFDerivMatrix (vectorFieldMu α β mu gam) p = jacobian α β p.1 p.2 := by
  rw [ODE.prodFDerivMatrix_def, vectorFieldMu_def,
    (hasFDerivAt_vectorField α β (mu + lambdaTr0 gam α β) gam p).fderiv,
    ODE.prodCLMMatrix_prodMatrixCLM]

/-- **General mixed-regime Hopf periodic-orbit branch theorem** (`Section 2.3`, line 272): for any
`α + β ≠ 0` and `gam ^ 2 < -α * β * (α + β) ^ 2`, `vectorFieldMu α β` undergoes a planar Hopf
bifurcation at `μ = 0` from `traceZeroEq α β gam` with frequency `hopfOmega α β gam`, exact second
derivative `iteratedDeriv 2 μ 0 = 2 * β * gam / ((α + β) * (hopfOmega α β gam) ^ 2)`, `C³`
periodic orbits `γ r` of period `T r > 0`, unit tangent Floquet multiplier, Abel–Liouville
monodromy determinant, and Floquet stability exchange whenever `gam ≠ 0`. -/
theorem exists_hopf_periodic_branch_vectorFieldMu {α β gam : ℝ} (hab : α + β ≠ 0)
    (hgam : gam ^ 2 < -α * β * (α + β) ^ 2) :
    let p₀ := traceZeroEq α β gam
    let ω := hopfOmega α β gam
    ∃ (δ : ℝ) (x_eq : ℝ → ℝ × ℝ) (μ T : ℝ → ℝ) (γ : ℝ → ℝ → ℝ × ℝ),
      0 < δ ∧
      (x_eq 0 = p₀ ∧ ContDiffAt ℝ 4 x_eq 0 ∧
        ∀ᶠ m in 𝓝 (0 : ℝ), vectorFieldMu α β m gam (x_eq m) = (0, 0)) ∧
      (μ 0 = 0 ∧ T 0 = 2 * Real.pi / ω ∧ ContDiffAt ℝ 3 μ 0 ∧ ContDiffAt ℝ 3 T 0 ∧
        deriv μ 0 = 0 ∧ deriv T 0 = 0 ∧
        iteratedDeriv 2 μ 0 = 2 * β * gam / ((α + β) * ω ^ 2)) ∧
      (ContDiffOn ℝ 3 (fun q : ℝ × ℝ ↦ γ q.1 q.2) (ball 0 δ ×ˢ univ) ∧
        (∀ t : ℝ, γ 0 t = p₀) ∧
        (∀ r ∈ ball (0 : ℝ) δ,
          0 < T r ∧ Function.Periodic (γ r) (T r) ∧
            γ r 0 = x_eq (μ r) + r • ((1 : ℝ), (0 : ℝ)) ∧
            ∀ t : ℝ, HasDerivAt (γ r) (vectorFieldMu α β (μ r) gam (γ r t)) t) ∧
        (∀ r ∈ ball (0 : ℝ) δ, r ≠ 0 →
          (∃ t₁ t₂ : ℝ, γ r t₁ ≠ γ r t₂) ∧ ∀ t : ℝ, γ r t ≠ x_eq (μ r))) ∧
      (∀ ρ > 0, ∃ δ' ∈ Ioo 0 δ, ∀ r ∈ ball (0 : ℝ) δ',
        |μ r| < ρ ∧ ∀ t : ℝ, ‖γ r t - p₀‖ < ρ) ∧
      (∀ r ∈ ball (0 : ℝ) δ, r ≠ 0 →
        (let v₀ : Fin 2 → ℝ := fun i ↦
            if i = 0 then (vectorFieldMu α β (μ r) gam (γ r 0)).1
            else (vectorFieldMu α β (μ r) gam (γ r 0)).2;
          v₀ ≠ 0 ∧
            TauCeti.monodromyOp (fun t ↦ jacobian α β (γ r t).1 (γ r t).2) (T r) 0 *ᵥ v₀ = v₀) ∧
        (TauCeti.monodromyOp (fun t ↦ jacobian α β (γ r t).1 (γ r t).2) (T r) 0).det =
          Real.exp (∫ s in (0 : ℝ)..(T r), 2 * ((γ r s).1 + (γ r s).2))) ∧
      (gam ≠ 0 → ∃ δ₁ ∈ Ioo 0 δ, ∀ r ∈ ball (0 : ℝ) δ₁, r ≠ 0 →
        0 < μ r * (β * gam / (α + β)) ∧
        (β * gam < 0 →
          ∫ s in (0 : ℝ)..(T r), 2 * ((γ r s).1 + (γ r s).2) < 0 ∧
          0 < (TauCeti.monodromyOp (fun t ↦ jacobian α β (γ r t).1 (γ r t).2) (T r) 0).det ∧
          (TauCeti.monodromyOp (fun t ↦ jacobian α β (γ r t).1 (γ r t).2) (T r) 0).det < 1) ∧
        (0 < β * gam →
          0 < ∫ s in (0 : ℝ)..(T r), 2 * ((γ r s).1 + (γ r s).2) ∧
          1 < (TauCeti.monodromyOp (fun t ↦ jacobian α β (γ r t).1 (γ r t).2) (T r) 0).det)) := by
  intro p₀ ω
  let F : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun mu ↦ vectorFieldMu α β mu gam
  obtain ⟨hmix, _, _, hω_pos, _, hhopf_J, _⟩ := (isHopfLinear_traceZeroEq_iff hab gam).2 hgam
  have hβ_ne : β ≠ 0 := right_ne_zero_of_mul (isMixed_iff.mp hmix).ne
  have hω_ne : ω ≠ 0 := hω_pos.ne'
  have hF_cd : ContDiffAt ℝ 4 (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2) (0, p₀) :=
    (contDiff4_uncurry_vectorFieldMu α β gam).contDiffAt
  have hF_eq : F 0 p₀ = (0, 0) := (isEquilibrium_traceZeroEq hab gam).2.1
  have hJF0 : ODE.prodFDerivMatrix (F 0) p₀ = jacobian α β p₀.1 p₀.2 :=
    prodFDerivMatrix_vectorFieldMu_eq α β 0 gam p₀
  have hHopf : ODE.IsHopfLinear (ODE.prodFDerivMatrix (F 0) p₀) ω := hJF0 ▸ hhopf_J
  have he₁ : ((1 : ℝ), (0 : ℝ)) ≠ (0, 0) := fun h ↦ one_ne_zero (congrArg Prod.fst h)
  obtain ⟨hcs_val, hcs_ne, _⟩ := hopfCrossSpeed_vectorFieldMu hab hgam
  obtain ⟨hGH_val, _, _, _⟩ := firstLyapunov_traceZeroEq_unit hab hgam
  change ODE.hopfCrossSpeed F 0 p₀ = -2 * (α + β) / ω ^ 2 at hcs_val
  change ODE.hopfCrossSpeed F 0 p₀ ≠ 0 at hcs_ne
  change ODE.firstLyapunovGH (F 0) p₀ (1, 0) (jacobian α β p₀.1 p₀.2) ω =
    2 * β * gam / ω ^ 4 at hGH_val
  have hGH_fd : ODE.firstLyapunovGH (F 0) p₀ (1, 0) (ODE.prodFDerivMatrix (F 0) p₀) ω =
      2 * β * gam / ω ^ 4 := by rw [hJF0, hGH_val]
  obtain ⟨δ, x_eq, μ, T, γ, hδ, hx_eq, ⟨hμ₀, hT₀, hμ_cd, hT_cd, hμ_d1, hT_d1, hμ_d2⟩,
    hγ_orb, hγ_small, hFl, hstab⟩ :=
    ODE.exists_planar_hopf_bifurcation hF_cd hF_eq hHopf he₁ hcs_ne
  have hμ_d2' : iteratedDeriv 2 μ 0 = 2 * β * gam / ((α + β) * ω ^ 2) := by
    rw [hμ_d2, hGH_fd, hcs_val]; field_simp [hab, hω_ne]
  have hA_eq (r : ℝ) : (fun t ↦ ODE.prodFDerivMatrix (F (μ r)) (γ r t)) =
      fun t ↦ jacobian α β (γ r t).1 (γ r t).2 :=
    funext fun t ↦ prodFDerivMatrix_vectorFieldMu_eq α β (μ r) gam (γ r t)
  have htr_eq (r : ℝ) :
      (∫ s in (0 : ℝ)..(T r), (ODE.prodFDerivMatrix (F (μ r)) (γ r s)).trace) =
        ∫ s in (0 : ℝ)..(T r), 2 * ((γ r s).1 + (γ r s).2) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      rw [prodFDerivMatrix_vectorFieldMu_eq, jacobian_trace]
  refine ⟨δ, x_eq, μ, T, γ, hδ, hx_eq,
    ⟨hμ₀, hT₀, hμ_cd, hT_cd, hμ_d1, hT_d1, hμ_d2'⟩, hγ_orb,
    fun ρ hρ ↦ ?_, fun r hr hr0 ↦ ?_, fun hgam_ne ↦ ?_⟩
  · obtain ⟨δ', hδ', hsm⟩ := hγ_small ρ hρ
    exact ⟨δ', hδ', fun r hr ↦ by simpa only [sub_zero] using hsm r hr⟩
  · obtain ⟨hunit, hdet⟩ := hFl r hr hr0
    dsimp only at hunit hdet
    rw [hA_eq r] at hunit hdet
    rw [htr_eq r] at hdet
    exact ⟨hunit, hdet⟩
  · have hω4 : 0 < ω ^ 4 := pow_pos hω_pos 4
    have hω2 : 0 < ω ^ 2 := sq_pos_of_pos hω_pos
    have hGH_ne :
        ODE.firstLyapunovGH (F 0) p₀ (1, 0) (ODE.prodFDerivMatrix (F 0) p₀) ω ≠ 0 := by
      rw [hGH_fd]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hβ_ne) hgam_ne) hω4.ne'
    obtain ⟨δ₁, hδ₁, hst⟩ := hstab hGH_ne
    refine ⟨δ₁, hδ₁, fun r hr hr0 ↦ ?_⟩
    obtain ⟨hside, hneg, hpos⟩ := hst r hr hr0
    have hside' : 0 < μ r * (β * gam / (α + β)) := by
      rw [sub_zero, hGH_fd, hcs_val] at hside
      have hrat : -(2 * β * gam / ω ^ 4) / (-2 * (α + β) / ω ^ 2) =
          (β * gam / (α + β)) / ω ^ 2 := by field_simp [hab, hω_ne]
      rw [hrat, ← mul_div_assoc, div_pos_iff_of_pos_right hω2] at hside
      exact hside
    refine ⟨hside', fun hbg_neg ↦ ?_, fun hbg_pos ↦ ?_⟩
    · have hGH_lt :
          ODE.firstLyapunovGH (F 0) p₀ (1, 0) (ODE.prodFDerivMatrix (F 0) p₀) ω < 0 := by
        rw [hGH_fd, div_neg_iff]; exact Or.inr ⟨by linarith, hω4⟩
      obtain ⟨hI, hd0, hd1⟩ := hneg hGH_lt
      dsimp only at hI hd0 hd1
      rw [htr_eq r] at hI
      rw [hA_eq r] at hd0 hd1
      exact ⟨hI, hd0, hd1⟩
    · have hGH_gt :
          0 < ODE.firstLyapunovGH (F 0) p₀ (1, 0) (ODE.prodFDerivMatrix (F 0) p₀) ω := by
        rw [hGH_fd, div_pos_iff_of_pos_right hω4]; linarith
      obtain ⟨hI, hd1⟩ := hpos hGH_gt
      dsimp only at hI hd1
      rw [htr_eq r] at hI
      rw [hA_eq r] at hd1
      exact ⟨hI, hd1⟩

end GeneralMixedHopfBranch

/-! ### 2. Canonical Mixed-Wedge Supercritical and Subcritical Bifurcation Theorems -/

section CanonicalMixedWedge

/-- Equivalence between the canonical mixed-wedge condition `β < 0 ∧ 0 < α + β` and the paper's
standing parameter inequalities `β < 0 < α ∧ |β| < α` (`Section 2.3`, line 260). -/
theorem canonical_mixed_wedge_iff (α β : ℝ) :
    (β < 0 ∧ 0 < α + β) ↔ (β < 0 ∧ 0 < α ∧ |β| < α) := by
  constructor
  · rintro ⟨hβ, hab⟩
    exact ⟨hβ, by linarith, by rw [abs_of_neg hβ]; linarith⟩
  · rintro ⟨hβ, _, habs⟩
    rw [abs_of_neg hβ] at habs
    exact ⟨hβ, by linarith⟩

private lemma eventuallyEq_eqBranch_zero {α β gam : ℝ}
    (hdet : (jacobian α β (traceZeroEq α β gam).1 (traceZeroEq α β gam).2).det ≠ 0)
    {x₁ x₂ : ℝ → ℝ × ℝ} (hx₁0 : x₁ 0 = traceZeroEq α β gam)
    (hx₂0 : x₂ 0 = traceZeroEq α β gam) (hc₁ : ContinuousAt x₁ 0) (hc₂ : ContinuousAt x₂ 0)
    (he₁ : ∀ᶠ m in 𝓝 (0 : ℝ), vectorFieldMu α β m gam (x₁ m) = 0)
    (he₂ : ∀ᶠ m in 𝓝 (0 : ℝ), vectorFieldMu α β m gam (x₂ m) = 0) :
    x₁ =ᶠ[𝓝 (0 : ℝ)] x₂ := by
  let p₀ := traceZeroEq α β gam
  let D : ℝ → ℝ := fun m ↦ ((x₁ m).1 + (x₂ m).1) * ((x₁ m).2 + (x₂ m).2) - 4 * α * β
  have hD0 : D 0 ≠ 0 := by
    have hD_eq : D 0 = (jacobian α β p₀.1 p₀.2).det := by
      dsimp [D, p₀]; rw [hx₁0, hx₂0, jacobian_det]; ring
    exact hD_eq ▸ hdet
  have hD_cont : ContinuousAt D 0 :=
    (((hc₁.fst.add hc₂.fst).mul (hc₁.snd.add hc₂.snd)).sub continuousAt_const)
  filter_upwards [he₁, he₂, hD_cont.eventually_ne hD0] with m hm₁ hm₂ hDm
  have hf₁ := Prod.ext_iff.mp ((vectorFieldMu_apply α β m gam (x₁ m).1 (x₁ m).2).symm.trans hm₁)
  have hf₂ := Prod.ext_iff.mp ((vectorFieldMu_apply α β m gam (x₂ m).1 (x₂ m).2).symm.trans hm₂)
  dsimp at hf₁ hf₂
  let u := (x₁ m).1 - (x₂ m).1
  let v := (x₁ m).2 - (x₂ m).2
  have eq1 : ((x₁ m).1 + (x₂ m).1) * u + 2 * α * v = 0 := by
    dsimp [u, v]; linear_combination hf₁.1 - hf₂.1
  have eq2 : 2 * β * u + ((x₁ m).2 + (x₂ m).2) * v = 0 := by
    dsimp [u, v]; linear_combination hf₁.2 - hf₂.2
  have hu0 : D m * u = 0 := by
    dsimp [D]; linear_combination ((x₁ m).2 + (x₂ m).2) * eq1 - 2 * α * eq2
  have hv0 : D m * v = 0 := by
    dsimp [D]; linear_combination ((x₁ m).1 + (x₂ m).1) * eq2 - 2 * β * eq1
  have hu : u = 0 := (mul_eq_zero.mp hu0).resolve_left hDm
  have hv : v = 0 := (mul_eq_zero.mp hv0).resolve_left hDm
  exact Prod.ext (sub_eq_zero.mp hu) (sub_eq_zero.mp hv)

/-- **Supercritical Hopf bifurcation theorem for `0 < gam`** (`Section 2.3`, lines 262, 272;
`Section 4.2`, lines 442, 444): in the canonical mixed wedge `β < 0`, `0 < α + β` with
`gammaTBNeg α β < gam < gammaTBPos α β` and `0 < gam`, `firstLyapunovKuznetsov < 0`,
`iteratedDeriv 2 μ 0 < 0`, and exponentially attracting periodic orbits (`0 < det M(r) < 1`)
bifurcate into `μ r < 0` around the Lyapunov-unstable equilibrium `x_eq (μ r)`. -/
theorem supercritical_hopf_periodic_orbits_of_gam_pos {α β gam : ℝ} (hβ : β < 0)
    (hab : 0 < α + β) (hgam : gammaTBNeg α β < gam ∧ gam < gammaTBPos α β) (hpos : 0 < gam) :
    let p₀ := traceZeroEq α β gam
    let ω := hopfOmega α β gam
    let J := jacobian α β p₀.1 p₀.2
    ODE.firstLyapunovKuznetsov (vectorFieldMu α β 0 gam) p₀ (1, 0) J ω < 0 ∧
      ∃ (δ₁ : ℝ) (x_eq : ℝ → ℝ × ℝ) (μ T : ℝ → ℝ) (γ : ℝ → ℝ → ℝ × ℝ),
        0 < δ₁ ∧ x_eq 0 = p₀ ∧ ContDiffAt ℝ 4 x_eq 0 ∧
        μ 0 = 0 ∧ T 0 = 2 * Real.pi / ω ∧ ContDiffAt ℝ 3 μ 0 ∧ ContDiffAt ℝ 3 T 0 ∧
        deriv μ 0 = 0 ∧ deriv T 0 = 0 ∧
        iteratedDeriv 2 μ 0 = 2 * β * gam / ((α + β) * ω ^ 2) ∧
        iteratedDeriv 2 μ 0 < 0 ∧
        ContDiffOn ℝ 3 (fun q : ℝ × ℝ ↦ γ q.1 q.2) (ball 0 δ₁ ×ˢ univ) ∧
        (∀ t : ℝ, γ 0 t = p₀) ∧
        ∀ r ∈ ball (0 : ℝ) δ₁, r ≠ 0 →
          μ r < 0 ∧
          vectorFieldMu α β (μ r) gam (x_eq (μ r)) = 0 ∧
          ¬ ODE.IsLyapunovStable (vectorFieldMu α β (μ r) gam) (x_eq (μ r)) ∧
          0 < T r ∧ Function.Periodic (γ r) (T r) ∧
          γ r 0 = x_eq (μ r) + r • ((1 : ℝ), (0 : ℝ)) ∧
          (∀ t : ℝ, HasDerivAt (γ r) (vectorFieldMu α β (μ r) gam (γ r t)) t) ∧
          (∃ t₁ t₂ : ℝ, γ r t₁ ≠ γ r t₂) ∧ (∀ t : ℝ, γ r t ≠ x_eq (μ r)) ∧
          0 < (TauCeti.monodromyOp (fun t ↦ jacobian α β (γ r t).1 (γ r t).2) (T r) 0).det ∧
          (TauCeti.monodromyOp (fun t ↦ jacobian α β (γ r t).1 (γ r t).2) (T r) 0).det < 1 := by
  intro p₀ ω J
  have hmix : IsMixed α β := isMixed_iff.mpr (mul_neg_of_pos_of_neg (by linarith) hβ)
  have hgam_sq : gam ^ 2 < -α * β * (α + β) ^ 2 :=
    ((abs_lt_gammaTB_iff_sq_lt hmix gam).2 hab).mpr hgam
  have he₁ : ((1 : ℝ), (0 : ℝ)) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.fst h)
  have hKuz_neg : ODE.firstLyapunovKuznetsov (vectorFieldMu α β 0 gam) p₀ (1, 0) J ω < 0 :=
    (((firstLyapunovKuznetsov_neg_iff hab.ne' hgam_sq he₁).2 hβ).mpr hpos)
  have hhopf := ((isHopfLinear_traceZeroEq_iff hab.ne' gam).2 hgam_sq).2.2.2.2.2.1
  have hω_pos : 0 < ω := hhopf.1
  have hdet_ne : J.det ≠ 0 := by rw [hhopf.2.2]; exact pow_ne_zero 2 hω_pos.ne'
  obtain ⟨δ, x_eq, μ, T, γ, hδ, ⟨hx0, hxc4, hx_ev⟩,
    ⟨hμ₀, hT₀, hμ_cd, hT_cd, hμ_d1, hT_d1, hμ_d2⟩,
    ⟨hγ_cd, hγ0, hγ_orb, hγ_nc⟩, _, _, hstab⟩ :=
    exists_hopf_periodic_branch_vectorFieldMu hab.ne' hgam_sq
  obtain ⟨δ_st, ⟨hδ_st_pos, hδ_st_lt⟩, hst⟩ := hstab hpos.ne'
  obtain ⟨δ_eq, hδ_eq_pos, pEq, hp0, hp_cd, hp_eq, _, hp_unst⟩ :=
    exists_equilibrium_branch_stability_near_hopf hab hgam_sq
  have hp_ev : ∀ᶠ m in 𝓝 (0 : ℝ), vectorFieldMu α β m gam (pEq m) = 0 :=
    Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hδ_eq_pos) hδ_eq_pos)
      fun m hm ↦ (hp_eq m hm).1
  have heq_br : x_eq =ᶠ[𝓝 (0 : ℝ)] pEq :=
    eventuallyEq_eqBranch_zero hdet_ne hx0 hp0 hxc4.continuousAt hp_cd.continuousAt hx_ev hp_ev
  obtain ⟨δ_u, hδ_u_pos, hbu⟩ := Metric.eventually_nhds_iff_ball.mp heq_br
  let ρ_eq : ℝ := min δ_eq δ_u
  have hρ_eq_pos : 0 < ρ_eq := lt_min hδ_eq_pos hδ_u_pos
  have hμ_tend : Tendsto μ (𝓝 0) (𝓝 0) := by simpa only [hμ₀] using hμ_cd.continuousAt.tendsto
  obtain ⟨δ_μ, hδ_μ_pos, hbμ⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hμ_tend.eventually (ball_mem_nhds 0 hρ_eq_pos))
  let δ₁ : ℝ := min δ_st δ_μ
  have hδ₁_pos : 0 < δ₁ := lt_min hδ_st_pos hδ_μ_pos
  have hδ₁_le_δ : δ₁ ≤ δ := (min_le_left _ _).trans hδ_st_lt.le
  have hbg_neg : β * gam < 0 := mul_neg_of_neg_of_pos hβ hpos
  have hμ_d2_neg : iteratedDeriv 2 μ 0 < 0 := by
    rw [hμ_d2, div_neg_iff]
    exact Or.inr ⟨by linarith, mul_pos hab (sq_pos_of_pos hω_pos)⟩
  refine ⟨hKuz_neg, δ₁, x_eq, μ, T, γ, hδ₁_pos, hx0, hxc4, hμ₀, hT₀, hμ_cd, hT_cd, hμ_d1, hT_d1,
    hμ_d2, hμ_d2_neg, hγ_cd.mono (prod_mono (ball_subset_ball hδ₁_le_δ) Subset.rfl), hγ0,
    fun r hr hr0 ↦ ?_⟩
  have hr_st : r ∈ ball (0 : ℝ) δ_st := ball_subset_ball (min_le_left _ _) hr
  have hr_δ : r ∈ ball (0 : ℝ) δ := ball_subset_ball hδ₁_le_δ hr
  have hr_μ : r ∈ ball (0 : ℝ) δ_μ := ball_subset_ball (min_le_right _ _) hr
  obtain ⟨hside, hneg_fl, _⟩ := hst r hr_st hr0
  have hcoef_neg : β * gam / (α + β) < 0 := div_neg_of_neg_of_pos hbg_neg hab
  have hμ_neg : μ r < 0 := by
    rcases mul_pos_iff.mp hside with ⟨_, hc⟩ | ⟨hm, _⟩
    · exact False.elim (hcoef_neg.not_gt hc)
    · exact hm
  have hμ_ball : μ r ∈ ball (0 : ℝ) ρ_eq := hbμ r hr_μ
  have hμ_abs : |μ r| < ρ_eq := by
    simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using hμ_ball
  have hμ_Ioo : μ r ∈ Ioo (-δ_eq) 0 := by
    have hlt : -δ_eq < μ r := by
      have h1 := (abs_lt.mp hμ_abs).1
      have h2 : ρ_eq ≤ δ_eq := min_le_left _ _
      linarith
    exact ⟨hlt, hμ_neg⟩
  have hx_pEq : x_eq (μ r) = pEq (μ r) :=
    hbu (μ r) (ball_subset_ball (min_le_right _ _) hμ_ball)
  have heq_zero : vectorFieldMu α β (μ r) gam (x_eq (μ r)) = 0 := by
    rw [hx_pEq]; exact (hp_eq (μ r) ⟨hμ_Ioo.1, hμ_Ioo.2.trans hδ_eq_pos⟩).1
  have hunst : ¬ ODE.IsLyapunovStable (vectorFieldMu α β (μ r) gam) (x_eq (μ r)) := by
    rw [hx_pEq]; exact (hp_unst (μ r) hμ_Ioo).2.2
  obtain ⟨hT_pos, hper, hγ_init, hode⟩ := hγ_orb r hr_δ
  obtain ⟨hnc, havoid⟩ := hγ_nc r hr_δ hr0
  obtain ⟨_, hd0, hd1⟩ := hneg_fl hbg_neg
  exact ⟨hμ_neg, heq_zero, hunst, hT_pos, hper, hγ_init, hode, hnc, havoid, hd0, hd1⟩

/-- **Subcritical Hopf bifurcation theorem for `gam < 0`** (`Section 2.3`, lines 262, 272;
`Section 4.2`, line 440): in the canonical mixed wedge `β < 0`, `0 < α + β` with
`gammaTBNeg α β < gam < gammaTBPos α β` and `gam < 0`, `0 < firstLyapunovKuznetsov`,
`0 < iteratedDeriv 2 μ 0`, and hyperbolic unstable periodic orbits (`1 < det M(r)`) bifurcate into
`0 < μ r`, coexisting with the locally asymptotically stable Hurwitz equilibrium `x_eq (μ r)`. -/
theorem subcritical_hopf_periodic_orbits_of_gam_neg {α β gam : ℝ} (hβ : β < 0)
    (hab : 0 < α + β) (hgam : gammaTBNeg α β < gam ∧ gam < gammaTBPos α β) (hneg : gam < 0) :
    let p₀ := traceZeroEq α β gam
    let ω := hopfOmega α β gam
    let J := jacobian α β p₀.1 p₀.2
    0 < ODE.firstLyapunovKuznetsov (vectorFieldMu α β 0 gam) p₀ (1, 0) J ω ∧
      ∃ (δ₁ : ℝ) (x_eq : ℝ → ℝ × ℝ) (μ T : ℝ → ℝ) (γ : ℝ → ℝ → ℝ × ℝ),
        0 < δ₁ ∧ x_eq 0 = p₀ ∧ ContDiffAt ℝ 4 x_eq 0 ∧
        μ 0 = 0 ∧ T 0 = 2 * Real.pi / ω ∧ ContDiffAt ℝ 3 μ 0 ∧ ContDiffAt ℝ 3 T 0 ∧
        deriv μ 0 = 0 ∧ deriv T 0 = 0 ∧
        iteratedDeriv 2 μ 0 = 2 * β * gam / ((α + β) * ω ^ 2) ∧
        0 < iteratedDeriv 2 μ 0 ∧
        ContDiffOn ℝ 3 (fun q : ℝ × ℝ ↦ γ q.1 q.2) (ball 0 δ₁ ×ˢ univ) ∧
        (∀ t : ℝ, γ 0 t = p₀) ∧
        ∀ r ∈ ball (0 : ℝ) δ₁, r ≠ 0 →
          0 < μ r ∧
          vectorFieldMu α β (μ r) gam (x_eq (μ r)) = 0 ∧
          ODE.IsLocallyAsymptoticallyStable (vectorFieldMu α β (μ r) gam) (x_eq (μ r)) ∧
          0 < T r ∧ Function.Periodic (γ r) (T r) ∧
          γ r 0 = x_eq (μ r) + r • ((1 : ℝ), (0 : ℝ)) ∧
          (∀ t : ℝ, HasDerivAt (γ r) (vectorFieldMu α β (μ r) gam (γ r t)) t) ∧
          (∃ t₁ t₂ : ℝ, γ r t₁ ≠ γ r t₂) ∧ (∀ t : ℝ, γ r t ≠ x_eq (μ r)) ∧
          1 < (TauCeti.monodromyOp (fun t ↦ jacobian α β (γ r t).1 (γ r t).2) (T r) 0).det := by
  intro p₀ ω J
  have hmix : IsMixed α β := isMixed_iff.mpr (mul_neg_of_pos_of_neg (by linarith) hβ)
  have hgam_sq : gam ^ 2 < -α * β * (α + β) ^ 2 :=
    ((abs_lt_gammaTB_iff_sq_lt hmix gam).2 hab).mpr hgam
  have he₁ : ((1 : ℝ), (0 : ℝ)) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.fst h)
  have hKuz_pos : 0 < ODE.firstLyapunovKuznetsov (vectorFieldMu α β 0 gam) p₀ (1, 0) J ω :=
    (((firstLyapunovKuznetsov_pos_iff hab.ne' hgam_sq he₁).2 hβ).mpr hneg)
  have hhopf := ((isHopfLinear_traceZeroEq_iff hab.ne' gam).2 hgam_sq).2.2.2.2.2.1
  have hω_pos : 0 < ω := hhopf.1
  have hdet_ne : J.det ≠ 0 := by rw [hhopf.2.2]; exact pow_ne_zero 2 hω_pos.ne'
  obtain ⟨δ, x_eq, μ, T, γ, hδ, ⟨hx0, hxc4, hx_ev⟩,
    ⟨hμ₀, hT₀, hμ_cd, hT_cd, hμ_d1, hT_d1, hμ_d2⟩,
    ⟨hγ_cd, hγ0, hγ_orb, hγ_nc⟩, _, _, hstab⟩ :=
    exists_hopf_periodic_branch_vectorFieldMu hab.ne' hgam_sq
  obtain ⟨δ_st, ⟨hδ_st_pos, hδ_st_lt⟩, hst⟩ := hstab hneg.ne
  obtain ⟨δ_eq, hδ_eq_pos, pEq, hp0, hp_cd, hp_eq, hp_sink, _⟩ :=
    exists_equilibrium_branch_stability_near_hopf hab hgam_sq
  have hp_ev : ∀ᶠ m in 𝓝 (0 : ℝ), vectorFieldMu α β m gam (pEq m) = 0 :=
    Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hδ_eq_pos) hδ_eq_pos)
      fun m hm ↦ (hp_eq m hm).1
  have heq_br : x_eq =ᶠ[𝓝 (0 : ℝ)] pEq :=
    eventuallyEq_eqBranch_zero hdet_ne hx0 hp0 hxc4.continuousAt hp_cd.continuousAt hx_ev hp_ev
  obtain ⟨δ_u, hδ_u_pos, hbu⟩ := Metric.eventually_nhds_iff_ball.mp heq_br
  let ρ_eq : ℝ := min δ_eq δ_u
  have hρ_eq_pos : 0 < ρ_eq := lt_min hδ_eq_pos hδ_u_pos
  have hμ_tend : Tendsto μ (𝓝 0) (𝓝 0) := by simpa only [hμ₀] using hμ_cd.continuousAt.tendsto
  obtain ⟨δ_μ, hδ_μ_pos, hbμ⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hμ_tend.eventually (ball_mem_nhds 0 hρ_eq_pos))
  let δ₁ : ℝ := min δ_st δ_μ
  have hδ₁_pos : 0 < δ₁ := lt_min hδ_st_pos hδ_μ_pos
  have hδ₁_le_δ : δ₁ ≤ δ := (min_le_left _ _).trans hδ_st_lt.le
  have hbg_pos : 0 < β * gam := mul_pos_of_neg_of_neg hβ hneg
  have hμ_d2_pos : 0 < iteratedDeriv 2 μ 0 := by
    rw [hμ_d2]
    exact div_pos (by linarith) (mul_pos hab (sq_pos_of_pos hω_pos))
  refine ⟨hKuz_pos, δ₁, x_eq, μ, T, γ, hδ₁_pos, hx0, hxc4, hμ₀, hT₀, hμ_cd, hT_cd, hμ_d1, hT_d1,
    hμ_d2, hμ_d2_pos, hγ_cd.mono (prod_mono (ball_subset_ball hδ₁_le_δ) Subset.rfl), hγ0,
    fun r hr hr0 ↦ ?_⟩
  have hr_st : r ∈ ball (0 : ℝ) δ_st := ball_subset_ball (min_le_left _ _) hr
  have hr_δ : r ∈ ball (0 : ℝ) δ := ball_subset_ball hδ₁_le_δ hr
  have hr_μ : r ∈ ball (0 : ℝ) δ_μ := ball_subset_ball (min_le_right _ _) hr
  obtain ⟨hside, _, hpos_fl⟩ := hst r hr_st hr0
  have hcoef_pos : 0 < β * gam / (α + β) := div_pos hbg_pos hab
  have hμ_pos : 0 < μ r := by
    rcases mul_pos_iff.mp hside with ⟨hm, _⟩ | ⟨_, hc⟩
    · exact hm
    · exact False.elim (hcoef_pos.not_gt hc)
  have hμ_ball : μ r ∈ ball (0 : ℝ) ρ_eq := hbμ r hr_μ
  have hμ_abs : |μ r| < ρ_eq := by
    simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using hμ_ball
  have hμ_Ioo : μ r ∈ Ioo 0 δ_eq := by
    have hlt : μ r < δ_eq := by
      have h1 := (abs_lt.mp hμ_abs).2
      have h2 : ρ_eq ≤ δ_eq := min_le_left _ _
      linarith
    exact ⟨hμ_pos, hlt⟩
  have hx_pEq : x_eq (μ r) = pEq (μ r) :=
    hbu (μ r) (ball_subset_ball (min_le_right _ _) hμ_ball)
  have heq_zero : vectorFieldMu α β (μ r) gam (x_eq (μ r)) = 0 := by
    rw [hx_pEq]; exact (hp_eq (μ r) ⟨(neg_lt_zero.mpr hδ_eq_pos).trans hμ_Ioo.1, hμ_Ioo.2⟩).1
  have hsink : ODE.IsLocallyAsymptoticallyStable (vectorFieldMu α β (μ r) gam) (x_eq (μ r)) := by
    rw [hx_pEq]; exact (hp_sink (μ r) hμ_Ioo).2
  obtain ⟨hT_pos, hper, hγ_init, hode⟩ := hγ_orb r hr_δ
  obtain ⟨hnc, havoid⟩ := hγ_nc r hr_δ hr0
  obtain ⟨_, hd1⟩ := hpos_fl hbg_pos
  exact ⟨hμ_pos, heq_zero, hsink, hT_pos, hper, hγ_init, hode, hnc, havoid, hd1⟩

end CanonicalMixedWedge

/-! ### 3. Concrete Figure 2 Benchmark Supercritical and Subcritical Witnesses -/

section BenchmarkWitnesses

/-- Concrete Figure 2 mixed-regime Hopf benchmark witness at `(α, β) = (31 / 10, -13 / 10)`
instantiating both supercritical (`gam = 1`) stable periodic orbits on `μ < 0` and subcritical
(`gam = -1`) unstable periodic orbits coexisting with a stable equilibrium on `μ > 0`. -/
theorem mixed_supercritical_and_subcritical_hopf_witness :
    let α : ℝ := 31 / 10
    let β : ℝ := -13 / 10
    gammaTBNeg α β < 1 ∧ (1 : ℝ) < gammaTBPos α β ∧
      gammaTBNeg α β < -1 ∧ (-1 : ℝ) < gammaTBPos α β ∧
      (∃ (δ₁ : ℝ) (x_eq : ℝ → ℝ × ℝ) (μ T : ℝ → ℝ) (γ : ℝ → ℝ → ℝ × ℝ),
        0 < δ₁ ∧ x_eq 0 = traceZeroEq α β 1 ∧ ContDiffAt ℝ 4 x_eq 0 ∧
        μ 0 = 0 ∧ T 0 = 2 * Real.pi / hopfOmega α β 1 ∧
        ∀ r ∈ ball (0 : ℝ) δ₁, r ≠ 0 →
          μ r < 0 ∧
          vectorFieldMu α β (μ r) 1 (x_eq (μ r)) = 0 ∧
          ¬ ODE.IsLyapunovStable (vectorFieldMu α β (μ r) 1) (x_eq (μ r)) ∧
          0 < T r ∧ Function.Periodic (γ r) (T r) ∧
          (∀ t : ℝ, HasDerivAt (γ r) (vectorFieldMu α β (μ r) 1 (γ r t)) t) ∧
          (∃ t₁ t₂ : ℝ, γ r t₁ ≠ γ r t₂) ∧ (∀ t : ℝ, γ r t ≠ x_eq (μ r)) ∧
          0 < (TauCeti.monodromyOp (fun t ↦ jacobian α β (γ r t).1 (γ r t).2) (T r) 0).det ∧
          (TauCeti.monodromyOp (fun t ↦ jacobian α β (γ r t).1 (γ r t).2) (T r) 0).det < 1) ∧
      (∃ (δ₁ : ℝ) (x_eq : ℝ → ℝ × ℝ) (μ T : ℝ → ℝ) (γ : ℝ → ℝ → ℝ × ℝ),
        0 < δ₁ ∧ x_eq 0 = traceZeroEq α β (-1) ∧ ContDiffAt ℝ 4 x_eq 0 ∧
        μ 0 = 0 ∧ T 0 = 2 * Real.pi / hopfOmega α β (-1) ∧
        ∀ r ∈ ball (0 : ℝ) δ₁, r ≠ 0 →
          0 < μ r ∧
          vectorFieldMu α β (μ r) (-1) (x_eq (μ r)) = 0 ∧
          ODE.IsLocallyAsymptoticallyStable (vectorFieldMu α β (μ r) (-1)) (x_eq (μ r)) ∧
          0 < T r ∧ Function.Periodic (γ r) (T r) ∧
          (∀ t : ℝ, HasDerivAt (γ r) (vectorFieldMu α β (μ r) (-1) (γ r t)) t) ∧
          (∃ t₁ t₂ : ℝ, γ r t₁ ≠ γ r t₂) ∧ (∀ t : ℝ, γ r t ≠ x_eq (μ r)) ∧
          1 < (TauCeti.monodromyOp (fun t ↦ jacobian α β (γ r t).1 (γ r t).2) (T r) 0).det) := by
  intro α β
  have hβ : β < 0 := by norm_num [β]
  have hab : 0 < α + β := by norm_num [α, β]
  have htb_gt : (1 : ℝ) < gammaTBPos α β := by
    rw [gammaTBPos_apply]
    have hsqrt : (2 : ℝ) < Real.sqrt (-α * β) := by
      have h2 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      rw [h2]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num [α, β])
    have hsum : α + β = 9 / 5 := by norm_num [α, β]
    rw [hsum]
    exact (by norm_num : (1 : ℝ) < 2 * (9 / 5)).trans
      (mul_lt_mul_of_pos_right hsqrt (by norm_num))
  have htb_lt : gammaTBNeg α β < -1 := by
    rw [gammaTBNeg_eq_neg_gammaTBPos]; linarith
  have hgam1 : gammaTBNeg α β < 1 ∧ (1 : ℝ) < gammaTBPos α β := ⟨by linarith, htb_gt⟩
  have hgam_neg1 : gammaTBNeg α β < -1 ∧ (-1 : ℝ) < gammaTBPos α β := ⟨htb_lt, by linarith⟩
  obtain ⟨_, δ_sup, x_sup, μ_sup, T_sup, γ_sup, hδ_sup, hx0_sup, hcd_sup, hμ0_sup, hT0_sup,
    _, _, _, _, _, _, _, _, h_sup⟩ :=
    supercritical_hopf_periodic_orbits_of_gam_pos hβ hab hgam1 one_pos
  obtain ⟨_, δ_sub, x_sub, μ_sub, T_sub, γ_sub, hδ_sub, hx0_sub, hcd_sub, hμ0_sub, hT0_sub,
    _, _, _, _, _, _, _, _, h_sub⟩ :=
    subcritical_hopf_periodic_orbits_of_gam_neg hβ hab hgam_neg1 (by norm_num)
  refine ⟨hgam1.1, hgam1.2, hgam_neg1.1, hgam_neg1.2,
    ⟨δ_sup, x_sup, μ_sup, T_sup, γ_sup, hδ_sup, hx0_sup, hcd_sup, hμ0_sup, hT0_sup,
      fun r hr hr0 ↦ ?_⟩,
    ⟨δ_sub, x_sub, μ_sub, T_sub, γ_sub, hδ_sub, hx0_sub, hcd_sub, hμ0_sub, hT0_sub,
      fun r hr hr0 ↦ ?_⟩⟩
  · obtain ⟨hμ, heq, hunst, hTp, hper, _, hode, hnc, hne, hd0, hd1⟩ := h_sup r hr hr0
    exact ⟨hμ, heq, hunst, hTp, hper, hode, hnc, hne, hd0, hd1⟩
  · obtain ⟨hμ, heq, hsink, hTp, hper, _, hode, hnc, hne, hd1⟩ := h_sub r hr hr0
    exact ⟨hμ, heq, hsink, hTp, hper, hode, hnc, hne, hd1⟩

end BenchmarkWitnesses

end Papers.arxiv_2605_03557

end
