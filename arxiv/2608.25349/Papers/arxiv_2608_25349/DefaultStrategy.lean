module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, David Simmons, "Well and
   badly approximable sets, and rapid winning", arXiv:2608.25349v2,
   https://arxiv.org/abs/2608.25349v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25349.Defs
public import Papers.arxiv_2608_25349.SL2Dynamics
public import Papers.arxiv_2608_25349.LatticeGrid
public import Papers.arxiv_2608_25349.OneStepDefault

/-!
# Inhomogeneous Default Strategy and Interleaved Recovery

Formalization of the parameter-free inhomogeneous default strategy, Schmidt even/odd interleaving,
and finite-segment / infinite-tail recovery estimates from Subsection 4.1
(`\label{subsec:default}`) of Mumtaz Hussain and David Simmons, *Well and badly approximable sets,
and rapid winning* (`arXiv:2608.25349`):

- **Unique short grid vector and inhomogeneous default move**: parameter-free short-vector
  detection (`IsUniqueShortGridVec`), horocycle shift (`inhomDefaultShift`), and one-step
  avoidance estimate (`inhomDefault_oneStep`).
- **Interleaved default strategy and recovery**: universal recovery thresholds
  (`defaultHomZeta`, `defaultInhomZeta`), even/odd interleaved strategy
  (`defaultInterleavedStrategy`), finite-segment and infinite-tail restart recovery
  (`defaultInterleaved_segment_recovery`, `defaultInterleaved_tail_recovery`),
  `lemma_default_recovery` (`\label{lem:default-recovery}`), and `lemma_inhomogeneous`
  (`\label{lem:inhomogeneous}`).

## Main declarations

- `IsUniqueShortGridVec`, `inhomDefaultShift`, `inhomDefault_oneStep`, `inhomDefaultAliceMove`
- `defaultHomZeta`, `defaultInhomZeta`, `defaultInterleavedStrategy`,
  `isLegalAliceStrategy_defaultInterleaved`
- `defaultInterleaved_segment_recovery`, `defaultInterleaved_tail_recovery`,
  `lemma_default_recovery`, `lemma_inhomogeneous`

## Source correspondence

- Subsection 4.1 (`\label{subsec:default}`, `arXiv:2608.25349`): Lemma 4
  (`\label{lem:inhomogeneous}`) and Lemma 5 (`\label{lem:default-recovery}`).
-/

public section

open Filter Metric Set Topology
open scoped MatrixGroups Pointwise

namespace Papers.arxiv_2608_25349

/-! ### Inhomogeneous Default Move, Interleaving, and Lemmas 4.2–4.3 -/

section InhomogeneousDefault

/-- Parameter-free predicate expressing that $h_0 \in H$ is strictly shorter than half of every
nonzero vector in the underlying lattice $\pi(H)$. -/
def IsUniqueShortGridVec (H : UnimodularGrid) (h₀ : Fin 2 → ℝ) : Prop :=
  memGrid H h₀ ∧ ∀ u : Fin 2 → ℝ, memLattice (gridProj H) u → u ≠ 0 → 2 * ‖h₀‖ < ‖u‖

/-- Definitional equality unfolding `IsUniqueShortGridVec`. -/
theorem IsUniqueShortGridVec_def (H : UnimodularGrid) (h₀ : Fin 2 → ℝ) :
    IsUniqueShortGridVec H h₀ ↔
      memGrid H h₀ ∧ ∀ u : Fin 2 → ℝ, memLattice (gridProj H) u → u ≠ 0 → 2 * ‖h₀‖ < ‖u‖ := by
  rfl

/-- Unfolding equivalence for `IsUniqueShortGridVec`. -/
@[simp, grind =]
theorem isUniqueShortGridVec_iff {H : UnimodularGrid} {h₀ : Fin 2 → ℝ} :
    IsUniqueShortGridVec H h₀ ↔
      memGrid H h₀ ∧ ∀ u : Fin 2 → ℝ, memLattice (gridProj H) u → u ≠ 0 → 2 * ‖h₀‖ < ‖u‖ := by
  rfl

/-- Uniqueness of a vector satisfying `IsUniqueShortGridVec H`. -/
theorem IsUniqueShortGridVec.unique {H : UnimodularGrid} {h₀ h₁ : Fin 2 → ℝ}
    (h0 : IsUniqueShortGridVec H h₀) (h1 : IsUniqueShortGridVec H h₁) : h₀ = h₁ := by
  by_contra hne
  have hu : memLattice (gridProj H) (h₁ - h₀) := sub_memLattice_of_memGrid h1.1 h0.1
  have hu0 : h₁ - h₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hlt0 := h0.2 (h₁ - h₀) hu hu0
  have hlt1 := h1.2 (h₁ - h₀) hu hu0
  have htri : ‖h₁ - h₀‖ ≤ ‖h₁‖ + ‖h₀‖ := norm_sub_le h₁ h₀
  linarith

/-- Parameter-free inhomogeneous default horocycle shift: if $H$ has a unique short vector $h_0$
satisfying `IsUniqueShortGridVec H h₀`, play `signAlignedShift α h₀`; otherwise shift by $0$. -/
noncomputable def inhomDefaultShift (α : ℝ) (H : UnimodularGrid) : ℝ :=
  @dite ℝ (∃ h₀ : Fin 2 → ℝ, IsUniqueShortGridVec H h₀) (Classical.propDecidable _)
    (fun h ↦ signAlignedShift α h.choose) (fun _ ↦ 0)

/-- Definitional equality unfolding `inhomDefaultShift`. -/
theorem inhomDefaultShift_def (α : ℝ) (H : UnimodularGrid) :
    inhomDefaultShift α H =
      @dite ℝ (∃ h₀ : Fin 2 → ℝ, IsUniqueShortGridVec H h₀) (Classical.propDecidable _)
        (fun h ↦ signAlignedShift α h.choose) (fun _ ↦ 0) := by
  rfl

/-- Legality bound $|z| + \alpha \le 1$ for `inhomDefaultShift`. -/
theorem abs_inhomDefaultShift_add_le {α : ℝ} (hα1 : α < 1) (H : UnimodularGrid) :
    |inhomDefaultShift α H| + α ≤ 1 := by
  rw [inhomDefaultShift_def]
  split_ifs with h
  · exact (abs_signAlignedShift_add hα1 h.choose).le
  · simp [hα1.le]

/-- Unit bound $|z| \le 1$ for `inhomDefaultShift`. -/
theorem abs_inhomDefaultShift_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (H : UnimodularGrid) :
    |inhomDefaultShift α H| ≤ 1 := by
  linarith [abs_inhomDefaultShift_add_le hα1 H]

/-- Parameter-free one-step inhomogeneous default recovery estimate: for any $\mu, \delta' \in
\mathbb{R}$, if $\pi(H) \in \mathcal{K}_\mu$ and $H \in \mathcal{F}_{\delta'}$, then applying
`inhomDefaultShift α H` places $M H$ in
$\mathcal{F}_{\min(\mu / (2 L(\alpha, \beta)),\, \mathrm{growthFactor}(\alpha)\,\delta')}$. -/
theorem inhomDefault_oneStep {α β μ δ' s y : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hs0 : 0 ≤ s) (hs1 : s ≤ -(1 / 2 : ℝ) * Real.log β)
    (hy : |y| ≤ 1) {H : UnimodularGrid} (hΛ : gridProj H ∈ InHomCompact μ)
    (hH : H ∈ InGridAvoidance δ') :
    (diagFlow s * horocycle y * diagFlow (ballFlowTime α) *
        horocycle (inhomDefaultShift α H)) • H ∈
      InGridAvoidance (min (μ / (2 * oneStepNormBound α β)) (growthFactor α * δ')) := by
  have hα1 : α < 1 := by linarith
  have hL_pos : 0 < oneStepNormBound α β := oneStepNormBound_pos hα0 hβ0
  have hz_le : |inhomDefaultShift α H| ≤ 1 := abs_inhomDefaultShift_le_one hα0 hα1 H
  let M :=
    diagFlow s * horocycle y * diagFlow (ballFlowTime α) * horocycle (inhomDefaultShift α H)
  refine mem_inGridAvoidance_iff.mpr fun w hw ↦ ?_
  let h := M⁻¹.1.mulVec w
  have hh : memGrid H h := (memGrid_smul_iff_inv M H w).mp hw
  have hMh : M.1.mulVec h = w := sl2_mulVec_inv M w
  have hlow_of_half : μ / 2 ≤ ‖h‖ →
      min (μ / (2 * oneStepNormBound α β)) (growthFactor α * δ') ≤ ‖w‖ := by
    intro hhalf
    have hinv := inv_mul_norm_le_oneStep_mulVec hα0 hα1 hβ0 hβ1 hs0 hs1 hy hz_le h
    refine (min_le_left _ _).trans ?_
    rw [← hMh]
    calc μ / (2 * oneStepNormBound α β) = (oneStepNormBound α β)⁻¹ * (μ / 2) := by ring
      _ ≤ (oneStepNormBound α β)⁻¹ * ‖h‖ :=
          mul_le_mul_of_nonneg_left hhalf (inv_nonneg.mpr hL_pos.le)
      _ ≤ ‖M.1.mulVec h‖ := hinv
  by_cases hex : ∃ h₀ : Fin 2 → ℝ, IsUniqueShortGridVec H h₀
  · let h₀ := hex.choose
    have hh₀ : IsUniqueShortGridVec H h₀ := hex.choose_spec
    have hshift : inhomDefaultShift α H = signAlignedShift α h₀ := by
      rw [inhomDefaultShift_def]
      split_ifs
      rfl
    by_cases heq : h = h₀
    · have hgf_pos : 0 < growthFactor α := lt_trans zero_lt_one (one_lt_growthFactor hα0 hα4)
      have hh₀_ge : δ' ≤ ‖h₀‖ := mem_inGridAvoidance_iff.mp hH h₀ hh₀.1
      have hexp : growthFactor α * ‖h₀‖ ≤ ‖w‖ := by
        rw [← hMh, heq]
        simpa [M, hshift] using growthFactor_mul_norm_le_oneStep hα0 hα4 hs0 hy h₀
      exact (min_le_right _ _).trans
        ((mul_le_mul_of_nonneg_left hh₀_ge hgf_pos.le).trans hexp)
    · apply hlow_of_half
      have hu : memLattice (gridProj H) (h - h₀) := sub_memLattice_of_memGrid hh hh₀.1
      have hu0 : h - h₀ ≠ 0 := sub_ne_zero.mpr heq
      have hμ_le : μ ≤ ‖h - h₀‖ := mem_inHomCompact_iff.mp hΛ (h - h₀) hu hu0
      have hshort := hh₀.2 (h - h₀) hu hu0
      have htri : ‖h - h₀‖ ≤ ‖h‖ + ‖h₀‖ := norm_sub_le h h₀
      linarith
  · apply hlow_of_half
    by_contra hlt
    push Not at hlt
    refine hex ⟨h, hh, fun u hu hu0 ↦ ?_⟩
    have hμ_le : μ ≤ ‖u‖ := mem_inHomCompact_iff.mp hΛ u hu hu0
    linarith

/-- Alice's inhomogeneous default move responding to Bob's ball `bm` with shift parameter
$\gamma$. -/
noncomputable def inhomDefaultAliceMove (α γ : ℝ) (bm : BobMove ℝ) : AliceMove ℝ :=
  ⟨⟨bm.center + bm.radius * inhomDefaultShift α (ballInhomState γ bm.center bm.radius),
    α * bm.radius⟩⟩

/-- Definitional equality unfolding `inhomDefaultAliceMove`. -/
theorem inhomDefaultAliceMove_def (α γ : ℝ) (bm : BobMove ℝ) :
    inhomDefaultAliceMove α γ bm =
      ⟨⟨bm.center + bm.radius * inhomDefaultShift α (ballInhomState γ bm.center bm.radius),
        α * bm.radius⟩⟩ := by
  rfl

/-- Legality of `inhomDefaultAliceMove α γ bm`. -/
theorem isLegalAliceStep_inhomDefault {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (γ : ℝ)
    {bm : BobMove ℝ} (hr : 0 < bm.radius) (hba : bm.alpha < α) :
    IsLegalAliceStep bm (inhomDefaultAliceMove α γ bm) := by
  rw [inhomDefaultAliceMove_def]
  exact isLegalAliceStep_shift hα0 (abs_inhomDefaultShift_add_le hα1 _) hr hba

/-- Universal homogeneous recovery threshold for the interleaved default strategy:
$\zeta_{\mathrm{def}}(\alpha, \beta) = \mathrm{homZeta}(\alpha, \beta \alpha \beta) /
L(\alpha, \beta)$. -/
noncomputable def defaultHomZeta (α β : ℝ) : ℝ :=
  homZeta α (β * α * β) / oneStepNormBound α β

/-- Definitional equality unfolding `defaultHomZeta`. -/
theorem defaultHomZeta_def (α β : ℝ) :
    defaultHomZeta α β = homZeta α (β * α * β) / oneStepNormBound α β := by
  rfl

/-- Positivity of `defaultHomZeta α β`. -/
theorem defaultHomZeta_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < defaultHomZeta α β := by
  rw [defaultHomZeta_def]
  exact div_pos (homZeta_pos hα (mul_pos (mul_pos hβ hα) hβ)) (oneStepNormBound_pos hα hβ)

/-- Universal inhomogeneous avoidance threshold for the interleaved default strategy:
$\zeta'_{\mathrm{def}}(\alpha, \beta) = \zeta_{\mathrm{def}}(\alpha, \beta) /
(2 L(\alpha, \beta \alpha \beta) L(\alpha, \beta))$. -/
noncomputable def defaultInhomZeta (α β : ℝ) : ℝ :=
  defaultHomZeta α β / (2 * oneStepNormBound α (β * α * β) * oneStepNormBound α β)

/-- Definitional equality unfolding `defaultInhomZeta`. -/
theorem defaultInhomZeta_def (α β : ℝ) :
    defaultInhomZeta α β =
      defaultHomZeta α β / (2 * oneStepNormBound α (β * α * β) * oneStepNormBound α β) := by
  rfl

/-- Positivity of `defaultInhomZeta α β`. -/
theorem defaultInhomZeta_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < defaultInhomZeta α β := by
  rw [defaultInhomZeta_def]
  exact div_pos (defaultHomZeta_pos hα hβ)
    (mul_pos (mul_pos zero_lt_two (oneStepNormBound_pos hα (mul_pos (mul_pos hβ hα) hβ)))
      (oneStepNormBound_pos hα hβ))

/-- Schmidt even/odd interleaved default strategy: play `homDefaultAliceMove α` on even rounds and
`inhomDefaultAliceMove α γ` on odd rounds. -/
noncomputable def defaultInterleavedStrategy (α γ : ℝ) : AliceStrategy ℝ :=
  fun n B _ ↦
    if n % 2 = 0 then homDefaultAliceMove α (B (Fin.last n))
    else inhomDefaultAliceMove α γ (B (Fin.last n))

/-- Definitional equality unfolding `defaultInterleavedStrategy`. -/
theorem defaultInterleavedStrategy_def (α γ : ℝ) :
    defaultInterleavedStrategy α γ =
      fun n B _ ↦
        if n % 2 = 0 then homDefaultAliceMove α (B (Fin.last n))
        else inhomDefaultAliceMove α γ (B (Fin.last n)) := by
  rfl

/-- Evaluation of `defaultInterleavedStrategy`. -/
@[simp]
theorem defaultInterleavedStrategy_apply (α γ : ℝ) (n : ℕ) (B : Fin (n + 1) → BobMove ℝ)
    (A : Fin n → AliceMove ℝ) :
    defaultInterleavedStrategy α γ n B A =
      if n % 2 = 0 then homDefaultAliceMove α (B (Fin.last n))
      else inhomDefaultAliceMove α γ (B (Fin.last n)) := by
  rfl

/-- `defaultInterleavedStrategy α γ` is legal on every initial set $I_0 \subseteq \mathbb{R}$. -/
theorem isLegalAliceStrategy_defaultInterleaved {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (γ : ℝ) (I₀ : Set ℝ) :
    IsLegalAliceStrategy α β I₀ (defaultInterleavedStrategy α γ) := by
  rw [isLegalAliceStrategy_iff]
  intro n B A h0 _ hB
  obtain ⟨hr, hba⟩ := bobMove_last_pos_and_alpha_lt h0 hB
  rw [defaultInterleavedStrategy_apply]
  split_ifs
  · exact isLegalAliceStep_homDefault hα0 hα1 hr hba
  · exact isLegalAliceStep_inhomDefault hα0 hα1 γ hr hba

private lemma oneStep_hom_div {α β r z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hz : |z| ≤ 1) {bm bm' : BobMove ℝ}
    (hbm : 0 < bm.radius)
    (hsub : bm'.toSet ⊆ (AliceMove.mk ⟨bm.center + bm.radius * z, α * bm.radius⟩).toSet)
    (hrad : β * (α * bm.radius) ≤ bm'.radius) (hbm' : 0 < bm'.radius)
    (hΛ : ballHomState bm.center bm.radius ∈ InHomCompact r) :
    ballHomState bm'.center bm'.radius ∈ InHomCompact (r / oneStepNormBound α β) := by
  obtain ⟨s, y, hs0, hs1, hy, hhom, _⟩ :=
    exists_oneStep_matrix_of_bobNext hα0 hβ0 hbm hsub hrad hbm'
  let M := diagFlow s * horocycle y * diagFlow (ballFlowTime α) * horocycle z
  rw [hhom]
  refine mem_inHomCompact_iff.mpr fun w hw hw0 ↦ ?_
  let u := M⁻¹.1.mulVec w
  have hu : memLattice (ballHomState bm.center bm.radius) u :=
    (memLattice_smul_iff_inv M _ w).mp hw
  have hMu : M.1.mulVec u = w := sl2_mulVec_inv M w
  have hu0 : u ≠ 0 := fun h0 ↦ hw0 (by rw [← hMu, h0, Matrix.mulVec_zero])
  have hr_le : r ≤ ‖u‖ := mem_inHomCompact_iff.mp hΛ u hu hu0
  have hinv := inv_mul_norm_le_oneStep_mulVec hα0 hα1 hβ0 hβ1 hs0 hs1 hy hz u
  have hL_pos : 0 < oneStepNormBound α β := oneStepNormBound_pos hα0 hβ0
  rw [← hMu, div_eq_inv_mul]
  exact (mul_le_mul_of_nonneg_left hr_le (inv_nonneg.mpr hL_pos.le)).trans hinv

private lemma oneStep_inhom_div {α β γ r z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hz : |z| ≤ 1) {bm bm' : BobMove ℝ}
    (hbm : 0 < bm.radius)
    (hsub : bm'.toSet ⊆ (AliceMove.mk ⟨bm.center + bm.radius * z, α * bm.radius⟩).toSet)
    (hrad : β * (α * bm.radius) ≤ bm'.radius) (hbm' : 0 < bm'.radius)
    (hH : ballInhomState γ bm.center bm.radius ∈ InGridAvoidance r) :
    ballInhomState γ bm'.center bm'.radius ∈ InGridAvoidance (r / oneStepNormBound α β) := by
  obtain ⟨s, y, hs0, hs1, hy, _, hinhom⟩ :=
    exists_oneStep_matrix_of_bobNext hα0 hβ0 hbm hsub hrad hbm'
  let M := diagFlow s * horocycle y * diagFlow (ballFlowTime α) * horocycle z
  rw [hinhom γ]
  refine mem_inGridAvoidance_iff.mpr fun w hw ↦ ?_
  let h := M⁻¹.1.mulVec w
  have hh : memGrid (ballInhomState γ bm.center bm.radius) h :=
    (memGrid_smul_iff_inv M _ w).mp hw
  have hMh : M.1.mulVec h = w := sl2_mulVec_inv M w
  have hr_le : r ≤ ‖h‖ := mem_inGridAvoidance_iff.mp hH h hh
  have hinv := inv_mul_norm_le_oneStep_mulVec hα0 hα1 hβ0 hβ1 hs0 hs1 hy hz h
  have hL_pos : 0 < oneStepNormBound α β := oneStepNormBound_pos hα0 hβ0
  rw [← hMh, div_eq_inv_mul]
  exact (mul_le_mul_of_nonneg_left hr_le (inv_nonneg.mpr hL_pos.le)).trans hinv

/-- Finite-segment recovery theorem for restarting the interleaved default strategy at an
arbitrary stage $n_0$ for any finite horizon $M$: given starting thresholds $\theta, \theta' > 0$,
there exist corridor thresholds $\theta_1, \theta'_1 > 0$ and a recovery time $N$ (depending only
on $\alpha, \beta, \theta, \theta'$) such that every legal segment of length $M$ stays inside
$\mathcal{K}_{\theta_1} \cap \mathcal{F}_{\theta'_1}$ for all $m \le M$ and lies in
$\mathcal{K}_{\zeta_{\mathrm{def}}} \cap \mathcal{F}_{\zeta'_{\mathrm{def}}}$ for all
$N \le m \le M$. -/
theorem defaultInterleaved_segment_recovery {α β θ θ' : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hθ : 0 < θ) (hθ' : 0 < θ') :
    ∃ (θ₁ θ'₁ : ℝ) (N : ℕ), 0 < θ₁ ∧ 0 < θ'₁ ∧
      ∀ (γ : ℝ) (n₀ M : ℕ) (B : ℕ → BobMove ℝ) (A : ℕ → AliceMove ℝ),
        0 < (B n₀).radius →
        (∀ m < M, A (n₀ + m) =
          if m % 2 = 0 then homDefaultAliceMove α (B (n₀ + m))
          else inhomDefaultAliceMove α γ (B (n₀ + m))) →
        (∀ m < M, IsLegalBobNext α β (A (n₀ + m)) (B (n₀ + m + 1))) →
        ballHomState (B n₀).center (B n₀).radius ∈ InHomCompact θ →
        ballInhomState γ (B n₀).center (B n₀).radius ∈ InGridAvoidance θ' →
        (∀ m ≤ M,
          ballHomState (B (n₀ + m)).center (B (n₀ + m)).radius ∈ InHomCompact θ₁ ∧
          ballInhomState γ (B (n₀ + m)).center (B (n₀ + m)).radius ∈ InGridAvoidance θ'₁) ∧
        (∀ m, N ≤ m → m ≤ M →
          ballHomState (B (n₀ + m)).center (B (n₀ + m)).radius ∈
            InHomCompact (defaultHomZeta α β) ∧
          ballInhomState γ (B (n₀ + m)).center (B (n₀ + m)).radius ∈
            InGridAvoidance (defaultInhomZeta α β)) := by
  have hα1 : α < 1 := by linarith
  let β' : ℝ := β * α * β
  have hβ'0 : 0 < β' := mul_pos (mul_pos hβ0 hα0) hβ0
  have hβ'1 : β' < 1 := by
    have hβα : β * α < 1 := by nlinarith
    nlinarith
  let L : ℝ := oneStepNormBound α β
  let L' : ℝ := oneStepNormBound α β'
  have hL_pos : 0 < L := oneStepNormBound_pos hα0 hβ0
  have hL_ge1 : 1 ≤ L := one_le_oneStepNormBound hα0 hα1 hβ0 hβ1
  have hL'_pos : 0 < L' := oneStepNormBound_pos hα0 hβ'0
  let ζ₀ : ℝ := homZeta α β'
  have hζ₀_pos : 0 < ζ₀ := homZeta_pos hα0 hβ'0
  let θ_even : ℝ := min ζ₀ θ
  have hθ_even_pos : 0 < θ_even := lt_min hζ₀_pos hθ
  let θ₁ : ℝ := θ_even / L
  have hθ₁_pos : 0 < θ₁ := div_pos hθ_even_pos hL_pos
  let θ'_odd : ℝ := min (θ₁ / (2 * L')) (θ' / L)
  have hθ'_odd_pos : 0 < θ'_odd :=
    lt_min (div_pos hθ₁_pos (mul_pos zero_lt_two hL'_pos)) (div_pos hθ' hL_pos)
  let θ'₁ : ℝ := θ'_odd / L
  have hθ'₁_pos : 0 < θ'₁ := div_pos hθ'_odd_pos hL_pos
  let ζ_odd : ℝ := defaultHomZeta α β / (2 * L')
  have hζ_odd_pos : 0 < ζ_odd :=
    div_pos (defaultHomZeta_pos hα0 hβ0) (mul_pos zero_lt_two hL'_pos)
  have hgf : 1 < growthFactor α := one_lt_growthFactor hα0 hα4
  obtain ⟨N₀, hrec₀⟩ := recurrence_corridor_and_recovery_fin hgf hζ₀_pos hθ
  obtain ⟨N₁, hrec₁⟩ :=
    recurrence_corridor_and_recovery_fin hgf (div_pos hθ₁_pos (mul_pos zero_lt_two hL'_pos))
      (div_pos hθ' hL_pos)
  obtain ⟨N₂, hrec₂⟩ := recurrence_corridor_and_recovery_fin hgf hζ_odd_pos hθ'_odd_pos
  refine ⟨θ₁, θ'₁, 2 * (N₀ + N₂) + 1, hθ₁_pos, hθ'₁_pos,
    fun γ n₀ M B A hr₀ hA hB hhom₀ hinhom₀ ↦ ?_⟩
  have hrad_pos : ∀ m ≤ M, 0 < (B (n₀ + m)).radius := by
    intro m hm
    rcases m with _ | m
    · simpa using hr₀
    · exact (isLegalBobNext_iff.mp (hB m (Nat.lt_of_succ_le hm))).2.2.1
  have hA_even : ∀ k, 2 * k < M → A (n₀ + 2 * k) = homDefaultAliceMove α (B (n₀ + 2 * k)) := by
    intro k hk
    rw [hA (2 * k) hk, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.mul_mod_right 2 k) h]
  have hA_odd : ∀ k, 2 * k + 1 < M →
      A (n₀ + (2 * k + 1)) = inhomDefaultAliceMove α γ (B (n₀ + (2 * k + 1))) := by
    intro k hk
    rw [hA (2 * k + 1) hk, ite_eq_right_iff.mpr fun h ↦ by omega]
  have hhom_step_even : ∀ k r, k < M / 2 → 0 < r →
      ballHomState (B (n₀ + 2 * k)).center (B (n₀ + 2 * k)).radius ∈ InHomCompact r →
      ballHomState (B (n₀ + 2 * (k + 1))).center (B (n₀ + 2 * (k + 1))).radius ∈
        InHomCompact (min ζ₀ (growthFactor α * r)) := by
    intro k r hk _ hΛk
    have h2k : 2 * k < M := by omega
    have h2k1 : 2 * k + 1 < M := by omega
    have hB1 := hB (2 * k) h2k
    have hB2 := hB (2 * k + 1) h2k1
    have hA1 := hA_even k h2k
    have hA2 := hA_odd k h2k1
    rw [hA1, homDefaultAliceMove_def, isLegalBobNext_iff] at hB1
    rw [hA2, inhomDefaultAliceMove_def, isLegalBobNext_iff] at hB2
    have hA2_sub : (inhomDefaultAliceMove α γ (B (n₀ + (2 * k + 1)))).toSet ⊆
        (B (n₀ + (2 * k + 1))).toSet := by
      rw [inhomDefaultAliceMove_def]
      simpa [AliceMove.toSet_def, BobMove.toSet_def, RapidBall.toSet_def] using
        (closedBall_shift_subset_iff (hrad_pos (2 * k + 1) h2k1.le) hα0).mpr
          (abs_inhomDefaultShift_add_le hα1 _)
    have hsub2 : (B (n₀ + 2 * (k + 1))).toSet ⊆
        (AliceMove.mk ⟨(B (n₀ + 2 * k)).center +
          (B (n₀ + 2 * k)).radius *
            homDefaultShift α
              (ballHomState (B (n₀ + 2 * k)).center (B (n₀ + 2 * k)).radius),
          α * (B (n₀ + 2 * k)).radius⟩).toSet := by
      have hsub_mid : (B (n₀ + (2 * k + 1) + 1)).toSet ⊆ (B (n₀ + (2 * k + 1))).toSet :=
        hB2.1.trans (by simpa [inhomDefaultAliceMove_def] using hA2_sub)
      have hidx : n₀ + 2 * (k + 1) = n₀ + (2 * k + 1) + 1 := by omega
      have hidx1 : n₀ + (2 * k + 1) = n₀ + 2 * k + 1 := by omega
      rw [hidx]; exact hsub_mid.trans (hidx1 ▸ hB1.1)
    have hrad2 : β' * (α * (B (n₀ + 2 * k)).radius) ≤ (B (n₀ + 2 * (k + 1))).radius := by
      have hidx : n₀ + 2 * (k + 1) = n₀ + (2 * k + 1) + 1 := by omega
      have hidx1 : n₀ + (2 * k + 1) = n₀ + 2 * k + 1 := by omega
      rw [hidx]
      have h1 : β * (α * (B (n₀ + 2 * k)).radius) ≤ (B (n₀ + (2 * k + 1))).radius :=
        hidx1 ▸ hB1.2.1
      have h2 : β * (α * (B (n₀ + (2 * k + 1))).radius) ≤
          (B (n₀ + (2 * k + 1) + 1)).radius := hB2.2.1
      calc β' * (α * (B (n₀ + 2 * k)).radius)
          = β * (α * (β * (α * (B (n₀ + 2 * k)).radius))) := by simp only [β']; ring
        _ ≤ β * (α * (B (n₀ + (2 * k + 1))).radius) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hα0.le) hβ0.le
        _ ≤ (B (n₀ + (2 * k + 1) + 1)).radius := h2
    obtain ⟨s, y, hs0, hs1, hy, hhom, _⟩ :=
      exists_oneStep_matrix_of_bobNext hα0 hβ'0 (hrad_pos (2 * k) h2k.le) hsub2 hrad2
        (hrad_pos (2 * (k + 1)) (by omega))
    rw [hhom]
    exact homDefault_oneStep hα0 hα4 hβ'0 hβ'1 hs0 hs1 hy hΛk
  have heven_all := hrec₀ (M / 2)
    (fun k r ↦ ballHomState (B (n₀ + 2 * k)).center (B (n₀ + 2 * k)).radius ∈ InHomCompact r)
    (fun _ _ _ _ hle hmem ↦ inHomCompact_anti hle hmem) (by simpa using hhom₀) hhom_step_even
  have hodd_hom_from_even : ∀ k r, 2 * k + 1 ≤ M →
      ballHomState (B (n₀ + 2 * k)).center (B (n₀ + 2 * k)).radius ∈ InHomCompact r →
      ballHomState (B (n₀ + (2 * k + 1))).center (B (n₀ + (2 * k + 1))).radius ∈
        InHomCompact (r / L) := by
    intro k r hle hΛk
    have h2k : 2 * k < M := by omega
    have hB1 := hB (2 * k) h2k
    rw [hA_even k h2k, homDefaultAliceMove_def, isLegalBobNext_iff] at hB1
    have hidx : n₀ + (2 * k + 1) = n₀ + 2 * k + 1 := by omega
    rw [hidx]
    exact oneStep_hom_div hα0 hα1 hβ0 hβ1 (abs_homDefaultShift_le_one hα0 hα1 _)
      (hrad_pos (2 * k) h2k.le) hB1.1 hB1.2.1 hB1.2.2.1 hΛk
  have hodd_inhom_step : ∀ (k : ℕ) (μ r : ℝ), 2 * k + 3 ≤ M →
      ballHomState (B (n₀ + (2 * k + 1))).center (B (n₀ + (2 * k + 1))).radius ∈
        InHomCompact μ →
      ballInhomState γ (B (n₀ + (2 * k + 1))).center (B (n₀ + (2 * k + 1))).radius ∈
        InGridAvoidance r →
      ballInhomState γ (B (n₀ + (2 * (k + 1) + 1))).center
          (B (n₀ + (2 * (k + 1) + 1))).radius ∈
        InGridAvoidance (min (μ / (2 * L')) (growthFactor α * r)) := by
    intro k μ r hle hΛodd hHodd
    have h2k1 : 2 * k + 1 < M := by omega
    have h2k2 : 2 * k + 2 < M := by omega
    have hB1 := hB (2 * k + 1) h2k1
    have hB2 := hB (2 * k + 2) h2k2
    have hA1 := hA_odd k h2k1
    have hA2 := hA_even (k + 1) (by omega)
    rw [hA1, inhomDefaultAliceMove_def, isLegalBobNext_iff] at hB1
    have h2k2_eq : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2k2_eq] at hA2
    rw [hA2, homDefaultAliceMove_def, isLegalBobNext_iff] at hB2
    have hA2_sub : (homDefaultAliceMove α (B (n₀ + (2 * k + 2)))).toSet ⊆
        (B (n₀ + (2 * k + 2))).toSet := by
      rw [homDefaultAliceMove_def]
      simpa [AliceMove.toSet_def, BobMove.toSet_def, RapidBall.toSet_def] using
        (closedBall_shift_subset_iff (hrad_pos (2 * k + 2) h2k2.le) hα0).mpr
          (abs_homDefaultShift_add_le hα1 _)
    have hsub2 : (B (n₀ + (2 * (k + 1) + 1))).toSet ⊆
        (AliceMove.mk ⟨(B (n₀ + (2 * k + 1))).center +
          (B (n₀ + (2 * k + 1))).radius *
            inhomDefaultShift α (ballInhomState γ (B (n₀ + (2 * k + 1))).center
              (B (n₀ + (2 * k + 1))).radius),
          α * (B (n₀ + (2 * k + 1))).radius⟩).toSet := by
      have hsub_mid : (B (n₀ + (2 * k + 2) + 1)).toSet ⊆ (B (n₀ + (2 * k + 2))).toSet :=
        hB2.1.trans (by simpa [homDefaultAliceMove_def] using hA2_sub)
      have hidx : n₀ + (2 * (k + 1) + 1) = n₀ + (2 * k + 2) + 1 := by omega
      have hidx1 : n₀ + (2 * k + 2) = n₀ + (2 * k + 1) + 1 := by omega
      rw [hidx]; exact hsub_mid.trans (hidx1 ▸ hB1.1)
    have hrad2 : β' * (α * (B (n₀ + (2 * k + 1))).radius) ≤
        (B (n₀ + (2 * (k + 1) + 1))).radius := by
      have hidx : n₀ + (2 * (k + 1) + 1) = n₀ + (2 * k + 2) + 1 := by omega
      have hidx1 : n₀ + (2 * k + 2) = n₀ + (2 * k + 1) + 1 := by omega
      rw [hidx]
      have h1 : β * (α * (B (n₀ + (2 * k + 1))).radius) ≤ (B (n₀ + (2 * k + 2))).radius :=
        hidx1 ▸ hB1.2.1
      have h2 : β * (α * (B (n₀ + (2 * k + 2))).radius) ≤
          (B (n₀ + (2 * k + 2) + 1)).radius := hB2.2.1
      calc β' * (α * (B (n₀ + (2 * k + 1))).radius)
          = β * (α * (β * (α * (B (n₀ + (2 * k + 1))).radius))) := by simp only [β']; ring
        _ ≤ β * (α * (B (n₀ + (2 * k + 2))).radius) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hα0.le) hβ0.le
        _ ≤ (B (n₀ + (2 * k + 2) + 1)).radius := h2
    obtain ⟨s, y, hs0, hs1, hy, _, hinhom⟩ :=
      exists_oneStep_matrix_of_bobNext hα0 hβ'0 (hrad_pos (2 * k + 1) h2k1.le) hsub2 hrad2
        (hrad_pos (2 * (k + 1) + 1) (by omega))
    rw [hinhom γ]
    exact inhomDefault_oneStep hα0 hα4 hβ'0 hβ'1 hs0 hs1 hy
      (by rwa [gridProj_ballInhomState]) hHodd
  have hodd_inhom_corr : ∀ k, 2 * k + 1 ≤ M →
      ballInhomState γ (B (n₀ + (2 * k + 1))).center (B (n₀ + (2 * k + 1))).radius ∈
        InGridAvoidance θ'_odd := by
    intro k hk
    have hM1 : 1 ≤ M := by omega
    have hH1 : ballInhomState γ (B (n₀ + 1)).center (B (n₀ + 1)).radius ∈
        InGridAvoidance (θ' / L) := by
      have hB0 := hB 0 (by omega)
      rw [hA_even 0 (by omega), homDefaultAliceMove_def, isLegalBobNext_iff] at hB0
      simpa using oneStep_inhom_div hα0 hα1 hβ0 hβ1 (abs_homDefaultShift_le_one hα0 hα1 _)
        hr₀ hB0.1 hB0.2.1 hB0.2.2.1 hinhom₀
    exact (hrec₁ ((M - 1) / 2)
      (fun j r ↦ ballInhomState γ (B (n₀ + (2 * j + 1))).center
        (B (n₀ + (2 * j + 1))).radius ∈ InGridAvoidance r)
      (fun _ _ _ _ hle hmem ↦ inGridAvoidance_anti hle hmem) (by simpa using hH1)
      (fun j r hj _ hHj ↦ hodd_inhom_step j θ₁ r (by omega)
        (hodd_hom_from_even j θ_even (by omega) (heven_all.1 j (by omega))) hHj)).1 k (by omega)
  have hodd_inhom_rec : ∀ k, N₀ + N₂ ≤ k → 2 * k + 1 ≤ M →
      ballInhomState γ (B (n₀ + (2 * k + 1))).center (B (n₀ + (2 * k + 1))).radius ∈
        InGridAvoidance ζ_odd := by
    intro k hk_ge hk_le
    have hK : N₀ ≤ (M - 1) / 2 := by omega
    have hbase : ballInhomState γ (B (n₀ + (2 * (N₀ + 0) + 1))).center
        (B (n₀ + (2 * (N₀ + 0) + 1))).radius ∈ InGridAvoidance θ'_odd :=
      hodd_inhom_corr N₀ (by omega)
    have hres := (hrec₂ ((M - 1) / 2 - N₀)
      (fun j r ↦ ballInhomState γ (B (n₀ + (2 * (N₀ + j) + 1))).center
        (B (n₀ + (2 * (N₀ + j) + 1))).radius ∈ InGridAvoidance r)
      (fun _ _ _ _ hle hmem ↦ inGridAvoidance_anti hle hmem) hbase
      (fun j r hj _ hHj ↦ by
        have hidx : N₀ + (j + 1) = (N₀ + j) + 1 := by omega
        rw [hidx]
        exact hodd_inhom_step (N₀ + j) (defaultHomZeta α β) r (by omega)
          (hodd_hom_from_even (N₀ + j) ζ₀ (by omega)
            (heven_all.2 (N₀ + j) (by omega) (by omega))) hHj)).2 (k - N₀) (by omega) (by omega)
    have hk_eq : N₀ + (k - N₀) = k := by omega
    rwa [hk_eq] at hres
  have heven_inhom_from_odd : ∀ k r, 2 * k + 2 ≤ M →
      ballInhomState γ (B (n₀ + (2 * k + 1))).center (B (n₀ + (2 * k + 1))).radius ∈
        InGridAvoidance r →
      ballInhomState γ (B (n₀ + (2 * k + 2))).center (B (n₀ + (2 * k + 2))).radius ∈
        InGridAvoidance (r / L) := by
    intro k r hle hHk
    have h2k1 : 2 * k + 1 < M := by omega
    have hB1 := hB (2 * k + 1) h2k1
    rw [hA_odd k h2k1, inhomDefaultAliceMove_def, isLegalBobNext_iff] at hB1
    have hidx : n₀ + (2 * k + 2) = n₀ + (2 * k + 1) + 1 := by omega
    rw [hidx]
    exact oneStep_inhom_div hα0 hα1 hβ0 hβ1 (abs_inhomDefaultShift_le_one hα0 hα1 _)
      (hrad_pos (2 * k + 1) h2k1.le) hB1.1 hB1.2.1 hB1.2.2.1 hHk
  have hdiv_le : ∀ x : ℝ, 0 ≤ x → x / L ≤ x := fun x hx ↦ div_le_self hx hL_ge1
  refine ⟨fun m hm ↦ ?_, fun m hmN hmM ↦ ?_⟩
  · rcases m with _ | m
    · simp only [add_zero]
      refine ⟨inHomCompact_anti ?_ hhom₀, inGridAvoidance_anti ?_ hinhom₀⟩
      · exact (hdiv_le θ_even hθ_even_pos.le).trans (min_le_right _ _)
      · exact (hdiv_le θ'_odd hθ'_odd_pos.le).trans
          ((min_le_right _ _).trans (hdiv_le θ' hθ'.le))
    · rcases Nat.even_or_odd (m + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · rcases k with _ | k
        · omega
        · have hm_eq : m + 1 = 2 * k + 2 := by omega
          have hm_even : m + 1 = 2 * (k + 1) := by omega
          refine ⟨?_, ?_⟩
          · rw [hm_even]
            exact inHomCompact_anti (hdiv_le θ_even hθ_even_pos.le)
              (heven_all.1 (k + 1) (by omega))
          · rw [hm_eq]
            exact heven_inhom_from_odd k θ'_odd (by omega) (hodd_inhom_corr k (by omega))
      · rw [hk]
        refine ⟨hodd_hom_from_even k θ_even (by omega) (heven_all.1 k (by omega)),
          inGridAvoidance_anti (hdiv_le θ'_odd hθ'_odd_pos.le) (hodd_inhom_corr k (by omega))⟩
  · rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · rcases k with _ | k
      · omega
      · have hm_eq : m = 2 * k + 2 := by omega
        have hm_even : m = 2 * (k + 1) := by omega
        refine ⟨?_, ?_⟩
        · rw [hm_even]
          exact inHomCompact_anti (hdiv_le ζ₀ hζ₀_pos.le)
            (heven_all.2 (k + 1) (by omega) (by omega))
        · rw [hm_eq]
          have hstep := heven_inhom_from_odd k ζ_odd (by omega)
            (hodd_inhom_rec k (by omega) (by omega))
          have heq : ζ_odd / L = defaultInhomZeta α β := by
            simp only [ζ_odd, L, L', defaultInhomZeta_def]; ring
          rwa [heq] at hstep
    · rw [hk]
      refine ⟨hodd_hom_from_even k ζ₀ (by omega) (heven_all.2 k (by omega) (by omega)), ?_⟩
      have hle : defaultInhomZeta α β ≤ ζ_odd := by
        have heq : defaultInhomZeta α β = ζ_odd / L := by
          simp only [ζ_odd, L, L', defaultInhomZeta_def]; ring
        rw [heq]; exact hdiv_le ζ_odd hζ_odd_pos.le
      exact inGridAvoidance_anti hle (hodd_inhom_rec k (by omega) (by omega))

/-- Infinite-tail recovery theorem for restarting the interleaved default strategy from any stage
$n_0 \in \mathbb{N}$: direct corollary of `defaultInterleaved_segment_recovery`. -/
theorem defaultInterleaved_tail_recovery {α β θ θ' : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hθ : 0 < θ) (hθ' : 0 < θ') :
    ∃ (θ₁ θ'₁ : ℝ) (N : ℕ), 0 < θ₁ ∧ 0 < θ'₁ ∧
      ∀ (γ : ℝ) (n₀ : ℕ) (B : ℕ → BobMove ℝ) (A : ℕ → AliceMove ℝ),
        0 < (B n₀).radius →
        (∀ m : ℕ, A (n₀ + m) =
          if m % 2 = 0 then homDefaultAliceMove α (B (n₀ + m))
          else inhomDefaultAliceMove α γ (B (n₀ + m))) →
        (∀ m : ℕ, IsLegalBobNext α β (A (n₀ + m)) (B (n₀ + m + 1))) →
        ballHomState (B n₀).center (B n₀).radius ∈ InHomCompact θ →
        ballInhomState γ (B n₀).center (B n₀).radius ∈ InGridAvoidance θ' →
        (∀ m : ℕ,
          ballHomState (B (n₀ + m)).center (B (n₀ + m)).radius ∈ InHomCompact θ₁ ∧
          ballInhomState γ (B (n₀ + m)).center (B (n₀ + m)).radius ∈ InGridAvoidance θ'₁) ∧
        (∀ m ≥ N,
          ballHomState (B (n₀ + m)).center (B (n₀ + m)).radius ∈
            InHomCompact (defaultHomZeta α β) ∧
          ballInhomState γ (B (n₀ + m)).center (B (n₀ + m)).radius ∈
            InGridAvoidance (defaultInhomZeta α β)) := by
  obtain ⟨θ₁, θ'₁, N, hθ₁, hθ'₁, hseg⟩ :=
    defaultInterleaved_segment_recovery hα0 hα4 hβ0 hβ1 hθ hθ'
  refine ⟨θ₁, θ'₁, N, hθ₁, hθ'₁,
    fun γ n₀ B A hr₀ hA hB hhom₀ hinhom₀ ↦ ⟨fun m ↦ ?_, fun m hm ↦ ?_⟩⟩
  · exact (hseg γ n₀ m B A hr₀ (fun k _ ↦ hA k) (fun k _ ↦ hB k) hhom₀ hinhom₀).1 m le_rfl
  · exact (hseg γ n₀ m B A hr₀ (fun k _ ↦ hA k) (fun k _ ↦ hB k) hhom₀ hinhom₀).2 m hm le_rfl

/-- **Lemma 4.3 (`\label{lem:default-recovery}`)**: starting from any compact homogeneous
threshold $\theta > 0$ and inhomogeneous avoidance threshold $\theta' > 0$, Alice's interleaved
default strategy `defaultInterleavedStrategy α γ` keeps the trajectory in a uniform corridor
$\mathcal{K}_{\theta_1} \cap \mathcal{F}_{\theta'_1}$ ($\theta_1, \theta'_1 > 0$) and returns it
in finitely many rounds to the universal region
$\mathcal{K}_{\zeta_{\mathrm{def}}} \cap \mathcal{F}_{\zeta'_{\mathrm{def}}}$. -/
theorem lemma_default_recovery {α β : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4)
    (hβ0 : 0 < β) (hβ1 : β < 1) (γ : ℝ) {θ θ' : ℝ} (hθ : 0 < θ) (hθ' : 0 < θ') :
    ∃ (θ₁ θ'₁ : ℝ) (N : ℕ), 0 < θ₁ ∧ 0 < θ'₁ ∧
      ∀ (I₀ : Set ℝ) (B : ℕ → BobMove ℝ),
        IsLegalPlay α β I₀ B (aliceMovesOfSeq (defaultInterleavedStrategy α γ) B) →
        ballHomState (B 0).center (B 0).radius ∈ InHomCompact θ →
        ballInhomState γ (B 0).center (B 0).radius ∈ InGridAvoidance θ' →
        (∀ n : ℕ, ballHomState (B n).center (B n).radius ∈ InHomCompact θ₁ ∧
          ballInhomState γ (B n).center (B n).radius ∈ InGridAvoidance θ'₁) ∧
        (∀ n ≥ N, ballHomState (B n).center (B n).radius ∈ InHomCompact (defaultHomZeta α β) ∧
          ballInhomState γ (B n).center (B n).radius ∈
            InGridAvoidance (defaultInhomZeta α β)) := by
  obtain ⟨θ₁, θ'₁, N, hθ₁, hθ'₁, htail⟩ :=
    defaultInterleaved_tail_recovery hα0 hα4 hβ0 hβ1 hθ hθ'
  refine ⟨θ₁, θ'₁, N, hθ₁, hθ'₁, fun I₀ B hplay hhom₀ hinhom₀ ↦ ?_⟩
  have hplay' := isLegalPlay_iff.mp hplay
  have hA : ∀ m : ℕ, aliceMovesOfSeq (defaultInterleavedStrategy α γ) B (0 + m) =
      if m % 2 = 0 then homDefaultAliceMove α (B (0 + m))
      else inhomDefaultAliceMove α γ (B (0 + m)) := by
    intro m
    rw [zero_add, aliceMovesOfSeq_apply, defaultInterleavedStrategy_apply]
    rfl
  simpa only [zero_add] using
    htail γ 0 B (aliceMovesOfSeq (defaultInterleavedStrategy α γ) B)
      (isLegalBobInit_iff.mp hplay'.1).2.1 hA
      (fun m ↦ by simpa only [zero_add] using hplay'.2.2 m) hhom₀ hinhom₀

/-- **Lemma 4.2 (`\label{lem:inhomogeneous}`)**: for $0 < \alpha < 1/4$, $0 < \beta < 1$, and any
shift $\gamma \in \mathbb{R}$, Alice's interleaved default strategy
`defaultInterleavedStrategy α γ` is universally legal and takes any play starting in
$\pi^{-1}(\mathcal{K}_\delta) \cap \mathcal{F}_\delta$ ($\delta > 0$) into the universal region
$\pi^{-1}(\mathcal{K}_{\zeta_{\mathrm{def}}}) \cap \mathcal{F}_{\zeta'_{\mathrm{def}}}$ after
finitely many rounds while staying inside a corridor
$\pi^{-1}(\mathcal{K}_\theta) \cap \mathcal{F}_{\theta'}$. -/
theorem lemma_inhomogeneous {α β : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4)
    (hβ0 : 0 < β) (hβ1 : β < 1) (γ : ℝ) :
    0 < defaultHomZeta α β ∧ 0 < defaultInhomZeta α β ∧
      (∀ I₀, IsLegalAliceStrategy α β I₀ (defaultInterleavedStrategy α γ)) ∧
      ∀ {δ : ℝ}, 0 < δ → ∃ (θ θ' : ℝ) (N : ℕ), 0 < θ ∧ 0 < θ' ∧
        ∀ (I₀ : Set ℝ) (B : ℕ → BobMove ℝ),
          IsLegalPlay α β I₀ B (aliceMovesOfSeq (defaultInterleavedStrategy α γ) B) →
          ballHomState (B 0).center (B 0).radius ∈ InHomCompact δ →
          ballInhomState γ (B 0).center (B 0).radius ∈ InGridAvoidance δ →
          (∀ n : ℕ, ballHomState (B n).center (B n).radius ∈ InHomCompact θ ∧
            ballInhomState γ (B n).center (B n).radius ∈ InGridAvoidance θ') ∧
          (∀ n ≥ N, ballHomState (B n).center (B n).radius ∈ InHomCompact (defaultHomZeta α β) ∧
            ballInhomState γ (B n).center (B n).radius ∈
              InGridAvoidance (defaultInhomZeta α β)) :=
  ⟨defaultHomZeta_pos hα0 hβ0, defaultInhomZeta_pos hα0 hβ0,
    isLegalAliceStrategy_defaultInterleaved hα0 (by linarith) γ,
    fun {δ} hδ ↦ lemma_default_recovery hα0 hα4 hβ0 hβ1 γ hδ hδ⟩

end InhomogeneousDefault

end Papers.arxiv_2608_25349
