module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert L. Frank and Paata Ivanisvili,
   "A counterexample to the Kato conjecture for positive commutators", arXiv:2608.07805 (v1),
   https://arxiv.org/abs/2608.07805. Original paper copyright (c) 2026 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SymmetricFock.Basic
public import Papers.arxiv_2608_07805.Kernel
public import Papers.arxiv_2608_07805.ParityTrace

import PaperLib.Analysis.NestAlgebra.Volterra
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Isometry
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Symmetric Fock Factorization, Positivity, and Trace of $i[\arctan(\alpha P), \arctan(\beta Q)]$

This module formalizes the positivity, trace-class property, and exact trace $\pi / 2$ of the
scaled arctangent commutator $i[\arctan(\alpha P), \arctan(\beta Q)]$ whenever $\alpha, \beta \in
\mathbb{R}$ satisfy $0 < \alpha \beta \le 2 \|T_{\mathrm{even}}\|^{-1}$, from Rupert L. Frank and
Paata Ivanisvili, *A counterexample to the Kato conjecture for positive commutators*
(`arXiv:2608.07805v1`).

1. **Separability of the symmetric Fock space**: if $H$ is separable, then `SymFock H` is
   separable (`separableSpace_symFock_of_separable`), hence `SymFock (Lp ℂ 2 volume)` is separable
   (`separableSpace_symFock_lp_two`), and any Hilbert basis of a separable Hilbert space has
   countable index set (`countable_of_hilbertBasis`).
2. **Unitary equivalence $U_s$ and nonnegativity of $A_s$**: the change of variables
   $x = s \tan \theta$ induces a unitary equivalence `unitaryUs s hs : L²(ℝ) ≃ₗᵢ[ℂ] L²(I)`
   intertwining $B_s$ with $s^{-1} T$ (`opBs_eq_unitaryConj_katoT`). Decomposing into
   $L^2_{\mathrm{even}}(I) \oplus L^2_{\mathrm{odd}}(I)$ shows $A_s = 2 s I - B_s \ge 0$ when
   $s^{-2} \le 2 \|T_{\mathrm{even}}\|^{-1}$ (`isPositive_opAs`).
3. **Fock-space factorization**: setting $\Phi_x = A_s^{1/2} h_x$ and
   $\Psi_x = \sqrt{s / 2}\, (s^2 + x^2)^{-1/2} e^{-\|\Phi_x\|^2 / 2} \mathrm{Exp}(\Phi_x)$,
   the operator $V u = \int_{\mathbb{R}} u(x) \Psi_x\,dx$ satisfies $C_s = V^* V$
   (`fockFactorOp_adjoint_comp_self`) and $\|V\|_{\mathrm{HS}}^2 = \pi / 2$
   (`isHilbertSchmidt_fockFactorOp`, `sq_hilbertSchmidtNorm_fockFactorOp`), giving positivity,
   trace-class membership, and trace $\pi / 2$ for $C_s$ (`commutatorCs_pos_and_trace`).
4. **Scaling and sign reduction**: intertwining dilation with Bochner--Plancherel
   (`bochnerPlancherelEquivReal_dilate`) reduces $i[\arctan(\alpha P), \arctan(\beta Q)]$ to
   $C_s$ with $s = (\alpha \beta)^{-1/2}$ (`dilate_conj_commutatorArctanScaled`), establishing the
   full two-parameter commutator positivity and trace theorem
   (`commutatorArctanScaled_pos_and_trace`).

## Main declarations

* `Papers.«arxiv-2608.07805».separableSpace_symFock_of_separable`,
  `Papers.«arxiv-2608.07805».separableSpace_symFock_lp_two`,
  `Papers.«arxiv-2608.07805».countable_of_hilbertBasis`.
* `Papers.«arxiv-2608.07805».unitaryUs`, `Papers.«arxiv-2608.07805».coeFn_unitaryUs`,
  `Papers.«arxiv-2608.07805».coeFn_unitaryUs_symm`,
  `Papers.«arxiv-2608.07805».opBs_eq_unitaryConj_katoT`,
  `Papers.«arxiv-2608.07805».isPositive_opAs`.
* `Papers.«arxiv-2608.07805».fockPhi`, `Papers.«arxiv-2608.07805».fockPhi_def`,
  `Papers.«arxiv-2608.07805».continuous_fockPhi`, `Papers.«arxiv-2608.07805».inner_fockPhi`,
  `Papers.«arxiv-2608.07805».inner_fockPhi_im_eq_zero`,
  `Papers.«arxiv-2608.07805».norm_sq_fockPhi_sub`.
* `Papers.«arxiv-2608.07805».fockPsi`, `Papers.«arxiv-2608.07805».fockPsi_def`,
  `Papers.«arxiv-2608.07805».continuous_fockPsi`, `Papers.«arxiv-2608.07805».norm_sq_fockPsi`,
  `Papers.«arxiv-2608.07805».integral_norm_sq_fockPsi`,
  `Papers.«arxiv-2608.07805».inner_fockPsi_eq_csKernel`.
* `Papers.«arxiv-2608.07805».fockFactorOp`, `Papers.«arxiv-2608.07805».fockFactorOp_def`,
  `Papers.«arxiv-2608.07805».fockFactorOp_apply`,
  `Papers.«arxiv-2608.07805».norm_fockFactorOp_apply_le`,
  `Papers.«arxiv-2608.07805».fockFactorOp_adjoint_comp_self`,
  `Papers.«arxiv-2608.07805».isHilbertSchmidt_fockFactorOp`,
  `Papers.«arxiv-2608.07805».sq_hilbertSchmidtNorm_fockFactorOp`,
  `Papers.«arxiv-2608.07805».commutatorCs_pos_and_trace`.
* `Papers.«arxiv-2608.07805».bochnerPlancherelEquivReal_dilate`,
  `Papers.«arxiv-2608.07805».dilate_conj_commutatorArctanScaled`,
  `Papers.«arxiv-2608.07805».commutatorArctanScaled_pos_and_trace`.

## Source correspondence

Corresponds to `main_v4.tex` (`arXiv:2608.07805v1`):
* `\label{prop:poscommgen}`: `Papers.«arxiv-2608.07805».commutatorArctanScaled_pos_and_trace`,
  `Papers.«arxiv-2608.07805».bochnerPlancherelEquivReal_dilate`,
  `Papers.«arxiv-2608.07805».dilate_conj_commutatorArctanScaled`.
* `\label{eq:Us-def}`: `Papers.«arxiv-2608.07805».unitaryUs`,
  `Papers.«arxiv-2608.07805».opBs_eq_unitaryConj_katoT`,
  `Papers.«arxiv-2608.07805».isPositive_opAs`.
* `\label{eq:Ds-distance}`, `\label{eq:exp-vector-identities}`, `\label{eq:Psi-x}`,
  `\label{eq:Cs-Gram}`, `\label{eq:Psi-norm}`, `\label{eq:Psi-L2}`:
  `Papers.«arxiv-2608.07805».fockPhi`, `Papers.«arxiv-2608.07805».norm_sq_fockPhi_sub`,
  `Papers.«arxiv-2608.07805».fockPsi`, `Papers.«arxiv-2608.07805».norm_sq_fockPsi`,
  `Papers.«arxiv-2608.07805».integral_norm_sq_fockPsi`,
  `Papers.«arxiv-2608.07805».inner_fockPsi_eq_csKernel`,
  `Papers.«arxiv-2608.07805».fockFactorOp`,
  `Papers.«arxiv-2608.07805».fockFactorOp_adjoint_comp_self`,
  `Papers.«arxiv-2608.07805».isHilbertSchmidt_fockFactorOp`,
  `Papers.«arxiv-2608.07805».sq_hilbertSchmidtNorm_fockFactorOp`,
  `Papers.«arxiv-2608.07805».commutatorCs_pos_and_trace`.

-/

public section

noncomputable section

open MeasureTheory PaperLib
open scoped ENNReal InnerProductSpace ComplexConjugate Topology

namespace Papers.arxiv_2608_07805

/-! ### 1. Separability of `SymFock H` and countable Hilbert bases -/

section Separability

/-- Separability of the symmetric bosonic Fock space `SymmetricFock.SymFock H` over any separable
complex Hilbert space `H`. -/
theorem separableSpace_symFock_of_separable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [TopologicalSpace.SeparableSpace H] :
    TopologicalSpace.SeparableSpace (SymmetricFock.SymFock H) := by
  classical
  obtain ⟨S, hS_count, hS_dense⟩ := TopologicalSpace.exists_countable_dense H
  have hS_sub : Countable S := hS_count.to_subtype
  let qCoe : ℚ × ℚ × S → SymmetricFock.SymFock H := fun ⟨a, b, x⟩ ↦
    (((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I) • SymmetricFock.expVec (x : H)
  let combine : List (ℚ × ℚ × S) → SymmetricFock.SymFock H := fun l ↦ (l.map qCoe).sum
  let D : Set (SymmetricFock.SymFock H) := Set.range combine
  have hD_count : D.Countable := Set.countable_range combine
  have hD_zero : (0 : SymmetricFock.SymFock H) ∈ closure D :=
    subset_closure ⟨[], by simp [combine]⟩
  have hD_add : ∀ {u v : SymmetricFock.SymFock H},
      u ∈ closure D → v ∈ closure D → u + v ∈ closure D := by
    intro u v hu hv
    rw [Metric.mem_closure_iff] at hu hv ⊢
    intro ε hε
    obtain ⟨u', ⟨l₁, rfl⟩, hu'⟩ := hu (ε / 2) (half_pos hε)
    obtain ⟨v', ⟨l₂, rfl⟩, hv'⟩ := hv (ε / 2) (half_pos hε)
    refine ⟨combine (l₁ ++ l₂), ⟨l₁ ++ l₂, rfl⟩, ?_⟩
    rw [show combine (l₁ ++ l₂) = combine l₁ + combine l₂ by
      simp [combine, List.map_append, List.sum_append]]
    calc dist (u + v) (combine l₁ + combine l₂)
        = ‖(u - combine l₁) + (v - combine l₂)‖ := by rw [dist_eq_norm]; congr 1; abel
      _ ≤ ‖u - combine l₁‖ + ‖v - combine l₂‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := by rw [← dist_eq_norm, ← dist_eq_norm]; exact add_lt_add hu' hv'
      _ = ε := add_halves ε
  have hD_gen : ∀ (c : ℂ) (x : H), c • SymmetricFock.expVec x ∈ closure D := by
    intro c x
    let f : ℝ × ℝ × H → SymmetricFock.SymFock H := fun p ↦
      ((p.1 : ℂ) + (p.2.1 : ℂ) * Complex.I) • SymmetricFock.expVec p.2.2
    have hf_cont : Continuous f :=
      ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).mul
          continuous_const)).smul
        (SymmetricFock.continuous_expVec.comp (continuous_snd.comp continuous_snd))
    let Q : Set (ℝ × ℝ × H) := (Set.range ((↑) : ℚ → ℝ)) ×ˢ (Set.range ((↑) : ℚ → ℝ)) ×ˢ S
    have hRat : Dense (Set.range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
    have hQ_dense : Dense Q := hRat.prod (hRat.prod hS_dense)
    have hQ_sub : f '' Q ⊆ D := by
      rintro _ ⟨⟨r₁, r₂, y⟩, ⟨⟨a, rfl⟩, ⟨b, rfl⟩, hy⟩, rfl⟩
      exact ⟨[(a, b, ⟨y, hy⟩)], by simp [combine, qCoe, f]⟩
    have hmem : f (c.re, c.im, x) ∈ closure (f '' Q) :=
      image_closure_subset_closure_image hf_cont
        (hQ_dense.closure_eq ▸ Set.mem_image_of_mem f (Set.mem_univ _))
    have hfc : f (c.re, c.im, x) = c • SymmetricFock.expVec x := by
      dsimp only [f]; congr 1; exact Complex.re_add_im c
    exact hfc ▸ closure_mono hQ_sub hmem
  have hspan_sub :
      (Submodule.span ℂ (Set.range (SymmetricFock.expVec (H := H))) :
        Set (SymmetricFock.SymFock H)) ⊆ closure D := by
    intro Ψ hΨ
    rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hΨ
    obtain ⟨c, rfl⟩ := hΨ
    change (c.sum fun x a ↦ a • SymmetricFock.expVec x) ∈ closure D
    rw [Finsupp.sum]
    induction c.support using Finset.induction_on with
    | empty => simpa using hD_zero
    | insert a s ha ih => rw [Finset.sum_insert ha]; exact hD_add (hD_gen (c a) a) ih
  exact ⟨⟨D, hD_count, fun Ψ ↦
    closure_minimal hspan_sub isClosed_closure (SymmetricFock.dense_span_range_expVec Ψ)⟩⟩

/-- Separability of `SymmetricFock.SymFock (Lp ℂ 2 (volume : Measure ℝ))`. -/
theorem separableSpace_symFock_lp_two :
    TopologicalSpace.SeparableSpace
      (SymmetricFock.SymFock (Lp ℂ 2 (volume : Measure ℝ))) := by
  have hsep : TopologicalSpace.SeparableSpace (Lp ℂ 2 (volume : Measure ℝ)) :=
    SubspaceLattice.separableSpace_lp_two_volume ℂ
  exact separableSpace_symFock_of_separable

/-- Any Hilbert basis `b : HilbertBasis ι ℂ E` of a separable complex Hilbert space `E` has a
countable index type `ι`. -/
theorem countable_of_hilbertBasis {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [TopologicalSpace.SeparableSpace E] (b : HilbertBasis ι ℂ E) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint
    (s := fun i ↦ Metric.ball (b i) (1 / 2))
    (fun i j hij ↦ Metric.ball_disjoint_ball ?_) (fun _ ↦ Metric.isOpen_ball)
    (fun _ ↦ Metric.nonempty_ball.2 (by positivity))
  have hsq : ‖b i - b j‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij, map_zero]
    ring
  have hnorm : 1 ≤ ‖b i - b j‖ := (sq_le_sq₀ zero_le_one (norm_nonneg _)).1 (by linarith)
  rw [dist_eq_norm]; linarith

end Separability

/-! ### 2. Unitary equivalence $U_s$ and nonnegativity of $A_s$ -/

section UnitaryUsAndPositivity

private theorem measurable_tan_aux : Measurable Real.tan := by
  rw [show Real.tan = fun x : ℝ ↦ Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos]
  exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable

private theorem hasDerivAt_thetaFun_aux {s : ℝ} (hs : s ≠ 0) (x : ℝ) :
    HasDerivAt (thetaFun s) (s / (s ^ 2 + x ^ 2)) x := by
  have h1 : HasDerivAt (fun r : ℝ ↦ Real.arctan (r / s)) (1 / (1 + (x / s) ^ 2) * s⁻¹) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).div_const s).arctan
  rw [show (fun r : ℝ ↦ Real.arctan (r / s)) = thetaFun s from
    funext fun r ↦ (thetaFun_def s r).symm] at h1
  exact h1.congr_deriv (by field_simp [hs, show s ^ 2 + x ^ 2 ≠ 0 by positivity])

private theorem cos_katoI_pos {θ : ℝ} (hθ : θ ∈ katoI) : 0 < Real.cos θ := by
  rw [mem_katoI_iff] at hθ
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ.2⟩

private theorem thetaFun_mem_katoI_aux (s x : ℝ) : thetaFun s x ∈ katoI := by
  rw [mem_katoI_iff, thetaFun_def]
  exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan (x / s)], Real.arctan_lt_pi_div_two _⟩

private theorem s_mul_tan_thetaFun {s : ℝ} (hs : s ≠ 0) (x : ℝ) :
    s * Real.tan (thetaFun s x) = x := by
  rw [thetaFun_def, Real.tan_arctan]; field_simp [hs]

private theorem thetaFun_s_mul_tan {s : ℝ} (hs : s ≠ 0) {θ : ℝ} (hθ : θ ∈ katoI) :
    thetaFun s (s * Real.tan θ) = θ := by
  rw [mem_katoI_iff] at hθ
  rw [thetaFun_def, mul_div_cancel_left₀ _ hs]
  exact Real.arctan_tan (by linarith [hθ.1]) hθ.2

private theorem injOn_s_mul_tan {s : ℝ} (hs : s ≠ 0) :
    Set.InjOn (fun θ : ℝ ↦ s * Real.tan θ) katoI := by
  intro θ₁ hθ₁ θ₂ hθ₂ hEq
  have := congrArg (thetaFun s) hEq
  rwa [thetaFun_s_mul_tan hs hθ₁, thetaFun_s_mul_tan hs hθ₂] at this

private theorem image_s_mul_tan_katoI {s : ℝ} (hs : s ≠ 0) :
    (fun θ : ℝ ↦ s * Real.tan θ) '' katoI = Set.univ := by
  ext x; simp only [Set.mem_image, Set.mem_univ, iff_true]
  exact ⟨thetaFun s x, thetaFun_mem_katoI_aux s x, s_mul_tan_thetaFun hs x⟩

private theorem hasDerivWithinAt_s_mul_tan (s : ℝ) {θ : ℝ} (hθ : θ ∈ katoI) :
    HasDerivWithinAt (fun φ : ℝ ↦ s * Real.tan φ) (s / Real.cos θ ^ 2) katoI θ := by
  simpa [div_eq_mul_inv] using
    ((Real.hasDerivAt_tan (cos_katoI_pos hθ).ne').const_mul s).hasDerivWithinAt

private theorem injOn_thetaFun {s : ℝ} (hs : s ≠ 0) : Set.InjOn (thetaFun s) Set.univ := by
  intro x _ y _ hEq
  have h1 := congrArg (fun r ↦ s * Real.tan r) hEq
  rwa [s_mul_tan_thetaFun hs x, s_mul_tan_thetaFun hs y] at h1

private theorem image_thetaFun_univ {s : ℝ} (hs : s ≠ 0) :
    thetaFun s '' Set.univ = katoI := by
  ext θ; simp only [Set.mem_image, Set.mem_univ, true_and]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ thetaFun_mem_katoI_aux s x,
    fun hθ ↦ ⟨s * Real.tan θ, thetaFun_s_mul_tan hs hθ⟩⟩

private theorem quasiMeasurePreserving_s_mul_tan {s : ℝ} (hs : 0 < s) :
    QuasiMeasurePreserving (fun θ : ℝ ↦ s * Real.tan θ) muI volume := by
  have hmeas_f : Measurable (fun θ : ℝ ↦ s * Real.tan θ) :=
    measurable_const.mul measurable_tan_aux
  refine ⟨hmeas_f.aemeasurable, fun A hA0 ↦ ?_⟩
  obtain ⟨A', hA_sub, hA'_meas, hA'_zero⟩ := exists_measurable_superset_of_null hA0
  refine measure_mono_null hA_sub ?_
  rw [Measure.map_apply hmeas_f hA'_meas]
  have hlin := (lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_katoI
    (fun θ hθ ↦ hasDerivWithinAt_s_mul_tan s hθ) (injOn_s_mul_tan hs.ne') (A'.indicator 1)).symm
  rw [image_s_mul_tan_katoI hs.ne', Measure.restrict_univ,
    lintegral_indicator_one hA'_meas, hA'_zero] at hlin
  have h_ae : (fun θ : ℝ ↦
      ENNReal.ofReal |s / Real.cos θ ^ 2| * A'.indicator 1 (s * Real.tan θ)) =ᵐ[muI] 0 :=
    (lintegral_eq_zero_iff' (((by fun_prop : Measurable fun θ ↦
      ENNReal.ofReal |s / Real.cos θ ^ 2|).mul
        ((measurable_one.indicator hA'_meas).comp hmeas_f)).aemeasurable)).1
      (muI_def ▸ hlin)
  have h_ae_ind : ∀ᵐ θ ∂muI, θ ∉ ((fun θ ↦ s * Real.tan θ) ⁻¹' A') := by
    rw [muI_def] at h_ae ⊢
    filter_upwards [h_ae, ae_restrict_mem measurableSet_katoI] with θ hθ hθI hmem
    have hjac_pos : 0 < ENNReal.ofReal |s / Real.cos θ ^ 2| :=
      ENNReal.ofReal_pos.2 (abs_pos.2 (div_ne_zero hs.ne' (pow_ne_zero 2 (cos_katoI_pos hθI).ne')))
    rcases mul_eq_zero.1 hθ with h0 | h0
    · exact hjac_pos.ne' h0
    · rw [Set.mem_preimage] at hmem; rw [Set.indicator_of_mem hmem, Pi.one_apply] at h0
      exact one_ne_zero h0
  rw [ae_iff] at h_ae_ind
  simpa only [not_not, Set.ofPred_mem_eq] using h_ae_ind

private theorem quasiMeasurePreserving_thetaFun {s : ℝ} (hs : 0 < s) :
    QuasiMeasurePreserving (thetaFun s) volume muI := by
  refine ⟨(measurable_thetaFun s).aemeasurable, fun B hB0 ↦ ?_⟩
  obtain ⟨B', hB_sub, hB'_meas, hB'_zero⟩ := exists_measurable_superset_of_null hB0
  refine measure_mono_null hB_sub ?_
  rw [Measure.map_apply (measurable_thetaFun s) hB'_meas]
  have hlin := (lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun x _ ↦ (hasDerivAt_thetaFun_aux hs.ne' x).hasDerivWithinAt)
    (injOn_thetaFun hs.ne') (B'.indicator 1)).symm
  rw [image_thetaFun_univ hs.ne', Measure.restrict_univ, ← muI_def,
    lintegral_indicator_one hB'_meas, hB'_zero] at hlin
  have h_ae : (fun x : ℝ ↦
      ENNReal.ofReal |s / (s ^ 2 + x ^ 2)| * B'.indicator 1 (thetaFun s x)) =ᵐ[volume] 0 :=
    (lintegral_eq_zero_iff' (((by fun_prop : Measurable fun x ↦
      ENNReal.ofReal |s / (s ^ 2 + x ^ 2)|).mul
        ((measurable_one.indicator hB'_meas).comp (measurable_thetaFun s))).aemeasurable)).1 hlin
  have h_ae_ind : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ (thetaFun s ⁻¹' B') := by
    filter_upwards [h_ae] with x hx hmem
    have hjac_pos : 0 < ENNReal.ofReal |s / (s ^ 2 + x ^ 2)| :=
      ENNReal.ofReal_pos.2 (abs_pos.2 (div_ne_zero hs.ne' (by positivity)))
    rcases mul_eq_zero.1 hx with h0 | h0
    · exact hjac_pos.ne' h0
    · rw [Set.mem_preimage] at hmem; rw [Set.indicator_of_mem hmem, Pi.one_apply] at h0
      exact one_ne_zero h0
  rw [ae_iff] at h_ae_ind
  simpa only [not_not, Set.ofPred_mem_eq] using h_ae_ind

private def usFun (s : ℝ) (u : ℝ → ℂ) (θ : ℝ) : ℂ :=
  ((Real.sqrt s * (Real.cos θ)⁻¹ : ℝ) : ℂ) * u (s * Real.tan θ)

private def usSymmFun (s : ℝ) (v : ℝ → ℂ) (x : ℝ) : ℂ :=
  (((Real.sqrt s)⁻¹ * Real.cos (thetaFun s x) : ℝ) : ℂ) * v (thetaFun s x)

private theorem eLpNorm_usFun_eq {s : ℝ} (hs : 0 < s) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    AEStronglyMeasurable (usFun s u) muI ∧
      eLpNorm (usFun s u) 2 muI = eLpNorm u 2 volume := by
  have hmeas_u : AEStronglyMeasurable (fun θ ↦ u (s * Real.tan θ)) muI :=
    (Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving (quasiMeasurePreserving_s_mul_tan hs)
  have hmeas : AEStronglyMeasurable (usFun s u) muI :=
    (by fun_prop : Measurable fun θ : ℝ ↦
      ((Real.sqrt s * (Real.cos θ)⁻¹ : ℝ) : ℂ)).aestronglyMeasurable.mul hmeas_u
  refine ⟨hmeas, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable u)]
  congr 1; simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have h_ae : (fun θ : ℝ ↦ ‖usFun s u θ‖ₑ ^ 2) =ᵐ[muI]
      fun θ : ℝ ↦ ENNReal.ofReal |s / Real.cos θ ^ 2| * ‖u (s * Real.tan θ)‖ₑ ^ 2 := by
    rw [muI_def]
    filter_upwards [ae_restrict_mem measurableSet_katoI] with θ hθ
    have hcos_pos : 0 < Real.cos θ := cos_katoI_pos hθ
    dsimp only [usFun]
    rw [eNorm_mul, mul_pow, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), abs_of_nonneg (by positivity),
      ← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt hs.le, inv_pow, div_eq_mul_inv]
  rw [lintegral_congr_ae h_ae, muI_def,
    ← lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_katoI
      (fun θ hθ ↦ hasDerivWithinAt_s_mul_tan s hθ) (injOn_s_mul_tan hs.ne') (fun x ↦ ‖u x‖ₑ ^ 2),
    image_s_mul_tan_katoI hs.ne', Measure.restrict_univ]

private theorem eLpNorm_usSymmFun_eq {s : ℝ} (hs : 0 < s) (v : Lp ℂ 2 muI) :
    AEStronglyMeasurable (usSymmFun s v) volume ∧
      eLpNorm (usSymmFun s v) 2 volume = eLpNorm v 2 muI := by
  have hmeas_v : AEStronglyMeasurable (fun x ↦ v (thetaFun s x)) volume :=
    (Lp.aestronglyMeasurable v).comp_quasiMeasurePreserving (quasiMeasurePreserving_thetaFun hs)
  have hmeas_c :
      Measurable (fun x : ℝ ↦ (((Real.sqrt s)⁻¹ * Real.cos (thetaFun s x) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul (Real.continuous_cos.measurable.comp (measurable_thetaFun s)))
  have hmeas : AEStronglyMeasurable (usSymmFun s v) volume :=
    hmeas_c.aestronglyMeasurable.mul hmeas_v
  refine ⟨hmeas, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable v)]
  congr 1; simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have h_eq : (fun x : ℝ ↦ ‖usSymmFun s v x‖ₑ ^ 2) =
      fun x : ℝ ↦ ENNReal.ofReal |s / (s ^ 2 + x ^ 2)| * ‖v (thetaFun s x)‖ₑ ^ 2 := by
    ext x
    have hcos_pos : 0 < Real.cos (thetaFun s x) := thetaFun_def s x ▸ Real.cos_arctan_pos _
    have hcos_sq : Real.cos (thetaFun s x) ^ 2 = s ^ 2 / (s ^ 2 + x ^ 2) := by
      rw [thetaFun_def, Real.cos_sq_arctan]; field_simp [hs.ne']
    have hsq : ((Real.sqrt s)⁻¹ * Real.cos (thetaFun s x)) ^ 2 = s / (s ^ 2 + x ^ 2) := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hs.le, hcos_sq]; field_simp [hs.ne']
    dsimp only [usSymmFun]
    rw [eNorm_mul, mul_pow, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), abs_of_nonneg (by positivity),
      ← ENNReal.ofReal_pow (by positivity), hsq]
  rw [h_eq, ← Measure.restrict_univ (μ := volume),
    ← lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (fun x _ ↦ (hasDerivAt_thetaFun_aux hs.ne' x).hasDerivWithinAt)
      (injOn_thetaFun hs.ne') (fun θ ↦ ‖v θ‖ₑ ^ 2),
    image_thetaFun_univ hs.ne', ← muI_def]

private theorem memLp_usFun {s : ℝ} (hs : 0 < s) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (usFun s u) 2 muI := by
  rw [memLp_iff, (eLpNorm_usFun_eq hs u).2]; exact Lp.eLpNorm_lt_top u

private theorem memLp_usSymmFun {s : ℝ} (hs : 0 < s) (v : Lp ℂ 2 muI) :
    MemLp (usSymmFun s v) 2 volume := by
  rw [memLp_iff, (eLpNorm_usSymmFun_eq hs v).2]; exact Lp.eLpNorm_lt_top v

/-- The unitary equivalence $U_s : L^2(\mathbb{R}) \to L^2(I)$ (`\label{eq:Us-def}`), given by
$(U_s u)(\theta) = \sqrt{s}\, (\cos\theta)^{-1} u(s \tan\theta)$ for $s > 0$. -/
def unitaryUs (s : ℝ) (hs : 0 < s) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 muI where
  toFun u := (memLp_usFun hs u).toLp (usFun s u)
  invFun v := (memLp_usSymmFun hs v).toLp (usSymmFun s v)
  map_add' u₁ u₂ := by
    refine Lp.ext ?_
    have hqmp := quasiMeasurePreserving_s_mul_tan hs
    have h1 := (memLp_usFun hs (u₁ + u₂)).coeFn_toLp
    have h2 : usFun s (u₁ + u₂ : Lp ℂ 2 volume) =ᵐ[muI]
        fun θ ↦ usFun s u₁ θ + usFun s u₂ θ :=
      (hqmp.ae_eq_comp (Lp.coeFn_add u₁ u₂)).mono fun θ hθ ↦ by
        have hθ' : ((u₁ + u₂ : Lp ℂ 2 volume) : ℝ → ℂ) (s * Real.tan θ) =
            u₁ (s * Real.tan θ) + u₂ (s * Real.tan θ) := hθ
        dsimp only [usFun]; rw [hθ', mul_add]
    have h3 : (fun θ ↦ usFun s u₁ θ + usFun s u₂ θ) =ᵐ[muI]
        fun θ ↦ ((memLp_usFun hs u₁).toLp (usFun s u₁)) θ +
          ((memLp_usFun hs u₂).toLp (usFun s u₂)) θ :=
      ((memLp_usFun hs u₁).coeFn_toLp.symm).add ((memLp_usFun hs u₂).coeFn_toLp.symm)
    have h4 := (Lp.coeFn_add ((memLp_usFun hs u₁).toLp (usFun s u₁))
      ((memLp_usFun hs u₂).toLp (usFun s u₂))).symm
    exact h1.trans (h2.trans (h3.trans h4))
  map_smul' c u := by
    refine Lp.ext ?_
    have hqmp := quasiMeasurePreserving_s_mul_tan hs
    have h1 := (memLp_usFun hs (c • u)).coeFn_toLp
    have h2 : usFun s (c • u : Lp ℂ 2 volume) =ᵐ[muI] fun θ ↦ c * usFun s u θ :=
      (hqmp.ae_eq_comp (Lp.coeFn_smul c u)).mono fun θ hθ ↦ by
        have hθ' : ((c • u : Lp ℂ 2 volume) : ℝ → ℂ) (s * Real.tan θ) =
            c * u (s * Real.tan θ) := hθ
        dsimp only [usFun]; rw [hθ', mul_left_comm]
    have h3 : (fun θ ↦ c * usFun s u θ) =ᵐ[muI]
        fun θ ↦ c • ((memLp_usFun hs u).toLp (usFun s u)) θ :=
      ((memLp_usFun hs u).coeFn_toLp.symm).mono fun θ hθ ↦ by dsimp only; rw [hθ, smul_eq_mul]
    have h4 := (Lp.coeFn_smul c ((memLp_usFun hs u).toLp (usFun s u))).symm
    simpa only [RingHom.id_apply] using h1.trans (h2.trans (h3.trans h4))
  left_inv u := by
    refine Lp.ext ?_
    have hqmp := quasiMeasurePreserving_thetaFun hs
    have h1 := (memLp_usSymmFun hs ((memLp_usFun hs u).toLp (usFun s u))).coeFn_toLp
    have h2 : usSymmFun s ((memLp_usFun hs u).toLp (usFun s u)) =ᵐ[volume] u :=
      (hqmp.ae_eq_comp (memLp_usFun hs u).coeFn_toLp).mono fun x hx ↦ by
        dsimp only [Function.comp_def, usSymmFun] at hx ⊢
        rw [hx]; dsimp only [usFun]
        have hcos_ne : Real.cos (thetaFun s x) ≠ 0 := (thetaFun_def s x ▸ Real.cos_arctan_pos _).ne'
        have hsqrt_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
        rw [s_mul_tan_thetaFun hs.ne' x, ← mul_assoc, ← Complex.ofReal_mul,
          show (Real.sqrt s)⁻¹ * Real.cos (thetaFun s x) *
            (Real.sqrt s * (Real.cos (thetaFun s x))⁻¹) = 1 by field_simp [hsqrt_ne, hcos_ne],
          Complex.ofReal_one, one_mul]
    exact h1.trans h2
  right_inv v := by
    refine Lp.ext ?_
    have hqmp := quasiMeasurePreserving_s_mul_tan hs
    have h1 := (memLp_usFun hs ((memLp_usSymmFun hs v).toLp (usSymmFun s v))).coeFn_toLp
    have h2 : (fun θ ↦ ((memLp_usSymmFun hs v).toLp (usSymmFun s v)) (s * Real.tan θ)) =ᵐ[muI]
        fun θ ↦ usSymmFun s v (s * Real.tan θ) :=
      hqmp.ae_eq_comp (memLp_usSymmFun hs v).coeFn_toLp
    have hI : ∀ᵐ θ ∂muI, θ ∈ katoI := muI_def ▸ ae_restrict_mem measurableSet_katoI
    have h3 : usFun s ((memLp_usSymmFun hs v).toLp (usSymmFun s v)) =ᵐ[muI] v :=
      (h2.and hI).mono fun θ ⟨h2θ, hθ⟩ ↦ by
        dsimp only at h2θ; dsimp only [usFun]; rw [h2θ]; dsimp only [usSymmFun]
        have hcos_ne : Real.cos θ ≠ 0 := (cos_katoI_pos hθ).ne'
        have hsqrt_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
        rw [thetaFun_s_mul_tan hs.ne' hθ, ← mul_assoc, ← Complex.ofReal_mul,
          show Real.sqrt s * (Real.cos θ)⁻¹ * ((Real.sqrt s)⁻¹ * Real.cos θ) = 1 by
            field_simp [hsqrt_ne, hcos_ne], Complex.ofReal_one, one_mul]
    exact h1.trans h3
  norm_map' u := by
    change ‖(memLp_usFun hs u).toLp (usFun s u)‖ = ‖u‖
    rw [Lp.norm_toLp, (eLpNorm_usFun_eq hs u).2, ← Lp.norm_def]

/-- Almost-everywhere evaluation formula for `unitaryUs`. -/
theorem coeFn_unitaryUs (s : ℝ) (hs : 0 < s) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (unitaryUs s hs u : ℝ → ℂ) =ᵐ[muI]
      fun θ ↦ ((Real.sqrt s * (Real.cos θ)⁻¹ : ℝ) : ℂ) * u (s * Real.tan θ) := by
  rw [unitaryUs]; exact (memLp_usFun hs u).coeFn_toLp

/-- Almost-everywhere evaluation formula for `(unitaryUs s hs).symm`. -/
theorem coeFn_unitaryUs_symm (s : ℝ) (hs : 0 < s) (v : Lp ℂ 2 muI) :
    ((unitaryUs s hs).symm v : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ (((Real.sqrt s)⁻¹ * Real.cos (thetaFun s x) : ℝ) : ℂ) * v (thetaFun s x) := by
  rw [unitaryUs]; exact (memLp_usSymmFun hs v).coeFn_toLp

private theorem opBsKernel_s_mul_tan {s : ℝ} (hs : 0 < s) {θ φ : ℝ}
    (hθ : θ ∈ katoI) (hφ : φ ∈ katoI) :
    (s / Real.cos θ ^ 2) * (s / Real.cos φ ^ 2) *
        opBsKernel s (s * Real.tan θ) (s * Real.tan φ) =
      s⁻¹ * (Real.sqrt s * (Real.cos θ)⁻¹) * (Real.sqrt s * (Real.cos φ)⁻¹) *
        katoTKernel θ φ := by
  have hcosθ : Real.cos θ ≠ 0 := (cos_katoI_pos hθ).ne'
  have hcosφ : Real.cos φ ≠ 0 := (cos_katoI_pos hφ).ne'
  have hid (ψ : ℝ) (hψ : Real.cos ψ ≠ 0) :
      s / (s ^ 2 + (s * Real.tan ψ) ^ 2) = s⁻¹ * Real.cos ψ ^ 2 := by
    have htan : 1 + Real.tan ψ ^ 2 = (Real.cos ψ ^ 2)⁻¹ := by
      rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hψ),
        add_comm, Real.sin_sq_add_cos_sq, one_div]
    rw [mul_pow, ← mul_one_add, htan]; field_simp [hs.ne', hψ]
  rw [opBsKernel_def, katoTKernel_def, thetaFun_s_mul_tan hs.ne' hθ,
    thetaFun_s_mul_tan hs.ne' hφ, hid θ hcosθ, hid φ hcosφ]
  field_simp [hs.ne', hcosθ, hcosφ]
  rw [Real.sq_sqrt hs.le]; ring

/-- Unitary equivalence between $B_s$ on $L^2(\mathbb{R})$ and $s^{-1} T$ on $L^2(I)$:
$B_s = s^{-1} U_s^{-1} T U_s$. -/
theorem opBs_eq_unitaryConj_katoT {s : ℝ} (hs : 0 < s) :
    opBs s hs = ((s⁻¹ : ℝ) : ℂ) • ((unitaryUs s hs).symm.conjStarAlgEquiv katoT) := by
  ext1 u₂
  refine ext_inner_left ℂ fun u₁ ↦ ?_
  rw [smul_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_symm, inner_smul_right]
  have hiso : ⟪u₁, (unitaryUs s hs).symm (katoT (unitaryUs s hs u₂))⟫_ℂ =
      ⟪unitaryUs s hs u₁, katoT (unitaryUs s hs u₂)⟫_ℂ := by
    conv_lhs => rw [← (unitaryUs s hs).symm_apply_apply u₁]
    exact (unitaryUs s hs).symm.inner_map_map _ _
  rw [hiso, inner_opBs_right, inner_katoT_right]
  let f : ℝ → ℝ → ℂ := fun x y ↦ starRingEnd ℂ (u₁ x) * (opBsKernel s x y : ℂ) * u₂ y
  have hf_int : Integrable (Function.uncurry f) ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (MeasureTheory.integrable_conj_mul_kernel_mul (opBsKernelL2 s hs) u₂ u₁).congr
      ((coeFn_opBsKernelL2 s hs).mono fun p hp ↦ by dsimp only [Function.uncurry, f]; rw [hp])
  have hchg_y (x : ℝ) : (∫ y : ℝ, f x y) =
      ∫ φ in katoI, (s / Real.cos φ ^ 2) • f x (s * Real.tan φ) := by
    have h1 := integral_image_eq_integral_abs_deriv_smul measurableSet_katoI
      (fun φ hφ ↦ hasDerivWithinAt_s_mul_tan s hφ) (injOn_s_mul_tan hs.ne') (f x)
    rw [image_s_mul_tan_katoI hs.ne', Measure.restrict_univ] at h1
    exact h1.trans (setIntegral_congr_fun measurableSet_katoI fun φ _ ↦ by
      rw [abs_of_nonneg (by positivity)])
  have hchg_x : (∫ x : ℝ, ∫ φ in katoI, (s / Real.cos φ ^ 2) • f x (s * Real.tan φ)) =
      ∫ θ in katoI, (s / Real.cos θ ^ 2) •
        (∫ φ in katoI, (s / Real.cos φ ^ 2) • f (s * Real.tan θ) (s * Real.tan φ)) := by
    have h1 := integral_image_eq_integral_abs_deriv_smul measurableSet_katoI
      (fun θ hθ ↦ hasDerivWithinAt_s_mul_tan s hθ) (injOn_s_mul_tan hs.ne')
      (fun x ↦ ∫ φ in katoI, (s / Real.cos φ ^ 2) • f x (s * Real.tan φ))
    rw [image_s_mul_tan_katoI hs.ne', Measure.restrict_univ] at h1
    exact h1.trans (setIntegral_congr_fun measurableSet_katoI fun θ _ ↦ by
      rw [abs_of_nonneg (by positivity)])
  let g : ℝ → ℝ → ℂ := fun θ φ ↦
    (s / Real.cos θ ^ 2) • ((s / Real.cos φ ^ 2) • f (s * Real.tan θ) (s * Real.tan φ))
  have hpull (θ : ℝ) :
      (s / Real.cos θ ^ 2) •
        (∫ φ in katoI, (s / Real.cos φ ^ 2) • f (s * Real.tan θ) (s * Real.tan φ)) =
      ∫ φ in katoI, g θ φ := (integral_smul (s / Real.cos θ ^ 2) _).symm
  let h : ℝ × ℝ → ℂ := fun q ↦ ((s⁻¹ : ℝ) : ℂ) *
    (starRingEnd ℂ ((unitaryUs s hs u₁) q.1) * (katoTKernel q.1 q.2 : ℂ) * (unitaryUs s hs u₂) q.2)
  have hh_int : Integrable h (muI.prod muI) :=
    ((MeasureTheory.integrable_conj_mul_kernel_mul katoTKernelL2
      (unitaryUs s hs u₂) (unitaryUs s hs u₁)).congr
      (coeFn_katoTKernelL2.mono fun q hq ↦ by dsimp only; rw [hq])).const_mul _
  have h_ae : Function.uncurry g =ᵐ[muI.prod muI] h := by
    filter_upwards [
      Measure.quasiMeasurePreserving_fst.ae (muI_def ▸ ae_restrict_mem measurableSet_katoI),
      Measure.quasiMeasurePreserving_snd.ae (muI_def ▸ ae_restrict_mem measurableSet_katoI),
      Measure.quasiMeasurePreserving_fst.ae_eq_comp (coeFn_unitaryUs s hs u₁),
      Measure.quasiMeasurePreserving_snd.ae_eq_comp (coeFn_unitaryUs s hs u₂)]
      with q hq1 hq2 h1 h2
    have h1' : (unitaryUs s hs u₁) q.1 =
        ((Real.sqrt s * (Real.cos q.1)⁻¹ : ℝ) : ℂ) * u₁ (s * Real.tan q.1) := h1
    have h2' : (unitaryUs s hs u₂) q.2 =
        ((Real.sqrt s * (Real.cos q.2)⁻¹ : ℝ) : ℂ) * u₂ (s * Real.tan q.2) := h2
    dsimp only [Function.uncurry, g, h, f]
    rw [h1', h2', map_mul, Complex.conj_ofReal, Complex.real_smul, Complex.real_smul]
    have hker := congrArg Complex.ofReal (opBsKernel_s_mul_tan hs hq1 hq2)
    simp only [Complex.ofReal_mul, Complex.ofReal_inv] at hker
    calc ((s / Real.cos q.1 ^ 2 : ℝ) : ℂ) * (((s / Real.cos q.2 ^ 2 : ℝ) : ℂ) *
          (starRingEnd ℂ (u₁ (s * Real.tan q.1)) *
            (opBsKernel s (s * Real.tan q.1) (s * Real.tan q.2) : ℂ) * u₂ (s * Real.tan q.2)))
        = (((s / Real.cos q.1 ^ 2 : ℝ) : ℂ) * ((s / Real.cos q.2 ^ 2 : ℝ) : ℂ) *
            (opBsKernel s (s * Real.tan q.1) (s * Real.tan q.2) : ℂ)) *
            (starRingEnd ℂ (u₁ (s * Real.tan q.1)) * u₂ (s * Real.tan q.2)) := by ring
      _ = ((s : ℂ)⁻¹ * ((Real.sqrt s : ℂ) * ((Real.cos q.1 : ℝ) : ℂ)⁻¹) *
            ((Real.sqrt s : ℂ) * ((Real.cos q.2 : ℝ) : ℂ)⁻¹) * (katoTKernel q.1 q.2 : ℂ)) *
            (starRingEnd ℂ (u₁ (s * Real.tan q.1)) * u₂ (s * Real.tan q.2)) := by rw [hker]
      _ = ((s⁻¹ : ℝ) : ℂ) * ((((Real.sqrt s * (Real.cos q.1)⁻¹ : ℝ) : ℂ) *
            starRingEnd ℂ (u₁ (s * Real.tan q.1))) * (katoTKernel q.1 q.2 : ℂ) *
            (((Real.sqrt s * (Real.cos q.2)⁻¹ : ℝ) : ℂ) * u₂ (s * Real.tan q.2))) := by
          simp only [Complex.ofReal_mul, Complex.ofReal_inv]; ring
  have hF1 : ∫ p : ℝ × ℝ, starRingEnd ℂ (u₁ p.1) * (opBsKernel s p.1 p.2 : ℂ) * u₂ p.2
      ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) =
      ∫ x : ℝ, ∫ y : ℝ, f x y := integral_prod (Function.uncurry f) hf_int
  rw [hF1]
  simp_rw [hchg_y]; rw [hchg_x]; simp_rw [hpull, ← muI_def]
  change (∫ θ, ∫ φ, Function.uncurry g (θ, φ) ∂muI ∂muI) = _
  rw [← integral_prod (Function.uncurry g) (hh_int.congr h_ae.symm), integral_congr_ae h_ae]
  dsimp only [h]; rw [integral_const_mul]

/-- **Nonnegativity of $A_s = 2s I - B_s$** when $s > 0$ and
$s^{-2} \le 2 \|T_{\mathrm{even}}\|^{-1}$. -/
theorem isPositive_opAs {s : ℝ} (hs : 0 < s) (hle : s⁻¹ ^ 2 ≤ 2 * ‖katoTeven‖⁻¹) :
    0 ≤ opAs s hs := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨isSelfAdjoint_opAs s hs, fun u ↦ ?_⟩
  have hsym : ⟪(opAs s hs) u, u⟫_ℂ = ⟪u, (opAs s hs) u⟫_ℂ := by
    conv_lhs => rw [← ContinuousLinearMap.isSelfAdjoint_iff'.1 (isSelfAdjoint_opAs s hs),
      ContinuousLinearMap.adjoint_inner_left]
  rw [ContinuousLinearMap.reApplyInnerSelf, hsym, RCLike.re_to_complex]
  have hnorm_pos : 0 < ‖katoTeven‖ := norm_katoTeven_pos
  have hs_bound : s⁻¹ * ‖katoTeven‖ ≤ 2 * s := by
    have hmul := mul_le_mul_of_nonneg_right hle (mul_pos hs hnorm_pos).le
    rwa [show s⁻¹ ^ 2 * (s * ‖katoTeven‖) = s⁻¹ * ‖katoTeven‖ by field_simp [hs.ne'],
      show 2 * ‖katoTeven‖⁻¹ * (s * ‖katoTeven‖) = 2 * s by field_simp [hnorm_pos.ne']] at hmul
  let v : Lp ℂ 2 muI := unitaryUs s hs u
  let ve : Lp ℂ 2 muI := evenSubspace.starProjection v
  let vo : Lp ℂ 2 muI := v - ve
  have hve_mem : ve ∈ evenSubspace := Submodule.starProjection_apply_mem evenSubspace v
  have hvo_orth : vo ∈ evenSubspaceᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have hvo_mem : vo ∈ oddSubspace := orthogonal_evenSubspace_eq_oddSubspace ▸ hvo_orth
  have hv_eq : v = ve + vo := by dsimp only [vo]; abel
  have hve_vo : ⟪ve, vo⟫_ℂ = 0 := (Submodule.mem_orthogonal evenSubspace vo).1 hvo_orth ve hve_mem
  have hnorm_v : ‖v‖ ^ 2 = ‖ve‖ ^ 2 + ‖vo‖ ^ 2 := by
    conv_lhs => rw [hv_eq]
    rw [@norm_add_sq ℂ, hve_vo]; simp
  have hve_Tvo : ⟪ve, katoT vo⟫_ℂ = 0 := by
    have hTvo : katoT vo ∈ evenSubspaceᗮ := by
      rw [orthogonal_evenSubspace_eq_oddSubspace]
      exact katoT_mapsTo_oddSubspace vo hvo_mem
    exact (Submodule.mem_orthogonal evenSubspace (katoT vo)).1 hTvo ve hve_mem
  have hvo_Tve : ⟪vo, katoT ve⟫_ℂ = 0 :=
    inner_eq_zero_symm.2 ((Submodule.mem_orthogonal evenSubspace vo).1 hvo_orth (katoT ve)
      (katoT_mapsTo_evenSubspace ve hve_mem))
  have hTv_split : ⟪v, katoT v⟫_ℂ = ⟪ve, katoT ve⟫_ℂ + ⟪vo, katoT vo⟫_ℂ := by
    conv_lhs => rw [hv_eq]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hve_Tvo, hvo_Tve,
      add_zero, zero_add]
  have heven_re : (⟪ve, katoT ve⟫_ℂ).re ≤ ‖katoTeven‖ * ‖ve‖ ^ 2 := by
    let veSub : evenSubspace := ⟨ve, hve_mem⟩
    rw [show ⟪ve, katoT ve⟫_ℂ = ⟪veSub, katoTeven veSub⟫_ℂ by
      rw [Submodule.coe_inner, katoTeven_apply]]
    calc (⟪veSub, katoTeven veSub⟫_ℂ).re
        ≤ ‖⟪veSub, katoTeven veSub⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖veSub‖ * ‖katoTeven veSub‖ := norm_inner_le_norm _ _
      _ ≤ ‖veSub‖ * (‖katoTeven‖ * ‖veSub‖) :=
          mul_le_mul_of_nonneg_left (katoTeven.le_opNorm veSub) (norm_nonneg _)
      _ = ‖katoTeven‖ * ‖ve‖ ^ 2 := by change ‖ve‖ * (‖katoTeven‖ * ‖ve‖) = _; ring
  have hodd_re : (⟪vo, katoT vo⟫_ℂ).re ≤ 0 := by
    let voSub : oddSubspace := ⟨vo, hvo_mem⟩
    have hneg_pos : (-katoTodd).IsPositive := by
      simpa only [ContinuousLinearMap.le_def, zero_sub] using katoTodd_le_zero
    have hre := hneg_pos.re_inner_nonneg_right voSub
    rw [neg_apply, inner_neg_right, RCLike.re_to_complex, Complex.neg_re, neg_nonneg] at hre
    rwa [show ⟪vo, katoT vo⟫_ℂ = ⟪voSub, katoTodd voSub⟫_ℂ by
      rw [Submodule.coe_inner, katoTodd_apply]]
  have hB_eq : ⟪u, opBs s hs u⟫_ℂ = ((s⁻¹ : ℝ) : ℂ) * ⟪v, katoT v⟫_ℂ := by
    rw [opBs_eq_unitaryConj_katoT hs, smul_apply,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_symm,
      inner_smul_right]
    congr 1; change ⟪u, (unitaryUs s hs).symm (katoT v)⟫_ℂ = ⟪v, katoT v⟫_ℂ
    rw [show u = (unitaryUs s hs).symm v from ((unitaryUs s hs).symm_apply_apply u).symm]
    exact (unitaryUs s hs).symm.inner_map_map v (katoT v)
  have hA_re : (⟪u, opAs s hs u⟫_ℂ).re = 2 * s * ‖u‖ ^ 2 - s⁻¹ * (⟪v, katoT v⟫_ℂ).re := by
    rw [show opAs s hs u = ((2 * s : ℝ) : ℂ) • u - opBs s hs u by rw [opAs_def]; rfl,
      inner_sub_right, inner_smul_right, hB_eq, Complex.sub_re, inner_self_eq_norm_sq_to_K]
    simp only [Complex.re_ofReal_mul]; norm_cast
  rw [hA_re, ((unitaryUs s hs).norm_map u).symm, hnorm_v, hTv_split, Complex.add_re]
  have h_even_part : s⁻¹ * (⟪ve, katoT ve⟫_ℂ).re ≤ 2 * s * ‖ve‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left heven_re (inv_nonneg.2 hs.le)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hs_bound (sq_nonneg _))
  have h_odd_part : s⁻¹ * (⟪vo, katoT vo⟫_ℂ).re ≤ 2 * s * ‖vo‖ ^ 2 :=
    (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hs.le) hodd_re).trans (by positivity)
  linarith

end UnitaryUsAndPositivity

/-! ### 3. Fock-space factorization $C_s = V^* V$, Hilbert--Schmidt $V$, and trace $\pi / 2$ -/

section FockFactorization

/-- The Fock-parameter vector $\Phi_x = A_s^{1/2} h_x \in L^2(\mathbb{R})$. -/
def fockPhi (s : ℝ) (hs : 0 < s) (x : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  CFC.sqrt (opAs s hs) (katoHx x)

/-- Unfolding formula for `fockPhi`. -/
theorem fockPhi_def (s : ℝ) (hs : 0 < s) (x : ℝ) :
    fockPhi s hs x = CFC.sqrt (opAs s hs) (katoHx x) := by rw [fockPhi]

/-- Continuity of $x \mapsto \Phi_x$ from $\mathbb{R}$ to $L^2(\mathbb{R})$. -/
@[fun_prop]
theorem continuous_fockPhi (s : ℝ) (hs : 0 < s) : Continuous (fockPhi s hs) := by
  rw [show fockPhi s hs = fun x ↦ CFC.sqrt (opAs s hs) (katoHx x) from funext (fockPhi_def s hs)]
  exact (CFC.sqrt (opAs s hs)).continuous.comp continuous_katoHx

/-- Inner product identity $\langle \Phi_x, \Phi_y \rangle = \langle h_x, A_s h_y \rangle$ when
`0 ≤ opAs s hs`. -/
theorem inner_fockPhi {s : ℝ} (hs : 0 < s) (hpos : 0 ≤ opAs s hs) (x y : ℝ) :
    ⟪fockPhi s hs x, fockPhi s hs y⟫_ℂ = ⟪katoHx x, opAs s hs (katoHx y)⟫_ℂ := by
  have hsqrt_pos : (CFC.sqrt (opAs s hs)).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.1 (CFC.sqrt_nonneg (opAs s hs))
  rw [fockPhi_def, fockPhi_def, hsqrt_pos.inner_left_eq_inner_right]
  change ⟪katoHx x, (CFC.sqrt (opAs s hs) * CFC.sqrt (opAs s hs)) (katoHx y)⟫_ℂ = _
  rw [CFC.sqrt_mul_sqrt_self (opAs s hs) hpos]

/-- Reality of $\langle \Phi_x, \Phi_y \rangle$ when `0 ≤ opAs s hs`. -/
theorem inner_fockPhi_im_eq_zero {s : ℝ} (hs : 0 < s) (hpos : 0 ≤ opAs s hs) (x y : ℝ) :
    (⟪fockPhi s hs x, fockPhi s hs y⟫_ℂ).im = 0 := by
  rw [inner_fockPhi hs hpos x y, inner_katoHx_opAs_im_eq_zero hs x y]

/-- Quadratic distance representation $D_s(x, y) = \frac{1}{2} \|\Phi_x - \Phi_y\|^2$ when
`0 ≤ opAs s hs`. -/
theorem norm_sq_fockPhi_sub {s : ℝ} (hs : 0 < s) (hpos : 0 ≤ opAs s hs) (x y : ℝ) :
    (1 / 2 : ℝ) * ‖fockPhi s hs x - fockPhi s hs y‖ ^ 2 = katoDs s x y := by
  have hsqrt_pos : (CFC.sqrt (opAs s hs)).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.1 (CFC.sqrt_nonneg (opAs s hs))
  have hsq : ‖fockPhi s hs x - fockPhi s hs y‖ ^ 2 =
      (⟪katoHx x - katoHx y, opAs s hs (katoHx x - katoHx y)⟫_ℂ).re := by
    rw [fockPhi_def, fockPhi_def, ← map_sub, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      hsqrt_pos.inner_left_eq_inner_right, RCLike.re_to_complex]
    change (⟪katoHx x - katoHx y,
      (CFC.sqrt (opAs s hs) * CFC.sqrt (opAs s hs)) (katoHx x - katoHx y)⟫_ℂ).re = _
    rw [CFC.sqrt_mul_sqrt_self (opAs s hs) hpos]
  rw [hsq, katoDs_eq_half_re_inner_opAs hs x y]

/-- The Fock-space kernel vector
$\Psi_x = \sqrt{\frac{s}{2}} \frac{e^{-\|\Phi_x\|^2 / 2}}{\sqrt{s^2 + x^2}}
\mathrm{Exp}(\Phi_x) \in \mathcal{F}_s(L^2(\mathbb{R}))$. -/
def fockPsi (s : ℝ) (hs : 0 < s) (x : ℝ) :
    SymmetricFock.SymFock (Lp ℂ 2 (volume : Measure ℝ)) :=
  ((Real.sqrt (s / 2) * Real.exp (-(‖fockPhi s hs x‖ ^ 2) / 2) /
    Real.sqrt (s ^ 2 + x ^ 2) : ℝ) : ℂ) •
      SymmetricFock.expVec (fockPhi s hs x)

/-- Unfolding formula for `fockPsi`. -/
theorem fockPsi_def (s : ℝ) (hs : 0 < s) (x : ℝ) :
    fockPsi s hs x =
      ((Real.sqrt (s / 2) * Real.exp (-(‖fockPhi s hs x‖ ^ 2) / 2) /
        Real.sqrt (s ^ 2 + x ^ 2) : ℝ) : ℂ) •
          SymmetricFock.expVec (fockPhi s hs x) := by rw [fockPsi]

/-- Continuity of $x \mapsto \Psi_x$ as a map $\mathbb{R} \to \mathcal{F}_s(L^2(\mathbb{R}))$. -/
@[fun_prop]
theorem continuous_fockPsi (s : ℝ) (hs : 0 < s) : Continuous (fockPsi s hs) := by
  rw [show fockPsi s hs = fun x ↦
    ((Real.sqrt (s / 2) * Real.exp (-(‖fockPhi s hs x‖ ^ 2) / 2) /
      Real.sqrt (s ^ 2 + x ^ 2) : ℝ) : ℂ) • SymmetricFock.expVec (fockPhi s hs x) from
    funext (fockPsi_def s hs)]
  have hphi : Continuous (fockPhi s hs) := continuous_fockPhi s hs
  have hcoeff : Continuous fun x : ℝ ↦
      Real.sqrt (s / 2) * Real.exp (-(‖fockPhi s hs x‖ ^ 2) / 2) / Real.sqrt (s ^ 2 + x ^ 2) :=
    (continuous_const.mul (Real.continuous_exp.comp (((hphi.norm.pow 2).neg).div_const 2))).div
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2)))
      fun x ↦ (Real.sqrt_pos.2 (by positivity)).ne'
  exact (Complex.continuous_ofReal.comp hcoeff).smul (SymmetricFock.continuous_expVec.comp hphi)

/-- Squared norm identity $\|\Psi_x\|^2 = \frac{s}{2(s^2 + x^2)}$. -/
theorem norm_sq_fockPsi {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ‖fockPsi s hs x‖ ^ 2 = s / (2 * (s ^ 2 + x ^ 2)) := by
  rw [fockPsi_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    SymmetricFock.norm_expVec, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have hexp : Real.exp ((2 : ℕ) * (-(‖fockPhi s hs x‖ ^ 2) / 2)) *
      Real.exp ((2 : ℕ) * (‖fockPhi s hs x‖ ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, show (2 : ℕ) * (-(‖fockPhi s hs x‖ ^ 2) / 2) +
      (2 : ℕ) * (‖fockPhi s hs x‖ ^ 2 / 2) = 0 by push_cast; ring, Real.exp_zero]
  calc (s / 2) * Real.exp ((2 : ℕ) * (-(‖fockPhi s hs x‖ ^ 2) / 2)) / (s ^ 2 + x ^ 2) *
        Real.exp ((2 : ℕ) * (‖fockPhi s hs x‖ ^ 2 / 2))
      = (s / 2) / (s ^ 2 + x ^ 2) *
          (Real.exp ((2 : ℕ) * (-(‖fockPhi s hs x‖ ^ 2) / 2)) *
            Real.exp ((2 : ℕ) * (‖fockPhi s hs x‖ ^ 2 / 2))) := by ring
    _ = s / (2 * (s ^ 2 + x ^ 2)) := by
        rw [hexp, mul_one]; field_simp [show s ^ 2 + x ^ 2 ≠ 0 by positivity]

private theorem norm_sq_fockPsi_eq_inv_mul_sq {s : ℝ} (hs : 0 < s) :
    (fun x : ℝ ↦ ‖fockPsi s hs x‖ ^ 2) =
      fun x : ℝ ↦ (2 * s)⁻¹ * (1 + (s⁻¹ * x) ^ 2)⁻¹ := funext fun x ↦ by
  rw [norm_sq_fockPsi hs x]
  field_simp [hs.ne', show s ^ 2 + x ^ 2 ≠ 0 by positivity,
    show 1 + (s⁻¹ * x) ^ 2 ≠ 0 by positivity]

private theorem integrable_norm_sq_fockPsi {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : ℝ ↦ ‖fockPsi s hs x‖ ^ 2) volume :=
  norm_sq_fockPsi_eq_inv_mul_sq hs ▸
    (integrable_inv_one_add_mul_sq (inv_ne_zero hs.ne')).const_mul _

/-- Total $L^2$ mass $\int_{\mathbb{R}} \|\Psi_x\|^2\,dx = \frac{\pi}{2}$. -/
theorem integral_norm_sq_fockPsi {s : ℝ} (hs : 0 < s) :
    ∫ x : ℝ, ‖fockPsi s hs x‖ ^ 2 = Real.pi / 2 := by
  rw [norm_sq_fockPsi_eq_inv_mul_sq hs, integral_const_mul, integral_univ_inv_one_add_mul_sq s⁻¹,
    abs_inv, abs_of_pos hs, div_inv_eq_mul]
  field_simp [hs.ne']

/-- Gram-matrix identity $\langle \Psi_x, \Psi_y \rangle = C_s(x, y)$ when `0 ≤ opAs s hs`. -/
theorem inner_fockPsi_eq_csKernel {s : ℝ} (hs : 0 < s) (hpos : 0 ≤ opAs s hs) (x y : ℝ) :
    ⟪fockPsi s hs x, fockPsi s hs y⟫_ℂ = (csKernel s x y : ℂ) := by
  rw [fockPsi_def, fockPsi_def, inner_smul_left, inner_smul_right,
    SymmetricFock.inner_expVec, Complex.conj_ofReal,
    show ⟪fockPhi s hs x, fockPhi s hs y⟫_ℂ = ((⟪fockPhi s hs x, fockPhi s hs y⟫_ℂ).re : ℂ) from
      Complex.ext rfl (by simp [inner_fockPhi_im_eq_zero hs hpos x y]), ← Complex.ofReal_exp]
  norm_cast
  have hD : -katoDs s x y =
      -(‖fockPhi s hs x‖ ^ 2) / 2 + -(‖fockPhi s hs y‖ ^ 2) / 2 +
        (⟪fockPhi s hs x, fockPhi s hs y⟫_ℂ).re := by
    rw [← norm_sq_fockPhi_sub hs hpos x y, norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex]; ring
  rw [csKernel_def, hD, Real.exp_add, Real.exp_add]
  have hsq_s : Real.sqrt (s / 2) * Real.sqrt (s / 2) = s / 2 := Real.mul_self_sqrt (by positivity)
  calc Real.sqrt (s / 2) * Real.exp (-(‖fockPhi s hs x‖ ^ 2) / 2) / Real.sqrt (s ^ 2 + x ^ 2) *
        (Real.sqrt (s / 2) * Real.exp (-(‖fockPhi s hs y‖ ^ 2) / 2) / Real.sqrt (s ^ 2 + y ^ 2) *
          Real.exp (⟪fockPhi s hs x, fockPhi s hs y⟫_ℂ).re)
      = (Real.sqrt (s / 2) * Real.sqrt (s / 2)) /
          (Real.sqrt (s ^ 2 + x ^ 2) * Real.sqrt (s ^ 2 + y ^ 2)) *
          (Real.exp (-(‖fockPhi s hs x‖ ^ 2) / 2) * Real.exp (-(‖fockPhi s hs y‖ ^ 2) / 2) *
            Real.exp (⟪fockPhi s hs x, fockPhi s hs y⟫_ℂ).re) := by ring
    _ = (1 / 2 : ℝ) * (s / (Real.sqrt (s ^ 2 + x ^ 2) * Real.sqrt (s ^ 2 + y ^ 2))) *
          (Real.exp (-(‖fockPhi s hs x‖ ^ 2) / 2) * Real.exp (-(‖fockPhi s hs y‖ ^ 2) / 2) *
            Real.exp (⟪fockPhi s hs x, fockPhi s hs y⟫_ℂ).re) := by rw [hsq_s]; ring

private theorem memLp_norm_fockPsi {s : ℝ} (hs : 0 < s) :
    MemLp (fun x : ℝ ↦ ‖fockPsi s hs x‖) 2 volume :=
  (memLp_two_iff_integrable_sq_norm (continuous_fockPsi s hs).norm.aestronglyMeasurable).2
    (by simpa [Real.norm_of_nonneg (norm_nonneg _)] using integrable_norm_sq_fockPsi hs)

private theorem integrable_smul_fockPsi {s : ℝ} (hs : 0 < s)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun x : ℝ ↦ u x • fockPsi s hs x) volume :=
  (memLp_one_iff_integrable.1 ((Lp.memLp u).norm.mul (memLp_norm_fockPsi hs))).mono'
    ((Lp.aestronglyMeasurable u).smul (continuous_fockPsi s hs).aestronglyMeasurable)
    (.of_forall fun _ ↦ (norm_smul _ _).le)

private theorem norm_integral_smul_fockPsi_le {s : ℝ} (hs : 0 < s)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖∫ x : ℝ, u x • fockPsi s hs x‖ ≤ Real.sqrt (Real.pi / 2) * ‖u‖ := by
  let nU : Lp ℝ 2 volume := (Lp.memLp u).norm.toLp (fun x ↦ ‖u x‖)
  let nPsi : Lp ℝ 2 volume := (memLp_norm_fockPsi hs).toLp (fun x ↦ ‖fockPsi s hs x‖)
  have hnU_norm : ‖nU‖ = ‖u‖ := by
    dsimp only [nU]; rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]; exact Lp.aestronglyMeasurable u
  have hnPsi_sq : ‖nPsi‖ ^ 2 = Real.pi / 2 := by
    dsimp only [nPsi]
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ), L2.inner_def,
      integral_congr_ae (.of_forall fun x ↦ real_inner_self_eq_norm_sq _), RCLike.re_to_real]
    refine (integral_congr_ae ?_).trans (integral_norm_sq_fockPsi hs)
    filter_upwards [(memLp_norm_fockPsi hs).coeFn_toLp] with x hx
    rw [hx, Real.norm_of_nonneg (norm_nonneg _)]
  have hnPsi_norm : ‖nPsi‖ = Real.sqrt (Real.pi / 2) := by
    rw [← hnPsi_sq, Real.sqrt_sq (norm_nonneg _)]
  have hinner : ∫ x : ℝ, ‖u x‖ * ‖fockPsi s hs x‖ = ⟪nU, nPsi⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp u).norm.coeFn_toLp, (memLp_norm_fockPsi hs).coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  calc ‖∫ x : ℝ, u x • fockPsi s hs x‖
      ≤ ∫ x : ℝ, ‖u x • fockPsi s hs x‖ := norm_integral_le_integral_norm _
    _ = ⟪nU, nPsi⟫_ℝ := by simp_rw [norm_smul]; exact hinner
    _ ≤ ‖nU‖ * ‖nPsi‖ := (le_abs_self _).trans (abs_real_inner_le_norm nU nPsi)
    _ = Real.sqrt (Real.pi / 2) * ‖u‖ := by rw [hnU_norm, hnPsi_norm, mul_comm]

/-- The Fock-space factorization operator
$V : L^2(\mathbb{R}) \to_L \mathcal{F}_s(L^2(\mathbb{R}))$ sending $u$ to
$\int_{\mathbb{R}} u(x) \Psi_x\,dx$. -/
def fockFactorOp (s : ℝ) (hs : 0 < s) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ]
      SymmetricFock.SymFock (Lp ℂ 2 (volume : Measure ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ x : ℝ, u x • fockPsi s hs x
      map_add' := fun u₁ u₂ ↦ by
        have h_ae : (fun x : ℝ ↦ (u₁ + u₂) x • fockPsi s hs x) =ᵐ[volume]
            fun x : ℝ ↦ u₁ x • fockPsi s hs x + u₂ x • fockPsi s hs x := by
          filter_upwards [Lp.coeFn_add u₁ u₂] with x hx
          rw [hx, Pi.add_apply, add_smul]
        rw [integral_congr_ae h_ae,
          integral_add (integrable_smul_fockPsi hs u₁) (integrable_smul_fockPsi hs u₂)]
      map_smul' := fun c u ↦ by
        have h_ae : (fun x : ℝ ↦ (c • u) x • fockPsi s hs x) =ᵐ[volume]
            fun x : ℝ ↦ c • (u x • fockPsi s hs x) := by
          filter_upwards [Lp.coeFn_smul c u] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul, smul_smul]
        rw [integral_congr_ae h_ae, integral_smul]; rfl }
    (Real.sqrt (Real.pi / 2)) (norm_integral_smul_fockPsi_le hs)

/-- Definitional characterization of `fockFactorOp`. -/
theorem fockFactorOp_def (s : ℝ) (hs : 0 < s) :
    (fockFactorOp s hs : Lp ℂ 2 (volume : Measure ℝ) →
      SymmetricFock.SymFock (Lp ℂ 2 (volume : Measure ℝ))) =
      fun u ↦ ∫ x : ℝ, u x • fockPsi s hs x := by
  ext1 u; rw [fockFactorOp]; rfl

/-- Pointwise Bochner-integral formula for `fockFactorOp`. -/
@[simp]
theorem fockFactorOp_apply (s : ℝ) (hs : 0 < s) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    fockFactorOp s hs u = ∫ x : ℝ, u x • fockPsi s hs x :=
  congrFun (fockFactorOp_def s hs) u

/-- Operator-norm bound $\|V u\| \le \sqrt{\pi / 2}\, \|u\|$ for `fockFactorOp`. -/
theorem norm_fockFactorOp_apply_le {s : ℝ} (hs : 0 < s) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖fockFactorOp s hs u‖ ≤ Real.sqrt (Real.pi / 2) * ‖u‖ := by
  rw [fockFactorOp_apply]; exact norm_integral_smul_fockPsi_le hs u

/-- Factorization identity $V^* V = C_s$ when `0 ≤ opAs s hs`. -/
theorem fockFactorOp_adjoint_comp_self {s : ℝ} (hs : 0 < s) (hpos : 0 ≤ opAs s hs) :
    ContinuousLinearMap.adjoint (fockFactorOp s hs) ∘L fockFactorOp s hs = commutatorCs s := by
  ext1 v
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    fockFactorOp_apply, fockFactorOp_apply,
    ← integral_inner_left (integrable_smul_fockPsi hs u)]
  have h_row (x : ℝ) :
      ⟪u x • fockPsi s hs x, ∫ y : ℝ, v y • fockPsi s hs y⟫_ℂ =
        ∫ y : ℝ, starRingEnd ℂ (u x) * (csKernel s x y : ℂ) * v y := by
    rw [inner_smul_left, ← integral_inner (integrable_smul_fockPsi hs v), ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by
      dsimp only; rw [inner_smul_right, inner_fockPsi_eq_csKernel hs hpos x y]; ring)
  simp_rw [h_row]
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦
      starRingEnd ℂ (u p.1) * (csKernel s p.1 p.2 : ℂ) * v p.2)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (MeasureTheory.integrable_conj_mul_kernel_mul (csKernelL2 s hs) v u).congr
      ((coeFn_csKernelL2 s hs).mono fun p hp ↦ by dsimp only; rw [hp])
  rw [← integral_prod (fun p : ℝ × ℝ ↦
      starRingEnd ℂ (u p.1) * (csKernel s p.1 p.2 : ℂ) * v p.2) hint_prod,
    inner_commutatorCs_right hs u v]

private theorem coeFn_adjoint_fockFactorOp {s : ℝ} (hs : 0 < s)
    (w : SymmetricFock.SymFock (Lp ℂ 2 (volume : Measure ℝ))) :
    (ContinuousLinearMap.adjoint (fockFactorOp s hs) w : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ ⟪fockPsi s hs x, w⟫_ℂ := by
  have hmem : MemLp (fun x : ℝ ↦ ⟪fockPsi s hs x, w⟫_ℂ) 2 volume := by
    refine ((memLp_norm_fockPsi hs).const_mul ‖w‖).mono
      ((continuous_fockPsi s hs).inner continuous_const).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
    exact norm_inner_le_norm (fockPsi s hs x) w
  have heq : ContinuousLinearMap.adjoint (fockFactorOp s hs) w =
      hmem.toLp (fun x ↦ ⟪fockPsi s hs x, w⟫_ℂ) := by
    refine ext_inner_left ℂ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, fockFactorOp_apply,
      ← integral_inner_left (integrable_smul_fockPsi hs u), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx, inner_smul_left, RCLike.inner_apply, mul_comm]
  exact heq ▸ hmem.coeFn_toLp

private theorem enorm_sq_lp_eq_lintegral {f : Lp ℂ 2 (volume : Measure ℝ)} :
    ‖f‖ₑ ^ 2 = ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 := by
  rw [show ‖f‖ₑ = eLpNorm f 2 volume by
      rw [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)],
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
    inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]

private theorem hilbertSchmidtEnergy_adjoint_fockFactorOp {s : ℝ} (hs : 0 < s) :
    let ι := (exists_hilbertBasis ℂ
      (SymmetricFock.SymFock (Lp ℂ 2 (volume : Measure ℝ)))).choose
    let b : HilbertBasis ι ℂ (SymmetricFock.SymFock (Lp ℂ 2 (volume : Measure ℝ))) :=
      (exists_hilbertBasis ℂ
        (SymmetricFock.SymFock (Lp ℂ 2 (volume : Measure ℝ)))).choose_spec.choose
    (ContinuousLinearMap.adjoint (fockFactorOp s hs)).hilbertSchmidtEnergy b =
      ENNReal.ofReal (Real.pi / 2) := by
  intro ι b
  have hsep : TopologicalSpace.SeparableSpace
      (SymmetricFock.SymFock (Lp ℂ 2 (volume : Measure ℝ))) :=
    separableSpace_symFock_lp_two
  have hcount : Countable ι := countable_of_hilbertBasis b
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have hcol (j : ι) :
      ‖ContinuousLinearMap.adjoint (fockFactorOp s hs) (b j)‖ₑ ^ 2 =
        ∫⁻ x : ℝ, ‖⟪b j, fockPsi s hs x⟫_ℂ‖ₑ ^ 2 := by
    rw [enorm_sq_lp_eq_lintegral]; refine lintegral_congr_ae ?_
    filter_upwards [coeFn_adjoint_fockFactorOp hs (b j)] with x hx
    rw [hx, ← ofReal_norm, ← ofReal_norm, norm_inner_symm]
  have hmeas (j : ι) :
      AEMeasurable (fun x : ℝ ↦ ‖⟪b j, fockPsi s hs x⟫_ℂ‖ₑ ^ 2) volume := by
    rw [show (fun x : ℝ ↦ ‖⟪b j, fockPsi s hs x⟫_ℂ‖ₑ ^ 2) =
      fun x : ℝ ↦ ENNReal.ofReal (‖⟪b j, fockPsi s hs x⟫_ℂ‖ ^ 2) from funext fun x ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]]
    exact ((continuous_const.inner (continuous_fockPsi s hs)).norm.pow
      2).measurable.ennreal_ofReal.aemeasurable
  calc ∑' j : ι, ‖ContinuousLinearMap.adjoint (fockFactorOp s hs) (b j)‖ₑ ^ 2
      = ∫⁻ x : ℝ, ∑' j : ι, ‖⟪b j, fockPsi s hs x⟫_ℂ‖ₑ ^ 2 := by
        rw [tsum_congr hcol, ← lintegral_tsum hmeas]
    _ = ∫⁻ x : ℝ, ‖fockPsi s hs x‖ₑ ^ 2 :=
        lintegral_congr_ae (.of_forall fun x ↦ b.tsum_enorm_sq_inner (fockPsi s hs x))
    _ = ENNReal.ofReal (∫ x : ℝ, ‖fockPsi s hs x‖ ^ 2) := by
        rw [show (fun x : ℝ ↦ ‖fockPsi s hs x‖ₑ ^ 2) =
            fun x : ℝ ↦ ENNReal.ofReal (‖fockPsi s hs x‖ ^ 2) from funext fun x ↦ by
          rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)],
          ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_fockPsi hs)
            (.of_forall fun _ ↦ sq_nonneg _)]
    _ = ENNReal.ofReal (Real.pi / 2) := by rw [integral_norm_sq_fockPsi hs]

/-- The factorization operator `fockFactorOp s hs` is Hilbert--Schmidt for every `0 < s`. -/
theorem isHilbertSchmidt_fockFactorOp {s : ℝ} (hs : 0 < s) :
    (fockFactorOp s hs).IsHilbertSchmidt := by
  obtain ⟨_, b₀, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))
  let b := (exists_hilbertBasis ℂ
    (SymmetricFock.SymFock (Lp ℂ 2 (volume : Measure ℝ)))).choose_spec.choose
  rw [(fockFactorOp s hs).isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b₀,
    ← ContinuousLinearMap.hilbertSchmidtEnergy_adjoint (fockFactorOp s hs) b₀ b,
    hilbertSchmidtEnergy_adjoint_fockFactorOp hs]
  exact ENNReal.ofReal_ne_top

/-- Exact Hilbert--Schmidt norm $\|V\|_{\mathrm{HS}}^2 = \pi / 2$ for `fockFactorOp s hs`. -/
theorem sq_hilbertSchmidtNorm_fockFactorOp {s : ℝ} (hs : 0 < s) :
    (fockFactorOp s hs).hilbertSchmidtNorm ^ 2 = Real.pi / 2 := by
  obtain ⟨_, b₀, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))
  let b := (exists_hilbertBasis ℂ
    (SymmetricFock.SymFock (Lp ℂ 2 (volume : Measure ℝ)))).choose_spec.choose
  rw [(fockFactorOp s hs).sq_hilbertSchmidtNorm b₀,
    ← ContinuousLinearMap.hilbertSchmidtEnergy_adjoint (fockFactorOp s hs) b₀ b,
    hilbertSchmidtEnergy_adjoint_fockFactorOp hs, ENNReal.toReal_ofReal (by positivity)]

private theorem operatorTrace_adjoint_comp_self {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {W : E →L[ℂ] F} (hW : W.IsHilbertSchmidt) :
    (ContinuousLinearMap.adjoint W ∘L W).operatorTrace = ((W.hilbertSchmidtNorm ^ 2 : ℝ) : ℂ) := by
  let b₀ := (exists_hilbertBasis ℂ E).choose_spec.choose
  rw [ContinuousLinearMap.operatorTrace_def]
  have hterm (i : _) : ⟪b₀ i, (ContinuousLinearMap.adjoint W ∘L W) (b₀ i)⟫_ℂ =
      Complex.ofRealCLM (‖W (b₀ i)‖ ^ 2) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K, Complex.ofRealCLM_apply]
    push_cast; rfl
  rw [tsum_congr hterm, ← Complex.ofRealCLM.map_tsum (hW.summable_norm_sq_apply b₀),
    hW.tsum_norm_sq_apply b₀]
  rfl

/-- Positivity, trace-class membership, and trace $\pi / 2$ of $C_s$ for $0 < s$ with
$s^{-2} \le 2 \|T_{\mathrm{even}}\|^{-1}$. -/
theorem commutatorCs_pos_and_trace {s : ℝ} (hs : 0 < s)
    (hle : s⁻¹ ^ 2 ≤ 2 * ‖katoTeven‖⁻¹) :
    0 ≤ commutatorCs s ∧ IsTraceClass (commutatorCs s) ∧
      (commutatorCs s).operatorTrace = (Real.pi / 2 : ℂ) := by
  have hfac := fockFactorOp_adjoint_comp_self hs (isPositive_opAs hs hle)
  have hHS := isHilbertSchmidt_fockFactorOp hs
  refine ⟨?_, ?_, ?_⟩
  · rw [← hfac, ContinuousLinearMap.nonneg_iff_isPositive]
    exact ContinuousLinearMap.isPositive_adjoint_comp_self (fockFactorOp s hs)
  · rw [← hfac, isTraceClass_iff_nuclearENorm_lt_top]
    exact hHS.nuclearENorm_adjoint_comp_lt_top hHS
  · rw [← hfac, operatorTrace_adjoint_comp_self hHS, sq_hilbertSchmidtNorm_fockFactorOp hs]
    push_cast; rfl

end FockFactorization

/-! ### 4. Scaling and sign reduction: two-parameter commutator positivity and trace -/

section ScalingReduction

private theorem bochnerPlancherelEquivReal_dilate_schwartz (c : ℝ) (hc : c ≠ 0)
    (φ : SchwartzMap ℝ ℂ) :
    (Lp.bochnerPlancherelEquivReal ℂ) (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc (φ.toLp 2)) =
      Lp.dilateLinearIsometryEquiv ℝ ℂ c⁻¹ (inv_ne_zero hc)
        ((Lp.bochnerPlancherelEquivReal ℂ) (φ.toLp 2)) := by
  have hφ_mem : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 volume
  have hφ_eq : φ.toLp 2 = hφ_mem.toLp (φ : ℝ → ℂ) :=
    Lp.ext ((φ.coeFn_toLp 2 volume).trans hφ_mem.coeFn_toLp.symm)
  let g : ℝ → ℂ := fun x ↦ (|c| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) • φ (c • x)
  have hg_int : Integrable g volume :=
    ((φ.integrable.comp_mul_left' hc).smul (|c| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ)).congr
      (.of_forall fun x ↦ by simp [g, smul_eq_mul])
  have hg_mem : MemLp g 2 volume := hφ_mem.unitaryDilate hc
  have hdil_eq : Lp.dilateLinearIsometryEquiv ℝ ℂ c hc (φ.toLp 2) = hg_mem.toLp g := by
    refine Lp.ext ?_
    have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ c • x) volume volume :=
      Measure.quasiMeasurePreserving_smul volume hc
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv c hc (φ.toLp 2),
      hqmp.ae_eq_comp (φ.coeFn_toLp 2 volume), hg_mem.coeFn_toLp] with x h1 h2 h3
    dsimp only [Function.comp_def] at h2; rw [h1, h2, h3]
  have h_lhs := hdil_eq ▸ hg_int.coeFn_bochnerPlancherelEquiv_toLp hg_mem
  have h_rhs_base := hφ_eq ▸ φ.integrable.coeFn_bochnerPlancherelEquiv_toLp hφ_mem
  have hqmp_inv : QuasiMeasurePreserving (fun ξ : ℝ ↦ c⁻¹ • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hc)
  have h_rhs :
      (⇑(Lp.dilateLinearIsometryEquiv ℝ ℂ c⁻¹ (inv_ne_zero hc)
          ((Lp.bochnerPlancherelEquivReal ℂ) (φ.toLp 2))) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ (|c⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
          bochnerFourier (φ : ℝ → ℂ) (c⁻¹ * ξ) := by
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv c⁻¹ (inv_ne_zero hc)
        ((Lp.bochnerPlancherelEquivReal ℂ) (φ.toLp 2)),
      hqmp_inv.ae_eq_comp h_rhs_base] with ξ h1 h2
    dsimp only [Function.comp_def] at h2
    simp only [smul_eq_mul] at h1 h2 ⊢; rw [h1, h2]
  have hbf : ∀ ξ : ℝ, bochnerFourier g ξ =
      (|c⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
        bochnerFourier (φ : ℝ → ℂ) (c⁻¹ * ξ) := fun ξ ↦ by
    rw [bochnerFourier_def, bochnerFourier_def]
    have hpull : (∫ x : ℝ, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • g x) =
        (|c| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
          ∫ x : ℝ, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • φ (c * x) := by
      rw [← integral_smul]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only [g]; simp only [Complex.real_smul, smul_eq_mul]; ring)
    have hchg : (∫ x : ℝ, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • φ (c * x)) =
        |c⁻¹| • ∫ y : ℝ, Complex.exp (-(⟪y, c⁻¹ * ξ⟫_ℝ : ℂ) * Complex.I) • φ y := by
      have hsub := Measure.integral_comp_mul_left
        (fun y : ℝ ↦ Complex.exp (-(⟪y, c⁻¹ * ξ⟫_ℝ : ℂ) * Complex.I) • φ y) c
      have h_eq : (fun x : ℝ ↦ Complex.exp (-(⟪c * x, c⁻¹ * ξ⟫_ℝ : ℂ) * Complex.I) • φ (c * x)) =
          fun x : ℝ ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • φ (c * x) := funext fun x ↦ by
        congr 2
        rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial,
          show (c⁻¹ * ξ) * (c * x) = ξ * x by field_simp [hc]]
      rwa [h_eq] at hsub
    rw [hpull, hchg, smul_smul, smul_smul, smul_smul]
    congr 1
    have habs : 0 < |c| := abs_pos.mpr hc
    rw [Module.finrank_self ℝ, Nat.cast_one, abs_inv]
    have hpow1 : |c| ^ ((1 : ℝ) / 2) * |c|⁻¹ = (|c|⁻¹) ^ ((1 : ℝ) / 2) := by
      rw [Real.inv_rpow habs.le, ← Real.rpow_neg habs.le,
        show -((1 : ℝ) / 2) = (1 : ℝ) / 2 + (-1 : ℝ) by norm_num, Real.rpow_add habs,
        Real.rpow_neg_one]
    rw [mul_assoc, hpow1, mul_comm]
  refine Lp.ext ?_
  filter_upwards [h_lhs, h_rhs] with ξ h1 h2; rw [h1, h2, hbf ξ]

/-- Intertwining of unitary `L²` dilation with the Bochner--Plancherel equivalence on `ℝ`:
$\mathcal{F}_B (D_c u) = D_{c^{-1}} (\mathcal{F}_B u)$. -/
theorem bochnerPlancherelEquivReal_dilate (c : ℝ) (hc : c ≠ 0)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (Lp.bochnerPlancherelEquivReal ℂ) (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc u) =
      Lp.dilateLinearIsometryEquiv ℝ ℂ c⁻¹ (inv_ne_zero hc)
        ((Lp.bochnerPlancherelEquivReal ℂ) u) :=
  DenseRange.induction_on
    (p := fun w ↦ (Lp.bochnerPlancherelEquivReal ℂ) (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc w) =
      Lp.dilateLinearIsometryEquiv ℝ ℂ c⁻¹ (inv_ne_zero hc)
        ((Lp.bochnerPlancherelEquivReal ℂ) w))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) u
    (isClosed_eq
      ((Lp.bochnerPlancherelEquivReal ℂ).continuous.comp
        (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc).continuous)
      ((Lp.dilateLinearIsometryEquiv ℝ ℂ c⁻¹ (inv_ne_zero hc)).continuous.comp
        (Lp.bochnerPlancherelEquivReal ℂ).continuous))
    (bochnerPlancherelEquivReal_dilate_schwartz c hc)

private theorem dilate_conj_positionBorelOp (c : ℝ) (hc : c ≠ 0) (g : ℝ → ℝ)
    (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x : ℝ, |g x| ≤ C)
    (hgc_meas : Measurable (fun x ↦ g (c * x)) := hg_meas.comp (measurable_const.mul measurable_id))
    (hgc_bdd : ∃ C : ℝ, ∀ x : ℝ, |g (c * x)| ≤ C :=
      hg_bdd.elim fun C hC ↦ ⟨C, fun x ↦ hC (c * x)⟩) :
    (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc).conjStarAlgEquiv
        (positionBorelOp g hg_meas hg_bdd) =
      positionBorelOp (fun x ↦ g (c * x)) hgc_meas hgc_bdd := by
  ext1 u; refine Lp.ext ?_
  have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ c • x) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hc
  let D := Lp.dilateLinearIsometryEquiv ℝ ℂ c hc
  filter_upwards [
    Lp.coeFn_dilateLinearIsometryEquiv c hc (positionBorelOp g hg_meas hg_bdd (D.symm u)),
    hqmp.ae_eq_comp (positionBorelOp_apply_ae g hg_meas hg_bdd (D.symm u)),
    hqmp.ae_eq_comp (Lp.coeFn_dilateLinearIsometryEquiv c⁻¹ (inv_ne_zero hc) u),
    positionBorelOp_apply_ae (fun x ↦ g (c * x)) hgc_meas hgc_bdd u] with x hx1 hx2 hx3 hx4
  dsimp only [Function.comp_def] at hx2 hx3
  simp only [smul_eq_mul] at hx1 hx2 hx3
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  change (D (positionBorelOp g hg_meas hg_bdd (D.symm u))) x = _
  rw [hx1, hx2, hx4]
  have hsymm : D.symm = Lp.dilateLinearIsometryEquiv ℝ ℂ c⁻¹ (inv_ne_zero hc) :=
    Lp.dilateLinearIsometryEquiv_symm c hc
  rw [← hsymm] at hx3
  rw [hx3, show c⁻¹ * (c * x) = x by field_simp [hc], Complex.real_smul, Complex.real_smul]
  have habs : 0 < |c| := abs_pos.mpr hc
  rw [Module.finrank_self ℝ, Nat.cast_one, abs_inv, Real.inv_rpow habs.le]
  have h_ne : ((|c| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos habs _).ne'
  push_cast
  calc ((|c| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
        ((g (c * x) : ℂ) * (((|c| ^ ((1 : ℝ) / 2) : ℝ) : ℂ)⁻¹ * u x))
      = (((|c| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * ((|c| ^ ((1 : ℝ) / 2) : ℝ) : ℂ)⁻¹) *
          ((g (c * x) : ℂ) * u x) := by ring
    _ = (g (c * x) : ℂ) * u x := by rw [mul_inv_cancel₀ h_ne, one_mul]

private theorem dilate_conj_momentumBorelOp (c : ℝ) (hc : c ≠ 0) (f : ℝ → ℝ)
    (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C)
    (hfc_meas : Measurable (fun x ↦ f (c⁻¹ * x)) :=
      hf_meas.comp (measurable_const.mul measurable_id))
    (hfc_bdd : ∃ C : ℝ, ∀ x : ℝ, |f (c⁻¹ * x)| ≤ C :=
      hf_bdd.elim fun C hC ↦ ⟨C, fun x ↦ hC (c⁻¹ * x)⟩) :
    (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc).conjStarAlgEquiv
        (momentumBorelOp f hf_meas hf_bdd) =
      momentumBorelOp (fun x ↦ f (c⁻¹ * x)) hfc_meas hfc_bdd := by
  let D := Lp.dilateLinearIsometryEquiv ℝ ℂ c hc
  let FB := Lp.bochnerPlancherelEquivReal ℂ
  have h_fb_dil : ∀ w : Lp ℂ 2 volume, FB (D.symm w) = D (FB w) := fun w ↦ by
    simpa [D, FB, inv_inv] using bochnerPlancherelEquivReal_dilate c⁻¹ (inv_ne_zero hc) w
  have h_dil_fbsymm : ∀ z : Lp ℂ 2 volume, D (FB.symm z) = FB.symm (D.symm z) := fun z ↦
    FB.injective (by rw [FB.apply_symm_apply, bochnerPlancherelEquivReal_dilate c hc (FB.symm z),
      FB.apply_symm_apply, ← Lp.dilateLinearIsometryEquiv_symm c hc])
  ext1 u
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, momentumBorelOp_eq_unitaryConj,
    momentumBorelOp_eq_unitaryConj, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_symm,
    h_fb_dil, h_dil_fbsymm]
  congr 1
  simpa [D, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply] using
    DFunLike.congr_fun (dilate_conj_positionBorelOp c⁻¹ (inv_ne_zero hc) f hf_meas hf_bdd
      hfc_meas hfc_bdd) (FB u)

/-- Scaling unitary equivalence (`0 < α`, `0 < β`): conjugating
$i[\arctan(\alpha P), \arctan(\beta Q)]$ by dilation by $c = \sqrt{\alpha / \beta}$ yields
$C_s$ with $s = (\alpha \beta)^{-1/2}$. -/
theorem dilate_conj_commutatorArctanScaled {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    let c := Real.sqrt (α / β)
    let s := (Real.sqrt (α * β))⁻¹
    (Lp.dilateLinearIsometryEquiv ℝ ℂ c (Real.sqrt_pos.2 (div_pos hα hβ)).ne').conjStarAlgEquiv
        (commutatorArctanScaled α β) =
      commutatorCs s := by
  intro c s
  have hc : c ≠ 0 := (Real.sqrt_pos.2 (div_pos hα hβ)).ne'
  let D := Lp.dilateLinearIsometryEquiv ℝ ℂ c hc
  have h_alpha : ∀ ξ : ℝ, arctanScaled α (c⁻¹ * ξ) = thetaFun s ξ := fun ξ ↦ by
    rw [arctanScaled_def, thetaFun_def]; congr 1
    have hfac : α * c⁻¹ = s⁻¹ := by
      dsimp only [c, s]
      rw [inv_inv, Real.sqrt_div hα.le, inv_div, ← mul_div_assoc,
        show α * Real.sqrt β = Real.sqrt (α ^ 2) * Real.sqrt β by rw [Real.sqrt_sq hα.le],
        ← Real.sqrt_mul (sq_nonneg α), show α ^ 2 * β = α * (α * β) by ring, Real.sqrt_mul hα.le]
      field_simp [(Real.sqrt_pos.2 hα).ne']
    rw [← mul_assoc, hfac, div_eq_inv_mul]
  have h_beta : ∀ x : ℝ, arctanScaled β (c * x) = thetaFun s x := fun x ↦ by
    rw [arctanScaled_def, thetaFun_def]; congr 1
    have hfac : β * c = s⁻¹ := by
      dsimp only [c, s]
      rw [inv_inv, Real.sqrt_div hα.le, ← mul_div_assoc,
        show β * Real.sqrt α = Real.sqrt (β ^ 2) * Real.sqrt α by rw [Real.sqrt_sq hβ.le],
        ← Real.sqrt_mul (sq_nonneg β), show β ^ 2 * α = β * (α * β) by ring, Real.sqrt_mul hβ.le]
      field_simp [(Real.sqrt_pos.2 hβ).ne']
    rw [← mul_assoc, hfac, div_eq_inv_mul]
  have hF : D.conjStarAlgEquiv
        (momentumBorelOp (arctanScaled α) (measurable_arctanScaled α)
          ⟨Real.pi / 2, abs_arctanScaled_le α⟩) =
      momentumBorelOp (thetaFun s) (measurable_thetaFun s) ⟨Real.pi / 2, abs_thetaFun_le s⟩ := by
    rw [dilate_conj_momentumBorelOp c hc]
    exact momentumBorelOp_congr_ae (Filter.Eventually.of_forall h_alpha)
  have hG : D.conjStarAlgEquiv
        (positionBorelOp (arctanScaled β) (measurable_arctanScaled β)
          ⟨Real.pi / 2, abs_arctanScaled_le β⟩) =
      positionBorelOp (thetaFun s) (measurable_thetaFun s) ⟨Real.pi / 2, abs_thetaFun_le s⟩ := by
    rw [dilate_conj_positionBorelOp c hc]
    exact positionBorelOp_congr_ae (Filter.Eventually.of_forall h_beta)
  rw [commutatorArctanScaled_def, katoCommutator_def, commutatorCs_eq_thetaFun s,
    katoCommutator_def, map_smul, map_sub, map_mul, map_mul, hF, hG]

private theorem commutatorArctanScaled_pos_and_trace_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hle : α * β ≤ 2 * ‖katoTeven‖⁻¹) :
    0 ≤ commutatorArctanScaled α β ∧ IsTraceClass (commutatorArctanScaled α β) ∧
      (commutatorArctanScaled α β).operatorTrace = (Real.pi / 2 : ℂ) := by
  let c := Real.sqrt (α / β)
  have hc : c ≠ 0 := (Real.sqrt_pos.2 (div_pos hα hβ)).ne'
  let s := (Real.sqrt (α * β))⁻¹
  have hs : 0 < s := inv_pos.2 (Real.sqrt_pos.2 (mul_pos hα hβ))
  have hs_le : s⁻¹ ^ 2 ≤ 2 * ‖katoTeven‖⁻¹ := by
    dsimp only [s]; rw [inv_inv, Real.sq_sqrt (mul_pos hα hβ).le]; exact hle
  let D := Lp.dilateLinearIsometryEquiv ℝ ℂ c hc
  let D_clm : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (D : Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume)
  let W : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ]
      SymmetricFock.SymFock (Lp ℂ 2 (volume : Measure ℝ)) :=
    fockFactorOp s hs ∘L D_clm
  have hW_fac : ContinuousLinearMap.adjoint W ∘L W = commutatorArctanScaled α β := by
    have h1 : commutatorArctanScaled α β = D.symm.conjStarAlgEquiv (commutatorCs s) := by
      rw [← dilate_conj_commutatorArctanScaled hα hβ, ← LinearIsometryEquiv.symm_conjStarAlgEquiv,
        StarAlgEquiv.symm_apply_apply]
    rw [h1, ← fockFactorOp_adjoint_comp_self hs (isPositive_opAs hs hs_le),
      LinearIsometryEquiv.conjStarAlgEquiv_apply, LinearIsometryEquiv.symm_symm]
    dsimp only [W, D_clm]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc, LinearIsometryEquiv.adjoint_eq_symm]
  have hW_hs : W.IsHilbertSchmidt := (isHilbertSchmidt_fockFactorOp hs).comp_right _
  have hW_norm_sq : W.hilbertSchmidtNorm ^ 2 = Real.pi / 2 := by
    have hadj_norm : ∀ x : Lp ℂ 2 (volume : Measure ℝ),
        ‖ContinuousLinearMap.adjoint D_clm x‖ = ‖x‖ := fun x ↦ by
      dsimp only [D_clm]; rw [LinearIsometryEquiv.adjoint_eq_symm]; exact D.symm.norm_map x
    rw [ContinuousLinearMap.hilbertSchmidtNorm_comp_coisometry (fockFactorOp s hs) D_clm hadj_norm,
      sq_hilbertSchmidtNorm_fockFactorOp hs]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hW_fac, ContinuousLinearMap.nonneg_iff_isPositive]
    exact ContinuousLinearMap.isPositive_adjoint_comp_self W
  · rw [← hW_fac, isTraceClass_iff_nuclearENorm_lt_top]
    exact hW_hs.nuclearENorm_adjoint_comp_lt_top hW_hs
  · rw [← hW_fac, operatorTrace_adjoint_comp_self hW_hs, hW_norm_sq]; push_cast; rfl

/-- If $\alpha, \beta \in \mathbb{R}$ satisfy
$0 < \alpha \beta \le 2 \|T_{\mathrm{even}}\|^{-1}$, then
$i[\arctan(\alpha P), \arctan(\beta Q)] \ge 0$, is trace class, and has operator trace $\pi / 2$. -/
theorem commutatorArctanScaled_pos_and_trace {α β : ℝ} (hpos : 0 < α * β)
    (hle : α * β ≤ 2 * ‖katoTeven‖⁻¹) :
    0 ≤ commutatorArctanScaled α β ∧ IsTraceClass (commutatorArctanScaled α β) ∧
      (commutatorArctanScaled α β).operatorTrace = (Real.pi / 2 : ℂ) := by
  rcases mul_pos_iff.1 hpos with ⟨hα, hβ⟩ | ⟨hα, hβ⟩
  · exact commutatorArctanScaled_pos_and_trace_pos hα hβ hle
  · rw [← commutatorArctanScaled_neg_neg α β]
    exact commutatorArctanScaled_pos_and_trace_pos (neg_pos.2 hα) (neg_pos.2 hβ)
      (by simpa [neg_mul_neg] using hle)

end ScalingReduction

end Papers.arxiv_2608_07805

end
