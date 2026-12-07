module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vajahat Karim Khan, "A Time-Varying
   Coefficient-Based Fixed-Time Neurodynamic Approach for Generalized Monotone Inclusion
   Problems and Its Applications", arXiv:2610.05142v1, https://arxiv.org/abs/2610.05142v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Cohypomonotone
public import PaperLib.Optimization.MonotoneOperator.Perturbation

/-!
# Generalized Monotone Operators, Resolvents, and Forward-Backward Contractions

Formalization under standard Lean axioms of the convex-analytic and generalized monotone-operator
preliminaries on real inner product and Hilbert spaces for the generalized monotone inclusion
problem $0 \in \mathcal{P}(w^*) + \mathcal{Q}(w^*)$: extended-real domains and subdifferentials,
$\Pi_{\mathcal{P}}$-monotone and maximal $\Pi_{\mathcal{P}}$-monotone operators, generalized
resolvent single-valuedness, cocoercivity, and full-domain maximality, forward-backward fixed-point
contractions and residual estimates, unique inclusion solvability across all parameter regimes, and
negative-modulus witnesses.

## Main declarations

- `erealDom`, `mem_subdifferential_hilbert_iff`, `subdifferential_indicator_eq_normalCone`,
  `existsUnique_norm_sub_minimal_nearestPointProj`, `IsPiMonotone`, `IsSinglePiMonotone`,
  `IsMaximalPiMonotone`, `isMaximalPiMonotone_iff_isMaximalMonotone_shift`
- `resolventOp`, `effectiveDomain_setResolvent_eq_univ_iff_isMaximalPiMonotone`,
  `generalized_resolvent_properties`, `IsMaximalPiMonotone.hasSingleValuedResolvent`
- `IsInclusionSolution`, `fbOp`, `IsStandingAssumption`,
  `exists_mu_isStandingAssumption_of_conditions`, `isStandingAssumption_of_zero_piP_and_pos_piQ`,
  `fbContractionConst`, `fbStrictContractionConst`, `exists_contraction_fbOp`,
  `existsUnique_inclusionSolution`, `uniqueInclusionSolution`,
  `exists_nontrivial_standingAssumption_weaklyMonotone`

## Source correspondence

Anchored to `main.tex`:
- `\label{inc1}`, `\label{ICFxTsec2}`: `IsInclusionSolution`, `erealDom`,
  `mem_subdifferential_hilbert_iff`, `subdifferential_indicator_eq_normalCone`,
  `existsUnique_norm_sub_minimal_nearestPointProj`, `IsPiMonotone`, `IsSinglePiMonotone`,
  `IsMaximalPiMonotone`, `isMaximalPiMonotone_zero_subdifferential`,
  `lipschitzWith_of_isCocoercive`, `resolventOp`, `resolventOp_subdifferential_eq_proximalOp`.
- `\label{GENMON}`, `\label{lem fixed point}`: `generalized_resolvent_properties`,
  `effectiveDomain_setResolvent_eq_univ_iff_isMaximalPiMonotone`,
  `IsMaximalPiMonotone.hasSingleValuedResolvent`, `isInclusionSolution_iff_mem_setResolvent`,
  `IsMaximalPiMonotone.isInclusionSolution_iff_mem_fixedPoints_fbOp`.
- `\label{ICAsmmain}`, `\label{tr1}` (`\label{patr1}`–`\label{pftr1}`), `\label{rem2}`:
  `IsStandingAssumption`, `exists_mu_isStandingAssumption_of_conditions`, `fbOp`,
  `fbContractionConst`, `fbStrictContractionConst`, `exists_contraction_fbOp`,
  `existsUnique_inclusionSolution`, `uniqueInclusionSolution`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2610_05142

/-! ### Convex Analysis Preliminaries on Real Hilbert Spaces -/

section ERealDomain
variable {H : Type*}
/-- The effective domain $\mathrm{dom}(\Upsilon) = \{w \in H \mid \Upsilon(w) < +\infty\}$. -/
def erealDom (Υ : H → EReal) : Set H := {w : H | Υ w < ⊤}
/-- Definitional unfolding of `erealDom`. -/
theorem erealDom_def (Υ : H → EReal) : erealDom Υ = {w : H | Υ w < ⊤} := rfl
/-- Membership characterization for `erealDom`. -/
@[simp, grind =] theorem mem_erealDom_iff {Υ : H → EReal} {w : H} :
    w ∈ erealDom Υ ↔ Υ w < ⊤ := Iff.rfl
end ERealDomain

section ConvexPreliminaries
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Hilbert-space characterization of the convex subdifferential $\partial \Gamma(w)$. -/
theorem mem_subdifferential_hilbert_iff {Γ : H → EReal} {w u : H} :
    u ∈ TauCeti.subdifferential (innerₗ H) Γ w ↔
      Γ w ≠ ⊥ ∧ Γ w ≠ ⊤ ∧ ∀ v : H, Γ w + (⟪u, v - w⟫_ℝ : EReal) ≤ Γ v := by
  rw [TauCeti.mem_subdifferential_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun v ↦ by rw [innerₗ_apply_apply, real_inner_comm]
/-- Pointwise equality $\partial i_C(w) = \mathcal{N}_C(w)$ between indicator subdifferential and
convex normal cone. -/
theorem subdifferential_indicator_eq_normalCone (C : Set H) (w : H) :
    TauCeti.subdifferential (innerₗ H) (MonotoneOperator.indicatorEReal C) w =
      VariationalAnalysis.convexNormalCone C w :=
  congrFun (MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone C) w
/-- For nonempty, closed, convex $C \subseteq H$ in a real Hilbert space,
`Metric.nearestPointProj C w` uniquely minimizes $\|v - w\|$ over $v \in C$. -/
theorem existsUnique_norm_sub_minimal_nearestPointProj [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (w : H) :
    Metric.nearestPointProj C w ∈ C ∧
      (∀ v ∈ C, ‖Metric.nearestPointProj C w - w‖ ≤ ‖v - w‖) ∧
      ∀ z ∈ C, (∀ v ∈ C, ‖z - w‖ ≤ ‖v - w‖) → z = Metric.nearestPointProj C w := by
  set p : H := Metric.nearestPointProj C w
  rcases VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
    hC_ne hC_closed hC_conv w with ⟨hp_mem, hp_ineq⟩
  have hpyth : ∀ v ∈ C, ‖v - p‖ ^ 2 + ‖p - w‖ ^ 2 ≤ ‖v - w‖ ^ 2 := fun v hv ↦ by
    have h1 := norm_sub_sq_real (v - p) (w - p)
    rw [show (v - p) - (w - p) = v - w by abel, real_inner_comm (w - p) (v - p)] at h1
    rw [h1, norm_sub_rev p w]; linarith [hp_ineq v hv]
  have hmin : ∀ v ∈ C, ‖p - w‖ ≤ ‖v - w‖ := fun v hv ↦ by
    nlinarith [hpyth v hv, sq_nonneg ‖v - p‖, norm_nonneg (p - w), norm_nonneg (v - w)]
  refine ⟨hp_mem, hmin, fun z hz hle ↦ ?_⟩
  have hzw_sq := pow_le_pow_left₀ (norm_nonneg (z - w)) (hle p hp_mem) 2
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [hpyth z hz, norm_nonneg (z - p)]))
end ConvexPreliminaries

/-! ### Generalized Monotone and Maximal Generalized Monotone Operators -/

section GeneralizedMonotonicity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Set-valued $\Pi_{\mathcal{P}}$-monotonicity:
$\langle w - y, u - v \rangle \ge \Pi_{\mathcal{P}} \|w - y\|^2$ across $\mathrm{gra}(\mathcal{P})$.
-/
def IsPiMonotone (piP : ℝ) (P : H → Set H) : Prop :=
  ∀ ⦃w y u v : H⦄, u ∈ P w → v ∈ P y → piP * ‖w - y‖ ^ 2 ≤ ⟪w - y, u - v⟫_ℝ
/-- Definitional unfolding of `IsPiMonotone`. -/
theorem isPiMonotone_def (piP : ℝ) (P : H → Set H) : IsPiMonotone piP P ↔
    ∀ ⦃w y u v : H⦄, u ∈ P w → v ∈ P y → piP * ‖w - y‖ ^ 2 ≤ ⟪w - y, u - v⟫_ℝ := Iff.rfl
/-- Unfolding characterization of `IsPiMonotone`. -/
@[simp, grind =] theorem isPiMonotone_iff {piP : ℝ} {P : H → Set H} : IsPiMonotone piP P ↔
    ∀ ⦃w y u v : H⦄, u ∈ P w → v ∈ P y → piP * ‖w - y‖ ^ 2 ≤ ⟪w - y, u - v⟫_ℝ := Iff.rfl
/-- `IsPiMonotone` agrees with `MonotoneOperator.IsSetStronglyMonotone` for any real modulus. -/
theorem isPiMonotone_iff_isSetStronglyMonotone {piP : ℝ} {P : H → Set H} :
    IsPiMonotone piP P ↔ MonotoneOperator.IsSetStronglyMonotone piP P := Iff.rfl
/-- Monotonicity of `IsPiMonotone` in the modulus. -/
theorem IsPiMonotone.mono {pi₁ pi₂ : ℝ} {P : H → Set H}
    (hP : IsPiMonotone pi₂ P) (hle : pi₁ ≤ pi₂) : IsPiMonotone pi₁ P :=
  fun _ _ _ _ hu hv ↦ (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans (hP hu hv)
/-- At modulus $0$, `IsPiMonotone 0 P` coincides with classical set-valued monotonicity. -/
theorem isPiMonotone_zero_iff {P : H → Set H} :
    IsPiMonotone 0 P ↔ MonotoneOperator.IsSetMonotone P := by
  simp [isPiMonotone_iff, MonotoneOperator.isSetMonotone_iff]
/-- Every $\Pi_{\mathcal{P}}$-monotone operator with $\Pi_{\mathcal{P}} \ge 0$ is monotone. -/
theorem IsPiMonotone.isSetMonotone_of_nonneg {piP : ℝ} {P : H → Set H}
    (hP : IsPiMonotone piP P) (hpi : 0 ≤ piP) : MonotoneOperator.IsSetMonotone P :=
  isPiMonotone_zero_iff.mp (hP.mono hpi)
/-- Every $\Pi_{\mathcal{P}}$-monotone operator with $\Pi_{\mathcal{P}} > 0$ is strictly monotone.
-/
theorem IsPiMonotone.isSetStrictlyMonotone_of_pos {piP : ℝ} {P : H → Set H}
    (hP : IsPiMonotone piP P) (hpi : 0 < piP) : MonotoneOperator.IsSetStrictlyMonotone P :=
  (isPiMonotone_iff_isSetStronglyMonotone.mp hP).isSetStrictlyMonotone hpi
/-- $\Pi_{\mathcal{P}}$-monotonicity equals $(-\Pi_{\mathcal{P}})$-hypomonotonicity. -/
theorem isPiMonotone_iff_isSetHypomonotone_neg {piP : ℝ} {P : H → Set H} :
    IsPiMonotone piP P ↔ MonotoneOperator.IsSetHypomonotone (-piP) P := by
  simp [isPiMonotone_iff, MonotoneOperator.isSetHypomonotone_iff]
/-- Shift characterization: $\mathcal{P}$ is $\Pi_{\mathcal{P}}$-monotone iff
$\mathcal{P} - \Pi_{\mathcal{P}} I$ is classically monotone. -/
theorem isPiMonotone_iff_sub_smul_id {piP : ℝ} {P : H → Set H} :
    IsPiMonotone piP P ↔ MonotoneOperator.IsSetMonotone
      (MonotoneOperator.opAdd P (MonotoneOperator.ofFun fun x ↦ -(piP • x))) :=
  MonotoneOperator.isSetStronglyMonotone_iff_sub_smul_id

/-- Single-valued $\Pi_{\mathcal{Q}}$-monotonicity:
$\langle w - y, \mathcal{Q}(w) - \mathcal{Q}(y) \rangle \ge \Pi_{\mathcal{Q}} \|w - y\|^2$. -/
def IsSinglePiMonotone (piQ : ℝ) (Q : H → H) : Prop :=
  ∀ w y : H, piQ * ‖w - y‖ ^ 2 ≤ ⟪w - y, Q w - Q y⟫_ℝ
/-- Definitional unfolding of `IsSinglePiMonotone`. -/
theorem isSinglePiMonotone_def (piQ : ℝ) (Q : H → H) :
    IsSinglePiMonotone piQ Q ↔ ∀ w y : H, piQ * ‖w - y‖ ^ 2 ≤ ⟪w - y, Q w - Q y⟫_ℝ := Iff.rfl
/-- Unfolding characterization of `IsSinglePiMonotone`. -/
@[simp, grind =] theorem isSinglePiMonotone_iff {piQ : ℝ} {Q : H → H} :
    IsSinglePiMonotone piQ Q ↔ ∀ w y : H, piQ * ‖w - y‖ ^ 2 ≤ ⟪w - y, Q w - Q y⟫_ℝ := Iff.rfl
/-- `IsSinglePiMonotone piQ Q` is equivalent to `IsPiMonotone piQ (MonotoneOperator.ofFun Q)`. -/
theorem isSinglePiMonotone_iff_ofFun {piQ : ℝ} {Q : H → H} :
    IsSinglePiMonotone piQ Q ↔ IsPiMonotone piQ (MonotoneOperator.ofFun Q) := by
  simp only [isSinglePiMonotone_iff, isPiMonotone_iff, MonotoneOperator.mem_ofFun_iff]
  exact ⟨fun h w y _ _ hu hv ↦ by subst hu; subst hv; exact h w y, fun h w y ↦ h rfl rfl⟩
/-- `IsSinglePiMonotone piQ Q` coincides with `IsStronglyMonotoneOperator piQ Q`. -/
theorem isSinglePiMonotone_iff_isStronglyMonotoneOperator {piQ : ℝ} {Q : H → H} :
    IsSinglePiMonotone piQ Q ↔ IsStronglyMonotoneOperator piQ Q :=
  isSinglePiMonotone_iff_ofFun.trans MonotoneOperator.isSetStronglyMonotone_ofFun_iff
/-- Monotonicity of `IsSinglePiMonotone` in the modulus. -/
theorem IsSinglePiMonotone.mono {pi₁ pi₂ : ℝ} {Q : H → H}
    (hQ : IsSinglePiMonotone pi₂ Q) (hle : pi₁ ≤ pi₂) : IsSinglePiMonotone pi₁ Q :=
  fun w y ↦ (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans (hQ w y)
/-- Every $\xi$-Lipschitz map $\mathcal{Q} : H \to H$ is $(-\xi)$-monotone. -/
theorem isSinglePiMonotone_neg_of_norm_sub_le {ξ : ℝ} {Q : H → H}
    (hQ : ∀ w₁ w₂ : H, ‖Q w₁ - Q w₂‖ ≤ ξ * ‖w₁ - w₂‖) : IsSinglePiMonotone (-ξ) Q := by
  rw [isSinglePiMonotone_iff_ofFun, isPiMonotone_iff_isSetHypomonotone_neg, neg_neg]
  exact MonotoneOperator.isSetHypomonotone_of_norm_sub_le hQ

/-- A $\Pi_{\mathcal{P}}$-monotone operator $\mathcal{P}$ is *maximal $\Pi_{\mathcal{P}}$-monotone*
if no proper $\Pi_{\mathcal{P}}$-monotone extension of $\mathcal{P}$ exists. -/
def IsMaximalPiMonotone (piP : ℝ) (P : H → Set H) : Prop :=
  IsPiMonotone piP P ∧
    ∀ P' : H → Set H, IsPiMonotone piP P' → (∀ x u : H, u ∈ P x → u ∈ P' x) → P' = P
/-- Definitional unfolding of `IsMaximalPiMonotone`. -/
theorem isMaximalPiMonotone_def (piP : ℝ) (P : H → Set H) :
    IsMaximalPiMonotone piP P ↔ IsPiMonotone piP P ∧
      ∀ P' : H → Set H, IsPiMonotone piP P' → (∀ x u : H, u ∈ P x → u ∈ P' x) → P' = P := Iff.rfl
/-- Unfolding characterization of `IsMaximalPiMonotone`. -/
@[grind =] theorem isMaximalPiMonotone_iff {piP : ℝ} {P : H → Set H} :
    IsMaximalPiMonotone piP P ↔ IsPiMonotone piP P ∧
      ∀ P' : H → Set H, IsPiMonotone piP P' → (∀ x u : H, u ∈ P x → u ∈ P' x) → P' = P := Iff.rfl
/-- Every maximal $\Pi_{\mathcal{P}}$-monotone operator is $\Pi_{\mathcal{P}}$-monotone. -/
theorem IsMaximalPiMonotone.isPiMonotone {piP : ℝ} {P : H → Set H}
    (hP : IsMaximalPiMonotone piP P) : IsPiMonotone piP P := hP.1

/-- Pointwise graph-maximality characterization of `IsMaximalPiMonotone`. -/
theorem isMaximalPiMonotone_iff_forall_mem {piP : ℝ} {P : H → Set H} :
    IsMaximalPiMonotone piP P ↔ IsPiMonotone piP P ∧
      ∀ x u : H, (∀ ⦃y v : H⦄, v ∈ P y → piP * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ) → u ∈ P x := by
  refine ⟨fun ⟨hP, hmax⟩ ↦ ⟨hP, fun x u hxu ↦ ?_⟩, fun ⟨hP, hmem⟩ ↦ ⟨hP, fun P' hP' hsub ↦ ?_⟩⟩
  · let P' : H → Set H := fun z ↦ P z ∪ {w : H | z = x ∧ w = u}
    have hP'_mono : IsPiMonotone piP P' := by
      rintro z₁ z₂ w₁ w₂ (hw₁ | ⟨rfl, rfl⟩) (hw₂ | ⟨rfl, rfl⟩)
      · exact hP hw₁ hw₂
      · have h := hxu hw₁
        rwa [norm_sub_rev z₂ z₁, show ⟪z₂ - z₁, w₂ - w₁⟫_ℝ = ⟪z₁ - z₂, w₁ - w₂⟫_ℝ by
          rw [show z₂ - z₁ = -(z₁ - z₂) by abel, show w₂ - w₁ = -(w₁ - w₂) by abel,
            inner_neg_left, inner_neg_right, neg_neg]] at h
      · exact hxu hw₂
      · simp
    have heq : P' = P := hmax P' hP'_mono fun z w hw ↦ Or.inl hw
    have hmem' : u ∈ P' x := Or.inr ⟨rfl, rfl⟩; rwa [heq] at hmem'
  · funext x; ext u; exact ⟨fun hu ↦ hmem x u fun y v hv ↦ hP' hu (hsub y v hv), hsub x u⟩
/-- Pointwise membership rule for a maximal $\Pi_{\mathcal{P}}$-monotone operator. -/
theorem IsMaximalPiMonotone.mem_of_piMonotone {piP : ℝ} {P : H → Set H}
    (hP : IsMaximalPiMonotone piP P) {x u : H}
    (h : ∀ ⦃y v : H⦄, v ∈ P y → piP * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ) : u ∈ P x :=
  (isMaximalPiMonotone_iff_forall_mem.mp hP).2 x u h
/-- Every maximal $\Pi_{\mathcal{P}}$-monotone operator has a nonempty graph. -/
theorem IsMaximalPiMonotone.graph_nonempty {piP : ℝ} {P : H → Set H}
    (hP : IsMaximalPiMonotone piP P) : (MonotoneOperator.graph P).Nonempty := by
  by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
  have h0 : (0 : H) ∈ P 0 := hP.mem_of_piMonotone fun y v hv ↦
    False.elim (show (y, v) ∈ (∅ : Set (H × H)) from hne ▸ hv)
  exact False.elim (show ((0 : H), (0 : H)) ∈ (∅ : Set (H × H)) from hne ▸ h0)
/-- Shift equivalence: $\mathcal{P}$ is maximal $\Pi_{\mathcal{P}}$-monotone iff
$\mathcal{P} - \Pi_{\mathcal{P}} I$ is classically maximally monotone. -/
theorem isMaximalPiMonotone_iff_isMaximalMonotone_shift {piP : ℝ} {P : H → Set H} :
    IsMaximalPiMonotone piP P ↔ MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.opAdd P (MonotoneOperator.ofFun fun x ↦ -(piP • x))) := by
  rw [isMaximalPiMonotone_iff_forall_mem, MonotoneOperator.isMaximalMonotone_iff,
    ← isPiMonotone_iff_sub_smul_id]
  refine and_congr_right fun _ ↦ ?_
  have hinner : ∀ x y a b : H,
      ⟪x - y, (a + -(piP • x)) - (b + -(piP • y))⟫_ℝ = ⟪x - y, a - b⟫_ℝ - piP * ‖x - y‖ ^ 2 := by
    intro x y a b
    rw [show (a + -(piP • x)) - (b + -(piP • y)) = (a - b) - piP • (x - y) by rw [smul_sub]; abel,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  constructor
  · intro hmem x u h
    refine ⟨u + piP • x, hmem x (u + piP • x) fun y v hv ↦ ?_, -(piP • x), rfl, by abel⟩
    have hineq := h (y := y) (v := v + -(piP • y)) ⟨v, hv, -(piP • y), rfl, rfl⟩
    have hrew := hinner x y (u + piP • x) v
    rw [show (u + piP • x) + -(piP • x) = u by abel] at hrew; rwa [hrew, sub_nonneg] at hineq
  · intro hmem x u h
    obtain ⟨w, hw, _, rfl, heq⟩ := hmem x (u + -(piP • x)) (by
      rintro y _ ⟨v, hv, _, rfl, rfl⟩; rw [hinner, sub_nonneg]; exact h hv)
    exact (add_right_cancel heq) ▸ hw
/-- At modulus $0$, `IsMaximalPiMonotone 0 P` coincides with `MonotoneOperator.IsMaximalMonotone P`.
-/
theorem isMaximalPiMonotone_zero_iff {P : H → Set H} :
    IsMaximalPiMonotone 0 P ↔ MonotoneOperator.IsMaximalMonotone P := by
  rw [isMaximalPiMonotone_iff_isMaximalMonotone_shift]
  have heq : MonotoneOperator.opAdd P (MonotoneOperator.ofFun fun x : H ↦ -((0 : ℝ) • x)) = P := by
    funext x; ext u; simp
  rw [heq]
/-- On a real Hilbert space, for $\Pi_{\mathcal{P}} \ge 0$, $\mathcal{P}$ is maximal
$\Pi_{\mathcal{P}}$-monotone iff it is $\Pi_{\mathcal{P}}$-monotone and maximally monotone. -/
theorem isMaximalPiMonotone_iff_of_nonneg [CompleteSpace H] {piP : ℝ} (hpi : 0 ≤ piP)
    {P : H → Set H} :
    IsMaximalPiMonotone piP P ↔ IsPiMonotone piP P ∧ MonotoneOperator.IsMaximalMonotone P := by
  rw [isMaximalPiMonotone_iff_isMaximalMonotone_shift]
  constructor
  · intro hshift
    let S : H →L[ℝ] H := piP • ContinuousLinearMap.id ℝ H
    have hS : ∀ x : H, 0 ≤ ⟪x, S x⟫_ℝ := fun x ↦ by
      change 0 ≤ ⟪x, piP • x⟫_ℝ; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      exact mul_nonneg hpi (sq_nonneg _)
    have hadd := hshift.add_continuousLinearMap hS
    have heq : MonotoneOperator.opAdd
        (MonotoneOperator.opAdd P (MonotoneOperator.ofFun fun x ↦ -(piP • x)))
        (MonotoneOperator.ofFun S) = P := by
      rw [MonotoneOperator.opAdd_assoc, MonotoneOperator.opAdd_ofFun]; funext x; ext u; simp [S]
    rw [heq] at hadd; exact ⟨isPiMonotone_iff_sub_smul_id.mpr hshift.isSetMonotone, hadd⟩
  · rintro ⟨hP_mono, hP_max⟩; exact hP_max.sub_smul_id_of_isSetStronglyMonotone hpi hP_mono
/-- Every continuous $\Pi_{\mathcal{P}}$-monotone map $B : H \to H$ lifts to a maximal
$\Pi_{\mathcal{P}}$-monotone operator `MonotoneOperator.ofFun B`. -/
theorem isMaximalPiMonotone_ofFun_of_continuous {piP : ℝ} {B : H → H}
    (hB_mono : IsSinglePiMonotone piP B) (hB_cont : Continuous B) :
    IsMaximalPiMonotone piP (MonotoneOperator.ofFun B) := by
  rw [isMaximalPiMonotone_iff_isMaximalMonotone_shift, MonotoneOperator.opAdd_ofFun]
  refine MonotoneOperator.isMaximalMonotone_ofFun_of_continuous ?_
    (hB_cont.add (continuous_const.smul continuous_id).neg)
  rw [← MonotoneOperator.isSetMonotone_ofFun_iff, ← MonotoneOperator.opAdd_ofFun,
    ← isPiMonotone_iff_sub_smul_id, ← isSinglePiMonotone_iff_ofFun]
  exact hB_mono
/-- For any $c \in \mathbb{R}$, $w \mapsto \{c w\}$ is maximal $c$-monotone. -/
theorem isMaximalPiMonotone_smul_id (c : ℝ) :
    IsMaximalPiMonotone c (MonotoneOperator.ofFun fun w : H ↦ c • w) :=
  isMaximalPiMonotone_ofFun_of_continuous
    (fun w y ↦ by rw [← smul_sub, real_inner_smul_right, real_inner_self_eq_norm_sq])
    (continuous_const.smul continuous_id)
/-- The subdifferential $\partial \Upsilon$ of a proper, epigraph-convex, lower semicontinuous
potential $\Upsilon : H \to \overline{\mathbb{R}}$ on a real Hilbert space is maximal $0$-monotone.
-/
theorem isMaximalPiMonotone_zero_subdifferential [CompleteSpace H] {Υ : H → EReal}
    (hΥ : VariationalAnalysis.IsProperPotential Υ)
    (hconv : Convex ℝ {q : H × ℝ | Υ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Υ) :
    IsMaximalPiMonotone 0 (TauCeti.subdifferential (innerₗ H) Υ) :=
  isMaximalPiMonotone_zero_iff.mpr
    (MonotoneOperator.isMaximalMonotone_subdifferential hΥ hconv hlsc)
/-- The convex normal cone $\mathcal{N}_C$ of a nonempty, closed, convex set $C \subseteq H$ in a
real Hilbert space is maximal $0$-monotone. -/
theorem isMaximalPiMonotone_zero_convexNormalCone [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    IsMaximalPiMonotone 0 (VariationalAnalysis.convexNormalCone C) :=
  isMaximalPiMonotone_zero_iff.mpr
    (MonotoneOperator.isMaximalMonotone_convexNormalCone hC_ne hC_closed hC_conv)
private lemma norm_sub_le_inv_mul_of_isCocoercive {ζ : ℝ} {Q : H → H}
    (hQ : IsCocoercive ζ Q) (hζ : 0 < ζ) (w₁ w₂ : H) :
    ‖Q w₁ - Q w₂‖ ≤ ζ⁻¹ * ‖w₁ - w₂‖ := by simpa only [one_div] using hQ.norm_sub_le hζ w₁ w₂
/-- Every $\zeta$-cocoercive operator $\mathcal{Q} : H \to H$ ($\zeta > 0$) is
$\zeta^{-1}$-Lipschitz continuous. -/
theorem lipschitzWith_of_isCocoercive {ζ : ℝ} {Q : H → H}
    (hQ : IsCocoercive ζ Q) (hζ : 0 < ζ) : LipschitzWith ⟨ζ⁻¹, inv_nonneg.mpr hζ.le⟩ Q := by
  have heq : (⟨ζ⁻¹, inv_nonneg.mpr hζ.le⟩ : ℝ≥0) = Real.toNNReal ζ⁻¹ :=
    Subtype.ext (Real.coe_toNNReal _ (inv_nonneg.mpr hζ.le)).symm
  rw [heq]; exact hQ.lipschitzWith hζ
end GeneralizedMonotonicity

/-! ### Resolvent Calculus for Generalized Monotone Operators -/

section ResolventOpDef
variable {H : Type*} [AddCommMonoid H] [Module ℝ H]
/-- Single-valued resolvent $\mathscr{R}_{\mu \mathcal{P}} = (I + \mu \mathcal{P})^{-1}$. -/
noncomputable def resolventOp (P : H → Set H) (μ : ℝ) : H → H := MonotoneOperator.resolvent P μ
/-- Definitional unfolding of `resolventOp`. -/
theorem resolventOp_def (P : H → Set H) (μ : ℝ) :
    resolventOp P μ = MonotoneOperator.resolvent P μ := rfl
/-- Pointwise evaluation formula for `resolventOp`. -/
@[simp, grind =] theorem resolventOp_apply (P : H → Set H) (μ : ℝ) (w : H) :
    resolventOp P μ w = MonotoneOperator.resolvent P μ w := rfl
end ResolventOpDef

section GeneralizedResolvent
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- For proper, epigraph-convex, lower semicontinuous $\Upsilon$ and $\mu > 0$,
$\mathscr{R}_{\mu \partial \Upsilon} = \mathrm{prox}_{\mu \Upsilon}$. -/
theorem resolventOp_subdifferential_eq_proximalOp [CompleteSpace H] {Υ : H → EReal}
    (hΥ : VariationalAnalysis.IsProperPotential Υ)
    (hconv : Convex ℝ {q : H × ℝ | Υ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Υ)
    {μ : ℝ} (hμ : 0 < μ) (w : H) :
    resolventOp (TauCeti.subdifferential (innerₗ H) Υ) μ w =
      VariationalAnalysis.proximalOp Υ ⟨μ, hμ.le⟩ w :=
  MonotoneOperator.resolvent_subdifferential_eq_proximalOp_of_pos hΥ hconv hlsc hμ w
/-- For nonempty, closed, convex $C \subseteq H$ and $\mu > 0$,
$\mathscr{R}_{\mu \mathcal{N}_C} = \mathrm{nearestPointProj}\ C$. -/
theorem resolventOp_convexNormalCone_eq_nearestPointProj [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {μ : ℝ} (hμ : 0 < μ) (w : H) :
    resolventOp (VariationalAnalysis.convexNormalCone C) μ w = Metric.nearestPointProj C w :=
  MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj hC_ne hC_closed hC_conv hμ w
/-- If $\mathcal{P}$ is $\Pi_{\mathcal{P}}$-monotone, $\mu > 0$, and
$1 + \mu \Pi_{\mathcal{P}} > 0$, $(I + \mu \mathcal{P})^{-1}$ is at most single-valued. -/
theorem isAtMostSingleValued_setResolvent_of_isPiMonotone {piP μ : ℝ} {P : H → Set H}
    (hP : IsPiMonotone piP P) (hμ : 0 < μ) (h1μ : 0 < 1 + μ * piP) :
    MonotoneOperator.IsAtMostSingleValued (MonotoneOperator.setResolvent P μ) :=
  MonotoneOperator.isAtMostSingleValued_setResolvent_of_isSetHypomonotone
    (isPiMonotone_iff_isSetHypomonotone_neg.mp hP) hμ.le (by linarith)
/-- Domain-wide $(1 + \mu \Pi_{\mathcal{P}})$-cocoercivity of $(I + \mu \mathcal{P})^{-1}$ for
$\Pi_{\mathcal{P}}$-monotone $\mathcal{P}$ and $\mu \ge 0$. -/
theorem inner_setResolvent_ge_of_isPiMonotone {piP μ : ℝ} {P : H → Set H}
    (hP : IsPiMonotone piP P) (hμ : 0 ≤ μ) {u v x y : H}
    (hx : x ∈ MonotoneOperator.setResolvent P μ u)
    (hy : y ∈ MonotoneOperator.setResolvent P μ v) :
    (1 + μ * piP) * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ := by
  have h1 : u ∈ MonotoneOperator.opAdd (MonotoneOperator.ofFun id)
      (MonotoneOperator.opSmul μ P) x := by
    rwa [MonotoneOperator.setResolvent_def, MonotoneOperator.mem_opInv_iff] at hx
  have h2 : v ∈ MonotoneOperator.opAdd (MonotoneOperator.ofFun id)
      (MonotoneOperator.opSmul μ P) y := by
    rwa [MonotoneOperator.setResolvent_def, MonotoneOperator.mem_opInv_iff] at hy
  have hstrong := MonotoneOperator.isSetStronglyMonotone_id_add_opSmul_of_isSetHypomonotone
    (isPiMonotone_iff_isSetHypomonotone_neg.mp hP) hμ h1 h2
  rwa [mul_neg, sub_neg_eq_add] at hstrong
/-- Every global selection $J(u) \in (I + \mu \mathcal{P})^{-1}(u)$ for
$\Pi_{\mathcal{P}}$-monotone $\mathcal{P}$ ($\mu \ge 0$) is
$(1 + \mu \Pi_{\mathcal{P}})$-cocoercive. -/
theorem isCocoercive_of_mem_setResolvent_isPiMonotone {piP μ : ℝ} {P : H → Set H}
    (hP : IsPiMonotone piP P) (hμ : 0 ≤ μ) {J : H → H}
    (hJ : ∀ u : H, J u ∈ MonotoneOperator.setResolvent P μ u) :
    IsCocoercive (1 + μ * piP) J := by
  have h := MonotoneOperator.isCocoercive_of_mem_setResolvent_isSetHypomonotone
    (isPiMonotone_iff_isSetHypomonotone_neg.mp hP) hμ hJ
  rwa [mul_neg, sub_neg_eq_add] at h
private lemma mem_setResolvent_iff_shift {E : Type*} [AddCommGroup E] [Module ℝ E]
    {piP μ : ℝ} {P : E → Set E} (hμ : μ ≠ 0) (hc : 1 + μ * piP ≠ 0) {u x : E} :
    x ∈ MonotoneOperator.setResolvent P μ u ↔ (1 + μ * piP)⁻¹ • u - x ∈
      MonotoneOperator.opSmul (μ / (1 + μ * piP))
        (MonotoneOperator.opAdd P (MonotoneOperator.ofFun fun z ↦ -(piP • z))) x := by
  set c : ℝ := 1 + μ * piP; set γ : ℝ := μ / c
  have hγ : γ ≠ 0 := div_ne_zero hμ hc
  rw [MonotoneOperator.mem_setResolvent_iff_mem hμ, MonotoneOperator.mem_opSmul_iff]
  have hvec : γ⁻¹ • (c⁻¹ • u - x) + piP • x = μ⁻¹ • (u - x) := by
    have hγc : γ⁻¹ * c⁻¹ = μ⁻¹ := by dsimp only [γ]; field_simp [hμ, hc]
    have hγ1 : -(γ⁻¹) + piP = -(μ⁻¹) := by dsimp only [γ, c]; field_simp [hμ, hc]; ring
    calc γ⁻¹ • (c⁻¹ • u - x) + piP • x
        = (γ⁻¹ * c⁻¹) • u + (-(γ⁻¹) + piP) • x := by
          rw [smul_sub, smul_smul, add_smul, neg_smul]; abel
      _ = μ⁻¹ • u + (-(μ⁻¹)) • x := by rw [hγc, hγ1]
      _ = μ⁻¹ • (u - x) := by rw [smul_sub, neg_smul]; abel
  refine ⟨fun hmem ↦ ⟨γ⁻¹ • (c⁻¹ • u - x), ⟨μ⁻¹ • (u - x), hmem, -(piP • x), rfl, ?_⟩,
    smul_inv_smul₀ hγ _⟩, ?_⟩
  · rw [← hvec]; abel
  · rintro ⟨w, ⟨v, hv, _, rfl, rfl⟩, hw⟩
    have hv_eq : v = γ⁻¹ • (c⁻¹ • u - x) + piP • x := by
      have h1 : γ⁻¹ • ((1 + μ * piP)⁻¹ • u - x) = v + -(piP • x) := by
        rw [← hw, inv_smul_smul₀ hγ]
      calc v = (v + -(piP • x)) + piP • x := by abel
        _ = γ⁻¹ • (c⁻¹ • u - x) + piP • x := by rw [← h1]
    rwa [← hvec, ← hv_eq]
/-- **Minty-type resolvent domain characterization**: on a real Hilbert space, for
$\Pi_{\mathcal{P}}$-monotone $\mathcal{P}$, $\mu > 0$, and $1 + \mu \Pi_{\mathcal{P}} > 0$,
$\mathrm{dom}(\mathscr{R}_{\mu \mathcal{P}}) = H$ iff $\mathcal{P}$ is maximal
$\Pi_{\mathcal{P}}$-monotone. -/
theorem effectiveDomain_setResolvent_eq_univ_iff_isMaximalPiMonotone [CompleteSpace H]
    {piP μ : ℝ} {P : H → Set H} (hP : IsPiMonotone piP P) (hμ : 0 < μ) (h1μ : 0 < 1 + μ * piP) :
    MonotoneOperator.effectiveDomain (MonotoneOperator.setResolvent P μ) = Set.univ ↔
      IsMaximalPiMonotone piP P := by
  set c : ℝ := 1 + μ * piP; set γ : ℝ := μ / c
  have hγ : 0 < γ := div_pos hμ h1μ
  let A : H → Set H := MonotoneOperator.opAdd P (MonotoneOperator.ofFun fun z ↦ -(piP • z))
  have hA_mono : MonotoneOperator.IsSetMonotone A := isPiMonotone_iff_sub_smul_id.mp hP
  rw [isMaximalPiMonotone_iff_isMaximalMonotone_shift]
  constructor
  · intro hdom
    have hγA_max : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.opSmul γ A) := by
      refine (MonotoneOperator.isSetMonotone_opSmul hγ.le hA_mono
        ).isMaximalMonotone_of_surjective_id_add fun y ↦ ?_
      have hmem_dom : c • y ∈
          MonotoneOperator.effectiveDomain (MonotoneOperator.setResolvent P μ) := by
        rw [hdom]; trivial
      obtain ⟨x, hx⟩ := hmem_dom
      rw [mem_setResolvent_iff_shift hμ.ne' h1μ.ne', inv_smul_smul₀ h1μ.ne'] at hx
      exact ⟨x, hx⟩
    have hback := hγA_max.opSmul (inv_pos.mpr hγ)
    rwa [MonotoneOperator.opSmul_smul, inv_mul_cancel₀ hγ.ne', MonotoneOperator.opSmul_one] at hback
  · intro hA_max; ext u
    simp only [MonotoneOperator.mem_effectiveDomain_iff, Set.mem_univ, iff_true]
    obtain ⟨x, hx⟩ := (hA_max.opSmul hγ).surjective_id_add (c⁻¹ • u)
    exact ⟨x, (mem_setResolvent_iff_shift hμ.ne' h1μ.ne').mpr hx⟩
/-- Combined three-part generalized resolvent theorem: single-valuedness on domain,
$(1 + \mu \Pi_{\mathcal{P}})$-cocoercivity, and full-domain maximality equivalence. -/
theorem generalized_resolvent_properties [CompleteSpace H] {piP μ : ℝ} {P : H → Set H}
    (hP : IsPiMonotone piP P) (hμ : 0 < μ) (h1μ : 0 < 1 + μ * piP) :
    MonotoneOperator.IsAtMostSingleValued (MonotoneOperator.setResolvent P μ) ∧
      (∀ ⦃u v x y : H⦄, x ∈ MonotoneOperator.setResolvent P μ u →
        y ∈ MonotoneOperator.setResolvent P μ v → (1 + μ * piP) * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ) ∧
      (MonotoneOperator.effectiveDomain (MonotoneOperator.setResolvent P μ) = Set.univ ↔
        IsMaximalPiMonotone piP P) :=
  ⟨isAtMostSingleValued_setResolvent_of_isPiMonotone hP hμ h1μ,
    fun _ _ _ _ hx hy ↦ inner_setResolvent_ge_of_isPiMonotone hP hμ.le hx hy,
    effectiveDomain_setResolvent_eq_univ_iff_isMaximalPiMonotone hP hμ h1μ⟩
/-- Every maximal $\Pi_{\mathcal{P}}$-monotone operator $\mathcal{P}$ on a real Hilbert space with
$\mu > 0$ and $1 + \mu \Pi_{\mathcal{P}} > 0$ has everywhere-defined single-valued resolvent. -/
theorem IsMaximalPiMonotone.hasSingleValuedResolvent [CompleteSpace H] {piP μ : ℝ} {P : H → Set H}
    (hP : IsMaximalPiMonotone piP P) (hμ : 0 < μ) (h1μ : 0 < 1 + μ * piP) :
    MonotoneOperator.HasSingleValuedResolvent P μ (resolventOp P μ) := by
  intro u
  have hdom := (effectiveDomain_setResolvent_eq_univ_iff_isMaximalPiMonotone
    hP.isPiMonotone hμ h1μ).mpr hP
  obtain ⟨x₀, hx₀⟩ : (MonotoneOperator.setResolvent P μ u).Nonempty := by
    change u ∈ MonotoneOperator.effectiveDomain (MonotoneOperator.setResolvent P μ)
    rw [hdom]; trivial
  have hmem_res : resolventOp P μ u ∈ MonotoneOperator.setResolvent P μ u :=
    MonotoneOperator.mem_setResolvent_iff.mpr
      (MonotoneOperator.resolvent_spec_of_exists ⟨x₀, MonotoneOperator.mem_setResolvent_iff.mp hx₀⟩)
  have hsingle := isAtMostSingleValued_setResolvent_of_isPiMonotone hP.isPiMonotone hμ h1μ
  ext x; exact ⟨fun hx ↦ hsingle u hx hmem_res, fun hx ↦ (Set.mem_singleton_iff.mp hx) ▸ hmem_res⟩
/-- Inclusion characterization $\mathscr{R}_{\mu \mathcal{P}}(u) = x \iff
\mu^{-1}(u - x) \in \mathcal{P}(x)$ under `IsMaximalPiMonotone`. -/
theorem IsMaximalPiMonotone.resolventOp_eq_iff_mem [CompleteSpace H] {piP μ : ℝ} {P : H → Set H}
    (hP : IsMaximalPiMonotone piP P) (hμ : 0 < μ) (h1μ : 0 < 1 + μ * piP) {u x : H} :
    resolventOp P μ u = x ↔ μ⁻¹ • (u - x) ∈ P x :=
  (hP.hasSingleValuedResolvent hμ h1μ).eq_iff_mem hμ.ne'
/-- Resolvent inclusion $\mu^{-1}(u - \mathscr{R}_{\mu \mathcal{P}}(u)) \in
\mathcal{P}(\mathscr{R}_{\mu \mathcal{P}}(u))$ under `IsMaximalPiMonotone`. -/
theorem IsMaximalPiMonotone.sub_resolventOp_mem [CompleteSpace H] {piP μ : ℝ} {P : H → Set H}
    (hP : IsMaximalPiMonotone piP P) (hμ : 0 < μ) (h1μ : 0 < 1 + μ * piP) (u : H) :
    μ⁻¹ • (u - resolventOp P μ u) ∈ P (resolventOp P μ u) :=
  (hP.resolventOp_eq_iff_mem hμ h1μ).mp rfl
/-- `resolventOp P μ` is $(1 + \mu \Pi_{\mathcal{P}})$-cocoercive under `IsMaximalPiMonotone`. -/
theorem IsMaximalPiMonotone.isCocoercive_resolventOp [CompleteSpace H] {piP μ : ℝ} {P : H → Set H}
    (hP : IsMaximalPiMonotone piP P) (hμ : 0 < μ) (h1μ : 0 < 1 + μ * piP) :
    IsCocoercive (1 + μ * piP) (resolventOp P μ) :=
  isCocoercive_of_mem_setResolvent_isPiMonotone hP.isPiMonotone hμ.le
    (hP.hasSingleValuedResolvent hμ h1μ).mem_setResolvent
/-- `resolventOp P μ` is $(1 + \mu \Pi_{\mathcal{P}})^{-1}$-Lipschitz continuous. -/
theorem IsMaximalPiMonotone.lipschitzWith_resolventOp [CompleteSpace H] {piP μ : ℝ} {P : H → Set H}
    (hP : IsMaximalPiMonotone piP P) (hμ : 0 < μ) (h1μ : 0 < 1 + μ * piP) :
    LipschitzWith ⟨(1 + μ * piP)⁻¹, inv_nonneg.mpr h1μ.le⟩ (resolventOp P μ) :=
  lipschitzWith_of_isCocoercive (hP.isCocoercive_resolventOp hμ h1μ) h1μ
/-- Explicit resolvent formula $\mathscr{R}_{\mu (c I)}(w) = (1 + \mu c)^{-1} w$ ($\mu > 0$,
$1 + \mu c > 0$). -/
theorem resolventOp_smul_id [CompleteSpace H] {c μ : ℝ} (hμ : 0 < μ) (h1μ : 0 < 1 + μ * c)
    (w : H) : resolventOp (MonotoneOperator.ofFun fun z : H ↦ c • z) μ w = (1 + μ * c)⁻¹ • w := by
  rw [(isMaximalPiMonotone_smul_id c).resolventOp_eq_iff_mem hμ h1μ, MonotoneOperator.mem_ofFun_iff]
  have hscalar : 1 - (1 + μ * c)⁻¹ = μ * c * (1 + μ * c)⁻¹ := by field_simp [h1μ.ne']; ring
  have hrew : w - (1 + μ * c)⁻¹ • w = (μ * c * (1 + μ * c)⁻¹) • w := by
    rw [← hscalar, sub_smul, one_smul]
  rw [hrew, smul_smul, smul_smul]; congr 1; field_simp [hμ.ne', h1μ.ne']
end GeneralizedResolvent

/-! ### Monotone Inclusion Problem and Forward-Backward Fixed-Point Characterization -/

section InclusionDefs
variable {H : Type*}
section Monoid
variable [AddCommMonoid H]
/-- Solution predicate $0 \in \mathcal{P}(w^*) + \mathcal{Q}(w^*)$ for the generalized monotone
inclusion problem. -/
def IsInclusionSolution (P : H → Set H) (Q : H → H) (wStar : H) : Prop :=
  (0 : H) ∈ MonotoneOperator.opAdd P (MonotoneOperator.ofFun Q) wStar
/-- Definitional unfolding of `IsInclusionSolution`. -/
theorem isInclusionSolution_def (P : H → Set H) (Q : H → H) (wStar : H) :
    IsInclusionSolution P Q wStar ↔
      (0 : H) ∈ MonotoneOperator.opAdd P (MonotoneOperator.ofFun Q) wStar := Iff.rfl
/-- `IsInclusionSolution P Q wStar` equals membership in $\mathrm{zer}(\mathcal{P} + \mathcal{Q})$.
-/
@[simp, grind =] theorem isInclusionSolution_iff_mem_zeroSet {P : H → Set H} {Q : H → H}
    {wStar : H} : IsInclusionSolution P Q wStar ↔
      wStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd P (MonotoneOperator.ofFun Q)) :=
  Iff.rfl
end Monoid

/-- Inclusion characterization: $0 \in \mathcal{P}(w^*) + \mathcal{Q}(w^*) \iff
-\mathcal{Q}(w^*) \in \mathcal{P}(w^*)$. -/
theorem isInclusionSolution_iff_neg_mem [AddCommGroup H] {P : H → Set H} {Q : H → H} {wStar : H} :
    IsInclusionSolution P Q wStar ↔ -Q wStar ∈ P wStar := by
  simp only [IsInclusionSolution, MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_ofFun_iff]
  exact ⟨fun ⟨u, hu, _, rfl, hsum⟩ ↦ (eq_neg_of_add_eq_zero_left hsum) ▸ hu,
    fun hmem ↦ ⟨-Q wStar, hmem, Q wStar, rfl, neg_add_cancel _⟩⟩

section Module
variable [AddCommGroup H] [Module ℝ H]
/-- Forward-backward operator $\Psi(w) = \mathscr{R}_{\mu \mathcal{P}}(w - \mu \mathcal{Q}(w))$. -/
noncomputable def fbOp (P : H → Set H) (Q : H → H) (μ : ℝ) (w : H) : H :=
  resolventOp P μ (w - μ • Q w)
/-- Definitional unfolding of `fbOp`. -/
theorem fbOp_def (P : H → Set H) (Q : H → H) (μ : ℝ) :
    fbOp P Q μ = fun w ↦ resolventOp P μ (w - μ • Q w) := rfl
/-- Pointwise evaluation formula for `fbOp`. -/
@[simp, grind =] theorem fbOp_apply (P : H → Set H) (Q : H → H) (μ : ℝ) (w : H) :
    fbOp P Q μ w = resolventOp P μ (w - μ • Q w) := rfl
/-- Relation between $w - \Psi(w)$ and `MonotoneOperator.fbResidual` for $\mu \ne 0$. -/
theorem sub_fbOp_eq_smul_fbResidual (P : H → Set H) (Q : H → H) {μ : ℝ} (hμ : μ ≠ 0) (w : H) :
    w - fbOp P Q μ w = μ • MonotoneOperator.fbResidual Q (resolventOp P μ) μ w := by
  rw [MonotoneOperator.fbResidual_apply, smul_inv_smul₀ hμ, fbOp_apply, resolventOp_apply]
/-- Set-valued resolvent fixed-point characterization (without maximality) for $\mu \ne 0$. -/
theorem isInclusionSolution_iff_mem_setResolvent {P : H → Set H} {Q : H → H} {μ : ℝ}
    (hμ : μ ≠ 0) {wStar : H} : IsInclusionSolution P Q wStar ↔
      wStar ∈ MonotoneOperator.setResolvent P μ (wStar - μ • Q wStar) := by
  rw [isInclusionSolution_iff_neg_mem, MonotoneOperator.mem_setResolvent_iff_mem hμ,
    show (wStar - μ • Q wStar) - wStar = -(μ • Q wStar) by abel, smul_neg, inv_smul_smul₀ hμ]
/-- Single-valued resolvent fixed-point characterization under `HasSingleValuedResolvent`. -/
theorem isInclusionSolution_iff_fbOp_eq_of_hasSingleValuedResolvent {P : H → Set H} {Q J : H → H}
    {μ : ℝ} (hμ : μ ≠ 0) (hJ : MonotoneOperator.HasSingleValuedResolvent P μ J) {wStar : H} :
    IsInclusionSolution P Q wStar ↔ J (wStar - μ • Q wStar) = wStar := by
  rw [isInclusionSolution_iff_mem_setResolvent hμ, hJ (wStar - μ • Q wStar),
    Set.mem_singleton_iff, eq_comm]
end Module
end InclusionDefs

section InclusionHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
/-- Fixed-point characterization for maximal $\Pi_{\mathcal{P}}$-monotone $\mathcal{P}$ ($\mu > 0$,
$1 + \mu \Pi_{\mathcal{P}} > 0$): $w^*$ solves $0 \in \mathcal{P}(w^*) + \mathcal{Q}(w^*)$ iff
$\mathscr{R}_{\mu \mathcal{P}}(w^* - \mu \mathcal{Q}(w^*)) = w^*$. -/
theorem IsMaximalPiMonotone.isInclusionSolution_iff_fbOp_eq {piP μ : ℝ} {P : H → Set H}
    {Q : H → H} (hP : IsMaximalPiMonotone piP P) (hμ : 0 < μ) (h1μ : 0 < 1 + μ * piP)
    {wStar : H} : IsInclusionSolution P Q wStar ↔ fbOp P Q μ wStar = wStar :=
  isInclusionSolution_iff_fbOp_eq_of_hasSingleValuedResolvent hμ.ne'
    (hP.hasSingleValuedResolvent hμ h1μ)
/-- Fixed-point-set form: $w^*$ solves $0 \in \mathcal{P}(w^*) + \mathcal{Q}(w^*)$ iff
$w^* \in \mathrm{Fix}(\mathscr{R}_{\mu \mathcal{P}} \circ (I - \mu \mathcal{Q}))$. -/
theorem IsMaximalPiMonotone.isInclusionSolution_iff_mem_fixedPoints_fbOp {piP μ : ℝ}
    {P : H → Set H} {Q : H → H} (hP : IsMaximalPiMonotone piP P) (hμ : 0 < μ)
    (h1μ : 0 < 1 + μ * piP) {wStar : H} :
    IsInclusionSolution P Q wStar ↔ wStar ∈ Function.fixedPoints (fbOp P Q μ) :=
  hP.isInclusionSolution_iff_fbOp_eq hμ h1μ
/-- Equality $\mathrm{Fix}(\mathscr{R}_{\mu \mathcal{P}} \circ (I - \mu \mathcal{Q})) =
\mathrm{zer}(\mathcal{P} + \mathcal{Q})$. -/
theorem IsMaximalPiMonotone.fixedPoints_fbOp_eq_zeroSet {piP μ : ℝ} {P : H → Set H} (Q : H → H)
    (hP : IsMaximalPiMonotone piP P) (hμ : 0 < μ) (h1μ : 0 < 1 + μ * piP) :
    Function.fixedPoints (fbOp P Q μ) =
      MonotoneOperator.zeroSet (MonotoneOperator.opAdd P (MonotoneOperator.ofFun Q)) :=
  Set.ext fun _ ↦ (hP.isInclusionSolution_iff_mem_fixedPoints_fbOp hμ h1μ).symm
end InclusionHilbert

/-! ### Standing Assumption and Sufficient Parameter Regimes -/

section StandingAssumption
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Standing assumption for $0 \in \mathcal{P}(w^*) + \mathcal{Q}(w^*)$: $\mathcal{P}$ is maximal
$\Pi_{\mathcal{P}}$-monotone, $\mathcal{Q}$ is $\Pi_{\mathcal{Q}}$-monotone and $\xi$-Lipschitz
($\xi \ge 0$), and $\mu > 0$ satisfies $1 + \mu \Pi_{\mathcal{P}} > 0$ and
$2(\Pi_{\mathcal{P}} + \Pi_{\mathcal{Q}}) + \mu \Pi_{\mathcal{P}}^2 - \mu \xi^2 > 0$. -/
def IsStandingAssumption (P : H → Set H) (Q : H → H) (piP piQ ξ μ : ℝ) : Prop :=
  0 ≤ ξ ∧ 0 < μ ∧ IsMaximalPiMonotone piP P ∧ IsSinglePiMonotone piQ Q ∧
    (∀ w₁ w₂ : H, ‖Q w₁ - Q w₂‖ ≤ ξ * ‖w₁ - w₂‖) ∧
    0 < 1 + μ * piP ∧ 0 < 2 * (piP + piQ) + μ * piP ^ 2 - μ * ξ ^ 2
/-- Definitional unfolding of `IsStandingAssumption`. -/
theorem isStandingAssumption_def (P : H → Set H) (Q : H → H) (piP piQ ξ μ : ℝ) :
    IsStandingAssumption P Q piP piQ ξ μ ↔
      0 ≤ ξ ∧ 0 < μ ∧ IsMaximalPiMonotone piP P ∧ IsSinglePiMonotone piQ Q ∧
        (∀ w₁ w₂ : H, ‖Q w₁ - Q w₂‖ ≤ ξ * ‖w₁ - w₂‖) ∧
        0 < 1 + μ * piP ∧ 0 < 2 * (piP + piQ) + μ * piP ^ 2 - μ * ξ ^ 2 := Iff.rfl
/-- Unfolding characterization of `IsStandingAssumption`. -/
@[simp, grind =] theorem isStandingAssumption_iff {P : H → Set H} {Q : H → H} {piP piQ ξ μ : ℝ} :
    IsStandingAssumption P Q piP piQ ξ μ ↔
      0 ≤ ξ ∧ 0 < μ ∧ IsMaximalPiMonotone piP P ∧ IsSinglePiMonotone piQ Q ∧
        (∀ w₁ w₂ : H, ‖Q w₁ - Q w₂‖ ≤ ξ * ‖w₁ - w₂‖) ∧
        0 < 1 + μ * piP ∧ 0 < 2 * (piP + piQ) + μ * piP ^ 2 - μ * ξ ^ 2 := Iff.rfl
/-- Positivity $\mu > 0$ under `IsStandingAssumption`. -/
theorem IsStandingAssumption.mu_pos {P : H → Set H} {Q : H → H} {piP piQ ξ μ : ℝ}
    (h : IsStandingAssumption P Q piP piQ ξ μ) : 0 < μ := h.2.1
/-- Maximal $\Pi_{\mathcal{P}}$-monotonicity of $\mathcal{P}$ under `IsStandingAssumption`. -/
theorem IsStandingAssumption.isMaximalPiMonotone {P : H → Set H} {Q : H → H} {piP piQ ξ μ : ℝ}
    (h : IsStandingAssumption P Q piP piQ ξ μ) : IsMaximalPiMonotone piP P := h.2.2.1
/-- $\Pi_{\mathcal{Q}}$-monotonicity of $\mathcal{Q}$ under `IsStandingAssumption`. -/
theorem IsStandingAssumption.isSinglePiMonotone {P : H → Set H} {Q : H → H} {piP piQ ξ μ : ℝ}
    (h : IsStandingAssumption P Q piP piQ ξ μ) : IsSinglePiMonotone piQ Q := h.2.2.2.1
/-- Positivity $1 + \mu \Pi_{\mathcal{P}} > 0$ under `IsStandingAssumption`. -/
theorem IsStandingAssumption.one_add_mul_pos {P : H → Set H} {Q : H → H} {piP piQ ξ μ : ℝ}
    (h : IsStandingAssumption P Q piP piQ ξ μ) : 0 < 1 + μ * piP := h.2.2.2.2.2.1
/-- Positivity $2(\Pi_{\mathcal{P}} + \Pi_{\mathcal{Q}}) + \mu \Pi_{\mathcal{P}}^2 - \mu \xi^2 > 0$
under `IsStandingAssumption`. -/
theorem IsStandingAssumption.quad_cond_pos {P : H → Set H} {Q : H → H} {piP piQ ξ μ : ℝ}
    (h : IsStandingAssumption P Q piP piQ ξ μ) :
    0 < 2 * (piP + piQ) + μ * piP ^ 2 - μ * ξ ^ 2 := h.2.2.2.2.2.2
/-- `LipschitzWith` packaging of $\mathcal{Q}$ under `IsStandingAssumption`. -/
theorem IsStandingAssumption.lipschitzWith {P : H → Set H} {Q : H → H} {piP piQ ξ μ : ℝ}
    (h : IsStandingAssumption P Q piP piQ ξ μ) : LipschitzWith ⟨ξ, h.1⟩ Q :=
  LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
    change dist (Q w₁) (Q w₂) ≤ ξ * dist w₁ w₂
    rw [dist_eq_norm, dist_eq_norm]; exact h.2.2.2.2.1 w₁ w₂
/-- Sufficient regime (i): $\Pi_{\mathcal{P}} + \Pi_{\mathcal{Q}} > 0$ guarantees existence of
$\mu > 0$ satisfying `IsStandingAssumption`. -/
theorem exists_mu_isStandingAssumption_of_sum_pos {P : H → Set H} {Q : H → H} {piP piQ ξ : ℝ}
    (hξ : 0 ≤ ξ) (hP : IsMaximalPiMonotone piP P) (hQ_mono : IsSinglePiMonotone piQ Q)
    (hQ_lip : ∀ w₁ w₂ : H, ‖Q w₁ - Q w₂‖ ≤ ξ * ‖w₁ - w₂‖) (hsum : 0 < piP + piQ) :
    ∃ μ : ℝ, IsStandingAssumption P Q piP piQ ξ μ := by
  let S : ℝ := piP + piQ; let K : ℝ := |piP| + |piP ^ 2 - ξ ^ 2| + 1
  have hK_pos : 0 < K := by positivity
  let μ : ℝ := min 1 S / K
  have hμ_pos : 0 < μ := div_pos (lt_min zero_lt_one hsum) hK_pos
  refine ⟨μ, hξ, hμ_pos, hP, hQ_mono, hQ_lip, ?_, ?_⟩
  · have hμ_le_inv : μ ≤ 1 / K := div_le_div_of_nonneg_right (min_le_left 1 S) hK_pos.le
    have hmul_lt : μ * |piP| < 1 := by
      have hle : μ * |piP| ≤ |piP| / K :=
        (mul_le_mul_of_nonneg_right hμ_le_inv (abs_nonneg piP)).trans_eq (one_div_mul_eq_div K _)
      exact hle.trans_lt ((div_lt_one hK_pos).mpr
        (by dsimp only [K]; linarith [abs_nonneg (piP ^ 2 - ξ ^ 2)]))
    have hneg : -(μ * |piP|) ≤ μ * piP := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le piP) hμ_pos.le
    linarith
  · have hμ_le_S : μ ≤ S / K := div_le_div_of_nonneg_right (min_le_right 1 S) hK_pos.le
    have hmul_lt : μ * |piP ^ 2 - ξ ^ 2| < S := by
      have hle : μ * |piP ^ 2 - ξ ^ 2| ≤ S * |piP ^ 2 - ξ ^ 2| / K :=
        (mul_le_mul_of_nonneg_right hμ_le_S (abs_nonneg _)).trans_eq (div_mul_eq_mul_div S K _)
      exact hle.trans_lt ((div_lt_iff₀ hK_pos).mpr
        (mul_lt_mul_of_pos_left (by dsimp only [K]; linarith [abs_nonneg piP]) hsum))
    have hneg : -(μ * |piP ^ 2 - ξ ^ 2|) ≤ μ * (piP ^ 2 - ξ ^ 2) := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le (piP ^ 2 - ξ ^ 2)) hμ_pos.le
    dsimp only [S] at hmul_lt; linarith
/-- Sufficient regime (ii): $\Pi_{\mathcal{P}} + \Pi_{\mathcal{Q}} = 0$ and
$\Pi_{\mathcal{P}}^2 > \xi^2$ guarantee existence of $\mu > 0$ satisfying `IsStandingAssumption`. -/
theorem exists_mu_isStandingAssumption_of_sum_zero {P : H → Set H} {Q : H → H} {piP piQ ξ : ℝ}
    (hξ : 0 ≤ ξ) (hP : IsMaximalPiMonotone piP P) (hQ_mono : IsSinglePiMonotone piQ Q)
    (hQ_lip : ∀ w₁ w₂ : H, ‖Q w₁ - Q w₂‖ ≤ ξ * ‖w₁ - w₂‖)
    (hsum : piP + piQ = 0) (hsq : ξ ^ 2 < piP ^ 2) :
    ∃ μ : ℝ, IsStandingAssumption P Q piP piQ ξ μ := by
  let μ : ℝ := 1 / (|piP| + 1)
  have hden_pos : 0 < |piP| + 1 := by positivity
  have hμ_pos : 0 < μ := div_pos zero_lt_one hden_pos
  refine ⟨μ, hξ, hμ_pos, hP, hQ_mono, hQ_lip, ?_, by linarith [mul_pos hμ_pos (sub_pos.mpr hsq)]⟩
  have hlt : μ * |piP| < 1 := by
    dsimp only [μ]; rw [one_div_mul_eq_div, div_lt_one hden_pos]; linarith
  have hneg : -(μ * |piP|) ≤ μ * piP := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le piP) hμ_pos.le
  linarith
/-- Sufficient regime (iii): $\Pi_{\mathcal{P}} + \Pi_{\mathcal{Q}} < 0$ and
$\Pi_{\mathcal{P}} > \xi$ guarantee existence of $\mu > 0$ satisfying `IsStandingAssumption`. -/
theorem exists_mu_isStandingAssumption_of_sum_neg {P : H → Set H} {Q : H → H} {piP piQ ξ : ℝ}
    (hξ : 0 ≤ ξ) (hP : IsMaximalPiMonotone piP P) (hQ_mono : IsSinglePiMonotone piQ Q)
    (hQ_lip : ∀ w₁ w₂ : H, ‖Q w₁ - Q w₂‖ ≤ ξ * ‖w₁ - w₂‖)
    (hsum : piP + piQ < 0) (hgt : ξ < piP) :
    ∃ μ : ℝ, IsStandingAssumption P Q piP piQ ξ μ := by
  have hpiP_pos : 0 < piP := lt_of_le_of_lt hξ hgt
  have hsq_pos : 0 < piP ^ 2 - ξ ^ 2 := by nlinarith
  let μ : ℝ := -2 * (piP + piQ) / (piP ^ 2 - ξ ^ 2) + 1
  have hdiv_pos : 0 < -2 * (piP + piQ) / (piP ^ 2 - ξ ^ 2) := div_pos (by linarith) hsq_pos
  have hμ_pos : 0 < μ := by dsimp only [μ]; linarith
  refine ⟨μ, hξ, hμ_pos, hP, hQ_mono, hQ_lip, by positivity, ?_⟩
  have hcalc : μ * (piP ^ 2 - ξ ^ 2) = -2 * (piP + piQ) + (piP ^ 2 - ξ ^ 2) := by
    dsimp only [μ]; rw [add_mul, div_mul_cancel₀ _ hsq_pos.ne', one_mul]
  linarith
/-- Combined three-regime existence of $\mu > 0$ satisfying `IsStandingAssumption`. -/
theorem exists_mu_isStandingAssumption_of_conditions {P : H → Set H} {Q : H → H} {piP piQ ξ : ℝ}
    (hξ : 0 ≤ ξ) (hP : IsMaximalPiMonotone piP P) (hQ_mono : IsSinglePiMonotone piQ Q)
    (hQ_lip : ∀ w₁ w₂ : H, ‖Q w₁ - Q w₂‖ ≤ ξ * ‖w₁ - w₂‖)
    (hcond : 0 < piP + piQ ∨ (piP + piQ = 0 ∧ ξ ^ 2 < piP ^ 2) ∨ (piP + piQ < 0 ∧ ξ < piP)) :
    ∃ μ : ℝ, IsStandingAssumption P Q piP piQ ξ μ := by
  rcases hcond with h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
  · exact exists_mu_isStandingAssumption_of_sum_pos hξ hP hQ_mono hQ_lip h1
  · exact exists_mu_isStandingAssumption_of_sum_zero hξ hP hQ_mono hQ_lip h2a h2b
  · exact exists_mu_isStandingAssumption_of_sum_neg hξ hP hQ_mono hQ_lip h3a h3b
/-- When $\mathcal{P}$ is maximally monotone ($\Pi_{\mathcal{P}} = 0$) and $\mathcal{Q}$ is
$\Pi_{\mathcal{Q}}$-strongly monotone ($\Pi_{\mathcal{Q}} > 0$) and $\xi$-Lipschitz ($\xi > 0$),
$(0, 2 \Pi_{\mathcal{Q}} / \xi^2)$ is nonempty and every $\mu$ in it satisfies
`IsStandingAssumption P Q 0 piQ ξ μ`. -/
theorem isStandingAssumption_of_zero_piP_and_pos_piQ {P : H → Set H} {Q : H → H} {piQ ξ : ℝ}
    (hP : MonotoneOperator.IsMaximalMonotone P) (hQ_mono : IsSinglePiMonotone piQ Q)
    (hpiQ : 0 < piQ) (hξ : 0 < ξ) (hQ_lip : ∀ w₁ w₂ : H, ‖Q w₁ - Q w₂‖ ≤ ξ * ‖w₁ - w₂‖) :
    (Set.Ioo (0 : ℝ) (2 * piQ / ξ ^ 2)).Nonempty ∧
      ∀ μ ∈ Set.Ioo (0 : ℝ) (2 * piQ / ξ ^ 2), IsStandingAssumption P Q 0 piQ ξ μ := by
  refine ⟨⟨piQ / ξ ^ 2, div_pos hpiQ (sq_pos_of_pos hξ),
    div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hξ)⟩, fun μ hμ ↦ ?_⟩
  have hmul : μ * ξ ^ 2 < 2 * piQ := (lt_div_iff₀ (sq_pos_of_pos hξ)).mp hμ.2
  exact ⟨hξ.le, hμ.1, isMaximalPiMonotone_zero_iff.mpr hP, hQ_mono, hQ_lip,
    by norm_num, by linarith⟩
end StandingAssumption

/-! ### Forward-Backward Contraction, Residual Bounds, and Unique Inclusion Solution -/

section ContractionConsts
/-- Explicit contraction factor
$c_0 = \frac{\sqrt{1 - 2 \mu \Pi_{\mathcal{Q}} + \mu^2 \xi^2}}{1 + \mu \Pi_{\mathcal{P}}}$. -/
noncomputable def fbContractionConst (piP piQ ξ μ : ℝ) : ℝ :=
  Real.sqrt (1 - 2 * μ * piQ + μ ^ 2 * ξ ^ 2) / (1 + μ * piP)
/-- Definitional unfolding of `fbContractionConst`. -/
theorem fbContractionConst_def (piP piQ ξ μ : ℝ) : fbContractionConst piP piQ ξ μ =
    Real.sqrt (1 - 2 * μ * piQ + μ ^ 2 * ξ ^ 2) / (1 + μ * piP) := rfl
/-- Nonnegativity of `fbContractionConst` whenever $1 + \mu \Pi_{\mathcal{P}} \ge 0$. -/
theorem fbContractionConst_nonneg {piP piQ ξ μ : ℝ} (h1μ : 0 ≤ 1 + μ * piP) :
    0 ≤ fbContractionConst piP piQ ξ μ := div_nonneg (Real.sqrt_nonneg _) h1μ
/-- Strict contraction inequality `fbContractionConst piP piQ ξ μ < 1` under the step-size bounds.
-/
theorem fbContractionConst_lt_one {piP piQ ξ μ : ℝ} (hμ : 0 < μ) (h1μ : 0 < 1 + μ * piP)
    (hquad : 0 < 2 * (piP + piQ) + μ * piP ^ 2 - μ * ξ ^ 2) :
    fbContractionConst piP piQ ξ μ < 1 := by
  rw [fbContractionConst_def, div_lt_one h1μ]
  have hdiff : 1 - 2 * μ * piQ + μ ^ 2 * ξ ^ 2 < (1 + μ * piP) ^ 2 := by
    nlinarith [mul_pos hμ hquad]
  rcases le_or_gt (1 - 2 * μ * piQ + μ ^ 2 * ξ ^ 2) 0 with hle | hpos
  · rwa [Real.sqrt_eq_zero_of_nonpos hle]
  · exact (Real.sqrt_lt' h1μ).mpr hdiff
/-- Strictly positive contraction factor in $(0, 1)$, agreeing with `fbContractionConst` whenever
positive and equal to $1 / 2$ when `fbContractionConst = 0`. -/
noncomputable def fbStrictContractionConst (piP piQ ξ μ : ℝ) : ℝ :=
  if 0 < fbContractionConst piP piQ ξ μ then fbContractionConst piP piQ ξ μ else 1 / 2
/-- Definitional unfolding of `fbStrictContractionConst`. -/
theorem fbStrictContractionConst_def (piP piQ ξ μ : ℝ) :
    fbStrictContractionConst piP piQ ξ μ =
      if 0 < fbContractionConst piP piQ ξ μ then fbContractionConst piP piQ ξ μ else 1 / 2 := rfl
/-- `fbStrictContractionConst` lies in $(0, 1)$ and dominates `fbContractionConst`. -/
theorem fbStrictContractionConst_mem_Ioo_and_ge {piP piQ ξ μ : ℝ} (hμ : 0 < μ)
    (h1μ : 0 < 1 + μ * piP) (hquad : 0 < 2 * (piP + piQ) + μ * piP ^ 2 - μ * ξ ^ 2) :
    fbStrictContractionConst piP piQ ξ μ ∈ Set.Ioo (0 : ℝ) 1 ∧
      fbContractionConst piP piQ ξ μ ≤ fbStrictContractionConst piP piQ ξ μ := by
  have hlt := fbContractionConst_lt_one hμ h1μ hquad
  rw [fbStrictContractionConst_def]; split_ifs with hpos
  · exact ⟨⟨hpos, hlt⟩, le_rfl⟩
  · push Not at hpos; exact ⟨⟨by norm_num, by norm_num⟩, by linarith⟩
end ContractionConsts

section ContractionAndExistence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
private lemma norm_forward_step_sq_le {P : H → Set H} {Q : H → H} {piP piQ ξ μ : ℝ}
    (h : IsStandingAssumption P Q piP piQ ξ μ) (w₁ w₂ : H) :
    ‖(w₁ - μ • Q w₁) - (w₂ - μ • Q w₂)‖ ^ 2 ≤
      (1 - 2 * μ * piQ + μ ^ 2 * ξ ^ 2) * ‖w₁ - w₂‖ ^ 2 := by
  rcases h with ⟨hξ, hμ, -, hQ_mono, hQ_lip, -, -⟩
  have hQ_sq : ‖Q w₁ - Q w₂‖ ^ 2 ≤ ξ ^ 2 * ‖w₁ - w₂‖ ^ 2 := by
    nlinarith [hQ_lip w₁ w₂, norm_nonneg (Q w₁ - Q w₂), mul_nonneg hξ (norm_nonneg (w₁ - w₂))]
  have hexp : ‖(w₁ - μ • Q w₁) - (w₂ - μ • Q w₂)‖ ^ 2 =
      ‖w₁ - w₂‖ ^ 2 - 2 * μ * ⟪w₁ - w₂, Q w₁ - Q w₂⟫_ℝ + μ ^ 2 * ‖Q w₁ - Q w₂‖ ^ 2 := by
    rw [show (w₁ - μ • Q w₁) - (w₂ - μ • Q w₂) = (w₁ - w₂) - μ • (Q w₁ - Q w₂) by
        rw [smul_sub]; abel,
      norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hμ.le, mul_pow]
    ring
  have hmono := mul_le_mul_of_nonneg_left (hQ_mono w₁ w₂)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hμ.le)
  have hμ2 := mul_le_mul_of_nonneg_left hQ_sq (sq_nonneg μ)
  linarith
/-- On any nontrivial real inner product space, `IsStandingAssumption` forces
$1 - 2 \mu \Pi_{\mathcal{Q}} + \mu^2 \xi^2 \ge 0$. -/
theorem IsStandingAssumption.radicand_nonneg [Nontrivial H] {P : H → Set H} {Q : H → H}
    {piP piQ ξ μ : ℝ} (h : IsStandingAssumption P Q piP piQ ξ μ) :
    0 ≤ 1 - 2 * μ * piQ + μ ^ 2 * ξ ^ 2 := by
  obtain ⟨w₁, w₂, hne⟩ := exists_pair_ne H
  exact nonneg_of_mul_nonneg_left ((sq_nonneg _).trans (norm_forward_step_sq_le h w₁ w₂))
    (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))
/-- Sharp Lipschitz contraction estimate $\|\Psi(w_1) - \Psi(w_2)\| \le c_0 \|w_1 - w_2\|$. -/
theorem IsStandingAssumption.norm_fbOp_sub_le [CompleteSpace H] {P : H → Set H} {Q : H → H}
    {piP piQ ξ μ : ℝ} (h : IsStandingAssumption P Q piP piQ ξ μ) (w₁ w₂ : H) :
    ‖fbOp P Q μ w₁ - fbOp P Q μ w₂‖ ≤ fbContractionConst piP piQ ξ μ * ‖w₁ - w₂‖ := by
  rcases eq_or_ne w₁ w₂ with rfl | hne
  · simp
  · have hres := norm_sub_le_inv_mul_of_isCocoercive
      (h.isMaximalPiMonotone.isCocoercive_resolventOp h.mu_pos h.one_add_mul_pos)
      h.one_add_mul_pos (w₁ - μ • Q w₁) (w₂ - μ • Q w₂)
    have hsq_le := norm_forward_step_sq_le h w₁ w₂
    have hrad_nn : 0 ≤ 1 - 2 * μ * piQ + μ ^ 2 * ξ ^ 2 :=
      nonneg_of_mul_nonneg_left
        ((sq_nonneg _).trans hsq_le) (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))
    have hnorm_fwd : ‖(w₁ - μ • Q w₁) - (w₂ - μ • Q w₂)‖ ≤
        Real.sqrt (1 - 2 * μ * piQ + μ ^ 2 * ξ ^ 2) * ‖w₁ - w₂‖ := by
      have hsqrt := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hrad_nn,
        Real.sqrt_sq (norm_nonneg _)] at hsqrt
    calc ‖fbOp P Q μ w₁ - fbOp P Q μ w₂‖
        ≤ (1 + μ * piP)⁻¹ * ‖(w₁ - μ • Q w₁) - (w₂ - μ • Q w₂)‖ := hres
      _ ≤ (1 + μ * piP)⁻¹ * (Real.sqrt (1 - 2 * μ * piQ + μ ^ 2 * ξ ^ 2) * ‖w₁ - w₂‖) :=
          mul_le_mul_of_nonneg_left hnorm_fwd (inv_nonneg.mpr h.one_add_mul_pos.le)
      _ = fbContractionConst piP piQ ξ μ * ‖w₁ - w₂‖ := by rw [fbContractionConst_def]; ring
/-- Under `IsStandingAssumption`, `fbOp P Q μ` is Lipschitz with constant `fbContractionConst`. -/
theorem IsStandingAssumption.lipschitzWith_fbOp [CompleteSpace H] {P : H → Set H} {Q : H → H}
    {piP piQ ξ μ : ℝ} (h : IsStandingAssumption P Q piP piQ ξ μ) :
    LipschitzWith ⟨fbContractionConst piP piQ ξ μ, fbContractionConst_nonneg h.one_add_mul_pos.le⟩
      (fbOp P Q μ) :=
  LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
    change dist (fbOp P Q μ w₁) (fbOp P Q μ w₂) ≤ fbContractionConst piP piQ ξ μ * dist w₁ w₂
    rw [dist_eq_norm, dist_eq_norm]; exact h.norm_fbOp_sub_le w₁ w₂
/-- Under `IsStandingAssumption` on a real Hilbert space, `fbOp P Q μ` is a Banach contraction. -/
theorem IsStandingAssumption.contractingWith_fbOp [CompleteSpace H] {P : H → Set H} {Q : H → H}
    {piP piQ ξ μ : ℝ} (h : IsStandingAssumption P Q piP piQ ξ μ) :
    ContractingWith ⟨fbContractionConst piP piQ ξ μ, fbContractionConst_nonneg h.one_add_mul_pos.le⟩
      (fbOp P Q μ) :=
  ⟨by exact_mod_cast fbContractionConst_lt_one h.mu_pos h.one_add_mul_pos h.quad_cond_pos,
    h.lipschitzWith_fbOp⟩
/-- General fixed-point residual and coercivity estimates for any $\aleph$-Lipschitz map $\Psi$. -/
theorem fixedPoint_residual_bounds_of_norm_sub_le {Ψ : H → H} {ℵ : ℝ}
    (hΨ : ∀ w₁ w₂ : H, ‖Ψ w₁ - Ψ w₂‖ ≤ ℵ * ‖w₁ - w₂‖) {wStar : H}
    (hfix : wStar ∈ Function.fixedPoints Ψ) (w : H) :
    ‖Ψ w - wStar‖ ≤ ℵ * ‖w - wStar‖ ∧ (1 - ℵ) * ‖w - wStar‖ ^ 2 ≤ ⟪w - Ψ w, w - wStar⟫_ℝ ∧
      ((1 - ℵ) * ‖w - wStar‖ ≤ ‖w - Ψ w‖ ∧ ‖w - Ψ w‖ ≤ (1 + ℵ) * ‖w - wStar‖) ∧
      ⟪w - Ψ w, w - wStar⟫_ℝ ≤ (1 + ℵ) * ‖w - wStar‖ ^ 2 := by
  have h1 : ‖Ψ w - wStar‖ ≤ ℵ * ‖w - wStar‖ := by
    simpa only [show Ψ wStar = wStar from hfix] using hΨ w wStar
  have hdecomp : w - Ψ w = (w - wStar) - (Ψ w - wStar) := by abel
  have hcs1 : ⟪Ψ w - wStar, w - wStar⟫_ℝ ≤ ℵ * ‖w - wStar‖ ^ 2 :=
    (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (by ring))
  have h3a : (1 - ℵ) * ‖w - wStar‖ ≤ ‖w - Ψ w‖ := by
    linarith [show ‖w - wStar‖ ≤ ‖w - Ψ w‖ + ‖Ψ w - wStar‖ by
      simpa only [sub_add_sub_cancel] using norm_add_le (w - Ψ w) (Ψ w - wStar)]
  have h3b : ‖w - Ψ w‖ ≤ (1 + ℵ) * ‖w - wStar‖ := by
    linarith [show ‖w - Ψ w‖ ≤ ‖w - wStar‖ + ‖Ψ w - wStar‖ by
      rw [hdecomp]; exact norm_sub_le (w - wStar) (Ψ w - wStar)]
  refine ⟨h1, ?_, ⟨h3a, h3b⟩, (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right h3b (norm_nonneg _)).trans_eq (by ring))⟩
  rw [hdecomp, inner_sub_left, real_inner_self_eq_norm_sq]; linarith
/-- **Forward-backward contraction and residual bounds**: under `IsStandingAssumption` on a real
Hilbert space, there exists $\aleph \in (0, 1)$ such that $\Psi = \mathrm{fbOp}\ P\ Q\ \mu$ is
$\aleph$-Lipschitz, $\mathrm{Fix}(\Psi)$ is nonempty and a singleton, and the six contraction and
residual bounds hold across all $w \in H$ and $w^* \in \mathrm{Fix}(\Psi)$. -/
theorem exists_contraction_fbOp [CompleteSpace H] {P : H → Set H} {Q : H → H} {piP piQ ξ μ : ℝ}
    (h : IsStandingAssumption P Q piP piQ ξ μ) :
    ∃ ℵ : ℝ, ∃ hℵ : ℵ ∈ Set.Ioo (0 : ℝ) 1, LipschitzWith ⟨ℵ, hℵ.1.le⟩ (fbOp P Q μ) ∧
      ((Function.fixedPoints (fbOp P Q μ)).Nonempty ∧
        (Function.fixedPoints (fbOp P Q μ)).Subsingleton) ∧
      (∀ w : H, ∀ wStar ∈ Function.fixedPoints (fbOp P Q μ),
        ‖fbOp P Q μ w - wStar‖ ≤ ℵ * ‖w - wStar‖) ∧
      (∀ w : H, ∀ wStar ∈ Function.fixedPoints (fbOp P Q μ),
        (1 - ℵ) * ‖w - wStar‖ ^ 2 ≤ ⟪w - fbOp P Q μ w, w - wStar⟫_ℝ) ∧
      (∀ w : H, ∀ wStar ∈ Function.fixedPoints (fbOp P Q μ),
        (1 - ℵ) * ‖w - wStar‖ ≤ ‖w - fbOp P Q μ w‖ ∧
          ‖w - fbOp P Q μ w‖ ≤ (1 + ℵ) * ‖w - wStar‖) ∧
      (∀ w : H, ∀ wStar ∈ Function.fixedPoints (fbOp P Q μ),
        ⟪w - fbOp P Q μ w, w - wStar⟫_ℝ ≤ (1 + ℵ) * ‖w - wStar‖ ^ 2) := by
  obtain ⟨hℵ_mem, hc_le⟩ :=
    fbStrictContractionConst_mem_Ioo_and_ge h.mu_pos h.one_add_mul_pos h.quad_cond_pos
  set ℵ : ℝ := fbStrictContractionConst piP piQ ξ μ
  have hnorm_le : ∀ w₁ w₂ : H, ‖fbOp P Q μ w₁ - fbOp P Q μ w₂‖ ≤ ℵ * ‖w₁ - w₂‖ := fun w₁ w₂ ↦
    (h.norm_fbOp_sub_le w₁ w₂).trans (mul_le_mul_of_nonneg_right hc_le (norm_nonneg _))
  have hlip : LipschitzWith ⟨ℵ, hℵ_mem.1.le⟩ (fbOp P Q μ) :=
    LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
      change dist (fbOp P Q μ w₁) (fbOp P Q μ w₂) ≤ ℵ * dist w₁ w₂
      rw [dist_eq_norm, dist_eq_norm]; exact hnorm_le w₁ w₂
  have hcontr := h.contractingWith_fbOp
  exact ⟨ℵ, hℵ_mem, hlip,
    ⟨⟨hcontr.fixedPoint (fbOp P Q μ), hcontr.fixedPoint_isFixedPt⟩,
      fun _ hx _ hy ↦ hcontr.fixedPoint_unique' hx hy⟩,
    fun w _ hw ↦ (fixedPoint_residual_bounds_of_norm_sub_le hnorm_le hw w).1,
    fun w _ hw ↦ (fixedPoint_residual_bounds_of_norm_sub_le hnorm_le hw w).2.1,
    fun w _ hw ↦ (fixedPoint_residual_bounds_of_norm_sub_le hnorm_le hw w).2.2.1,
    fun w _ hw ↦ (fixedPoint_residual_bounds_of_norm_sub_le hnorm_le hw w).2.2.2⟩
/-- Strict positivity $\langle w - w^*, w - \Psi(w) \rangle > 0$ for $w \ne w^*$ under
`IsStandingAssumption`. -/
theorem IsStandingAssumption.inner_sub_fbOp_pos [CompleteSpace H] {P : H → Set H} {Q : H → H}
    {piP piQ ξ μ : ℝ} (h : IsStandingAssumption P Q piP piQ ξ μ) {w wStar : H}
    (hfix : wStar ∈ Function.fixedPoints (fbOp P Q μ)) (hne : w ≠ wStar) :
    0 < ⟪w - wStar, w - fbOp P Q μ w⟫_ℝ := by
  obtain ⟨ℵ, hℵ, -, -, -, hcoerc, -, -⟩ := exists_contraction_fbOp h
  have hpos : 0 < (1 - ℵ) * ‖w - wStar‖ ^ 2 :=
    mul_pos (sub_pos.mpr hℵ.2) (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))
  rw [real_inner_comm]; exact hpos.trans_le (hcoerc w wStar hfix)
/-- **Existence and uniqueness for the generalized monotone inclusion problem**: under
`IsStandingAssumption` on a real Hilbert space, $0 \in \mathcal{P}(w^*) + \mathcal{Q}(w^*)$ admits a
unique solution $w^* \in H$. -/
theorem existsUnique_inclusionSolution [CompleteSpace H] {P : H → Set H} {Q : H → H}
    {piP piQ ξ μ : ℝ} (h : IsStandingAssumption P Q piP piQ ξ μ) :
    ∃! wStar : H, IsInclusionSolution P Q wStar := by
  have hcontr := h.contractingWith_fbOp
  let wStar : H := hcontr.fixedPoint (fbOp P Q μ)
  have hfix : fbOp P Q μ wStar = wStar := hcontr.fixedPoint_isFixedPt
  have hiff : ∀ w : H, IsInclusionSolution P Q w ↔ fbOp P Q μ w = w := fun w ↦
    h.isMaximalPiMonotone.isInclusionSolution_iff_fbOp_eq h.mu_pos h.one_add_mul_pos
  exact ⟨wStar, (hiff wStar).mpr hfix,
    fun y hy ↦ hcontr.fixedPoint_unique' ((hiff y).mp hy) hfix⟩
/-- Canonical unique solution $w^* \in H$ of $0 \in \mathcal{P}(w^*) + \mathcal{Q}(w^*)$. -/
noncomputable def uniqueInclusionSolution [CompleteSpace H] {P : H → Set H} {Q : H → H}
    {piP piQ ξ μ : ℝ} (h : IsStandingAssumption P Q piP piQ ξ μ) : H :=
  (existsUnique_inclusionSolution h).choose
/-- Specification: `uniqueInclusionSolution h` solves the inclusion problem. -/
theorem uniqueInclusionSolution_spec [CompleteSpace H] {P : H → Set H} {Q : H → H}
    {piP piQ ξ μ : ℝ} (h : IsStandingAssumption P Q piP piQ ξ μ) :
    IsInclusionSolution P Q (uniqueInclusionSolution h) :=
  (existsUnique_inclusionSolution h).choose_spec.1
/-- Uniqueness: any inclusion solution equals `uniqueInclusionSolution h`. -/
theorem uniqueInclusionSolution_eq [CompleteSpace H] {P : H → Set H} {Q : H → H}
    {piP piQ ξ μ : ℝ} (h : IsStandingAssumption P Q piP piQ ξ μ) {w : H}
    (hw : IsInclusionSolution P Q w) : w = uniqueInclusionSolution h :=
  (existsUnique_inclusionSolution h).choose_spec.2 w hw
/-- `uniqueInclusionSolution h` is a fixed point of `fbOp P Q μ`. -/
theorem fbOp_uniqueInclusionSolution [CompleteSpace H] {P : H → Set H} {Q : H → H}
    {piP piQ ξ μ : ℝ} (h : IsStandingAssumption P Q piP piQ ξ μ) :
    fbOp P Q μ (uniqueInclusionSolution h) = uniqueInclusionSolution h :=
  (h.isMaximalPiMonotone.isInclusionSolution_iff_fbOp_eq h.mu_pos h.one_add_mul_pos).mp
    (uniqueInclusionSolution_spec h)
/-- Membership in `Function.fixedPoints (fbOp P Q μ)` iff equal to `uniqueInclusionSolution h`. -/
theorem mem_fixedPoints_fbOp_iff_eq_uniqueInclusionSolution [CompleteSpace H]
    {P : H → Set H} {Q : H → H} {piP piQ ξ μ : ℝ}
    (h : IsStandingAssumption P Q piP piQ ξ μ) {w : H} :
    w ∈ Function.fixedPoints (fbOp P Q μ) ↔ w = uniqueInclusionSolution h := by
  rw [← h.isMaximalPiMonotone.isInclusionSolution_iff_mem_fixedPoints_fbOp
    h.mu_pos h.one_add_mul_pos]
  exact ⟨uniqueInclusionSolution_eq h, fun hw ↦ hw ▸ uniqueInclusionSolution_spec h⟩
/-- Unique solvability of $0 \in \mathcal{P}(w^*) + \mathcal{Q}(w^*)$ under any of the three
sufficient parameter regimes (i)–(iii). -/
theorem existsUnique_inclusionSolution_of_conditions [CompleteSpace H]
    {P : H → Set H} {Q : H → H} {piP piQ ξ : ℝ}
    (hξ : 0 ≤ ξ) (hP : IsMaximalPiMonotone piP P) (hQ_mono : IsSinglePiMonotone piQ Q)
    (hQ_lip : ∀ w₁ w₂ : H, ‖Q w₁ - Q w₂‖ ≤ ξ * ‖w₁ - w₂‖)
    (hcond : 0 < piP + piQ ∨ (piP + piQ = 0 ∧ ξ ^ 2 < piP ^ 2) ∨ (piP + piQ < 0 ∧ ξ < piP)) :
    ∃! wStar : H, IsInclusionSolution P Q wStar := by
  obtain ⟨μ, hμ⟩ := exists_mu_isStandingAssumption_of_conditions hξ hP hQ_mono hQ_lip hcond
  exact existsUnique_inclusionSolution hμ
end ContractionAndExistence

/-! ### Non-Vacuity Witnesses with Negative Monotonicity Modulus -/

section Witnesses
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Concrete instantiation of `IsStandingAssumption` with negative modulus $\Pi_{\mathcal{P}} = -1$:
$\mathcal{P}(w) = \{-w\}$, $\mathcal{Q}(w) = 2 w$, $\Pi_{\mathcal{Q}} = 2$, $\xi = 2$, $\mu = 1/4$.
-/
theorem isStandingAssumption_neg_id_two_smul :
    IsStandingAssumption (MonotoneOperator.ofFun fun w : H ↦ -w) (fun w : H ↦ (2 : ℝ) • w)
      (-1) 2 2 (1 / 4) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · simpa only [neg_one_smul] using isMaximalPiMonotone_smul_id (H := H) (-1)
  · intro w y; rw [← smul_sub, real_inner_smul_right, real_inner_self_eq_norm_sq]
  · intro w₁ w₂; rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
end Witnesses

/-- On every nontrivial real Hilbert space, `IsStandingAssumption` is inhabited by a genuinely
non-monotone ($\Pi_{\mathcal{P}} = -1 < 0$) operator $\mathcal{P}$ with unique solution $w^* = 0$.
-/
theorem exists_nontrivial_standingAssumption_weaklyMonotone (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (P : H → Set H) (Q : H → H) (piP piQ ξ μ : ℝ),
      piP < 0 ∧ ¬ MonotoneOperator.IsSetMonotone P ∧
        IsStandingAssumption P Q piP piQ ξ μ ∧
        uniqueInclusionSolution (isStandingAssumption_neg_id_two_smul (H := H)) = 0 := by
  refine ⟨MonotoneOperator.ofFun (fun w : H ↦ -w), fun w : H ↦ (2 : ℝ) • w,
    -1, 2, 2, 1 / 4, by norm_num, MonotoneOperator.not_isSetMonotone_ofFun_neg,
    isStandingAssumption_neg_id_two_smul, ?_⟩
  symm; refine uniqueInclusionSolution_eq isStandingAssumption_neg_id_two_smul ?_
  rw [isInclusionSolution_iff_neg_mem, MonotoneOperator.mem_ofFun_iff]; simp

end Papers.arxiv_2610_05142
