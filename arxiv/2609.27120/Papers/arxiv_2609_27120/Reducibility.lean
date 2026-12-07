module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Razo and Eliahu Cohen, "Dual Boundary Condition Inference: A Two-Boundary Product Rule and Its
Implications", arXiv:2609.27120 (v1), https://arxiv.org/abs/2609.27120v1. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_27120.Iteration
public import Papers.arxiv_2609_27120.QuantumABL

/-!
# Two-Boundary Reducibility Criterion and Boundary Classification

This module formalizes the structural and algebraic core of Section 8 ("When the Second Boundary
Adds No Distinctions Beyond the First") of `arXiv:2609.27120v1`:

1. Normalization bridge between raw weights `(pfwd, pbwd)` and the normalized forward boundary
   $P(\omega) = \mathcal{C}[p_{\mathrm{fwd}}(\omega)]$ under positive-overlap domain conditions
   (`dbciOperator_normalizeWeight_left`, `support_normalizeWeight_eq`).
2. The support-proportionality equivalence relation `SupportProportional`, the effective backward
   boundary quotient `EffectiveBoundary p`, the total fiber space `TotalEffectiveBoundary X`,
   inversion between $D$ and $\bar{B}$ (`dbciOfEffective`, `effectiveOfOutput`, `totalDBCI`),
   forward determination `IsForwardDetermined`, and the stratified Bayes-space support-pattern
   structure (`supportPattern`, `mulEffective`, `invEffective`,
   `supportProportional_mul_cancel_left`).
3. **Two-Boundary Reducibility Criterion**: five-way characterization between fiberwise
   determination of $D$ by $P$, factorization $D = G \circ P$, `IsForwardDetermined P B`,
   fiberwise constancy of `effectiveBoundary P B`, and existence of a dependent section $h$ with
   $\bar{B}(\omega) = h(P(\omega))$ (`dbci_determined_iff_isForwardDetermined`,
   `reducibility_criterion_tfae`, `dbci_determined_of_raw_iff`).
4. Necessity of quotienting by positive rescaling (`isForwardDetermined_of_raw_determined`,
   `exists_isForwardDetermined_raw_not_determined` contrasting $b$ and $7b$).
5. Boundary classification (`isForwardDetermined_of_forward_derived`,
   `isForwardDetermined_of_model_fixed`, `isForwardDetermined_of_model_fixed_up_to_scale`,
   `exists_model_fixed_reweights_without_distinguishing_fibers`, `not_isForwardDetermined_iff`),
   separating power and summary recomputation (`isForwardDetermined_of_injective`,
   `exists_grouped_summary_breaks_reducibility`), impossibility rule classes
   (`induced_factor_mem_ruleClass`, `exists_linear_rules_not_closed_under_dbci`), time-indexed
   histories (`reducibility_at_time`, `exists_history_const_within_vs_across`), and deterministic
   vs. post-selected quantum ABL boundaries (`isForwardDetermined_of_deterministic_terminal`,
   `exists_abl_not_forwardDetermined`).

## Main declarations

- `Papers.arxiv_2609_27120.SupportProportional`,
  `Papers.arxiv_2609_27120.EffectiveBoundary`,
  `Papers.arxiv_2609_27120.effectiveOfWeight`,
  `Papers.arxiv_2609_27120.dbciOfEffective`,
  `Papers.arxiv_2609_27120.effectiveOfOutput`,
  `Papers.arxiv_2609_27120.TotalEffectiveBoundary`,
  `Papers.arxiv_2609_27120.effectiveBoundary`,
  `Papers.arxiv_2609_27120.totalDBCI`,
  `Papers.arxiv_2609_27120.IsForwardDetermined`: effective backward boundary and forward
  determination.
- `Papers.arxiv_2609_27120.supportPattern`,
  `Papers.arxiv_2609_27120.mulEffective`,
  `Papers.arxiv_2609_27120.invEffective`,
  `Papers.arxiv_2609_27120.supportProportional_mul_cancel_left`: stratified Bayes-space
  structure on fixed forward support.
- `Papers.arxiv_2609_27120.dbci_determined_iff_isForwardDetermined`,
  `Papers.arxiv_2609_27120.reducibility_criterion_tfae`,
  `Papers.arxiv_2609_27120.dbci_determined_of_raw_iff`: Two-Boundary Reducibility Criterion.
- `Papers.arxiv_2609_27120.exists_isForwardDetermined_raw_not_determined`,
  `Papers.arxiv_2609_27120.exists_reducibility_nontrivial_witness`: raw vs. effective
  separation and non-vacuity witnesses.
- `Papers.arxiv_2609_27120.induced_factor_mem_ruleClass`,
  `Papers.arxiv_2609_27120.exists_linear_rules_not_closed_under_dbci`,
  `Papers.arxiv_2609_27120.exists_grouped_summary_breaks_reducibility`,
  `Papers.arxiv_2609_27120.exists_history_const_within_vs_across`,
  `Papers.arxiv_2609_27120.exists_abl_not_forwardDetermined`: scope, rule-class, history,
  and ABL separation theorems.

## Source correspondence

In `main.tex` (`arXiv:2609.27120v1`, Section 8):
- Setup (`P = \mathcal{C}[\pfwd]`): `dbciOperator_normalizeWeight_left`,
  `support_normalizeWeight_eq`, `sum_mul_normalizeWeight_pos_iff`.
- Definition 22 and Bayes-space discussion:
  `SupportProportional`, `supportPropSetoid`, `EffectiveBoundary`, `effectiveOfWeight`,
  `dbciOfEffective`, `effectiveOfOutput`, `TotalEffectiveBoundary`, `effectiveBoundary`,
  `totalDBCI`, `IsForwardDetermined`, `supportPattern`, `mulEffective`, `invEffective`,
  `supportProportional_mul_cancel_left`.
- Proposition 23: `dbci_determined_iff_isForwardDetermined`,
  `reducibility_criterion_tfae`, `exists_factor_dbci_iff_isForwardDetermined`,
  `dbci_determined_of_raw_iff`.
- Remark 24: `isForwardDetermined_of_raw_determined`,
  `exists_isForwardDetermined_raw_not_determined`.
- Remark 27: `isForwardDetermined_of_forward_derived`,
  `isForwardDetermined_of_model_fixed`, `isForwardDetermined_of_model_fixed_up_to_scale`,
  `exists_model_fixed_reweights_without_distinguishing_fibers`, `not_isForwardDetermined_iff`.
- Remark 28: `isForwardDetermined_of_injective`,
  `exists_grouped_summary_breaks_reducibility`.
- Remark 29: `induced_factor_mem_ruleClass`,
  `exists_linear_rules_not_closed_under_dbci`.
- Remark 30: `reducibility_at_time`,
  `exists_history_const_within_vs_across`.
- Remark 31: `isForwardDetermined_of_deterministic_terminal`,
  `exists_abl_not_forwardDetermined`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_27120

open ProbabilityTheory
open scoped BigOperators

private lemma isProbDist_fin2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsProbDist ![a, b] := by
  rw [isProbDist_iff, Fin.sum_univ_two]
  refine ⟨fun i ↦ ?_, hab⟩
  fin_cases i
  · exact ha
  · exact hb

section RawToNormalizedBridge

variable {X : Type*}

/-- Replacing the forward weight by its normalization `normalizeWeight pfwd` leaves `dbciOperator`
unchanged whenever `∑ y, pfwd y > 0`. -/
theorem dbciOperator_normalizeWeight_left [Fintype X] {pfwd pbwd : X → ℝ}
    (hsum : 0 < ∑ y : X, pfwd y) :
    dbciOperator (normalizeWeight pfwd) pbwd = dbciOperator pfwd pbwd := by
  have hnorm : normalizeWeight pfwd = fun x ↦ (∑ y : X, pfwd y)⁻¹ * pfwd x := by
    ext x
    rw [normalizeWeight_apply, div_eq_inv_mul]
  rw [hnorm]
  exact dbciOperator_smul_left (inv_pos.mpr hsum).ne' pfwd pbwd

/-- When `∑ y, w y ≠ 0`, `normalizeWeight w` has the exact same support as `w`. -/
@[simp]
theorem support_normalizeWeight_eq [Fintype X] {w : X → ℝ} (hsum : ∑ y : X, w y ≠ 0) :
    Function.support (normalizeWeight w) = Function.support w := by
  ext x
  simp only [Function.mem_support, normalizeWeight_apply, ne_eq, div_eq_zero_iff, hsum, or_false]

/-- For weights with `∑ y, pfwd y > 0`, `∑ y, normalizeWeight pfwd y * pbwd y > 0` holds if and
only if `∑ y, pfwd y * pbwd y > 0`. -/
theorem sum_mul_normalizeWeight_pos_iff [Fintype X] {pfwd pbwd : X → ℝ}
    (hsum : 0 < ∑ y : X, pfwd y) :
    0 < ∑ y : X, normalizeWeight pfwd y * pbwd y ↔ 0 < ∑ y : X, pfwd y * pbwd y := by
  have hrew : (∑ y : X, normalizeWeight pfwd y * pbwd y) =
      (∑ y : X, pfwd y * pbwd y) / ∑ y : X, pfwd y := by
    simp_rw [normalizeWeight_apply, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [hrew, div_pos_iff_of_pos_right hsum]

end RawToNormalizedBridge

section EffectiveBoundaryDef

variable {X : Type*}

/-- Equivalence relation `b ~_p b'` of positive proportionality restricted to `Function.support p`:
`∃ c > 0, ∀ x ∈ Function.support p, b x = c * b' x`. -/
@[expose]
def SupportProportional (p b b' : X → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Function.support p, b x = c * b' x

/-- Definitional unfolding of `SupportProportional`. -/
lemma supportProportional_def (p b b' : X → ℝ) :
    SupportProportional p b b' ↔ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Function.support p, b x = c * b' x :=
  Iff.rfl

/-- `SupportProportional p b b'` holds for itself. -/
lemma supportProportional_refl (p b : X → ℝ) : SupportProportional p b b :=
  ⟨1, zero_lt_one, fun _ _ ↦ (one_mul _).symm⟩

/-- `SupportProportional p` is symmetric. -/
lemma supportProportional_symm {p b b' : X → ℝ} (h : SupportProportional p b b') :
    SupportProportional p b' b := by
  obtain ⟨c, hc, hprop⟩ := h
  refine ⟨c⁻¹, inv_pos.mpr hc, fun x hx ↦ ?_⟩
  rw [hprop x hx, inv_mul_cancel_left₀ hc.ne']

/-- `SupportProportional p` is transitive. -/
lemma supportProportional_trans {p b₁ b₂ b₃ : X → ℝ}
    (h₁₂ : SupportProportional p b₁ b₂) (h₂₃ : SupportProportional p b₂ b₃) :
    SupportProportional p b₁ b₃ := by
  obtain ⟨c₁, hc₁, h1⟩ := h₁₂
  obtain ⟨c₂, hc₂, h2⟩ := h₂₃
  refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, fun x hx ↦ ?_⟩
  rw [h1 x hx, h2 x hx, mul_assoc]

/-- `SupportProportional p` is an equivalence relation on `X → ℝ`. -/
lemma equivalence_supportProportional (p : X → ℝ) : Equivalence (SupportProportional p) :=
  ⟨supportProportional_refl p, fun h ↦ supportProportional_symm h,
    fun h₁ h₂ ↦ supportProportional_trans h₁ h₂⟩

/-- Setoid of backward weights on `X` modulo `SupportProportional p`. -/
@[expose]
def supportPropSetoid (p : X → ℝ) : Setoid (X → ℝ) where
  r := SupportProportional p
  iseqv := equivalence_supportProportional p

/-- Quotient of backward weights modulo positive scalar rescaling on `Function.support p`. -/
@[expose]
def EffectiveBoundary (p : X → ℝ) : Type _ :=
  Quotient (supportPropSetoid p)

/-- Effective backward boundary class $\bar{b}$ of a weight `b` relative to `p`. -/
@[expose]
def effectiveOfWeight (p b : X → ℝ) : EffectiveBoundary p :=
  Quotient.mk (supportPropSetoid p) b

/-- Definitional unfolding of `effectiveOfWeight`. -/
lemma effectiveOfWeight_def (p b : X → ℝ) :
    effectiveOfWeight p b = Quotient.mk (supportPropSetoid p) b :=
  rfl

/-- Two weights have the same effective backward boundary class relative to `p` if and only if they
are positively proportional on `Function.support p`. -/
@[simp, grind =]
theorem effectiveOfWeight_eq_iff (p b b' : X → ℝ) :
    effectiveOfWeight p b = effectiveOfWeight p b' ↔ SupportProportional p b b' :=
  Quotient.eq (r := supportPropSetoid p)

/-- Positive scalar rescaling leaves `effectiveOfWeight` unchanged. -/
@[simp]
lemma effectiveOfWeight_smul_pos (p : X → ℝ) {c : ℝ} (hc : 0 < c) (b : X → ℝ) :
    effectiveOfWeight p (fun x ↦ c * b x) = effectiveOfWeight p b :=
  (effectiveOfWeight_eq_iff p _ b).mpr ⟨c, hc, fun _ _ ↦ rfl⟩

/-- Two weights agreeing on `Function.support p` define the same `effectiveOfWeight`. -/
lemma effectiveOfWeight_eq_of_eqOn {p b b' : X → ℝ} (h : Set.EqOn b b' (Function.support p)) :
    effectiveOfWeight p b = effectiveOfWeight p b' :=
  (effectiveOfWeight_eq_iff p b b').mpr ⟨1, zero_lt_one, fun x hx ↦ by rw [one_mul, h hx]⟩

/-- Total fiber space $\Sigma_{p : X \to \mathbb{R}} \mathcal{E}_p$ of forward boundaries paired
with their effective backward boundary class. -/
@[expose]
def TotalEffectiveBoundary (X : Type*) : Type _ :=
  Σ p : X → ℝ, EffectiveBoundary p

/-- Effective backward boundary map $\omega \mapsto (P(\omega), \bar{B}(\omega))$ on a case
family `Ω`. -/
@[expose]
def effectiveBoundary {Ω : Type*} (P B : Ω → X → ℝ) (ω : Ω) : TotalEffectiveBoundary X :=
  ⟨P ω, effectiveOfWeight (P ω) (B ω)⟩

/-- Definitional unfolding of `effectiveBoundary`. -/
lemma effectiveBoundary_def {Ω : Type*} (P B : Ω → X → ℝ) (ω : Ω) :
    effectiveBoundary P B ω = ⟨P ω, effectiveOfWeight (P ω) (B ω)⟩ :=
  rfl

/-- First projection of `effectiveBoundary P B ω` is `P ω`. -/
@[simp, grind =]
lemma effectiveBoundary_fst {Ω : Type*} (P B : Ω → X → ℝ) (ω : Ω) :
    (effectiveBoundary P B ω).1 = P ω :=
  rfl

private lemma sigma_effective_eq_iff {p₁ p₂ : X → ℝ} {b₁ b₂ : X → ℝ} (hp : p₁ = p₂) :
    (⟨p₁, effectiveOfWeight p₁ b₁⟩ : TotalEffectiveBoundary X) = ⟨p₂, effectiveOfWeight p₂ b₂⟩ ↔
      SupportProportional p₁ b₁ b₂ := by
  subst hp
  simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, effectiveOfWeight_eq_iff]

/-- Equality of `effectiveBoundary P B` at two cases characterizes equality of forward boundaries
and support proportionality of backward weights. -/
theorem effectiveBoundary_eq_iff {Ω : Type*} (P B : Ω → X → ℝ) (ω₁ ω₂ : Ω) :
    effectiveBoundary P B ω₁ = effectiveBoundary P B ω₂ ↔
      P ω₁ = P ω₂ ∧ SupportProportional (P ω₁) (B ω₁) (B ω₂) := by
  refine ⟨fun h ↦ ?_, fun ⟨hp, hprop⟩ ↦ (sigma_effective_eq_iff hp).mpr hprop⟩
  have hp : P ω₁ = P ω₂ := congrArg Sigma.fst h
  exact ⟨hp, (sigma_effective_eq_iff hp).mp h⟩

/-- A backward boundary family `B` is *forward-determined* relative to `P` on `Ω` if cases sharing
the same forward boundary carry support-proportional backward weights. -/
@[expose]
def IsForwardDetermined {Ω : Type*} (P B : Ω → X → ℝ) : Prop :=
  ∀ ω₁ ω₂ : Ω, P ω₁ = P ω₂ → SupportProportional (P ω₁) (B ω₁) (B ω₂)

/-- Definitional unfolding of `IsForwardDetermined`. -/
lemma isForwardDetermined_def {Ω : Type*} (P B : Ω → X → ℝ) :
    IsForwardDetermined P B ↔
      ∀ ω₁ ω₂ : Ω, P ω₁ = P ω₂ → SupportProportional (P ω₁) (B ω₁) (B ω₂) :=
  Iff.rfl

/-- `IsForwardDetermined P B` holds iff `effectiveBoundary P B` is constant on the fibers of `P`. -/
theorem isForwardDetermined_iff_effectiveBoundary_eq {Ω : Type*} (P B : Ω → X → ℝ) :
    IsForwardDetermined P B ↔
      ∀ ω₁ ω₂ : Ω, P ω₁ = P ω₂ → effectiveBoundary P B ω₁ = effectiveBoundary P B ω₂ := by
  refine ⟨fun h ω₁ ω₂ hp ↦ (effectiveBoundary_eq_iff P B ω₁ ω₂).mpr ⟨hp, h ω₁ ω₂ hp⟩,
    fun h ω₁ ω₂ hp ↦ ((effectiveBoundary_eq_iff P B ω₁ ω₂).mp (h ω₁ ω₂ hp)).2⟩

/-- `IsForwardDetermined P B` holds iff `effectiveOfWeight (P ω) (B ω)` factors through a
dependent function `h : ∀ p, EffectiveBoundary p`. -/
theorem isForwardDetermined_iff_exists_effective_factor {Ω : Type*} (P B : Ω → X → ℝ) :
    IsForwardDetermined P B ↔
      ∃ h : ∀ p : X → ℝ, EffectiveBoundary p, ∀ ω : Ω, effectiveOfWeight (P ω) (B ω) = h (P ω) := by
  classical
  refine ⟨fun hdet ↦ ?_, ?_⟩
  · refine ⟨fun p ↦ if hp : ∃ ω : Ω, P ω = p then
        effectiveOfWeight p (B hp.choose)
      else effectiveOfWeight p 0, fun ω ↦ ?_⟩
    have hex : ∃ ω' : Ω, P ω' = P ω := ⟨ω, rfl⟩
    dsimp only
    rw [dite_eq_left hex, effectiveOfWeight_eq_iff]
    exact hdet ω hex.choose hex.choose_spec.symm
  · rintro ⟨h, hfac⟩ ω₁ ω₂ hp
    rw [← effectiveOfWeight_eq_iff]
    have h1 := hfac ω₁
    have h2 := hfac ω₂
    rw [← hp] at h2
    exact h1.trans h2.symm

section BayesStratification

/-- Support pattern `Function.support p ∩ Function.support b` descended to `EffectiveBoundary p`,
indexing the Bayes-space strata of weights sharing the same active support. -/
@[expose]
def supportPattern (p : X → ℝ) : EffectiveBoundary p → Set X :=
  Quotient.lift (fun b ↦ Function.support p ∩ Function.support b) fun b b' ⟨c, hc, hprop⟩ ↦ by
    ext x
    simp only [Set.mem_inter_iff, Function.mem_support, ne_eq]
    constructor
    · rintro ⟨hpx, hbx⟩
      refine ⟨hpx, fun hb' ↦ hbx ?_⟩
      rw [hprop x hpx, hb', mul_zero]
    · rintro ⟨hpx, hb'⟩
      refine ⟨hpx, fun hbx ↦ hb' ?_⟩
      have h0 : c * b' x = 0 := (hprop x hpx).symm.trans hbx
      exact (mul_eq_zero.mp h0).resolve_left hc.ne'

/-- Support pattern of `effectiveOfWeight p b` is `Function.support p ∩ Function.support b`. -/
@[simp, grind =]
lemma supportPattern_effectiveOfWeight (p b : X → ℝ) :
    supportPattern p (effectiveOfWeight p b) = Function.support p ∩ Function.support b :=
  rfl

/-- Pointwise Bayes-space perturbation product on `EffectiveBoundary p`. -/
@[expose]
def mulEffective (p : X → ℝ) :
    EffectiveBoundary p → EffectiveBoundary p → EffectiveBoundary p :=
  Quotient.lift₂ (fun b₁ b₂ ↦ effectiveOfWeight p (fun x ↦ b₁ x * b₂ x))
    fun a₁ b₁ a₂ b₂ ⟨c₁, hc₁, h1⟩ ⟨c₂, hc₂, h2⟩ ↦ by
      rw [effectiveOfWeight_eq_iff]
      refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, fun x hx ↦ ?_⟩
      dsimp only
      rw [h1 x hx, h2 x hx]
      ring

/-- Evaluation of `mulEffective` on representatives. -/
@[simp, grind =]
lemma mulEffective_effectiveOfWeight (p b₁ b₂ : X → ℝ) :
    mulEffective p (effectiveOfWeight p b₁) (effectiveOfWeight p b₂) =
      effectiveOfWeight p (fun x ↦ b₁ x * b₂ x) :=
  rfl

/-- `mulEffective p` is commutative. -/
lemma mulEffective_comm (p : X → ℝ) (q₁ q₂ : EffectiveBoundary p) :
    mulEffective p q₁ q₂ = mulEffective p q₂ q₁ := by
  induction q₁ using Quotient.inductionOn with | _ b₁ =>
  induction q₂ using Quotient.inductionOn with | _ b₂ =>
  change effectiveOfWeight p (fun x ↦ b₁ x * b₂ x) = effectiveOfWeight p (fun x ↦ b₂ x * b₁ x)
  simp only [mul_comm]

/-- `mulEffective p` is associative. -/
lemma mulEffective_assoc (p : X → ℝ) (q₁ q₂ q₃ : EffectiveBoundary p) :
    mulEffective p (mulEffective p q₁ q₂) q₃ = mulEffective p q₁ (mulEffective p q₂ q₃) := by
  induction q₁ using Quotient.inductionOn with | _ b₁ =>
  induction q₂ using Quotient.inductionOn with | _ b₂ =>
  induction q₃ using Quotient.inductionOn with | _ b₃ =>
  change effectiveOfWeight p (fun x ↦ b₁ x * b₂ x * b₃ x) =
    effectiveOfWeight p (fun x ↦ b₁ x * (b₂ x * b₃ x))
  simp only [mul_assoc]

/-- Neutral class $x \mapsto 1$ in `EffectiveBoundary p`. -/
@[expose]
def unitEffective (p : X → ℝ) : EffectiveBoundary p :=
  effectiveOfWeight p (fun _ ↦ 1)

/-- `unitEffective p` is a left identity for `mulEffective p`. -/
@[simp]
lemma unitEffective_mul (p : X → ℝ) (q : EffectiveBoundary p) :
    mulEffective p (unitEffective p) q = q := by
  induction q using Quotient.inductionOn with | _ b =>
  change effectiveOfWeight p (fun x ↦ 1 * b x) = effectiveOfWeight p b
  simp only [one_mul]

/-- Pointwise reciprocal class $b \mapsto (x \mapsto b(x)^{-1})$ on `EffectiveBoundary p`. -/
@[expose]
def invEffective (p : X → ℝ) : EffectiveBoundary p → EffectiveBoundary p :=
  Quotient.lift (fun b ↦ effectiveOfWeight p (fun x ↦ (b x)⁻¹)) fun b b' ⟨c, hc, hprop⟩ ↦ by
    rw [effectiveOfWeight_eq_iff]
    refine ⟨c⁻¹, inv_pos.mpr hc, fun x hx ↦ ?_⟩
    dsimp only
    rw [hprop x hx, mul_inv]

/-- Evaluation of `invEffective` on representatives. -/
@[simp, grind =]
lemma invEffective_effectiveOfWeight (p b : X → ℝ) :
    invEffective p (effectiveOfWeight p b) = effectiveOfWeight p (fun x ↦ (b x)⁻¹) :=
  rfl

/-- On the full-support Bayes stratum
`supportPattern p (effectiveOfWeight p b) = Function.support p`, `invEffective` is the exact
multiplicative inverse for `mulEffective`. -/
lemma mulEffective_invEffective {p b : X → ℝ}
    (hfull : Function.support p ⊆ Function.support b) :
    mulEffective p (effectiveOfWeight p b) (invEffective p (effectiveOfWeight p b)) =
      unitEffective p := by
  rw [invEffective_effectiveOfWeight, mulEffective_effectiveOfWeight, unitEffective]
  refine effectiveOfWeight_eq_of_eqOn fun x hx ↦ ?_
  exact mul_inv_cancel₀ (Function.mem_support.mp (hfull hx))

/-- Left cancellation in the Bayes stratum of weights nonvanishing on `Function.support p`. -/
theorem supportProportional_mul_cancel_left {p a b₁ b₂ : X → ℝ}
    (ha : Function.support p ⊆ Function.support a) :
    SupportProportional p (fun x ↦ a x * b₁ x) (fun x ↦ a x * b₂ x) ↔
      SupportProportional p b₁ b₂ := by
  constructor
  · rintro ⟨c, hc, hprop⟩
    refine ⟨c, hc, fun x hx ↦ ?_⟩
    have hax : a x ≠ 0 := Function.mem_support.mp (ha hx)
    have hmul : a x * b₁ x = a x * (c * b₂ x) := by
      dsimp only at hprop
      rw [hprop x hx]
      ring
    exact mul_left_cancel₀ hax hmul
  · rintro ⟨c, hc, hprop⟩
    refine ⟨c, hc, fun x hx ↦ ?_⟩
    dsimp only
    rw [hprop x hx]
    ring

end BayesStratification

section FiniteOutcomeOperators

/-- Recovering the effective backward boundary from a DBCI output via $b(x) \propto d(x) / p(x)$ on
`Function.support p`. -/
@[expose]
def effectiveOfOutput (p d : X → ℝ) : EffectiveBoundary p :=
  effectiveOfWeight p (fun x ↦ d x / p x)

/-- Definitional unfolding of `effectiveOfOutput`. -/
lemma effectiveOfOutput_def (p d : X → ℝ) :
    effectiveOfOutput p d = effectiveOfWeight p (fun x ↦ d x / p x) :=
  rfl

variable [Fintype X]

/-- `dbciOperator p` respects `SupportProportional p`. -/
lemma dbciOperator_eq_of_supportProportional {p b b' : X → ℝ}
    (h : SupportProportional p b b') :
    dbciOperator p b = dbciOperator p b' := by
  obtain ⟨c, hc, hprop⟩ := h
  have hfun : (fun x : X ↦ p x * b x) = fun x : X ↦ c * (p x * b' x) := by
    ext x
    by_cases hpx : p x = 0
    · simp [hpx]
    · rw [hprop x (Function.mem_support.mpr hpx)]
      ring
  rw [dbciOperator_eq_normalizeWeight, hfun, normalizeWeight_smul hc.ne',
    ← dbciOperator_eq_normalizeWeight]

/-- DBCI operator descended to the effective backward boundary quotient `EffectiveBoundary p`. -/
@[expose]
def dbciOfEffective (p : X → ℝ) : EffectiveBoundary p → (X → ℝ) :=
  Quotient.lift (dbciOperator p) fun _ _ h ↦ dbciOperator_eq_of_supportProportional h

/-- Evaluation of `dbciOfEffective` on `effectiveOfWeight p b` recovers `dbciOperator p b`. -/
@[simp, grind =]
theorem dbciOfEffective_effectiveOfWeight (p b : X → ℝ) :
    dbciOfEffective p (effectiveOfWeight p b) = dbciOperator p b :=
  rfl

/-- Evaluation of `dbciOfEffective` on a pair `q : TotalEffectiveBoundary X`. -/
@[expose]
def totalDBCI (q : TotalEffectiveBoundary X) : X → ℝ :=
  dbciOfEffective q.1 q.2

/-- Evaluating `totalDBCI` at `effectiveBoundary P B ω` yields `dbciOperator (P ω) (B ω)`. -/
@[simp, grind =]
theorem totalDBCI_effectiveBoundary {Ω : Type*} (P B : Ω → X → ℝ) (ω : Ω) :
    totalDBCI (effectiveBoundary P B ω) = dbciOperator (P ω) (B ω) :=
  rfl

/-- Under `∑ y, p y * b y > 0`, `effectiveOfOutput p (dbciOperator p b)` recovers
`effectiveOfWeight p b`. -/
theorem effectiveOfOutput_dbciOperator {p b : X → ℝ} (hZ : 0 < ∑ y : X, p y * b y) :
    effectiveOfOutput p (dbciOperator p b) = effectiveOfWeight p b := by
  rw [effectiveOfOutput_def, effectiveOfWeight_eq_iff]
  refine ⟨(∑ y : X, p y * b y)⁻¹, inv_pos.mpr hZ, fun x hx ↦ ?_⟩
  have hpx : p x ≠ 0 := Function.mem_support.mp hx
  dsimp only
  rw [dbciOperator_apply, div_div, mul_comm (∑ y : X, p y * b y) (p x), ← div_div,
    mul_div_cancel_left₀ _ hpx, div_eq_inv_mul]

/-- Left-inverse property of `dbciOfEffective` and `effectiveOfOutput` on `dbciOperator p b`. -/
theorem dbciOfEffective_effectiveOfOutput {p b : X → ℝ} (hZ : 0 < ∑ y : X, p y * b y) :
    dbciOfEffective p (effectiveOfOutput p (dbciOperator p b)) = dbciOperator p b := by
  rw [effectiveOfOutput_dbciOperator hZ, dbciOfEffective_effectiveOfWeight]

/-- Two cases sharing the same forward boundary and DBCI output have equal `effectiveBoundary` under
strictly positive overlap. -/
theorem effectiveBoundary_eq_of_dbciOperator_eq {Ω : Type*} {P B : Ω → X → ℝ} {ω₁ ω₂ : Ω}
    (hP : P ω₁ = P ω₂)
    (hD : dbciOperator (P ω₁) (B ω₁) = dbciOperator (P ω₂) (B ω₂))
    (hZ₁ : 0 < ∑ y : X, P ω₁ y * B ω₁ y) (hZ₂ : 0 < ∑ y : X, P ω₂ y * B ω₂ y) :
    effectiveBoundary P B ω₁ = effectiveBoundary P B ω₂ := by
  rw [effectiveBoundary_eq_iff]
  refine ⟨hP, (effectiveOfWeight_eq_iff _ _ _).mp ?_⟩
  have h2 := effectiveOfOutput_dbciOperator hZ₂
  rw [← hP] at h2 hD
  rw [← effectiveOfOutput_dbciOperator hZ₁, hD, h2]

/-- For any normalized weight `d` supported inside `Function.support p`, `dbciOfEffective p
(effectiveOfOutput p d) = d`. -/
theorem dbciOfEffective_effectiveOfOutput_of_support_subset {p d : X → ℝ}
    (hsupp : Function.support d ⊆ Function.support p) (hsum : ∑ y : X, d y = 1) :
    dbciOfEffective p (effectiveOfOutput p d) = d := by
  rw [effectiveOfOutput_def, dbciOfEffective_effectiveOfWeight]
  ext x
  have hmul : ∀ y : X, p y * (d y / p y) = d y := fun y ↦ by
    by_cases hpy : p y = 0
    · have hdy : d y = 0 := by
        by_contra hd0
        exact absurd hpy (Function.mem_support.mp (hsupp (Function.mem_support.mpr hd0)))
      simp [hpy, hdy]
    · exact mul_div_cancel₀ _ hpy
  simp_rw [dbciOperator_apply, hmul, hsum, div_one]

/-- Canonical normalization of `b` supported on `Function.support p`:
$x \mapsto b(x) / \sum_{y \in \mathrm{supp}(p)} b(y)$ on `Function.support p`, and $0$ off it. -/
@[expose]
def normOnSupport (p b : X → ℝ) (x : X) : ℝ :=
  if p x = 0 then 0 else b x / ∑ y : X, if p y = 0 then 0 else b y

/-- Definitional unfolding of `normOnSupport`. -/
lemma normOnSupport_def (p b : X → ℝ) :
    normOnSupport p b =
      fun x ↦ if p x = 0 then 0 else b x / ∑ y : X, if p y = 0 then 0 else b y :=
  rfl

/-- Positive support-proportionality implies equality of `normOnSupport`. -/
lemma normOnSupport_eq_of_supportProportional {p b b' : X → ℝ} (h : SupportProportional p b b') :
    normOnSupport p b = normOnSupport p b' := by
  obtain ⟨c, hc, hprop⟩ := h
  have hterm : ∀ y : X, (if p y = 0 then 0 else b y) = c * (if p y = 0 then 0 else b' y) :=
    fun y ↦ by
      by_cases hpy : p y = 0
      · simp [hpy]
      · simp only [hpy, ↓reduceIte, hprop y (Function.mem_support.mpr hpy)]
  ext x
  simp only [normOnSupport_def]
  by_cases hpx : p x = 0
  · simp [hpx]
  · simp_rw [hterm]
    simp only [hpx, ↓reduceIte, ← Finset.mul_sum, hprop x (Function.mem_support.mpr hpx),
      mul_div_mul_left _ _ hc.ne']

/-- On nonnegative weights with strictly positive overlap with `p`, equality of `normOnSupport`
implies `SupportProportional`. -/
lemma supportProportional_of_normOnSupport_eq {p b b' : X → ℝ}
    (hb : ∀ x, 0 ≤ b x) (hb' : ∀ x, 0 ≤ b' x)
    (hZ : 0 < ∑ y : X, p y * b y) (hZ' : 0 < ∑ y : X, p y * b' y)
    (heq : normOnSupport p b = normOnSupport p b') :
    SupportProportional p b b' := by
  have hsum_pos : ∀ {w : X → ℝ}, (∀ x, 0 ≤ w x) → (0 < ∑ y : X, p y * w y) →
      0 < ∑ y : X, if p y = 0 then 0 else w y := fun {w} hw hZw ↦ by
    have hex : ∃ y : X, 0 < p y * w y := by
      by_contra hnone
      push Not at hnone
      exact hZw.not_ge (Finset.sum_nonpos fun y _ ↦ hnone y)
    obtain ⟨y₀, hy₀⟩ := hex
    have hpy₀ : p y₀ ≠ 0 := fun h0 ↦ by simp [h0] at hy₀
    have hwy₀ : 0 < w y₀ := by
      by_contra hle
      have h0 : w y₀ = 0 := le_antisymm (not_lt.mp hle) (hw y₀)
      simp [h0] at hy₀
    refine Finset.sum_pos' (fun y _ ↦ by split_ifs <;> [exact le_rfl; exact hw y])
      ⟨y₀, Finset.mem_univ y₀, by simpa [hpy₀] using hwy₀⟩
  have hS : 0 < ∑ y : X, if p y = 0 then 0 else b y := hsum_pos hb hZ
  have hS' : 0 < ∑ y : X, if p y = 0 then 0 else b' y := hsum_pos hb' hZ'
  refine ⟨(∑ y : X, if p y = 0 then 0 else b y) / (∑ y : X, if p y = 0 then 0 else b' y),
    div_pos hS hS', fun x hx ↦ ?_⟩
  have hpx : p x ≠ 0 := Function.mem_support.mp hx
  have hfx := congr_fun heq x
  simp only [normOnSupport_def, hpx, ↓reduceIte] at hfx
  rw [div_eq_div_iff hS.ne' hS'.ne'] at hfx
  rw [div_mul_eq_mul_div, eq_div_iff hS'.ne', mul_comm (∑ y : X, if p y = 0 then 0 else b y)]
  exact hfx

end FiniteOutcomeOperators

end EffectiveBoundaryDef

section TwoBoundaryReducibilityCriterion

variable {X Ω : Type*}

/-- **Proposition (Two-Boundary Reducibility Criterion)**: under minimal positive-overlap
domain conditions $Z(\omega) > 0$, `dbciOperator (P ω) (B ω)` is determined by `P ω` alone on
`Ω` if and only if `IsForwardDetermined P B`. -/
theorem dbci_determined_iff_isForwardDetermined [Fintype X] {P B : Ω → X → ℝ}
    (hZ : ∀ ω : Ω, 0 < ∑ y : X, P ω y * B ω y) :
    (∀ ω₁ ω₂ : Ω, P ω₁ = P ω₂ → dbciOperator (P ω₁) (B ω₁) = dbciOperator (P ω₂) (B ω₂)) ↔
      IsForwardDetermined P B := by
  constructor
  · intro hdet ω₁ ω₂ hP
    refine ⟨(∑ y : X, P ω₁ y * B ω₁ y) / (∑ y : X, P ω₂ y * B ω₂ y),
      div_pos (hZ ω₁) (hZ ω₂), fun x hx ↦ ?_⟩
    have hpx : P ω₁ x ≠ 0 := Function.mem_support.mp hx
    have hD := congr_fun (hdet ω₁ ω₂ hP) x
    simp only [dbciOperator_apply] at hD
    rw [div_eq_div_iff (hZ ω₁).ne' (hZ ω₂).ne'] at hD
    have hPx : P ω₂ x = P ω₁ x := congr_fun hP.symm x
    rw [hPx] at hD
    have hmul : P ω₁ x * (B ω₁ x * ∑ y : X, P ω₂ y * B ω₂ y) =
        P ω₁ x * (B ω₂ x * ∑ y : X, P ω₁ y * B ω₁ y) := by
      simpa only [mul_assoc] using hD
    have hEq := mul_left_cancel₀ hpx hmul
    rw [div_mul_eq_mul_div, eq_div_iff (hZ ω₂).ne', mul_comm (∑ y : X, P ω₁ y * B ω₁ y)]
    exact hEq
  · intro hdet ω₁ ω₂ hP
    have hprop := hdet ω₁ ω₂ hP
    rw [← dbciOfEffective_effectiveOfWeight, ← dbciOfEffective_effectiveOfWeight, hP]
    rw [hP] at hprop
    congr 1
    exact (effectiveOfWeight_eq_iff _ _ _).mpr hprop

/-- Five-way equivalence for the Two-Boundary Reducibility Criterion on an arbitrary case family
`Ω`: (i) fiberwise constancy of `D`, (ii) factorization `D = G ∘ P`, (iii) forward determination
of `B̄`, (iv) fiberwise constancy of `effectiveBoundary P B`, and (v) factorization of
`effectiveOfWeight` through a dependent section `h`. -/
theorem reducibility_criterion_tfae [Fintype X] {P B : Ω → X → ℝ}
    (hZ : ∀ ω : Ω, 0 < ∑ y : X, P ω y * B ω y) :
    List.TFAE
      [ ∀ ω₁ ω₂ : Ω, P ω₁ = P ω₂ → dbciOperator (P ω₁) (B ω₁) = dbciOperator (P ω₂) (B ω₂),
        ∃ G : (X → ℝ) → (X → ℝ), ∀ ω : Ω, dbciOperator (P ω) (B ω) = G (P ω),
        IsForwardDetermined P B,
        ∀ ω₁ ω₂ : Ω, P ω₁ = P ω₂ → effectiveBoundary P B ω₁ = effectiveBoundary P B ω₂,
        ∃ h : ∀ p : X → ℝ, EffectiveBoundary p, ∀ ω : Ω,
          effectiveOfWeight (P ω) (B ω) = h (P ω) ] := by
  classical
  tfae_have 1 ↔ 3 := dbci_determined_iff_isForwardDetermined hZ
  tfae_have 3 ↔ 4 := isForwardDetermined_iff_effectiveBoundary_eq P B
  tfae_have 3 ↔ 5 := isForwardDetermined_iff_exists_effective_factor P B
  tfae_have 1 → 2 := fun hdet ↦ by
    refine ⟨fun p ↦ if hp : ∃ ω : Ω, P ω = p then
        dbciOperator p (B hp.choose)
      else 0, fun ω ↦ ?_⟩
    have hex : ∃ ω' : Ω, P ω' = P ω := ⟨ω, rfl⟩
    dsimp only
    rw [dite_eq_left hex]
    have hD := hdet ω hex.choose hex.choose_spec.symm
    rwa [hex.choose_spec] at hD
  tfae_have 2 → 1 := by
    rintro ⟨G, hG⟩ ω₁ ω₂ hP
    rw [hG ω₁, hG ω₂, hP]
  tfae_finish

/-- Factorization characterization of `dbciOperator (P ω) (B ω)` through `P`. -/
theorem exists_factor_dbci_iff_isForwardDetermined [Fintype X] {P B : Ω → X → ℝ}
    (hZ : ∀ ω : Ω, 0 < ∑ y : X, P ω y * B ω y) :
    (∃ G : (X → ℝ) → (X → ℝ), ∀ ω : Ω, dbciOperator (P ω) (B ω) = G (P ω)) ↔
      IsForwardDetermined P B :=
  (reducibility_criterion_tfae hZ).out 2 3

/-- Raw-weight formulation of the Two-Boundary Reducibility Criterion for unnormalized forward
weights `pfwd` (`P ω = normalizeWeight (pfwd ω)`) and backward weights `pbwd` with positive
forward sums and positive overlap. -/
theorem dbci_determined_of_raw_iff [Fintype X] {pfwd pbwd : Ω → X → ℝ}
    (hsum : ∀ ω : Ω, 0 < ∑ y : X, pfwd ω y)
    (hZ : ∀ ω : Ω, 0 < ∑ y : X, pfwd ω y * pbwd ω y) :
    (∀ ω₁ ω₂ : Ω, normalizeWeight (pfwd ω₁) = normalizeWeight (pfwd ω₂) →
        dbciOperator (pfwd ω₁) (pbwd ω₁) = dbciOperator (pfwd ω₂) (pbwd ω₂)) ↔
      IsForwardDetermined (fun ω ↦ normalizeWeight (pfwd ω)) pbwd := by
  have hZnorm : ∀ ω : Ω, 0 < ∑ y : X, normalizeWeight (pfwd ω) y * pbwd ω y :=
    fun ω ↦ (sum_mul_normalizeWeight_pos_iff (hsum ω)).mpr (hZ ω)
  have heq : ∀ ω : Ω, dbciOperator (normalizeWeight (pfwd ω)) (pbwd ω) =
      dbciOperator (pfwd ω) (pbwd ω) :=
    fun ω ↦ dbciOperator_normalizeWeight_left (hsum ω)
  simpa only [heq] using dbci_determined_iff_isForwardDetermined hZnorm

/-- Non-vacuity witness for `TwoBoundaryReducibilityCriterion` on `Fin 3 → Fin 2 → ℝ`: two distinct
cases share `P 0 = P 1 ≠ P 2` with non-equal yet proportional backward weights `B 0 ≠ B 1` on a
nontrivial fiber and a distinct forward boundary `P 2` with an incompatible effective backward
boundary, satisfying all reducibility equivalences with a nontrivial forward factor `G`. -/
theorem exists_reducibility_nontrivial_witness :
    ∃ (P B : Fin 3 → Fin 2 → ℝ) (G : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      (∀ ω, IsProbDist (P ω)) ∧ (∀ ω x, 0 < P ω x) ∧ (∀ ω x, 0 < B ω x) ∧
        (∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y) ∧
        P 0 = P 1 ∧ P 0 ≠ P 2 ∧ B 0 ≠ B 1 ∧
        IsForwardDetermined P B ∧ (∀ ω, dbciOperator (P ω) (B ω) = G (P ω)) ∧
        G (P 0) ≠ P 0 ∧ G (P 0) ≠ G (P 2) := by
  let p₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let p₂ : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  let b₀ : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  let b₁ : Fin 2 → ℝ := ![1, 2]
  let b₂ : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  let P : Fin 3 → Fin 2 → ℝ := ![p₀, p₀, p₂]
  let B : Fin 3 → Fin 2 → ℝ := ![b₀, b₁, b₂]
  have hp₀ : IsProbDist p₀ := isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hp₂ : IsProbDist p₂ := isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hP_prob : ∀ ω : Fin 3, IsProbDist (P ω) := fun ω ↦ by
    fin_cases ω
    exacts [hp₀, hp₀, hp₂]
  have hP_pos : ∀ ω : Fin 3, ∀ x : Fin 2, 0 < P ω x := fun ω x ↦ by
    fin_cases ω <;> fin_cases x <;> norm_num [P, p₀, p₂]
  have hB_pos : ∀ ω : Fin 3, ∀ x : Fin 2, 0 < B ω x := fun ω x ↦ by
    fin_cases ω <;> fin_cases x <;> norm_num [B, b₀, b₁, b₂]
  have hZ : ∀ ω : Fin 3, 0 < ∑ y : Fin 2, P ω y * B ω y := fun ω ↦
    Finset.sum_pos (fun y _ ↦ mul_pos (hP_pos ω y) (hB_pos ω y)) Finset.univ_nonempty
  have hP01 : P 0 = P 1 := rfl
  have hP02 : P 0 ≠ P 2 := fun h ↦ by
    have h0 := congr_fun h 0
    norm_num [P, p₀, p₂] at h0
  have hB01 : B 0 ≠ B 1 := fun h ↦ by
    have h0 := congr_fun h 0
    norm_num [B, b₀, b₁] at h0
  have hdet : IsForwardDetermined P B := fun ω₁ ω₂ hP ↦ by
    fin_cases ω₁ <;> fin_cases ω₂
    · exact supportProportional_refl _ _
    · exact ⟨1 / 3, by norm_num, fun x _ ↦ by fin_cases x <;> norm_num [B, b₀, b₁]⟩
    · exact absurd hP hP02
    · exact ⟨3, by norm_num, fun x _ ↦ by fin_cases x <;> norm_num [B, b₀, b₁]⟩
    · exact supportProportional_refl _ _
    · exact absurd hP hP02
    · exact absurd hP.symm hP02
    · exact absurd hP.symm hP02
    · exact supportProportional_refl _ _
  obtain ⟨G, hG⟩ := (exists_factor_dbci_iff_isForwardDetermined hZ).mpr hdet
  have hGP0_ne : G (P 0) ≠ P 0 := fun h ↦ by
    rw [← hG 0] at h
    have h0 := congr_fun h 0
    norm_num [P, B, p₀, b₀, dbciOperator_apply, Fin.sum_univ_two] at h0
  have hGP02_ne : G (P 0) ≠ G (P 2) := fun h ↦ by
    rw [← hG 0, ← hG 2] at h
    have h0 := congr_fun h 0
    norm_num [P, B, p₀, p₂, b₀, b₂, dbciOperator_apply, Fin.sum_univ_two] at h0
  exact ⟨P, B, G, hP_prob, hP_pos, hB_pos, hZ, hP01, hP02, hB01, hdet, hG, hGP0_ne, hGP02_ne⟩

end TwoBoundaryReducibilityCriterion

section EffectiveNecessaryRemark

/-- Forward determination of the raw backward weight `B` suffices for `IsForwardDetermined P B`. -/
theorem isForwardDetermined_of_raw_determined {X Ω : Type*} {P B : Ω → X → ℝ}
    (hraw : ∀ ω₁ ω₂ : Ω, P ω₁ = P ω₂ → B ω₁ = B ω₂) :
    IsForwardDetermined P B := fun ω₁ ω₂ hP ↦ by
  rw [hraw ω₁ ω₂ hP]
  exact supportProportional_refl _ _

/-- **Converse failure for raw weights** (`b` vs. `7b`): two cases can share a strictly positive
forward probability distribution `P` and have the same DBCI output (`IsForwardDetermined P B`
holds), while the raw backward weights $b$ and $7b$ differ. -/
theorem exists_isForwardDetermined_raw_not_determined :
    ∃ (P B : Bool → Fin 2 → ℝ),
      (∀ ω, IsProbDist (P ω)) ∧ (∀ ω x, 0 < P ω x) ∧ (∀ ω x, 0 < B ω x) ∧
        (∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y) ∧
        IsForwardDetermined P B ∧
        (∀ ω₁ ω₂, P ω₁ = P ω₂ → dbciOperator (P ω₁) (B ω₁) = dbciOperator (P ω₂) (B ω₂)) ∧
        (P false = P true ∧ B false ≠ B true) := by
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let b : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  let P : Bool → Fin 2 → ℝ := fun _ ↦ p
  let B : Bool → Fin 2 → ℝ := fun ω x ↦ if ω then 7 * b x else b x
  have hp_pos : ∀ x : Fin 2, 0 < p x := fun x ↦ by fin_cases x <;> norm_num [p]
  have hp_prob : IsProbDist p :=
    isProbDist_fin2 (hp_pos 0).le (hp_pos 1).le (by norm_num [p])
  have hb_pos : ∀ x : Fin 2, 0 < b x := fun x ↦ by fin_cases x <;> norm_num [b]
  have hB_pos : ∀ ω x, 0 < B ω x := fun ω x ↦ by
    cases ω
    · exact hb_pos x
    · exact mul_pos (by norm_num) (hb_pos x)
  have hZ : ∀ ω : Bool, 0 < ∑ y : Fin 2, P ω y * B ω y := fun ω ↦
    Finset.sum_pos (fun y _ ↦ mul_pos (hp_pos y) (hB_pos ω y)) Finset.univ_nonempty
  have hdet : IsForwardDetermined P B := fun ω₁ ω₂ _ ↦ by
    cases ω₁ <;> cases ω₂
    · exact supportProportional_refl _ _
    · exact ⟨1 / 7, by norm_num, fun x _ ↦ by simp [B]⟩
    · exact ⟨7, by norm_num, fun x _ ↦ by simp [B]⟩
    · exact supportProportional_refl _ _
  have hne : B false ≠ B true := fun h ↦ by
    have h0 := congr_fun h 0
    norm_num [B, b] at h0
  exact ⟨P, B, fun _ ↦ hp_prob, fun _ ↦ hp_pos, hB_pos, hZ, hdet,
    (dbci_determined_iff_isForwardDetermined hZ).mpr hdet, rfl, hne⟩

end EffectiveNecessaryRemark

section BoundaryClassification

variable {X Ω : Type*}

/-- **Remark (Boundary classification — forward-derived)**: if the backward weight is computed from
the forward boundary (`B ω = f (P ω)`), then `IsForwardDetermined P B` holds. -/
theorem isForwardDetermined_of_forward_derived {P B : Ω → X → ℝ} (f : (X → ℝ) → (X → ℝ))
    (hB : ∀ ω : Ω, B ω = f (P ω)) :
    IsForwardDetermined P B :=
  isForwardDetermined_of_raw_determined fun ω₁ ω₂ hP ↦ by rw [hB ω₁, hB ω₂, hP]

/-- **Remark (Boundary classification — model-fixed)**: a constant backward weight `B ω = b₀` across
all cases in `Ω` is automatically forward-determined. -/
theorem isForwardDetermined_of_model_fixed {P B : Ω → X → ℝ} (b₀ : X → ℝ)
    (hB : ∀ ω : Ω, B ω = b₀) :
    IsForwardDetermined P B :=
  isForwardDetermined_of_forward_derived (fun _ ↦ b₀) hB

/-- A backward boundary that agrees with a fixed reference `b₀` up to a case-dependent positive
scale on `Function.support (P ω)` is forward-determined. -/
theorem isForwardDetermined_of_model_fixed_up_to_scale {P B : Ω → X → ℝ} (b₀ : X → ℝ)
    (hB : ∀ ω : Ω, SupportProportional (P ω) (B ω) b₀) :
    IsForwardDetermined P B := fun ω₁ ω₂ hP ↦ by
  have h1 := hB ω₁
  have h2 := hB ω₂
  rw [← hP] at h2
  exact supportProportional_trans h1 (supportProportional_symm h2)

/-- A model-fixed backward boundary (`B ω = b₀`) is forward-determined and therefore adds no
distinctions within a fiber of `P`, while still reweighting individual forward distributions and
distinguishing distinct forward inputs. -/
theorem exists_model_fixed_reweights_without_distinguishing_fibers :
    ∃ (P B : Bool → Fin 2 → ℝ) (b₀ : Fin 2 → ℝ),
      (∀ ω, IsProbDist (P ω)) ∧ (∀ ω, B ω = b₀) ∧ (∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y) ∧
        IsForwardDetermined P B ∧
        (∀ ω₁ ω₂, P ω₁ = P ω₂ → dbciOperator (P ω₁) (B ω₁) = dbciOperator (P ω₂) (B ω₂)) ∧
        dbciOperator (P false) (B false) ≠ P false ∧
        P false ≠ P true ∧
        dbciOperator (P false) (B false) ≠ dbciOperator (P true) (B true) := by
  let p₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let p₁ : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  let b₀ : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  let P : Bool → Fin 2 → ℝ := fun ω ↦ if ω then p₁ else p₀
  let B : Bool → Fin 2 → ℝ := fun _ ↦ b₀
  have hp₀ : IsProbDist p₀ := isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hp₁ : IsProbDist p₁ := isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hP_prob : ∀ ω, IsProbDist (P ω) := fun ω ↦ by cases ω; exacts [hp₀, hp₁]
  have hZ : ∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y := fun ω ↦ by
    rw [Fin.sum_univ_two]
    cases ω <;> norm_num [P, B, p₀, p₁, b₀]
  have hdet : IsForwardDetermined P B := isForwardDetermined_of_model_fixed b₀ fun _ ↦ rfl
  refine ⟨P, B, b₀, hP_prob, fun _ ↦ rfl, hZ, hdet,
    (dbci_determined_iff_isForwardDetermined hZ).mpr hdet, ?_, ?_, ?_⟩
  · intro heq
    have h0 := congr_fun heq 0
    norm_num [P, B, p₀, b₀, dbciOperator_apply, Fin.sum_univ_two] at h0
  · intro heq
    have h0 := congr_fun heq 0
    norm_num [P, p₀, p₁] at h0
  · intro heq
    have h0 := congr_fun heq 0
    norm_num [P, B, p₀, p₁, b₀, dbciOperator_apply, Fin.sum_univ_two] at h0

/-- Characterization of non-forward-determined backward boundaries by the existence of a pair of
cases sharing the same forward boundary with non-proportional backward weights on its support. -/
theorem not_isForwardDetermined_iff (P B : Ω → X → ℝ) :
    ¬ IsForwardDetermined P B ↔
      ∃ ω₁ ω₂ : Ω, P ω₁ = P ω₂ ∧ ¬ SupportProportional (P ω₁) (B ω₁) (B ω₂) := by
  rw [isForwardDetermined_def]
  push Not
  rfl

end BoundaryClassification

section SeparatingPower

variable {X Ω : Type*}

/-- **Remark (Separating power)**: when `P` is injective on `Ω`, every fiber of `P` is a
singleton and `IsForwardDetermined P B` holds vacuously for every `B`. -/
theorem isForwardDetermined_of_injective {P : Ω → X → ℝ} (B : Ω → X → ℝ)
    (hinj : Function.Injective P) :
    IsForwardDetermined P B := fun ω₁ ω₂ hP ↦ by
  rw [hinj hP]
  exact supportProportional_refl _ _

/-- **Summary recomputation vs. grouping**: replacing `P` by a summary `Ptilde` and recomputing
`Dtilde = dbciOperator (Ptilde ω) (B ω)` preserves the Two-Boundary Reducibility Criterion for
`(Ptilde, B)`, whereas merely grouping the original inputs `(P, D)` under `Ptilde` can break the
equivalence even when `P` is injective on `Ω`. -/
theorem exists_grouped_summary_breaks_reducibility :
    ∃ (P B Ptilde : Bool → Fin 2 → ℝ),
      Function.Injective P ∧ (∀ ω, IsProbDist (P ω)) ∧ (∀ ω, IsProbDist (Ptilde ω)) ∧
        (∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y) ∧
        (∀ ω, 0 < ∑ y : Fin 2, Ptilde ω y * B ω y) ∧
        ((∀ ω₁ ω₂, Ptilde ω₁ = Ptilde ω₂ →
            dbciOperator (Ptilde ω₁) (B ω₁) = dbciOperator (Ptilde ω₂) (B ω₂)) ↔
          IsForwardDetermined Ptilde B) ∧
        (∀ ω₁ ω₂, Ptilde ω₁ = Ptilde ω₂ →
          dbciOperator (P ω₁) (B ω₁) = dbciOperator (P ω₂) (B ω₂)) ∧
        ¬ IsForwardDetermined Ptilde B ∧
        dbciOperator (Ptilde false) (B false) ≠ dbciOperator (Ptilde true) (B true) := by
  let P : Bool → Fin 2 → ℝ := fun ω ↦ if ω then ![3 / 4, 1 / 4] else ![1 / 4, 3 / 4]
  let B : Bool → Fin 2 → ℝ := fun ω ↦ if ω then ![1, 3] else ![3, 1]
  let Ptilde : Bool → Fin 2 → ℝ := fun _ ↦ ![1 / 2, 1 / 2]
  have hinj : Function.Injective P := fun ω₁ ω₂ heq ↦ by
    cases ω₁ <;> cases ω₂
    · rfl
    · have h0 := congr_fun heq 0; norm_num [P] at h0
    · have h0 := congr_fun heq 0; norm_num [P] at h0
    · rfl
  have hP_prob : ∀ ω, IsProbDist (P ω) := fun ω ↦ by
    cases ω <;> exact isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hPt_prob : ∀ ω, IsProbDist (Ptilde ω) := fun _ ↦
    isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hZ : ∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y := fun ω ↦ by
    rw [Fin.sum_univ_two]
    cases ω <;> norm_num [P, B]
  have hZt : ∀ ω, 0 < ∑ y : Fin 2, Ptilde ω y * B ω y := fun ω ↦ by
    rw [Fin.sum_univ_two]
    cases ω <;> norm_num [Ptilde, B]
  have hD_const : ∀ ω₁ ω₂, Ptilde ω₁ = Ptilde ω₂ →
      dbciOperator (P ω₁) (B ω₁) = dbciOperator (P ω₂) (B ω₂) := fun ω₁ ω₂ _ ↦ by
    ext x
    cases ω₁ <;> cases ω₂ <;> fin_cases x <;>
      norm_num [P, B, dbciOperator_apply, Fin.sum_univ_two]
  have hnot : ¬ IsForwardDetermined Ptilde B := fun hdet ↦ by
    obtain ⟨c, hc, hprop⟩ := hdet false true rfl
    have h0 := hprop 0 (by norm_num [Ptilde])
    have h1 := hprop 1 (by norm_num [Ptilde])
    simp only [B, Bool.false_eq_true, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    linarith
  have hDtilde_ne : dbciOperator (Ptilde false) (B false) ≠
      dbciOperator (Ptilde true) (B true) := fun heq ↦ by
    have h0 := congr_fun heq 0
    norm_num [Ptilde, B, dbciOperator_apply, Fin.sum_univ_two] at h0
  exact ⟨P, B, Ptilde, hinj, hP_prob, hPt_prob, hZ, hZt,
    dbci_determined_iff_isForwardDetermined hZt, hD_const, hnot, hDtilde_ne⟩

end SeparatingPower

section ImpossibilityResults

/-- **Remark (Impossibility rule-class membership)**: if a rule class `C` on `X → ℝ` contains the
identity, contains a backward-weight map `h` representing the effective backward boundary
`effectiveOfWeight (P ω) (B ω) = effectiveOfWeight (P ω) (h (P ω))`, and is closed under
pointwise DBCI products, then the induced forward factor `G` with `D(ω) = G(P(ω))` belongs to
`C`. -/
theorem induced_factor_mem_ruleClass {X Ω : Type*} [Fintype X]
    {P B : Ω → X → ℝ} (C : Set ((X → ℝ) → (X → ℝ)))
    (hid : (id : (X → ℝ) → (X → ℝ)) ∈ C)
    (h : (X → ℝ) → (X → ℝ)) (hh : h ∈ C)
    (hclosed : ∀ f ∈ C, ∀ g ∈ C, (fun p ↦ dbciOperator (f p) (g p)) ∈ C)
    (hfac : ∀ ω : Ω, effectiveOfWeight (P ω) (B ω) = effectiveOfWeight (P ω) (h (P ω))) :
    ∃ G ∈ C, ∀ ω : Ω, dbciOperator (P ω) (B ω) = G (P ω) := by
  refine ⟨fun p ↦ dbciOperator (id p) (h p), hclosed id hid h hh, fun ω ↦ ?_⟩
  rw [← dbciOfEffective_effectiveOfWeight, hfac ω, dbciOfEffective_effectiveOfWeight]
  rfl

/-- **Linear rule classes are not closed under DBCI**: taking the full positive simplex on `Fin 2`,
the forward-derived map `h = id` is `ℝ`-linear, hence `IsForwardDetermined`, yet the induced map
`P ↦ dbciOperator P (h P)` coincides with no `ℝ`-linear map on `Fin 2 → ℝ`. -/
theorem exists_linear_rules_not_closed_under_dbci :
    let Ω := {p : Fin 2 → ℝ // IsProbDist p ∧ ∀ x, 0 < p x}
    let P : Ω → Fin 2 → ℝ := fun ω ↦ ω.1
    let h : (Fin 2 → ℝ) → (Fin 2 → ℝ) := id
    let B : Ω → Fin 2 → ℝ := fun ω ↦ h (P ω)
    IsLinearMap ℝ h ∧ IsForwardDetermined P B ∧
      ¬ ∃ G : (Fin 2 → ℝ) → (Fin 2 → ℝ), IsLinearMap ℝ G ∧
        ∀ ω : Ω, dbciOperator (P ω) (B ω) = G (P ω) := by
  intro Ω P h B
  refine ⟨(LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).isLinear,
    isForwardDetermined_of_forward_derived h fun _ ↦ rfl, ?_⟩
  rintro ⟨G, hG, hfac⟩
  let p₁ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let p₂ : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  let p₃ : Fin 2 → ℝ := (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂
  have hp₁_pos : ∀ x, 0 < p₁ x := fun x ↦ by fin_cases x <;> norm_num [p₁]
  have hp₂_pos : ∀ x, 0 < p₂ x := fun x ↦ by fin_cases x <;> norm_num [p₂]
  have hp₃_pos : ∀ x, 0 < p₃ x := fun x ↦ by
    fin_cases x <;> simp [p₃, p₁, p₂] <;> norm_num
  have hp₁ : IsProbDist p₁ := isProbDist_fin2 (hp₁_pos 0).le (hp₁_pos 1).le (by norm_num [p₁])
  have hp₂ : IsProbDist p₂ := isProbDist_fin2 (hp₂_pos 0).le (hp₂_pos 1).le (by norm_num [p₂])
  have hp₃ : IsProbDist p₃ := by
    rw [isProbDist_iff, Fin.sum_univ_two]
    refine ⟨Fin.forall_fin_two.mpr ⟨(hp₃_pos 0).le, (hp₃_pos 1).le⟩, ?_⟩
    simp [p₃, p₁, p₂]; norm_num
  let ω₁ : Ω := ⟨p₁, hp₁, hp₁_pos⟩
  let ω₂ : Ω := ⟨p₂, hp₂, hp₂_pos⟩
  let ω₃ : Ω := ⟨p₃, hp₃, hp₃_pos⟩
  have hlin : G p₃ = (1 / 2 : ℝ) • G p₁ + (1 / 2 : ℝ) • G p₂ := by
    change G ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) = _
    rw [hG.map_add, hG.map_smul, hG.map_smul]
  have h1 := hfac ω₁
  have h2 := hfac ω₂
  have h3 := hfac ω₃
  have h3_0 := congr_fun h3 0
  have hlin_0 := congr_fun hlin 0
  have h1_0 := congr_fun h1 0
  have h2_0 := congr_fun h2 0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hlin_0
  rw [← h1_0, ← h2_0, ← h3_0] at hlin_0
  simp only [P, B, h, ω₁, ω₂, ω₃, id_eq, dbciOperator_apply, Fin.sum_univ_two] at hlin_0
  have hp₃_0 : p₃ 0 = 5 / 12 := by simp [p₃, p₁, p₂]; norm_num
  have hp₃_1 : p₃ 1 = 7 / 12 := by simp [p₃, p₁, p₂]; norm_num
  rw [hp₃_0, hp₃_1] at hlin_0
  norm_num [p₁, p₂] at hlin_0

end ImpossibilityResults

section ScopeLimitsAndCriterionPurpose

/-- **Remark (Time-indexed histories)**: at each fixed time `t`, the Two-Boundary Reducibility
Criterion applies unchanged to `(P t, B t)` under positive overlap. -/
theorem reducibility_at_time {T X H : Type*} [Fintype X]
    (P B : T → H → X → ℝ) (hZ : ∀ t : T, ∀ h : H, 0 < ∑ y : X, P t h y * B t h y)
    (t : T) :
    (∀ h₁ h₂ : H, P t h₁ = P t h₂ →
        dbciOperator (P t h₁) (B t h₁) = dbciOperator (P t h₂) (B t h₂)) ↔
      IsForwardDetermined (P t) (B t) :=
  dbci_determined_iff_isForwardDetermined (hZ t)

/-- **Constancy within vs. across histories**: a backward boundary retained constantly within each
history `h` can distinguish two histories sharing the same current forward state `P t h`, whereas a
boundary shared across all histories is forward-determined at every time `t` while still
reweighting an evolving forward state under `iterDBCI`. -/
theorem exists_history_const_within_vs_across :
    (∃ (P B : ℕ → Bool → Fin 2 → ℝ),
      (∀ t h, 0 < ∑ y : Fin 2, P t h y * B t h y) ∧
      (∀ t h, B t h = B 0 h) ∧
      P 1 false = P 1 true ∧ ¬ IsForwardDetermined (P 1) (B 1) ∧
      dbciOperator (P 1 false) (B 1 false) ≠ dbciOperator (P 1 true) (B 1 true)) ∧
    (∃ (P B : ℕ → Bool → Fin 2 → ℝ) (b₀ : Fin 2 → ℝ),
      (∀ t h, B t h = b₀) ∧
      (∀ t h, IsProbDist (P t h)) ∧
      (∀ t h, P (t + 1) h = iterDBCI b₀ (P t h)) ∧
      (∀ t, IsForwardDetermined (P t) (B t)) ∧
      P 1 false ≠ P 0 false) := by
  refine ⟨?_, ?_⟩
  · let P : ℕ → Bool → Fin 2 → ℝ := fun _ _ ↦ ![1 / 2, 1 / 2]
    let B : ℕ → Bool → Fin 2 → ℝ := fun _ h ↦ if h then ![1 / 3, 2 / 3] else ![2 / 3, 1 / 3]
    have hZ : ∀ t h, 0 < ∑ y : Fin 2, P t h y * B t h y := fun t h ↦ by
      rw [Fin.sum_univ_two]
      cases h <;> norm_num [P, B]
    have hnot : ¬ IsForwardDetermined (P 1) (B 1) := fun hdet ↦ by
      obtain ⟨c, hc, hprop⟩ := hdet false true rfl
      have h0 := hprop 0 (by norm_num [P])
      have h1 := hprop 1 (by norm_num [P])
      simp only [B, Bool.false_eq_true, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      linarith
    have hne : dbciOperator (P 1 false) (B 1 false) ≠ dbciOperator (P 1 true) (B 1 true) :=
      fun heq ↦ by
        have h0 := congr_fun heq 0
        norm_num [P, B, dbciOperator_apply, Fin.sum_univ_two] at h0
    exact ⟨P, B, hZ, fun _ _ ↦ rfl, rfl, hnot, hne⟩
  · let b₀ : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let P : ℕ → Bool → Fin 2 → ℝ := fun t h ↦
      (iterDBCI b₀)^[t] (if h then ![1 / 3, 2 / 3] else ![1 / 2, 1 / 2])
    let B : ℕ → Bool → Fin 2 → ℝ := fun _ _ ↦ b₀
    have hb₀ : ∀ x : Fin 2, 0 < b₀ x := fun x ↦ by fin_cases x <;> norm_num [b₀]
    have hP0 : ∀ h : Bool, IsProbDist (if h then ![1 / 3, 2 / 3] else ![1 / 2, 1 / 2]) :=
      fun h ↦ by cases h <;> exact isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num)
    have hne : P 1 false ≠ P 0 false := fun heq ↦ by
      have h0 := congr_fun heq 0
      simp only [P, Function.iterate_one, Function.iterate_zero, id_eq, Bool.false_eq_true,
        ↓reduceIte, iterDBCI_apply, Fin.sum_univ_two, b₀,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0
      norm_num at h0
    exact ⟨P, B, b₀, fun _ _ ↦ rfl, fun t h ↦ isProbDist_iterDBCI_iterate (hP0 h) hb₀ t,
      fun t h ↦ Function.iterate_succ_apply' _ _ _,
      fun t ↦ isForwardDetermined_of_model_fixed b₀ fun _ ↦ rfl, hne⟩

/-- **Deterministic terminal dynamics**: when the forward distribution `P ω` determines the initial
state `ψ ω` and the backward boundary arises deterministically via `U (ψ ω)`, `IsForwardDetermined
P B` holds automatically. -/
theorem isForwardDetermined_of_deterministic_terminal {X H Ω : Type*} [Fintype X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (b : OrthonormalBasis X ℂ H)
    (P : Ω → X → ℝ) (ψ : Ω → H) (U : H → H)
    (hinit : ∀ ω₁ ω₂ : Ω, P ω₁ = P ω₂ → ψ ω₁ = ψ ω₂) :
    IsForwardDetermined P (fun ω ↦ bornProbBasis b (U (ψ ω))) :=
  isForwardDetermined_of_raw_determined fun ω₁ ω₂ hP ↦ by rw [hinit ω₁ ω₂ hP]

/-- **Post-selected quantum ABL family is not forward-determined** (Remark 31): even for a fixed
completely specified normalized pure initial state $\psi$ on $\mathbb{C}^2$ (so the forward Born
distribution $P$ is constant), varying the post-selected normalized pure state $\phi(\omega)$
produces positive overlap and distinct rank-one ABL outcomes, violating `IsForwardDetermined`. -/
theorem exists_abl_not_forwardDetermined :
    let b := EuclideanSpace.basisFun (Fin 2) ℂ
    ∃ (ψ : EuclideanSpace ℂ (Fin 2)) (φ : Bool → EuclideanSpace ℂ (Fin 2)),
      QuantumInformation.IsNormalizedState ψ ∧
        (∀ ω, QuantumInformation.IsNormalizedState (φ ω)) ∧
        (∀ ω, 0 < ∑ x : Fin 2, bornProbBasis b ψ x * bornProbBasis b (φ ω) x) ∧
        bornProbBasis b ψ = bornProbBasis b ψ ∧
        ¬ IsForwardDetermined (fun _ : Bool ↦ bornProbBasis b ψ)
          (fun ω ↦ bornProbBasis b (φ ω)) ∧
        ablPureProb (rankOneMeasurement b) ψ (φ false) ≠
          ablPureProb (rankOneMeasurement b) ψ (φ true) := by
  intro b
  let ψ : EuclideanSpace ℂ (Fin 2) := phaseState b (fun _ ↦ 0) ![1 / 2, 1 / 2]
  let φ : Bool → EuclideanSpace ℂ (Fin 2) := fun ω ↦
    phaseState b (fun _ ↦ 0) (if ω then ![3 / 4, 1 / 4] else ![1 / 4, 3 / 4])
  have hpψ : IsProbDist (![1 / 2, 1 / 2] : Fin 2 → ℝ) :=
    isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hpφ : ∀ ω : Bool,
      IsProbDist (if ω then (![3 / 4, 1 / 4] : Fin 2 → ℝ) else ![1 / 4, 3 / 4]) := fun ω ↦ by
    cases ω <;> exact isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hBψ : bornProbBasis b ψ = ![1 / 2, 1 / 2] :=
    bornProbBasis_phaseState b (fun _ ↦ 0) hpψ.nonneg
  have hBφ : ∀ ω : Bool,
      bornProbBasis b (φ ω) = if ω then ![3 / 4, 1 / 4] else ![1 / 4, 3 / 4] := fun ω ↦
    bornProbBasis_phaseState b (fun _ ↦ 0) (hpφ ω).nonneg
  have hZ : ∀ ω : Bool, 0 < ∑ x : Fin 2, bornProbBasis b ψ x * bornProbBasis b (φ ω) x :=
    fun ω ↦ by
      rw [hBψ, hBφ ω, Fin.sum_univ_two]
      cases ω <;> norm_num
  have hne : ablPureProb (rankOneMeasurement b) ψ (φ false) ≠
      ablPureProb (rankOneMeasurement b) ψ (φ true) := fun heq ↦ by
    rw [ablPureProb_rankOneMeasurement, ablPureProb_rankOneMeasurement,
      hBψ, hBφ false, hBφ true] at heq
    have h0 := congr_fun heq 0
    norm_num [dbciOperator_apply, Fin.sum_univ_two] at h0
  have hnot : ¬ IsForwardDetermined (fun _ : Bool ↦ bornProbBasis b ψ)
      (fun ω ↦ bornProbBasis b (φ ω)) := by
    rw [← dbci_determined_iff_isForwardDetermined hZ]
    intro hdet
    exact hne (by
      rw [ablPureProb_rankOneMeasurement, ablPureProb_rankOneMeasurement]
      exact hdet false true rfl)
  exact ⟨ψ, φ, isNormalizedState_phaseState b _ hpψ,
    fun ω ↦ isNormalizedState_phaseState b _ (hpφ ω), hZ, rfl, hnot, hne⟩

end ScopeLimitsAndCriterionPurpose

end Papers.arxiv_2609_27120
