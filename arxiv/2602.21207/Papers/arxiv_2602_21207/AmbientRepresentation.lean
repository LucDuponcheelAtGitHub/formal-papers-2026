module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jaehwan Kim, "Three-sign cancellation hypernumber systems and associator curvature",
arXiv:2602.21207 (v1), https://arxiv.org/abs/2602.21207. Original paper copyright (c) 2026
Jaehwan Kim, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2602_21207.Associativity
public import Papers.arxiv_2602_21207.CancellationMonoid

/-!
# Ambient Representation, Defect Interpretation, and Obstruction Theorem

This module formalizes Sections 6.2 (`\label{subsec:ambient-link-H}`) and 6.3
(`\label{subsec:ambient-nogo}`) of Jaehwan Kim, *Three-sign cancellation hypernumber systems and
associator curvature* (`arXiv:2602.21207v1`).

## Main declarations

- **Real shadow and ambient embedding (`def:real-shadow-embedding`, `lem:iota-basic`,
  `rem:iota-intuition`)**:
  - `Papers.«arxiv-2602.21207».Hypernumber.realShadow`,
    `Papers.«arxiv-2602.21207».Hypernumber.realShadow_def`,
    `Papers.«arxiv-2602.21207».Hypernumber.realShadow_eq_toReal`: net real coordinate `0 ↦ 0`,
    `(+, a) ↦ a`, `(-, a) ↦ -a`, `(Λ, a) ↦ 0`.
  - `Papers.«arxiv-2602.21207».Hypernumber.cancelCoord`,
    `Papers.«arxiv-2602.21207».Hypernumber.cancelCoord_def`,
    `Papers.«arxiv-2602.21207».Hypernumber.cancelCoord_nonneg`: stored cancellation coordinate
    `0 ↦ 0`, `(+, a) ↦ 0`, `(-, a) ↦ 0`, `(Λ, a) ↦ a`.
  - `Papers.«arxiv-2602.21207».ambientEmb`, `Papers.«arxiv-2602.21207».ambientEmb_def`,
    `Papers.«arxiv-2602.21207».ambientEmb_injective`,
    `Papers.«arxiv-2602.21207».proj_comp_ambientEmb`,
    `Papers.«arxiv-2602.21207».ambientEmb_iemb`,
    `Papers.«arxiv-2602.21207».image_ambientEmb_Rc`: injective ambient embedding into
    `CancellationMonoid`.
- **Ambient triple sum and `Λ`-projection (`lem:ambient-sum-triple`–`thm:ambient-defect-summary`)**:
  - `Papers.«arxiv-2602.21207».ambient_sum_triple`: ambient sum of `((+, a), (-, b), (Λ, c))`.
  - `Papers.«arxiv-2602.21207».abs_val_add_mass_pos`, `Papers.«arxiv-2602.21207».projLambda`,
    `Papers.«arxiv-2602.21207».projLambda_def`,
    `Papers.«arxiv-2602.21207».projLambda_mem_lambdaSector_union_zero`,
    `Papers.«arxiv-2602.21207».sgn_projLambda_of_ne_zero`,
    `Papers.«arxiv-2602.21207».mag_projLambda_of_ne_zero`,
    `Papers.«arxiv-2602.21207».projLambda_smul_nonneg`,
    `Papers.«arxiv-2602.21207».projLambda_smul_nonneg_cases`,
    `Papers.«arxiv-2602.21207».not_projLambda_smul_conj_at_zero_scalar`,
    `Papers.«arxiv-2602.21207».not_projLambda_smul_conj_at_zero_state`: canonical `Λ`-projection
    from `CancellationMonoid` to `H_Λ = lambdaSector ∪ {0}` and nonnegative homogeneity.
  - `Papers.«arxiv-2602.21207».ambient_two_bracketings`,
    `Papers.«arxiv-2602.21207».thm_ambient_defect_summary`: interpretation of the two hyper-sum
    bracketings and associator curvature via `projLambda` and accumulated cancellation mass.
- **Ambient representation and obstruction (`def:ambient-representation`,
  `lem:ambient-bracket-intersection`, `thm:nogo-ambient`)**:
  - `Papers.«arxiv-2602.21207».isAmbientRep_iff`,
    `Papers.«arxiv-2602.21207».IsAmbientRep.comp_eq_id`: characterization and composition form of
    `IsAmbientRep` (defined in `Defs.lean`).
  - `Papers.«arxiv-2602.21207».isAmbientRep_discreteHyper_real`: non-vacuity witness on
    `DiscreteHyper ℝ` into `ℝ`.
  - `Papers.«arxiv-2602.21207».IsAmbientRep.bracket_intersection_nonempty`: necessary nonempty
    bracketing intersection condition for every triple.
  - `Papers.«arxiv-2602.21207».bracketings_inter_empty_pos_neg_lambda`,
    `Papers.«arxiv-2602.21207».no_ambient_representation`,
    `Papers.«arxiv-2602.21207».not_exists_ambient_representation`,
    `Papers.«arxiv-2602.21207».not_exists_decoding_cancellationMonoid`: non-existence of any
    bracket-independent ambient representation of `Hypernumber`.

## Source correspondence

Mapping against `main_submission_v2.tex`:

- `\label{subsec:ambient-link-H}`: Sections 1 and 2 of this module.
- `\label{def:real-shadow-embedding}`: `Hypernumber.realShadow`, `Hypernumber.cancelCoord`,
  `ambientEmb`.
- `\label{lem:iota-basic}`, `\label{rem:iota-intuition}`: `ambientEmb_injective`,
  `proj_comp_ambientEmb`, `ambientEmb_iemb`, `image_ambientEmb_Rc`.
- `\label{lem:ambient-sum-triple}`: `ambient_sum_triple`.
- `\label{def:Lambda-projection-ambient}`: `projLambda`, `projLambda_mem_lambdaSector_union_zero`.
- `\label{lem:PLambda-basic}`: `projLambda_mem_lambdaSector_union_zero`,
  `sgn_projLambda_of_ne_zero`, `mag_projLambda_of_ne_zero`, `projLambda_smul_nonneg`,
  `projLambda_smul_pos`, `projLambda_smul_nonneg_cases`,
  `not_projLambda_smul_conj_at_zero_scalar`, `not_projLambda_smul_conj_at_zero_state`.
- `\label{prop:ambient-two-bracketings}`: `ambient_two_bracketings`.
- `\label{thm:ambient-defect-summary}`, `\label{rem:ambient-vs-H}`:
  `thm_ambient_defect_summary`.
- `\label{subsec:ambient-nogo}`: Section 3 of this module.
- `\label{def:ambient-representation}`: `IsAmbientRep` (defined in `Defs.lean`),
  `isAmbientRep_iff`, `IsAmbientRep.comp_eq_id`, `isAmbientRep_discreteHyper_real`.
- `\label{lem:ambient-bracket-intersection}`: `IsAmbientRep.bracket_intersection_nonempty`.
- `\label{thm:nogo-ambient}`: `bracketings_inter_empty_pos_neg_lambda`,
  `no_ambient_representation`, `not_exists_ambient_representation`,
  `not_exists_decoding_cancellationMonoid`.

## Formalization notes

- `\label{lem:PLambda-basic}` (3) (`arXiv:2602.21207v1`, lines 4568–4590): the piecewise formula
  for `P_Λ(λ x, λ c)` states the zero branch as `λ = 0, (x, c) = (0, 0)` (conjunction), leaving
  `(λ = 0, (x, c) ≠ (0, 0))` and `(λ > 0, (x, c) = (0, 0))` in the `"otherwise"` branch
  `(Λ, λ(|x| + c)) = (Λ, 0) ∉ H` even though `P_Λ(λ x, λ c) = 0`, and the proof (lines
  4583–4585) skips `(λ > 0, (x, c) = (0, 0))`. Witnessed at `(0, (1, 0))` and `(1, (0, 0))` by
  `not_projLambda_smul_conj_at_zero_scalar` and `not_projLambda_smul_conj_at_zero_state`; repaired
  to the disjunction `t = 0 ∨ (u.val = 0 ∧ u.mass = 0)` in `projLambda_smul_nonneg_cases`.
-/

@[expose] public section

namespace Papers.arxiv_2602_21207

/-! ### 1. Real Shadow and Ambient Embedding -/

namespace Hypernumber

private lemma cases_sign_local {P : Hypernumber → Prop} (zero : P 0)
    (pos : ∀ a (ha : 0 < a), P (ofPos a ha))
    (neg : ∀ a (ha : 0 < a), P (ofNeg a ha))
    (lambda : ∀ a (ha : 0 < a), P (ofLambda a ha)) : ∀ x, P x
  | .zero => zero
  | .of .pos a ha => pos a ha
  | .of .neg a ha => neg a ha
  | .of .lambda a ha => lambda a ha

/-- Real shadow map `ρ : Hypernumber → ℝ` sending `0 ↦ 0`, `(+, a) ↦ a`, `(-, a) ↦ -a`, and
`(Λ, a) ↦ 0`. -/
def realShadow : Hypernumber → ℝ
  | .zero => 0
  | .of .pos a _ => a
  | .of .neg a _ => -a
  | .of .lambda _ _ => 0

/-- Definitional characterization of `Hypernumber.realShadow`. -/
lemma realShadow_def (x : Hypernumber) :
    x.realShadow =
      Hypernumber.casesOn x 0 (fun σ a _ ↦ NonzeroSign.casesOn σ a (-a) 0) := by
  cases x with
  | zero => rfl
  | of σ a ha => cases σ <;> rfl

/-- Evaluation of `realShadow` at `0`. -/
@[simp, grind =] theorem realShadow_zero : (0 : Hypernumber).realShadow = 0 := rfl

/-- Evaluation of `realShadow` at `1`. -/
@[simp, grind =] theorem realShadow_one : (1 : Hypernumber).realShadow = 1 := rfl

/-- Evaluation of `realShadow` at `(+, a)`. -/
@[simp, grind =] theorem realShadow_ofPos (a : ℝ) (ha : 0 < a) :
    (ofPos a ha).realShadow = a := rfl

/-- Evaluation of `realShadow` at `(-, a)`. -/
@[simp, grind =] theorem realShadow_ofNeg (a : ℝ) (ha : 0 < a) :
    (ofNeg a ha).realShadow = -a := rfl

/-- Evaluation of `realShadow` at `(Λ, a)`. -/
@[simp, grind =] theorem realShadow_ofLambda (a : ℝ) (ha : 0 < a) :
    (ofLambda a ha).realShadow = 0 := rfl

/-- `Hypernumber.realShadow` coincides with the real projection `Hypernumber.toReal`. -/
theorem realShadow_eq_toReal (x : Hypernumber) : x.realShadow = x.toReal := by
  cases x using cases_sign_local <;> simp

/-- Evaluation of `realShadow` on embedded real numbers `iemb r`. -/
@[simp, grind =] theorem realShadow_iemb (r : ℝ) : (iemb r).realShadow = r := by
  rw [realShadow_eq_toReal, toReal_iemb]

/-- Stored cancellation coordinate `c : Hypernumber → ℝ` sending `0 ↦ 0`, `(+, a) ↦ 0`,
`(-, a) ↦ 0`, and `(Λ, a) ↦ a`. -/
def cancelCoord : Hypernumber → ℝ
  | .zero => 0
  | .of .pos _ _ => 0
  | .of .neg _ _ => 0
  | .of .lambda a _ => a

/-- Definitional characterization of `Hypernumber.cancelCoord`. -/
lemma cancelCoord_def (x : Hypernumber) :
    x.cancelCoord =
      Hypernumber.casesOn x 0 (fun σ a _ ↦ NonzeroSign.casesOn σ 0 0 a) := by
  cases x with
  | zero => rfl
  | of σ a ha => cases σ <;> rfl

/-- Evaluation of `cancelCoord` at `0`. -/
@[simp, grind =] theorem cancelCoord_zero : (0 : Hypernumber).cancelCoord = 0 := rfl

/-- Evaluation of `cancelCoord` at `1`. -/
@[simp, grind =] theorem cancelCoord_one : (1 : Hypernumber).cancelCoord = 0 := rfl

/-- Evaluation of `cancelCoord` at `(+, a)`. -/
@[simp, grind =] theorem cancelCoord_ofPos (a : ℝ) (ha : 0 < a) :
    (ofPos a ha).cancelCoord = 0 := rfl

/-- Evaluation of `cancelCoord` at `(-, a)`. -/
@[simp, grind =] theorem cancelCoord_ofNeg (a : ℝ) (ha : 0 < a) :
    (ofNeg a ha).cancelCoord = 0 := rfl

/-- Evaluation of `cancelCoord` at `(Λ, a)`. -/
@[simp, grind =] theorem cancelCoord_ofLambda (a : ℝ) (ha : 0 < a) :
    (ofLambda a ha).cancelCoord = a := rfl

/-- Evaluation of `cancelCoord` on embedded real numbers `iemb r`. -/
@[simp, grind =] theorem cancelCoord_iemb (r : ℝ) : (iemb r).cancelCoord = 0 := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · simp [hr]
  · simp
  · simp [hr]

/-- Stored cancellation coordinate `x.cancelCoord` is always nonnegative. -/
theorem cancelCoord_nonneg (x : Hypernumber) : 0 ≤ x.cancelCoord := by
  cases x using cases_sign_local with
  | zero => simp
  | pos a ha => simp
  | neg a ha => simp
  | lambda a ha => simpa using ha.le

end Hypernumber

/-- Ambient embedding `ι : Hypernumber → CancellationMonoid` pairing the real shadow and stored
cancellation mass: `x ↦ (x.realShadow, x.cancelCoord)`. -/
def ambientEmb (x : Hypernumber) : CancellationMonoid :=
  CancellationMonoid.mkNonneg x.realShadow x.cancelCoord x.cancelCoord_nonneg

/-- Definitional unfolding of `ambientEmb`. -/
lemma ambientEmb_def (x : Hypernumber) :
    ambientEmb x =
      CancellationMonoid.mkNonneg x.realShadow x.cancelCoord x.cancelCoord_nonneg := rfl

/-- First coordinate of `ambientEmb x` is `x.realShadow`. -/
@[simp, grind =] theorem ambientEmb_val (x : Hypernumber) :
    (ambientEmb x).val = x.realShadow := rfl

/-- Second coordinate of `ambientEmb x` is `x.cancelCoord`. -/
@[simp, grind =] theorem ambientEmb_mass (x : Hypernumber) :
    (ambientEmb x).mass = x.cancelCoord := rfl

/-- Evaluation of `ambientEmb` at `0`. -/
@[simp, grind =] theorem ambientEmb_zero : ambientEmb 0 = 0 := by
  apply CancellationMonoid.ext <;> simp

/-- Evaluation of `ambientEmb` at `1`. -/
@[simp, grind =] theorem ambientEmb_one :
    ambientEmb 1 = CancellationMonoid.mkNonneg 1 0 le_rfl := by
  apply CancellationMonoid.ext <;> simp

/-- Evaluation of `ambientEmb` at `(+, a)`. -/
@[simp, grind =] theorem ambientEmb_ofPos (a : ℝ) (ha : 0 < a) :
    ambientEmb (Hypernumber.ofPos a ha) = CancellationMonoid.mkNonneg a 0 le_rfl := by
  apply CancellationMonoid.ext <;> simp

/-- Evaluation of `ambientEmb` at `(-, a)`. -/
@[simp, grind =] theorem ambientEmb_ofNeg (a : ℝ) (ha : 0 < a) :
    ambientEmb (Hypernumber.ofNeg a ha) = CancellationMonoid.mkNonneg (-a) 0 le_rfl := by
  apply CancellationMonoid.ext <;> simp

/-- Evaluation of `ambientEmb` at `(Λ, a)`. -/
@[simp, grind =] theorem ambientEmb_ofLambda (a : ℝ) (ha : 0 < a) :
    ambientEmb (Hypernumber.ofLambda a ha) = CancellationMonoid.mkNonneg 0 a ha.le := by
  apply CancellationMonoid.ext <;> simp

/-- Injectivity of the ambient embedding `ambientEmb : Hypernumber → CancellationMonoid`. -/
theorem ambientEmb_injective : Function.Injective ambientEmb := by
  intro x y h
  have hv : x.realShadow = y.realShadow := by
    simpa using congrArg CancellationMonoid.val h
  have hm : x.cancelCoord = y.cancelCoord := by
    simpa using congrArg CancellationMonoid.mass h
  cases x using Hypernumber.cases_sign_local <;> cases y using Hypernumber.cases_sign_local <;>
    simp_all only [Hypernumber.realShadow_zero, Hypernumber.realShadow_ofPos,
      Hypernumber.realShadow_ofNeg, Hypernumber.realShadow_ofLambda,
      Hypernumber.cancelCoord_zero, Hypernumber.cancelCoord_ofPos,
      Hypernumber.cancelCoord_ofNeg, Hypernumber.cancelCoord_ofLambda, Hypernumber.ofNeg_inj]
  all_goals linarith

/-- Equality characterization for `ambientEmb`. -/
@[simp, grind =] theorem ambientEmb_inj {x y : Hypernumber} :
    ambientEmb x = ambientEmb y ↔ x = y :=
  ambientEmb_injective.eq_iff

/-- Characterization of `ambientEmb x = 0`. -/
@[simp, grind =] theorem ambientEmb_eq_zero_iff {x : Hypernumber} :
    ambientEmb x = 0 ↔ x = 0 := by
  rw [← ambientEmb_zero, ambientEmb_inj]

/-- Composing the real-line projection `CancellationMonoid.proj` with `ambientEmb` recovers
`Hypernumber.realShadow`. -/
theorem proj_comp_ambientEmb :
    CancellationMonoid.proj ∘ ambientEmb = Hypernumber.realShadow := by
  ext x
  simp

/-- Restriction of `ambientEmb` to the classical real line `Rc = Set.range iemb`:
`ambientEmb (iemb r) = (r, 0)`. -/
@[simp, grind =] theorem ambientEmb_iemb (r : ℝ) :
    ambientEmb (iemb r) = CancellationMonoid.mkNonneg r 0 le_rfl := by
  apply CancellationMonoid.ext <;> simp

/-- Image of the classical real line `Rc` under `ambientEmb` is the zero-mass line
`{(r, 0) : r ∈ ℝ}` in `CancellationMonoid`. -/
theorem image_ambientEmb_Rc :
    ambientEmb '' Rc = {u : CancellationMonoid | u.mass = 0} := by
  ext u
  rw [Rc_def]
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, rfl⟩
    simp
  · intro hm
    refine ⟨u.val, ?_⟩
    apply CancellationMonoid.ext
    · simp
    · simp [hm]

/-! ### 2. Ambient Triple Sum, `Λ`-Projection, and Defect Interpretation -/

/-- Ambient sum of the embedded ordered triple `((+, a), (-, b), (Λ, c))` in `CancellationMonoid`:
`ι(+, a) + ι(-, b) + ι(Λ, c) = (a - b, c + C(a, -b))`. -/
theorem ambient_sum_triple {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ambientEmb (Hypernumber.ofPos a ha) + ambientEmb (Hypernumber.ofNeg b hb) +
        ambientEmb (Hypernumber.ofLambda c hc) =
      CancellationMonoid.mkNonneg (a - b) (c + cancellationMass a (-b))
        (add_nonneg hc.le (cancellationMass_nonneg a (-b))) := by
  apply CancellationMonoid.ext
  · simp [sub_eq_add_neg]
  · simp [add_comm]

/-- For every nonzero `u : CancellationMonoid`, the combined mass `|u.val| + u.mass` is strictly
positive. -/
theorem abs_val_add_mass_pos {u : CancellationMonoid} (hu : u ≠ 0) :
    0 < |u.val| + u.mass := by
  have hnonneg : 0 ≤ |u.val| + u.mass := add_nonneg (abs_nonneg u.val) u.mass_nonneg
  refine lt_of_le_of_ne hnonneg ?_
  intro h0
  have habs : |u.val| = 0 := by linarith [abs_nonneg u.val, u.mass_nonneg]
  have hmass : u.mass = 0 := by linarith [abs_nonneg u.val, u.mass_nonneg]
  exact hu (CancellationMonoid.ext (abs_eq_zero.mp habs) hmass)

/-- A `CancellationMonoid` element whose real value and cancellation mass are not both zero is
nonzero. -/
theorem ne_zero_of_not_val_mass_zero {u : CancellationMonoid}
    (h : ¬(u.val = 0 ∧ u.mass = 0)) : u ≠ 0 :=
  fun h0 ↦ h <| by
    rw [h0, CancellationMonoid.zero_val, CancellationMonoid.zero_mass]
    exact ⟨rfl, rfl⟩

/-- Canonical `Λ`-projection `P_Λ : CancellationMonoid → H_Λ ⊂ Hypernumber` sending `(0, 0) ↦ 0`
and every nonzero state `(x, c)` to `(Λ, |x| + c)`. -/
noncomputable def projLambda (u : CancellationMonoid) : Hypernumber :=
  if h : u.val = 0 ∧ u.mass = 0 then 0
  else Hypernumber.ofLambda (|u.val| + u.mass)
    (abs_val_add_mass_pos (ne_zero_of_not_val_mass_zero h))

/-- Definitional unfolding of `projLambda`. -/
lemma projLambda_def (u : CancellationMonoid) :
    projLambda u =
      if h : u.val = 0 ∧ u.mass = 0 then 0
      else Hypernumber.ofLambda (|u.val| + u.mass)
        (abs_val_add_mass_pos (ne_zero_of_not_val_mass_zero h)) := rfl

/-- Evaluation of `projLambda` at `0 : CancellationMonoid`. -/
@[simp, grind =] theorem projLambda_zero : projLambda 0 = 0 := by
  simp [projLambda_def]

/-- Evaluation of `projLambda` on any nonzero element `u ≠ 0` of `CancellationMonoid`. -/
theorem projLambda_of_ne_zero {u : CancellationMonoid} (hu : u ≠ 0)
    (hpos : 0 < |u.val| + u.mass := abs_val_add_mass_pos hu) :
    projLambda u = Hypernumber.ofLambda (|u.val| + u.mass) hpos := by
  have hnot : ¬(u.val = 0 ∧ u.mass = 0) :=
    fun ⟨hv, hm⟩ ↦ hu (CancellationMonoid.ext hv hm)
  simp [projLambda_def, hnot]

/-- Characterization of `projLambda u = 0`. -/
@[simp, grind =] theorem projLambda_eq_zero_iff {u : CancellationMonoid} :
    projLambda u = 0 ↔ u = 0 := by
  by_cases hu : u = 0
  · simp [hu]
  · simp [projLambda_of_ne_zero hu, hu]

/-- Every value `projLambda u` lies in `H_Λ = lambdaSector ∪ {0}`. -/
theorem projLambda_mem_lambdaSector_union_zero (u : CancellationMonoid) :
    projLambda u = 0 ∨ projLambda u ∈ lambdaSector := by
  by_cases hu : u = 0
  · left; simp [hu]
  · right; rw [projLambda_of_ne_zero hu, mem_lambdaSector_iff, Hypernumber.sgn_ofLambda]

/-- For every nonzero `u : CancellationMonoid`, `projLambda u` has sign `Λ`. -/
theorem sgn_projLambda_of_ne_zero {u : CancellationMonoid} (hu : u ≠ 0) :
    (projLambda u).sgn = .lambda := by
  rw [projLambda_of_ne_zero hu, Hypernumber.sgn_ofLambda]

/-- For every nonzero `u : CancellationMonoid`, `projLambda u` has magnitude `|u.val| + u.mass`. -/
theorem mag_projLambda_of_ne_zero {u : CancellationMonoid} (hu : u ≠ 0) :
    (projLambda u).mag = |u.val| + u.mass := by
  rw [projLambda_of_ne_zero hu, Hypernumber.mag_ofLambda]

/-- Magnitude of `projLambda u` equals `|u.val| + u.mass` for all `u : CancellationMonoid`. -/
theorem mag_projLambda (u : CancellationMonoid) :
    (projLambda u).mag = |u.val| + u.mass := by
  by_cases hu : u = 0
  · subst hu; simp
  · exact mag_projLambda_of_ne_zero hu

/-- Nonnegative scalar homogeneity of `projLambda`: scaling `(x, c)` by `t ≥ 0` corresponds to
real scalar multiplication `t • projLambda (x, c)`. -/
theorem projLambda_smul_nonneg {t : ℝ} (ht : 0 ≤ t) (u : CancellationMonoid) :
    projLambda (CancellationMonoid.mkNonneg (t * u.val) (t * u.mass)
        (mul_nonneg ht u.mass_nonneg)) =
      t • projLambda u := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have h0 : CancellationMonoid.mkNonneg (0 * u.val) (0 * u.mass)
        (mul_nonneg le_rfl u.mass_nonneg) = 0 := by
      apply CancellationMonoid.ext <;> simp
    rw [h0, projLambda_zero, Hypernumber.zero_smul_hyper]
  · by_cases hu : u = 0
    · subst hu
      have h0 : CancellationMonoid.mkNonneg (t * (0 : CancellationMonoid).val)
          (t * (0 : CancellationMonoid).mass)
          (mul_nonneg ht (0 : CancellationMonoid).mass_nonneg) = 0 := by
        apply CancellationMonoid.ext <;> simp
      rw [h0, projLambda_zero, Hypernumber.smul_zero_scalar]
    · have hne : CancellationMonoid.mkNonneg (t * u.val) (t * u.mass)
          (mul_nonneg ht u.mass_nonneg) ≠ 0 := by
        intro h0
        have hv := congrArg CancellationMonoid.val h0
        have hm := congrArg CancellationMonoid.mass h0
        simp only [CancellationMonoid.mkNonneg_val, CancellationMonoid.mkNonneg_mass,
          CancellationMonoid.zero_val, CancellationMonoid.zero_mass, mul_eq_zero,
          ht_pos.ne', false_or] at hv hm
        exact hu (CancellationMonoid.ext hv hm)
      rw [projLambda_of_ne_zero hne, projLambda_of_ne_zero hu]
      apply Hypernumber.ext_sgn_mag
      · rw [Hypernumber.sgn_ofLambda, Hypernumber.sgn_smul_of_pos ht_pos, Hypernumber.sgn_ofLambda]
      · rw [Hypernumber.mag_ofLambda, Hypernumber.mag_smul, Hypernumber.mag_ofLambda,
          CancellationMonoid.mkNonneg_val, CancellationMonoid.mkNonneg_mass, abs_mul,
          abs_of_pos ht_pos, mul_add]

/-- Explicit `Λ`-form of `projLambda` under positive scaling `t > 0` of a nonzero state `u ≠ 0`. -/
theorem projLambda_smul_pos {t : ℝ} (ht : 0 < t) {u : CancellationMonoid} (hu : u ≠ 0) :
    projLambda (CancellationMonoid.mkNonneg (t * u.val) (t * u.mass)
        (mul_nonneg ht.le u.mass_nonneg)) =
      Hypernumber.ofLambda (t * (|u.val| + u.mass))
        (mul_pos ht (abs_val_add_mass_pos hu)) := by
  rw [projLambda_smul_nonneg ht.le u, projLambda_of_ne_zero hu]
  apply Hypernumber.ext_sgn_mag
  · rw [Hypernumber.sgn_smul_of_pos ht, Hypernumber.sgn_ofLambda, Hypernumber.sgn_ofLambda]
  · rw [Hypernumber.mag_smul, Hypernumber.mag_ofLambda, Hypernumber.mag_ofLambda, abs_of_pos ht]

/-- Piecewise evaluation of `projLambda` under nonnegative scaling `t ≥ 0`: evaluates to `0` when
`t = 0` or `u = 0`, and to `(Λ, t * (|u.val| + u.mass))` when `0 < t` and `u ≠ 0`. -/
theorem projLambda_smul_nonneg_cases {t : ℝ} (ht : 0 ≤ t) (u : CancellationMonoid) :
    projLambda (CancellationMonoid.mkNonneg (t * u.val) (t * u.mass)
        (mul_nonneg ht u.mass_nonneg)) =
      if h : t = 0 ∨ (u.val = 0 ∧ u.mass = 0) then 0
      else Hypernumber.ofLambda (t * (|u.val| + u.mass))
        (mul_pos (lt_of_le_of_ne ht (Ne.symm (not_or.mp h).1))
          (abs_val_add_mass_pos (ne_zero_of_not_val_mass_zero (not_or.mp h).2))) := by
  by_cases h : t = 0 ∨ (u.val = 0 ∧ u.mass = 0)
  · simp only [h, ↓reduceDIte]
    rw [projLambda_smul_nonneg ht u]
    rcases h with rfl | ⟨hv, hm⟩
    · exact Hypernumber.zero_smul_hyper _
    · have hu : u = 0 := CancellationMonoid.ext hv hm
      rw [hu, projLambda_zero, Hypernumber.smul_zero_scalar]
  · simp only [h, ↓reduceDIte]
    have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm (not_or.mp h).1)
    have hu : u ≠ 0 := ne_zero_of_not_val_mass_zero (not_or.mp h).2
    exact projLambda_smul_pos ht_pos hu

/-- Counterexample at `t = 0`, `u = (1, 0)` refuting the literal conjunction condition
`t = 0 ∧ u.val = 0 ∧ u.mass = 0` in Lemma `\label{lem:PLambda-basic}` (3): the conjunction
fails, `projLambda (0 • u) = 0`, and the `"otherwise"` magnitude `0 * (|u.val| + u.mass) = 0`
is not strictly positive (so `(Λ, 0) ∉ Hypernumber`). -/
theorem not_projLambda_smul_conj_at_zero_scalar :
    let u : CancellationMonoid := CancellationMonoid.mkNonneg 1 0 le_rfl
    ¬((0 : ℝ) = 0 ∧ u.val = 0 ∧ u.mass = 0) ∧
      projLambda (CancellationMonoid.mkNonneg ((0 : ℝ) * u.val) ((0 : ℝ) * u.mass)
        (mul_nonneg le_rfl u.mass_nonneg)) = 0 ∧
      ¬(0 < (0 : ℝ) * (|u.val| + u.mass)) :=
  ⟨by simp, by simp [projLambda_def], by simp⟩

/-- Counterexample at `t = 1`, `u = (0, 0)` refuting the literal conjunction condition
`t = 0 ∧ u.val = 0 ∧ u.mass = 0` in Lemma `\label{lem:PLambda-basic}` (3): the conjunction
fails, `projLambda (1 • 0) = 0`, and the `"otherwise"` magnitude `1 * (|0| + 0) = 0` is not
strictly positive (so `(Λ, 0) ∉ Hypernumber`). -/
theorem not_projLambda_smul_conj_at_zero_state :
    let u : CancellationMonoid := 0
    ¬((1 : ℝ) = 0 ∧ u.val = 0 ∧ u.mass = 0) ∧
      projLambda (CancellationMonoid.mkNonneg ((1 : ℝ) * u.val) ((1 : ℝ) * u.mass)
        (mul_nonneg zero_le_one u.mass_nonneg)) = 0 ∧
      ¬(0 < (1 : ℝ) * (|u.val| + u.mass)) :=
  ⟨by simp, by simp [projLambda_def], by simp⟩

/-- Ambient interpretation of the two hyper-sum bracketings for `((+, a), (-, b), (Λ, c))`:
the right bracketing equals `{projLambda U}` (realizing full ambient cancellation mass), the left
bracketing equals `{projLambda (a - b, c)}`, and the associator curvature equals
`cancellationMass a (-b)`. -/
theorem ambient_two_bracketings {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let U : CancellationMonoid :=
      ambientEmb (Hypernumber.ofPos a ha) + ambientEmb (Hypernumber.ofNeg b hb) +
        ambientEmb (Hypernumber.ofLambda c hc)
    haddLeft (Hypernumber.ofPos a ha)
        (HyperAdd.hadd (Hypernumber.ofNeg b hb) (Hypernumber.ofLambda c hc)) =
      {projLambda U} ∧
    haddRight (HyperAdd.hadd (Hypernumber.ofPos a ha) (Hypernumber.ofNeg b hb))
        (Hypernumber.ofLambda c hc) =
      {projLambda (CancellationMonoid.mkNonneg (a - b) c hc.le)} ∧
    projLambda U =
      Hypernumber.ofLambda (|a - b| + c + cancellationMass a (-b))
        (add_pos_of_nonneg_of_pos (add_nonneg (abs_nonneg _) hc.le)
          (by rw [(cancellationMass_neg_right ha.le hb.le).2]
              exact mul_pos two_pos (lt_min ha hb))) ∧
    projLambda U = Hypernumber.ofLambda (a + b + c) (add_pos (add_pos ha hb) hc) ∧
    projLambda (CancellationMonoid.mkNonneg (a - b) c hc.le) =
      Hypernumber.ofLambda (|a - b| + c) (add_pos_of_nonneg_of_pos (abs_nonneg _) hc) ∧
    assocCurv a b c = (|a - b| + c + cancellationMass a (-b)) - (|a - b| + c) ∧
    assocCurv a b c = cancellationMass a (-b) := by
  intro U
  have hU : U = CancellationMonoid.mkNonneg (a - b) (c + cancellationMass a (-b))
      (add_nonneg hc.le (cancellationMass_nonneg a (-b))) := ambient_sum_triple ha hb hc
  have hU_ne : U ≠ 0 := by
    intro h0
    have hm := congrArg CancellationMonoid.mass h0
    rw [hU, CancellationMonoid.mkNonneg_mass, CancellationMonoid.zero_mass] at hm
    have hcm := cancellationMass_nonneg a (-b)
    linarith
  have hpart_ne : CancellationMonoid.mkNonneg (a - b) c hc.le ≠ 0 := by
    intro h0
    have hm := congrArg CancellationMonoid.mass h0
    rw [CancellationMonoid.mkNonneg_mass, CancellationMonoid.zero_mass] at hm
    linarith
  have hC : cancellationMass a (-b) = a + b - |a - b| :=
    (cancellationMass_neg_right ha.le hb.le).1
  have hprojU1 : projLambda U =
      Hypernumber.ofLambda (|a - b| + c + cancellationMass a (-b))
        (add_pos_of_nonneg_of_pos (add_nonneg (abs_nonneg _) hc.le)
          (by rw [(cancellationMass_neg_right ha.le hb.le).2]
              exact mul_pos two_pos (lt_min ha hb))) := by
    rw [projLambda_of_ne_zero hU_ne, Hypernumber.ofLambda_inj, hU,
      CancellationMonoid.mkNonneg_val, CancellationMonoid.mkNonneg_mass]
    ring
  have hprojU2 : projLambda U =
      Hypernumber.ofLambda (a + b + c) (add_pos (add_pos ha hb) hc) := by
    rw [hprojU1, Hypernumber.ofLambda_inj, hC]
    ring
  have hprojPart : projLambda (CancellationMonoid.mkNonneg (a - b) c hc.le) =
      Hypernumber.ofLambda (|a - b| + c) (add_pos_of_nonneg_of_pos (abs_nonneg _) hc) := by
    rw [projLambda_of_ne_zero hpart_ne, Hypernumber.ofLambda_inj,
      CancellationMonoid.mkNonneg_val, CancellationMonoid.mkNonneg_mass]
  have ⟨hL, hR⟩ := assoc_bracketings_pos_neg_lambda ha hb hc
  refine ⟨?_, ?_, hprojU1, hprojU2, hprojPart, ?_, assocCurv_eq_cancellationMass ha.le hb.le c⟩
  · rw [hR, hprojU2]
  · rw [hL, hprojPart, Set.singleton_eq_singleton_iff, Hypernumber.ofLambda_inj]
    ring
  · rw [assocCurv_eq_cancellationMass ha.le hb.le c]
    ring

/-- Ambient interpretation summary theorem for `((+, a), (-, b), (Λ, c))` (`a, b, c > 0`):
the ambient triple sum `U` is bracketing-independent and equals `(a - b, c + C(a, -b))`, the left
and right hyper-sums are singleton `projLambda` projections of `(a - b, c)` and `U`, and the
associator curvature `assocCurv a b c` equals the extra mass `U.mass - c = C(a, -b)`. -/
theorem thm_ambient_defect_summary {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let U : CancellationMonoid :=
      ambientEmb (Hypernumber.ofPos a ha) + ambientEmb (Hypernumber.ofNeg b hb) +
        ambientEmb (Hypernumber.ofLambda c hc)
    (U = ambientEmb (Hypernumber.ofPos a ha) +
        (ambientEmb (Hypernumber.ofNeg b hb) + ambientEmb (Hypernumber.ofLambda c hc)) ∧
      U = CancellationMonoid.mkNonneg (a - b) (c + cancellationMass a (-b))
        (add_nonneg hc.le (cancellationMass_nonneg a (-b)))) ∧
    (haddRight (HyperAdd.hadd (Hypernumber.ofPos a ha) (Hypernumber.ofNeg b hb))
        (Hypernumber.ofLambda c hc) =
      {projLambda (CancellationMonoid.mkNonneg (a - b) c hc.le)} ∧
     haddLeft (Hypernumber.ofPos a ha)
        (HyperAdd.hadd (Hypernumber.ofNeg b hb) (Hypernumber.ofLambda c hc)) =
      {projLambda U}) ∧
    (assocCurv a b c = cancellationMass a (-b) ∧ assocCurv a b c = U.mass - c) := by
  intro U
  have hU : U = CancellationMonoid.mkNonneg (a - b) (c + cancellationMass a (-b))
      (add_nonneg hc.le (cancellationMass_nonneg a (-b))) := ambient_sum_triple ha hb hc
  have ⟨hR, hL, _, _, _, _, hcurv⟩ := ambient_two_bracketings ha hb hc
  refine ⟨⟨add_assoc _ _ _, hU⟩, ⟨hL, hR⟩, hcurv, ?_⟩
  rw [hcurv, hU, CancellationMonoid.mkNonneg_mass]
  ring

/-! ### 3. Ambient Representation and Obstruction Theorem -/

/-- Characterization of `IsAmbientRep` in terms of its five defining conditions. -/
theorem isAmbientRep_iff {H K : Type*} [HyperAdd H] [AddCommMonoid K]
    {ι : H → K} {D : K → H} :
    IsAmbientRep ι D ↔
      (∀ x y : H, HyperAdd.hadd x y = HyperAdd.hadd y x) ∧
      Function.Injective ι ∧
      Function.LeftInverse D ι ∧
      (∀ x y : H, D (ι x + ι y) ∈ HyperAdd.hadd x y) ∧
      (∀ x y z : H, D (ι x + ι y + ι z) ∈
        haddRight (HyperAdd.hadd x y) z ∩ haddLeft x (HyperAdd.hadd y z)) :=
  ⟨fun h ↦ ⟨h.comm, h.inj, h.left_inv, h.sum_mem, h.triple_mem_inter⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Function composition form `D ∘ ι = id` of condition (AR1) for an ambient representation. -/
theorem IsAmbientRep.comp_eq_id {H K : Type*} [HyperAdd H] [AddCommMonoid K]
    {ι : H → K} {D : K → H} (h : IsAmbientRep ι D) : D ∘ ι = id :=
  h.left_inv.comp_eq_id

/-- Non-vacuity witness: the discrete hyperstructure `DiscreteHyper ℝ` admits an ambient
representation in `ℝ` via `DiscreteHyper.val` and `DiscreteHyper.mk`. -/
theorem isAmbientRep_discreteHyper_real :
    IsAmbientRep (H := DiscreteHyper ℝ) (K := ℝ) DiscreteHyper.val DiscreteHyper.mk where
  comm x y := by rw [DiscreteHyper.hadd_def, DiscreteHyper.hadd_def, add_comm]
  inj _ _ h := DiscreteHyper.ext h
  left_inv _ := rfl
  sum_mem x y := by rw [DiscreteHyper.hadd_def]; rfl
  triple_mem_inter x y z := by
    refine ⟨?_, ?_⟩
    · rw [mem_haddRight_iff]
      exact ⟨⟨x.val + y.val⟩, by rw [DiscreteHyper.hadd_def]; rfl,
        by rw [DiscreteHyper.hadd_def]; rfl⟩
    · rw [mem_haddLeft_iff]
      exact ⟨⟨y.val + z.val⟩, by rw [DiscreteHyper.hadd_def]; rfl,
        by rw [DiscreteHyper.hadd_def, add_assoc]; rfl⟩

/-- Necessary bracket-intersection condition for an ambient representation: for every triple
`(x, y, z)`, the two bracketings `(x ⊞ y) ⊞ z` and `x ⊞ (y ⊞ z)` have nonempty intersection. -/
theorem IsAmbientRep.bracket_intersection_nonempty {H K : Type*} [HyperAdd H] [AddCommMonoid K]
    {ι : H → K} {D : K → H} (h : IsAmbientRep ι D) (x y z : H) :
    (haddRight (HyperAdd.hadd x y) z ∩ haddLeft x (HyperAdd.hadd y z)).Nonempty :=
  ⟨D (ι x + ι y + ι z), h.triple_mem_inter x y z⟩

/-- For every ordered triple `((+, a), (-, b), (Λ, c))` with `a, b, c > 0`, the two hyper-sum
bracketings in `Hypernumber` are disjoint. -/
theorem bracketings_inter_empty_pos_neg_lambda {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    haddRight (HyperAdd.hadd (Hypernumber.ofPos a ha) (Hypernumber.ofNeg b hb))
        (Hypernumber.ofLambda c hc) ∩
      haddLeft (Hypernumber.ofPos a ha)
        (HyperAdd.hadd (Hypernumber.ofNeg b hb) (Hypernumber.ofLambda c hc)) = ∅ := by
  have ⟨hL, hR⟩ := assoc_bracketings_pos_neg_lambda ha hb hc
  rw [hL, hR, Set.eq_empty_iff_forall_notMem]
  intro w hw
  rcases hw with ⟨hwL, hwR⟩
  rw [Set.mem_singleton_iff] at hwL hwR
  have heq := hwL.symm.trans hwR
  rw [Hypernumber.ofLambda_inj] at heq
  have hpos := assocCurv_pos ha hb c
  rw [assocCurv_eq_add_sub_abs] at hpos
  linarith

/-- Obstruction theorem: no commutative monoid `K`, encoding `ι : Hypernumber → K`, and decoding
`D : K → Hypernumber` can form an ambient representation satisfying (AR1)–(AR3). -/
theorem no_ambient_representation {K : Type*} [AddCommMonoid K]
    (ι : Hypernumber → K) (D : K → Hypernumber) : ¬IsAmbientRep ι D := by
  intro h
  obtain ⟨w, hw⟩ := h.bracket_intersection_nonempty
    (Hypernumber.ofPos 1 one_pos) (Hypernumber.ofNeg 1 one_pos) (Hypernumber.ofLambda 1 one_pos)
  rw [bracketings_inter_empty_pos_neg_lambda one_pos one_pos one_pos] at hw
  exact hw

/-- Existential form of the obstruction theorem: there exists no commutative monoid `K` with an
ambient representation of `Hypernumber`. -/
theorem not_exists_ambient_representation.{u} :
    ¬∃ (K : Type u) (_ : AddCommMonoid K) (ι : Hypernumber → K) (D : K → Hypernumber),
      IsAmbientRep ι D := by
  rintro ⟨K, _, ι, D, h⟩
  exact no_ambient_representation ι D h

/-- Specialization to the ambient cancellation monoid: no decoding map
`D : CancellationMonoid → Hypernumber` completes `ambientEmb` to an ambient representation. -/
theorem not_exists_decoding_cancellationMonoid :
    ¬∃ D : CancellationMonoid → Hypernumber, IsAmbientRep ambientEmb D := by
  rintro ⟨D, h⟩
  exact no_ambient_representation ambientEmb D h

end Papers.arxiv_2602_21207

end
