module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Moriba Kemessia Jah, "The Epistemic Support-Point Filter: Jaynesian Maximum Entropy Meets
Popperian Falsification — A Possibilistic Minimax-Entropy Optimality Proof",
arXiv:2603.10065 (v1, 2026), https://arxiv.org/abs/2603.10065v2.
Original paper copyright (c) 2026 Moriba Kemessia Jah, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.MeasureTheory.Capacity.ChoquetIntegral
public import PaperLib.Probability.Possibility.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_10065.EllipsoidMVEE

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Setup: Possibility Distributions, $\alpha$-Cuts, Possibilistic Entropy, and Innovation Geometry

Formalizes Section 2 of Moriba Kemessia Jah, *The Epistemic Support-Point
Filter: Jaynesian Maximum Entropy Meets Popperian Falsification* (`arXiv:2603.10065v2`), on top of
the genuine MVEE geometry in `Papers.arxiv_2603_10065.EllipsoidMVEE`, the canonical possibility
measure `ProbabilityTheory.PossibilityMeasure` from `PaperLib.Probability.Possibility.Basic`,
and the canonical Choquet integral `MeasureTheory.choquetIntegral` from
`PaperLib.MeasureTheory.Capacity.ChoquetIntegral`, under standard Lean axioms.

## Source correspondence (`ESPF_Optimality_v5.tex`)

- Section 2.1, Def 2.1: `FinitePossibilityDist`, `FinitePossibilityDist.toPossibilityMeasure`,
  `espfAlphaCut`, `coe_espfAlphaCut`, `espfAlphaCut_subset_of_le`, `espfMinSurvivors`,
  `espfAlphaCutVolume`.
- Section 2.1, Def 2.2: `possibilisticEntropy`,
  `possibilisticEntropy_eq_integral_half_log_det_add_kappa`.
- Section 2.1, Rem 2.3: `espfAlphaCut_uniformFinitePossibilityDist`,
  `espfAlphaCutVolume_uniformFinitePossibilityDist`,
  `possibilisticEntropy_uniformFinitePossibilityDist`,
  `possibilisticEntropy_uniform_eq_half_log_det_add_kappa`,
  `possibilisticEntropy_uniform_ne_log_vol_add_kappa_oneDim`.
- Section 2.1, Rem 2.4: `neg_log_min_eq_max_neg_log`, `neg_log_min_ne_add_of_mem_Ioo`,
  `exists_neg_log_min_ne_add`, `exists_block_ellipsoidVolume_ne_mul`.
- Section 2.1, Def 2.5 & Rem 2.6: `espfCompatibility`, `espfConjunctiveUpdate`,
  `espfMaxConjunctive`, `espfNormalizedUpdate`, `espfNormalizedDist`,
  `espfNormalizedUpdate_lt_one_of_lt`, `espfKernelExtension`.
- Section 2.2, Def 2.7: `IsEpistemicallyAdmissibleStep`,
  `IsEpistemicallyAdmissibleStep.minimal_volume_affineBall_full`,
  `exists_isEpistemicallyAdmissibleStep_twoDim`.
- Section 2.3, Def 2.9: `whitenedInnovation`,
  `espfCompatibility_whitenedInnovation_mem_Ioc`.
- Section 2.3, Def 2.10 & Rem 2.11: `espfAggregateSurprisal`, `espfAggregateSurprisal_eq_sSup`,
  `espfChoquetSurprisal`, `espfChoquetSurprisal_uniformFinitePossibilityDist_eq_sup'`,
  `exists_choquetSurprisal_ne_aggregateSurprisal`, `espfInfoContent`, `espfChoquetInfoContent`.

## Formalization Notes

- Remark 2.3 writes $H_\pi = \log V + \kappa_n$ for the uniform distribution, whereas
  $V = c_n (\det \Pi)^{1/2}$ already includes $c_n = e^{\kappa_n}$, so
  $H_\pi = \log V = \frac{1}{2} \log \det \Pi + \kappa_n$
  (`possibilisticEntropy_uniform_ne_log_vol_add_kappa_oneDim`).
- Remark 2.4 asserts $V = V_1 \cdot V_2$ for block-diagonal ellipsoids, whereas
  $c_{n_1 + n_2} \ne c_{n_1} c_{n_2}$ in general (`exists_block_ellipsoidVolume_ne_mul`).
- Definition 2.10 / Remark 2.11 identifies the Sugeno integral
  $\sup_i \min(\frac{1}{2} q^{(i)}, \pi^{(i)})$ with the possibility Choquet integral
  (`espfChoquetSurprisal`), whereas they differ when $\frac{1}{2} q^{(i)} > 1$
  (`exists_choquetSurprisal_ne_aggregateSurprisal`).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2603_10065

/-! ### 1. Finite-support possibility distributions and $\alpha$-cuts -/

section PossibilityDistAndAlphaCuts

/-- Normalized finite-support possibility distribution $\pi : \mathrm{Fin}\ M \to (0, 1]$ with
$\max_i \pi(i) = 1$. -/
@[ext]
structure FinitePossibilityDist (M : ℕ) where
  /-- Pointwise possibility value $\pi^{(i)}$. -/
  val : Fin M → ℝ
  /-- Strict positivity $\pi^{(i)} > 0$. -/
  val_pos : ∀ i : Fin M, 0 < val i
  /-- Upper bound $\pi^{(i)} \le 1$. -/
  val_le_one : ∀ i : Fin M, val i ≤ 1
  /-- Normalization $\max_i \pi^{(i)} = 1$. -/
  exists_val_eq_one : ∃ i : Fin M, val i = 1

/-- Coercion from `FinitePossibilityDist M` to `Fin M → ℝ`. -/
instance instCoeFunFinitePossibilityDist {M : ℕ} :
    CoeFun (FinitePossibilityDist M) (fun _ ↦ Fin M → ℝ) where
  coe := FinitePossibilityDist.val

/-- Every finite possibility distribution has nonempty support ($M > 0$). -/
theorem FinitePossibilityDist.pos {M : ℕ} (p : FinitePossibilityDist M) : 0 < M := by
  rcases p.exists_val_eq_one with ⟨i, _⟩; exact Fin.pos i

/-- Every possibility value lies in $(0, 1]$. -/
theorem FinitePossibilityDist.mem_Ioc {M : ℕ} (p : FinitePossibilityDist M) (i : Fin M) :
    p i ∈ Ioc (0 : ℝ) 1 := ⟨p.val_pos i, p.val_le_one i⟩

/-- Every possibility value is nonnegative. -/
theorem FinitePossibilityDist.nonneg {M : ℕ} (p : FinitePossibilityDist M) (i : Fin M) :
    0 ≤ p i := (p.val_pos i).le

/-- The uniform possibility distribution $\pi^{(i)} = 1$ on $\mathrm{Fin}\ M$ ($M > 0$). -/
def uniformFinitePossibilityDist (M : ℕ) [NeZero M] : FinitePossibilityDist M where
  val := fun _ ↦ 1
  val_pos := fun _ ↦ zero_lt_one
  val_le_one := fun _ ↦ le_rfl
  exists_val_eq_one := ⟨⟨0, NeZero.pos M⟩, rfl⟩

/-- Definitional formula for `uniformFinitePossibilityDist`. -/
theorem uniformFinitePossibilityDist_def (M : ℕ) [NeZero M] :
    (uniformFinitePossibilityDist M).val = fun _ ↦ 1 := by rw [uniformFinitePossibilityDist]

/-- Evaluating `uniformFinitePossibilityDist` yields $1$. -/
@[simp]
theorem uniformFinitePossibilityDist_apply (M : ℕ) [NeZero M] (i : Fin M) :
    uniformFinitePossibilityDist M i = 1 := by rw [uniformFinitePossibilityDist_def]

/-- The $\alpha$-cut $C_\alpha = \{i \in \mathrm{Fin}\ M \mid \pi^{(i)} \ge \alpha\}$. -/
def espfAlphaCut {M : ℕ} (p : Fin M → ℝ) (α : ℝ) : Finset (Fin M) :=
  Finset.univ.filter fun i ↦ α ≤ p i

/-- Definitional unfolding of `espfAlphaCut`. -/
theorem espfAlphaCut_def {M : ℕ} (p : Fin M → ℝ) (α : ℝ) :
    espfAlphaCut p α = Finset.univ.filter fun i ↦ α ≤ p i := by rw [espfAlphaCut]

/-- Membership characterization for `espfAlphaCut`. -/
@[simp]
theorem mem_espfAlphaCut_iff {M : ℕ} {p : Fin M → ℝ} {α : ℝ} {i : Fin M} :
    i ∈ espfAlphaCut p α ↔ α ≤ p i := by simp [espfAlphaCut_def]

/-- Nesting (antitonicity) of $\alpha$-cuts: $\alpha \le \alpha' \implies C_{\alpha'} \subseteq
C_\alpha$. -/
theorem espfAlphaCut_subset_of_le {M : ℕ} (p : Fin M → ℝ) {α α' : ℝ} (h : α ≤ α') :
    espfAlphaCut p α' ⊆ espfAlphaCut p α := fun _ hi ↦
  mem_espfAlphaCut_iff.mpr (h.trans (mem_espfAlphaCut_iff.mp hi))

/-- Pointwise dominance $\pi' \le \pi$ implies $C_\alpha(\pi') \subseteq C_\alpha(\pi)$. -/
theorem espfAlphaCut_mono_dist {M : ℕ} {p' p : Fin M → ℝ} (h : ∀ i, p' i ≤ p i) (α : ℝ) :
    espfAlphaCut p' α ⊆ espfAlphaCut p α := fun i hi ↦
  mem_espfAlphaCut_iff.mpr ((mem_espfAlphaCut_iff.mp hi).trans (h i))

/-- Every $\alpha$-cut of a normalized possibility distribution with $\alpha \le 1$ is nonempty. -/
theorem FinitePossibilityDist.espfAlphaCut_nonempty {M : ℕ} (p : FinitePossibilityDist M)
    {α : ℝ} (hα : α ≤ 1) : (espfAlphaCut p α).Nonempty := by
  rcases p.exists_val_eq_one with ⟨i₀, hi₀⟩
  exact ⟨i₀, mem_espfAlphaCut_iff.mpr (hi₀ ▸ hα)⟩

/-- For the uniform distribution, $C_\alpha = \mathrm{univ}$ for every $\alpha \le 1$. -/
@[simp]
theorem espfAlphaCut_uniformFinitePossibilityDist (M : ℕ) [NeZero M] {α : ℝ} (hα : α ≤ 1) :
    espfAlphaCut (uniformFinitePossibilityDist M) α = Finset.univ := by ext i; simp [hα]

/-- Coercion of the $\alpha$-cut finset to a set $\{i \mid \alpha \le \pi^{(i)}\}$. -/
theorem coe_espfAlphaCut {M : ℕ} (p : Fin M → ℝ) (α : ℝ) :
    (espfAlphaCut p α : Set (Fin M)) = {i | α ≤ p i} := by
  ext i
  simp

/-- Canonical `ProbabilityTheory.PossibilityMeasure (Fin M)` induced by a normalized finite
possibility distribution `p : FinitePossibilityDist M`, defined by $\Pi(A) = \sup_{i \in A} \pi_i$.
-/
def FinitePossibilityDist.toPossibilityMeasure {M : ℕ} (p : FinitePossibilityDist M) :
    ProbabilityTheory.PossibilityMeasure (Fin M) where
  toFun := fun A ↦ sSup (p '' A)
  map_empty' := by simp [Real.sSup_empty]
  map_univ' := by
    apply le_antisymm
    · rcases p.exists_val_eq_one with ⟨i₀, hi₀⟩
      refine csSup_le ⟨1, i₀, Set.mem_univ i₀, hi₀⟩ ?_
      rintro _ ⟨i, _, rfl⟩
      exact p.val_le_one i
    · rcases p.exists_val_eq_one with ⟨i₀, hi₀⟩
      exact le_csSup (Set.toFinite (p '' Set.univ)).bddAbove ⟨i₀, Set.mem_univ i₀, hi₀⟩
  map_union' := by
    intro A B
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
      · simp [Real.sSup_empty]
      · have hnn : 0 ≤ sSup (p '' B) :=
          (p.nonneg b).trans (le_csSup (Set.toFinite _).bddAbove ⟨b, hb, rfl⟩)
        simp [Real.sSup_empty, hnn]
    · rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
      · have hnn : 0 ≤ sSup (p '' A) :=
          (p.nonneg a).trans (le_csSup (Set.toFinite _).bddAbove ⟨a, ha, rfl⟩)
        simp [Real.sSup_empty, hnn]
      · rw [Set.image_union]
        exact csSup_union (Set.toFinite _).bddAbove ⟨p a, a, ha, rfl⟩
          (Set.toFinite _).bddAbove ⟨p b, b, hb, rfl⟩

/-- Evaluation formula for `FinitePossibilityDist.toPossibilityMeasure`. -/
theorem FinitePossibilityDist.toPossibilityMeasure_apply {M : ℕ}
    (p : FinitePossibilityDist M) (A : Set (Fin M)) :
    p.toPossibilityMeasure A = sSup (p '' A) := by
  rfl

/-- On any nonempty finset $A \subseteq \mathrm{Fin}\ M$, `p.toPossibilityMeasure` equals the
finite maximum `A.sup' hA p`. -/
theorem FinitePossibilityDist.toPossibilityMeasure_coe_finset_eq_sup' {M : ℕ}
    (p : FinitePossibilityDist M) (A : Finset (Fin M)) (hA : A.Nonempty) :
    p.toPossibilityMeasure (A : Set (Fin M)) = A.sup' hA p := by
  rw [FinitePossibilityDist.toPossibilityMeasure_apply]
  apply le_antisymm
  · rcases hA with ⟨i₀, hi₀⟩
    refine csSup_le ⟨p i₀, i₀, hi₀, rfl⟩ ?_
    rintro _ ⟨i, hi, rfl⟩
    exact Finset.le_sup' (f := (p : Fin M → ℝ)) hi
  · refine Finset.sup'_le hA _ fun i hi ↦ ?_
    exact le_csSup (Set.toFinite _).bddAbove ⟨i, hi, rfl⟩

/-- Singleton evaluation of `FinitePossibilityDist.toPossibilityMeasure`. -/
@[simp]
theorem FinitePossibilityDist.toPossibilityMeasure_singleton {M : ℕ}
    (p : FinitePossibilityDist M) (i : Fin M) :
    p.toPossibilityMeasure {i} = p i := by
  rw [FinitePossibilityDist.toPossibilityMeasure_apply, Set.image_singleton, csSup_singleton]

/-- Normalization of `FinitePossibilityDist.toPossibilityMeasure`: $\Pi(\mathrm{univ}) = 1$. -/
theorem FinitePossibilityDist.toPossibilityMeasure_univ {M : ℕ}
    (p : FinitePossibilityDist M) :
    p.toPossibilityMeasure Set.univ = 1 :=
  p.toPossibilityMeasure.apply_univ

/-- Maxitivity of `FinitePossibilityDist.toPossibilityMeasure`:
$\Pi(A \cup B) = \max(\Pi(A), \Pi(B))$. -/
theorem FinitePossibilityDist.toPossibilityMeasure_union {M : ℕ}
    (p : FinitePossibilityDist M) (A B : Set (Fin M)) :
    p.toPossibilityMeasure (A ∪ B) =
      max (p.toPossibilityMeasure A) (p.toPossibilityMeasure B) :=
  p.toPossibilityMeasure.apply_union A B

/-- Any `FinitePossibilityDist.toPossibilityMeasure` induces a monotone capacity in the sense of
`MeasureTheory.IsMonotoneCapacity`. -/
theorem FinitePossibilityDist.toPossibilityMeasure_isMonotoneCapacity {M : ℕ}
    [MeasurableSpace (Fin M)] (p : FinitePossibilityDist M) :
    MeasureTheory.IsMonotoneCapacity p.toPossibilityMeasure :=
  MeasureTheory.isMonotoneCapacity_iff.mpr
    ⟨p.toPossibilityMeasure.apply_empty, fun _ _ _ _ hAB ↦ p.toPossibilityMeasure.mono hAB⟩

/-- Minimum non-degenerate survivor count $N_{\min} = 2n + 1$ in state dimension $n$. -/
def espfMinSurvivors (n : ℕ) : ℕ := 2 * n + 1

/-- Definitional formula for `espfMinSurvivors`. -/
theorem espfMinSurvivors_def (n : ℕ) : espfMinSurvivors n = 2 * n + 1 := by rw [espfMinSurvivors]

/-- The minimum survivor threshold $2n + 1$ is strictly positive. -/
theorem espfMinSurvivors_pos (n : ℕ) : 0 < espfMinSurvivors n := by
  rw [espfMinSurvivors_def]; omega

end PossibilityDistAndAlphaCuts

/-! ### 2. Genuine MVEE $\alpha$-cut volumes, possibilistic entropy $H_\pi$, and counterexamples -/

section MVEEVolumesAndEntropy

/-- The $\alpha$-cut volume $V_\alpha$: genuine MVEE volume `mveeVolume χ C_α` when
$|C_\alpha| \ge 2n + 1$, and $0$ when $|C_\alpha| < 2n + 1$. -/
def espfAlphaCutVolume {n M : ℕ} (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ) (α : ℝ) : ℝ :=
  if espfMinSurvivors n ≤ (espfAlphaCut p α).card then mveeVolume χ (espfAlphaCut p α) else 0

/-- Definitional unfolding of `espfAlphaCutVolume`. -/
theorem espfAlphaCutVolume_def {n M : ℕ} (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ) (α : ℝ) :
    espfAlphaCutVolume χ p α =
      if espfMinSurvivors n ≤ (espfAlphaCut p α).card then
        mveeVolume χ (espfAlphaCut p α)
      else 0 := by rw [espfAlphaCutVolume]

/-- Evaluation of `espfAlphaCutVolume` when $|C_\alpha| \ge 2n + 1$. -/
@[simp]
theorem espfAlphaCutVolume_of_minSurvivors_le {n M : ℕ}
    (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ) {α : ℝ}
    (hcard : espfMinSurvivors n ≤ (espfAlphaCut p α).card) :
    espfAlphaCutVolume χ p α = mveeVolume χ (espfAlphaCut p α) := by
  simp [espfAlphaCutVolume_def, hcard]

/-- Evaluation of `espfAlphaCutVolume` when $|C_\alpha| < 2n + 1$. -/
@[simp]
theorem espfAlphaCutVolume_of_lt_minSurvivors {n M : ℕ}
    (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ) {α : ℝ}
    (hcard : (espfAlphaCut p α).card < espfMinSurvivors n) :
    espfAlphaCutVolume χ p α = 0 := by simp [espfAlphaCutVolume_def, not_le.mpr hcard]

/-- Nonnegativity of `espfAlphaCutVolume`. -/
theorem espfAlphaCutVolume_nonneg {n M : ℕ}
    (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ) (α : ℝ) :
    0 ≤ espfAlphaCutVolume χ p α := by
  rw [espfAlphaCutVolume_def]
  split_ifs
  · exact mveeVolume_nonneg χ _
  · exact le_rfl

/-- Strict positivity of $V_\alpha$ when $|C_\alpha| \ge 2n + 1$ and $\det \Pi_\alpha > 0$. -/
theorem espfAlphaCutVolume_pos_of_det_pos {n M : ℕ}
    (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ) {α : ℝ}
    (hcard : espfMinSurvivors n ≤ (espfAlphaCut p α).card)
    (hdet : 0 < mveeDet χ (espfAlphaCut p α)) :
    0 < espfAlphaCutVolume χ p α := by
  rw [espfAlphaCutVolume_of_minSurvivors_le χ p hcard]; exact mveeVolume_pos_of_det_pos hdet

/-- Antitonicity of `espfAlphaCutVolume` in the cut level $\alpha$. -/
theorem espfAlphaCutVolume_anti {n M : ℕ} (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ) :
    Antitone (espfAlphaCutVolume χ p) := by
  intro α α' hα
  have hsub := espfAlphaCut_subset_of_le p hα
  by_cases h' : espfMinSurvivors n ≤ (espfAlphaCut p α').card
  · have h := h'.trans (Finset.card_le_card hsub)
    rw [espfAlphaCutVolume_of_minSurvivors_le χ p h', espfAlphaCutVolume_of_minSurvivors_le χ p h]
    exact mveeVolume_mono χ hsub
  · rw [espfAlphaCutVolume_of_lt_minSurvivors χ p (lt_of_not_ge h')]
    exact espfAlphaCutVolume_nonneg χ p α

/-- Monotonicity of `espfAlphaCutVolume` under pointwise dominance $\pi' \le \pi$. -/
theorem espfAlphaCutVolume_mono_dist {n M : ℕ}
    (χ : Fin M → (Fin n → ℝ)) {p' p : Fin M → ℝ} (hp : ∀ i, p' i ≤ p i) (α : ℝ) :
    espfAlphaCutVolume χ p' α ≤ espfAlphaCutVolume χ p α := by
  have hsub := espfAlphaCut_mono_dist hp α
  by_cases h' : espfMinSurvivors n ≤ (espfAlphaCut p' α).card
  · have h := h'.trans (Finset.card_le_card hsub)
    rw [espfAlphaCutVolume_of_minSurvivors_le χ p' h', espfAlphaCutVolume_of_minSurvivors_le χ p h]
    exact mveeVolume_mono χ hsub
  · rw [espfAlphaCutVolume_of_lt_minSurvivors χ p' (lt_of_not_ge h')]
    exact espfAlphaCutVolume_nonneg χ p α

/-- Every $\alpha$-cut volume is bounded above by the full-support MVEE volume. -/
theorem espfAlphaCutVolume_le_fullVolume {n M : ℕ}
    (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ) (α : ℝ) :
    espfAlphaCutVolume χ p α ≤ mveeVolume χ Finset.univ := by
  rw [espfAlphaCutVolume_def]
  split_ifs
  · exact mveeVolume_mono χ (Finset.subset_univ _)
  · exact mveeVolume_nonneg χ Finset.univ

/-- Possibilistic entropy $H_\pi = \int_0^1 \log V_\alpha \, d\alpha$. -/
def possibilisticEntropy {n M : ℕ} (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ) : ℝ :=
  ∫ α in (0 : ℝ)..1, Real.log (espfAlphaCutVolume χ p α)

/-- Definitional unfolding of `possibilisticEntropy`. -/
theorem possibilisticEntropy_def {n M : ℕ} (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ) :
    possibilisticEntropy χ p = ∫ α in (0 : ℝ)..1, Real.log (espfAlphaCutVolume χ p α) := by
  rw [possibilisticEntropy]

/-- Log-determinant representation $H_\pi = \int_0^1 (\frac{1}{2} \log \det \Pi_\alpha + \kappa_n)
\, d\alpha$ when all $\alpha$-cuts on $(0, 1]$ are non-degenerate with positive MVEE determinant. -/
theorem possibilisticEntropy_eq_integral_half_log_det_add_kappa {n M : ℕ}
    (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ)
    (hcard : ∀ α ∈ Ioc (0 : ℝ) 1, espfMinSurvivors n ≤ (espfAlphaCut p α).card)
    (hdet : ∀ α ∈ Ioc (0 : ℝ) 1, 0 < mveeDet χ (espfAlphaCut p α)) :
    possibilisticEntropy χ p =
      ∫ α in (0 : ℝ)..1,
        ((1 / 2 : ℝ) * Real.log (mveeDet χ (espfAlphaCut p α)) + espfKappaConst n) := by
  rw [possibilisticEntropy_def]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun α hα ↦ ?_)
  rw [uIoc_of_le zero_le_one] at hα
  rw [espfAlphaCutVolume_of_minSurvivors_le χ p (hcard α hα)]
  exact log_mveeVolume_eq (hdet α hα)

/-- For the uniform distribution with $M \ge 2n + 1$, every $\alpha$-cut volume ($\alpha \le 1$)
equals the full-support MVEE volume. -/
theorem espfAlphaCutVolume_uniformFinitePossibilityDist {n M : ℕ} [NeZero M]
    (χ : Fin M → (Fin n → ℝ)) (hM : espfMinSurvivors n ≤ M) {α : ℝ} (hα : α ≤ 1) :
    espfAlphaCutVolume χ (uniformFinitePossibilityDist M) α = mveeVolume χ Finset.univ := by
  have hcard : espfMinSurvivors n ≤ (espfAlphaCut (uniformFinitePossibilityDist M) α).card := by
    simpa [espfAlphaCut_uniformFinitePossibilityDist M hα] using hM
  rw [espfAlphaCutVolume_of_minSurvivors_le χ _ hcard,
    espfAlphaCut_uniformFinitePossibilityDist M hα]

/-- For the uniform distribution with $M \ge 2n + 1$, $H_\pi = \log V$. -/
theorem possibilisticEntropy_uniformFinitePossibilityDist {n M : ℕ} [NeZero M]
    (χ : Fin M → (Fin n → ℝ)) (hM : espfMinSurvivors n ≤ M) :
    possibilisticEntropy χ (uniformFinitePossibilityDist M) =
      Real.log (mveeVolume χ Finset.univ) := by
  rw [possibilisticEntropy_def]
  have hcongr :
      ∫ α in (0 : ℝ)..1, Real.log (espfAlphaCutVolume χ (uniformFinitePossibilityDist M) α) =
        ∫ _ in (0 : ℝ)..1, Real.log (mveeVolume χ Finset.univ) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun α hα ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hα
    rw [espfAlphaCutVolume_uniformFinitePossibilityDist χ hM hα.2]
  rw [hcongr, intervalIntegral.integral_const, sub_zero, one_smul]

/-- For the uniform distribution with $M \ge 2n + 1$ and positive MVEE determinant,
$H_\pi = \frac{1}{2} \log \det \Pi_{\mathrm{univ}} + \kappa_n$. -/
theorem possibilisticEntropy_uniform_eq_half_log_det_add_kappa {n M : ℕ} [NeZero M]
    (χ : Fin M → (Fin n → ℝ)) (hM : espfMinSurvivors n ≤ M)
    (hdet : 0 < mveeDet χ Finset.univ) :
    possibilisticEntropy χ (uniformFinitePossibilityDist M) =
      (1 / 2 : ℝ) * Real.log (mveeDet χ Finset.univ) + espfKappaConst n := by
  rw [possibilisticEntropy_uniformFinitePossibilityDist χ hM]; exact log_mveeVolume_eq hdet

/-- Explicit 1D three-point counterexample refuting $H_\pi = \log V + \kappa_1$ for the uniform
distribution: on $\{-1, 0, 1\}$, $V = 2$ and $H_\pi = \log V = \log 2 \ne \log V + \kappa_1$. -/
theorem possibilisticEntropy_uniform_ne_log_vol_add_kappa_oneDim :
    let χ : Fin 3 → (Fin 1 → ℝ) := ![fun _ ↦ (-1 : ℝ), fun _ ↦ 0, fun _ ↦ 1]
    possibilisticEntropy χ (uniformFinitePossibilityDist 3) =
        Real.log (mveeVolume χ Finset.univ) ∧
      mveeVolume χ Finset.univ = 2 ∧
      possibilisticEntropy χ (uniformFinitePossibilityDist 3) ≠
        Real.log (mveeVolume χ Finset.univ) + espfKappaConst 1 := by
  intro χ
  have hM : espfMinSurvivors 1 ≤ 3 := by rw [espfMinSurvivors_def]
  have hmvee : IsMVEE χ Finset.univ (fun _ ↦ ((-1 : ℝ) + 1) / 2)
      ((((1 - (-1 : ℝ)) / 2) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    refine isMVEE_oneDim_interval (by norm_num) (fun i _ ↦ ?_)
      ⟨0, Finset.mem_univ _, by simp [χ]⟩ ⟨2, Finset.mem_univ _, by simp [χ]⟩
    fin_cases i <;> norm_num [χ]
  have hvol : mveeVolume χ Finset.univ = 2 := by
    rw [hmvee.mveeVolume_eq, ellipsoidVolumeOfShape_def, espfUnitBallVolumeConst_one]
    have hdet : ((((1 - (-1 : ℝ)) / 2) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = 1 := by
      norm_num [Matrix.det_smul, Matrix.det_one]
    rw [hdet, Real.sqrt_one, mul_one]
  have hent := possibilisticEntropy_uniformFinitePossibilityDist χ hM
  refine ⟨hent, hvol, ?_⟩
  rw [hent]; intro heq; exact espfKappaConst_one_ne_zero (by linarith)

/-- Under $\min$-conjunction, $-\log(\min(a, b)) = \max(-\log a, -\log b)$ for $a, b > 0$. -/
theorem neg_log_min_eq_max_neg_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -Real.log (min a b) = max (-Real.log a) (-Real.log b) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_left]; exact neg_le_neg (Real.log_le_log ha hab)
  · rw [min_eq_right hba, max_eq_right]; exact neg_le_neg (Real.log_le_log hb hba)

/-- Non-additivity of $-\log$ under $\min$-conjunction for $a, b \in (0, 1)$. -/
theorem neg_log_min_ne_add_of_mem_Ioo {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) :
    -Real.log (min a b) ≠ -Real.log a + -Real.log b := by
  have hloga : Real.log a < 0 := Real.log_neg ha.1 ha.2
  have hlogb : Real.log b < 0 := Real.log_neg hb.1 hb.2
  rw [neg_log_min_eq_max_neg_log ha.1 hb.1]
  rcases le_total (-Real.log a) (-Real.log b) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

/-- Explicit witness $a = b = 1/2 \in (0, 1)$ for non-additivity of $-\log \circ \min$. -/
theorem exists_neg_log_min_ne_add :
    ∃ a ∈ Ioo (0 : ℝ) 1, ∃ b ∈ Ioo (0 : ℝ) 1,
      -Real.log (min a b) ≠ -Real.log a + -Real.log b :=
  ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩,
    neg_log_min_ne_add_of_mem_Ioo ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩⟩

/-- Counterexample to block-diagonal ellipsoid-volume factorization $V = V_1 \cdot V_2$:
for $n_1 = n_2 = 1$ and $P_1 = P_2 = I_1$, $c_2 = \pi \ne 4 = c_1^2$. -/
theorem exists_block_ellipsoidVolume_ne_mul :
    ∃ (P₁ : Matrix (Fin 1) (Fin 1) ℝ) (P₂ : Matrix (Fin 1) (Fin 1) ℝ),
      P₁.PosDef ∧ P₂.PosDef ∧
      espfUnitBallVolumeConst (1 + 1) * Real.sqrt (Matrix.fromBlocks P₁ 0 0 P₂).det ≠
        ellipsoidVolumeOfShape P₁ * ellipsoidVolumeOfShape P₂ := by
  have h1pos : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
    have h := hasVFISpectralBounds_scalar (n := 1) (c := 1) (ε := 1) (Λ := 1)
      zero_lt_one le_rfl le_rfl
    rw [hasVFISpectralBounds_def, one_smul] at h; exact h.2.2.1
  refine ⟨1, 1, h1pos, h1pos, ?_⟩
  have hc2 : espfUnitBallVolumeConst (1 + 1) = Real.pi := by
    rw [espfUnitBallVolumeConst_def]
    have harg : (((1 + 1 : ℕ) : ℝ) / 2) = 1 := by norm_num
    rw [harg, Real.rpow_one, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, div_one]
  have hdet :
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
        (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  have hv1 : ellipsoidVolumeOfShape (1 : Matrix (Fin 1) (Fin 1) ℝ) = 2 := by
    rw [ellipsoidVolumeOfShape_def, espfUnitBallVolumeConst_one, Matrix.det_one,
      Real.sqrt_one, mul_one]
  rw [hc2, hdet, Real.sqrt_one, mul_one, hv1]
  linarith [Real.pi_lt_four]

end MVEEVolumesAndEntropy

/-! ### 3. Innovation geometry, ESPF conjunctive update, max-normalization, and kernel extension -/

section InnovationAndESPFUpdate

private lemma dotProduct_self_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

/-- Whitened squared innovation $q^{(i)}_k = \|L_e^{-1}(y_k - h(\chi^{(i)}))\|_2^2$. -/
def whitenedInnovation {n m : ℕ} (L_e : Matrix (Fin m) (Fin m) ℝ)
    (h : (Fin n → ℝ) → (Fin m → ℝ)) (y_k : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  (L_e⁻¹ *ᵥ (y_k - h x)) ⬝ᵥ (L_e⁻¹ *ᵥ (y_k - h x))

/-- Definitional unfolding of `whitenedInnovation`. -/
theorem whitenedInnovation_def {n m : ℕ} (L_e : Matrix (Fin m) (Fin m) ℝ)
    (h : (Fin n → ℝ) → (Fin m → ℝ)) (y_k : Fin m → ℝ) (x : Fin n → ℝ) :
    whitenedInnovation L_e h y_k x =
      (L_e⁻¹ *ᵥ (y_k - h x)) ⬝ᵥ (L_e⁻¹ *ᵥ (y_k - h x)) := by rw [whitenedInnovation]

/-- The whitened squared innovation is always nonnegative. -/
theorem whitenedInnovation_nonneg {n m : ℕ} (L_e : Matrix (Fin m) (Fin m) ℝ)
    (h : (Fin n → ℝ) → (Fin m → ℝ)) (y_k : Fin m → ℝ) (x : Fin n → ℝ) :
    0 ≤ whitenedInnovation L_e h y_k x := by
  rw [whitenedInnovation_def]; exact dotProduct_self_nonneg _

/-- When $h(x) = y_k$, the whitened squared innovation vanishes. -/
@[simp]
theorem whitenedInnovation_eq_zero_of_apply_eq {n m : ℕ} (L_e : Matrix (Fin m) (Fin m) ℝ)
    (h : (Fin n → ℝ) → (Fin m → ℝ)) (y_k : Fin m → ℝ) {x : Fin n → ℝ} (hx : h x = y_k) :
    whitenedInnovation L_e h y_k x = 0 := by simp [whitenedInnovation_def, hx]

/-- Evidence compatibility $\mathrm{Comp}(q) = \exp(-\frac{1}{2} q)$. -/
def espfCompatibility (q : ℝ) : ℝ := Real.exp (-(1 / 2 : ℝ) * q)

/-- Definitional unfolding of `espfCompatibility`. -/
theorem espfCompatibility_def (q : ℝ) :
    espfCompatibility q = Real.exp (-(1 / 2 : ℝ) * q) := by rw [espfCompatibility]

/-- Compatibility at zero innovation equals $1$. -/
@[simp]
theorem espfCompatibility_zero : espfCompatibility 0 = 1 := by simp [espfCompatibility_def]

/-- Evidence compatibility is strictly positive. -/
theorem espfCompatibility_pos (q : ℝ) : 0 < espfCompatibility q := by
  rw [espfCompatibility_def]; exact Real.exp_pos _

/-- For $q \ge 0$, $\mathrm{Comp}(q) \le 1$. -/
theorem espfCompatibility_le_one_of_nonneg {q : ℝ} (hq : 0 ≤ q) : espfCompatibility q ≤ 1 := by
  rw [espfCompatibility_def, Real.exp_le_one_iff]; linarith

/-- For $q \ge 0$, $\mathrm{Comp}(q) \in (0, 1]$. -/
theorem espfCompatibility_mem_Ioc_of_nonneg {q : ℝ} (hq : 0 ≤ q) :
    espfCompatibility q ∈ Ioc (0 : ℝ) 1 :=
  ⟨espfCompatibility_pos q, espfCompatibility_le_one_of_nonneg hq⟩

/-- Compatibility of a whitened squared innovation lies in $(0, 1]$. -/
theorem espfCompatibility_whitenedInnovation_mem_Ioc {n m : ℕ} (L_e : Matrix (Fin m) (Fin m) ℝ)
    (h : (Fin n → ℝ) → (Fin m → ℝ)) (y_k : Fin m → ℝ) (x : Fin n → ℝ) :
    espfCompatibility (whitenedInnovation L_e h y_k x) ∈ Ioc (0 : ℝ) 1 :=
  espfCompatibility_mem_Ioc_of_nonneg (whitenedInnovation_nonneg L_e h y_k x)

/-- Antitonicity characterization of `espfCompatibility`. -/
@[simp]
theorem espfCompatibility_le_iff {q₁ q₂ : ℝ} :
    espfCompatibility q₂ ≤ espfCompatibility q₁ ↔ q₁ ≤ q₂ := by
  rw [espfCompatibility_def, espfCompatibility_def, Real.exp_le_exp]
  constructor <;> intro h <;> linarith

/-- Strict antitonicity characterization of `espfCompatibility`. -/
@[simp]
theorem espfCompatibility_lt_iff {q₁ q₂ : ℝ} :
    espfCompatibility q₂ < espfCompatibility q₁ ↔ q₁ < q₂ := by
  rw [espfCompatibility_def, espfCompatibility_def, Real.exp_lt_exp]
  constructor <;> intro h <;> linarith

/-- Unnormalized conjunctive possibility update
$\hat{\pi}^{(i)}_k = \min(\pi^{(i)}_{k|k-1}, \mathrm{Comp}^{(i)}_k)$. -/
def espfConjunctiveUpdate {M : ℕ} (p : Fin M → ℝ) (q : Fin M → ℝ) (i : Fin M) : ℝ :=
  min (p i) (espfCompatibility (q i))

/-- Definitional unfolding of `espfConjunctiveUpdate`. -/
theorem espfConjunctiveUpdate_def {M : ℕ} (p : Fin M → ℝ) (q : Fin M → ℝ) (i : Fin M) :
    espfConjunctiveUpdate p q i = min (p i) (espfCompatibility (q i)) := by
  rw [espfConjunctiveUpdate]

/-- The conjunctive update is bounded above by the prior possibility. -/
theorem espfConjunctiveUpdate_le_prior {M : ℕ} (p : Fin M → ℝ) (q : Fin M → ℝ) (i : Fin M) :
    espfConjunctiveUpdate p q i ≤ p i := by rw [espfConjunctiveUpdate_def]; exact min_le_left _ _

/-- The conjunctive update is bounded above by evidence compatibility. -/
theorem espfConjunctiveUpdate_le_compatibility {M : ℕ} (p : Fin M → ℝ) (q : Fin M → ℝ)
    (i : Fin M) :
    espfConjunctiveUpdate p q i ≤ espfCompatibility (q i) := by
  rw [espfConjunctiveUpdate_def]; exact min_le_right _ _

/-- Strict positivity of the conjunctive update for strictly positive priors. -/
theorem espfConjunctiveUpdate_pos {M : ℕ} {p : Fin M → ℝ} (hp : ∀ i, 0 < p i)
    (q : Fin M → ℝ) (i : Fin M) :
    0 < espfConjunctiveUpdate p q i := by
  rw [espfConjunctiveUpdate_def]; exact lt_min (hp i) (espfCompatibility_pos (q i))

/-- Maximum unnormalized post-update possibility $\max_j \hat{\pi}^{(j)}_k$. -/
def espfMaxConjunctive {M : ℕ} [NeZero M] (p : Fin M → ℝ) (q : Fin M → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (espfConjunctiveUpdate p q)

/-- Definitional unfolding of `espfMaxConjunctive`. -/
theorem espfMaxConjunctive_def {M : ℕ} [NeZero M] (p : Fin M → ℝ) (q : Fin M → ℝ) :
    espfMaxConjunctive p q = Finset.univ.sup' Finset.univ_nonempty (espfConjunctiveUpdate p q) := by
  rw [espfMaxConjunctive]

/-- Every unnormalized possibility is bounded by `espfMaxConjunctive`. -/
theorem espfConjunctiveUpdate_le_max {M : ℕ} [NeZero M] (p : Fin M → ℝ) (q : Fin M → ℝ)
    (i : Fin M) :
    espfConjunctiveUpdate p q i ≤ espfMaxConjunctive p q := by
  rw [espfMaxConjunctive_def]; exact Finset.le_sup' (espfConjunctiveUpdate p q) (Finset.mem_univ i)

/-- Strict positivity of `espfMaxConjunctive` for strictly positive priors. -/
theorem espfMaxConjunctive_pos {M : ℕ} [NeZero M] {p : Fin M → ℝ} (hp : ∀ i, 0 < p i)
    (q : Fin M → ℝ) :
    0 < espfMaxConjunctive p q :=
  (espfConjunctiveUpdate_pos hp q ⟨0, NeZero.pos M⟩).trans_le
    (espfConjunctiveUpdate_le_max p q ⟨0, NeZero.pos M⟩)

/-- Attainability of `espfMaxConjunctive` at an anchor hypothesis $i_0 \in \mathrm{Fin}\ M$. -/
theorem exists_espfConjunctiveUpdate_eq_max {M : ℕ} [NeZero M] (p : Fin M → ℝ) (q : Fin M → ℝ) :
    ∃ i₀ : Fin M, espfConjunctiveUpdate p q i₀ = espfMaxConjunctive p q := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (espfConjunctiveUpdate p q)
  exact ⟨i₀, by rw [espfMaxConjunctive_def, ← hi₀]⟩

/-- Max-normalized post-update possibility
$\tilde{\pi}^{(i)}_k = \hat{\pi}^{(i)}_k / \max_j \hat{\pi}^{(j)}_k$. -/
def espfNormalizedUpdate {M : ℕ} [NeZero M] (p : Fin M → ℝ) (q : Fin M → ℝ) (i : Fin M) : ℝ :=
  espfConjunctiveUpdate p q i / espfMaxConjunctive p q

/-- Definitional unfolding of `espfNormalizedUpdate`. -/
theorem espfNormalizedUpdate_def {M : ℕ} [NeZero M] (p : Fin M → ℝ) (q : Fin M → ℝ) (i : Fin M) :
    espfNormalizedUpdate p q i = espfConjunctiveUpdate p q i / espfMaxConjunctive p q := by
  rw [espfNormalizedUpdate]

/-- Normalized post-update distribution packaged as a `FinitePossibilityDist M`. -/
def espfNormalizedDist {M : ℕ} [NeZero M] (p : FinitePossibilityDist M) (q : Fin M → ℝ) :
    FinitePossibilityDist M where
  val := espfNormalizedUpdate p q
  val_pos := fun i ↦ div_pos (espfConjunctiveUpdate_pos p.val_pos q i)
    (espfMaxConjunctive_pos p.val_pos q)
  val_le_one := fun i ↦ (div_le_one (espfMaxConjunctive_pos p.val_pos q)).mpr
    (espfConjunctiveUpdate_le_max p q i)
  exists_val_eq_one := by
    obtain ⟨i₀, hi₀⟩ := exists_espfConjunctiveUpdate_eq_max p q
    exact ⟨i₀, by rw [espfNormalizedUpdate_def, hi₀,
      div_self (espfMaxConjunctive_pos p.val_pos q).ne']⟩

/-- Pointwise evaluation of `espfNormalizedDist`. -/
@[simp]
theorem espfNormalizedDist_apply {M : ℕ} [NeZero M] (p : FinitePossibilityDist M)
    (q : Fin M → ℝ) (i : Fin M) :
    espfNormalizedDist p q i = espfNormalizedUpdate p q i := by rw [espfNormalizedDist]

/-- Generic non-uniformity after the first update: from a uniform prior, if $q^{(i_1)} <
q^{(i_2)}$ with $q \ge 0$, then $\tilde{\pi}^{(i_2)} < 1$. -/
theorem espfNormalizedUpdate_lt_one_of_lt {M : ℕ} [NeZero M]
    {q : Fin M → ℝ} (hq : ∀ i, 0 ≤ q i) {i₁ i₂ : Fin M} (hlt : q i₁ < q i₂) :
    espfNormalizedUpdate (uniformFinitePossibilityDist M) q i₂ < 1 := by
  have hcomp := espfCompatibility_lt_iff.mpr hlt
  have h1 : espfConjunctiveUpdate (uniformFinitePossibilityDist M) q i₁ =
      espfCompatibility (q i₁) := by
    rw [espfConjunctiveUpdate_def, uniformFinitePossibilityDist_apply,
      min_eq_right (espfCompatibility_le_one_of_nonneg (hq i₁))]
  have h2 : espfConjunctiveUpdate (uniformFinitePossibilityDist M) q i₂ =
      espfCompatibility (q i₂) := by
    rw [espfConjunctiveUpdate_def, uniformFinitePossibilityDist_apply,
      min_eq_right (espfCompatibility_le_one_of_nonneg (hq i₂))]
  have hmax_ge := h1 ▸ espfConjunctiveUpdate_le_max (uniformFinitePossibilityDist M) q i₁
  have hmax_pos := espfMaxConjunctive_pos (uniformFinitePossibilityDist M).val_pos q
  rw [espfNormalizedUpdate_def, div_lt_one hmax_pos, h2]
  exact hcomp.trans_le hmax_ge

/-- Max-min kernel extension $\max_{j \in J} \min(\tilde{\pi}^{(j)}, \kappa(x, \chi^{(j)}))$. -/
def espfKernelExtension {M : ℕ} {X : Type*} (J : Finset (Fin M)) (hJ : J.Nonempty)
    (p : Fin M → ℝ) (χ : Fin M → X) (κ : X → X → ℝ) (x : X) : ℝ :=
  J.sup' hJ fun j ↦ min (p j) (κ x (χ j))

/-- Definitional unfolding of `espfKernelExtension`. -/
theorem espfKernelExtension_def {M : ℕ} {X : Type*} (J : Finset (Fin M)) (hJ : J.Nonempty)
    (p : Fin M → ℝ) (χ : Fin M → X) (κ : X → X → ℝ) (x : X) :
    espfKernelExtension J hJ p χ κ x = J.sup' hJ fun j ↦ min (p j) (κ x (χ j)) := by
  rw [espfKernelExtension]

/-- Range bound $[0, 1]$ for `espfKernelExtension` when $\kappa \ge 0$ and $p \in [0, 1]$ on $J$. -/
theorem espfKernelExtension_mem_Icc {M : ℕ} {X : Type*} (J : Finset (Fin M)) (hJ : J.Nonempty)
    {p : Fin M → ℝ} (hp0 : ∀ j ∈ J, 0 ≤ p j) (hp1 : ∀ j ∈ J, p j ≤ 1)
    (χ : Fin M → X) {κ : X → X → ℝ} (hκ0 : ∀ x y, 0 ≤ κ x y) (x : X) :
    espfKernelExtension J hJ p χ κ x ∈ Icc (0 : ℝ) 1 := by
  rw [espfKernelExtension_def, mem_Icc]
  rcases hJ with ⟨j₀, hj₀⟩
  refine ⟨(le_min (hp0 j₀ hj₀) (hκ0 x (χ j₀))).trans
    (Finset.le_sup' (fun j ↦ min (p j) (κ x (χ j))) hj₀),
    Finset.sup'_le ⟨j₀, hj₀⟩ _ fun j hj ↦ (min_le_left _ _).trans (hp1 j hj)⟩

/-- Monotonicity of `espfKernelExtension` with respect to survivor possibilities on $J$. -/
theorem espfKernelExtension_mono_dist {M : ℕ} {X : Type*} (J : Finset (Fin M)) (hJ : J.Nonempty)
    {p' p : Fin M → ℝ} (hp : ∀ j ∈ J, p' j ≤ p j) (χ : Fin M → X) (κ : X → X → ℝ) (x : X) :
    espfKernelExtension J hJ p' χ κ x ≤ espfKernelExtension J hJ p χ κ x := by
  rw [espfKernelExtension_def, espfKernelExtension_def]
  exact Finset.sup'_le hJ _ fun j hj ↦
    (min_le_min_right _ (hp j hj)).trans (Finset.le_sup' (fun k ↦ min (p k) (κ x (χ k))) hj)

end InnovationAndESPFUpdate

/-! ### 4. Epistemically admissible filters ($\mathcal{F}$) and Sugeno vs. Choquet information -/

section AdmissibleFiltersAndChoquet

/-- An epistemically admissible filter step (class $\mathcal{F}$) in dimension $n$ over support
size $M$, grounded in genuine `IsMVEE` and `HasVFISpectralBounds`. -/
@[ext]
structure IsEpistemicallyAdmissibleStep (n M : ℕ) where
  /-- Support cloud $\{\chi^{(i)}_k\}_{i=1}^M \subset \mathbb{R}^n$. -/
  support : Fin M → (Fin n → ℝ)
  /-- Pre-update normalized possibility distribution $\pi_{k|k-1}$. -/
  priorDist : FinitePossibilityDist M
  /-- Unnormalized post-update possibility profile $\hat{\pi}_{k|k}$. -/
  unnormalizedPost : Fin M → ℝ
  /-- Normalized post-update possibility distribution $\tilde{\pi}_{k|k}$. -/
  postDist : FinitePossibilityDist M
  /-- Center $c_k \in \mathbb{R}^n$ of the full-support MVEE. -/
  mveeCenter : Fin n → ℝ
  /-- Shape matrix $\Pi_k$ of the full-support MVEE. -/
  mveeShape : Matrix (Fin n) (Fin n) ℝ
  /-- VFI lower eigenvalue bound $\varepsilon > 0$. -/
  vfiLower : ℝ
  /-- VFI upper eigenvalue bound $\Lambda < \infty$. -/
  vfiUpper : ℝ
  /-- Operational commitment point $\hat{x}_k \in \mathbb{R}^n$. -/
  commitmentPoint : Fin n → ℝ
  /-- Evidence-only survivor selection rule $q_k \mapsto J \subseteq \mathrm{Fin}\ M$. -/
  selectSurvivors : (Fin M → ℝ) → Finset (Fin M)
  /-- Genuine MVEE witness for the full support cloud. -/
  isMVEE_full : IsMVEE support Finset.univ mveeCenter mveeShape
  /-- Conjunctive update $\hat{\pi}^{(i)}_{k|k} \le \pi^{(i)}_{k|k-1}$. -/
  conjunctive_le : ∀ i : Fin M, unnormalizedPost i ≤ priorDist i
  /-- Strict positivity of unnormalized post-update possibilities. -/
  unnormalizedPost_pos : ∀ i : Fin M, 0 < unnormalizedPost i
  /-- VFI spectral bounds on the full-support MVEE shape matrix. -/
  vfi_bounds : HasVFISpectralBounds mveeShape vfiLower vfiUpper
  /-- Admissibility of the commitment point $\hat{x}_k \in \{\chi^{(i)}_k\}$. -/
  commitment_mem_support : ∃ i : Fin M, commitmentPoint = support i
  /-- Max-normalization coupling $\tilde{\pi}^{(i)}_{k|k} = \hat{\pi}^{(i)}_{k|k} /
  \max_j \hat{\pi}^{(j)}_{k|k}$. -/
  postDist_eq_normalized : ∀ (hM : (Finset.univ : Finset (Fin M)).Nonempty) (i : Fin M),
    postDist i = unnormalizedPost i / Finset.univ.sup' hM unnormalizedPost
  /-- Survivor selection always returns a nonempty subset of support hypotheses. -/
  selectSurvivors_nonempty : ∀ q : Fin M → ℝ, (selectSurvivors q).Nonempty
  /-- Survivor selection is downward-closed with respect to innovation ordering. -/
  selectSurvivors_order_closed : ∀ (q : Fin M → ℝ) {i j : Fin M},
    q i ≤ q j → j ∈ selectSurvivors q → i ∈ selectSurvivors q

/-- The full-support MVEE of an epistemically admissible filter step encloses the support cloud
and minimizes Lebesgue volume among all affine-equiv images of the Euclidean unit ball in
`EuclideanSpace ℝ (Fin n)`. -/
theorem IsEpistemicallyAdmissibleStep.minimal_volume_affineBall_full {n M : ℕ}
    (F : IsEpistemicallyAdmissibleStep n M) :
    (∀ i : Fin M, F.support i ∈ ellipsoidSet F.mveeCenter F.mveeShape) ∧
      ∀ e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
        ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' Set.range F.support) ⊆
          e '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
        volume.real
            ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ''
              ellipsoidSet F.mveeCenter F.mveeShape) ≤
          volume.real (e '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  simpa only [Finset.mem_univ, forall_true_left, Finset.coe_univ, Set.image_univ] using
    F.isMVEE_full.minimal_volume_affineBall

/-- Non-vacuity witness for `IsEpistemicallyAdmissibleStep` on a pairwise distinct 6-point 2D
cross-polytope in the falsification regime ($\det \Pi_k < 1$) with non-uniform `postDist` and
strict conjunctive contraction. -/
theorem exists_isEpistemicallyAdmissibleStep_twoDim :
    ∃ F : IsEpistemicallyAdmissibleStep 2 6,
      Function.Injective F.support ∧
      F.mveeShape.det < 1 ∧
      (∃ i : Fin 6, F.postDist i < 1) ∧
      ∃ i : Fin 6, F.unnormalizedPost i < F.priorDist i := by
  let χ : Fin 6 → (Fin 2 → ℝ) :=
    ![![(1 / 2 : ℝ), 0], ![(-1 / 2 : ℝ), 0], ![0, (1 / 2 : ℝ)],
      ![0, (-1 / 2 : ℝ)], ![0, 0], ![(1 / 4 : ℝ), 0]]
  let prior : FinitePossibilityDist 6 := uniformFinitePossibilityDist 6
  let q : Fin 6 → ℝ := ![0, 2, 2, 2, 2, 2]
  have hq : ∀ i : Fin 6, 0 ≤ q i := fun i ↦ by fin_cases i <;> norm_num [q]
  have hmvee : IsMVEE χ Finset.univ 0
      (((1 / 2 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    refine isMVEE_crossPolytope (by norm_num) (fun i _ ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_)
    · fin_cases i <;> norm_num [χ, dotProduct, Fin.sum_univ_two]
    · fin_cases k
      · refine ⟨0, Finset.mem_univ _, ?_⟩; ext j; fin_cases j <;> simp [χ]
      · refine ⟨2, Finset.mem_univ _, ?_⟩; ext j; fin_cases j <;> simp [χ]
    · fin_cases k
      · refine ⟨1, Finset.mem_univ _, ?_⟩; ext j; fin_cases j <;> simp [χ]; norm_num
      · refine ⟨3, Finset.mem_univ _, ?_⟩; ext j; fin_cases j <;> simp [χ]; norm_num
  let F : IsEpistemicallyAdmissibleStep 2 6 :=
    { support := χ
      priorDist := prior
      unnormalizedPost := espfConjunctiveUpdate prior q
      postDist := espfNormalizedDist prior q
      mveeCenter := 0
      mveeShape := ((1 / 2 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      vfiLower := 1 / 8
      vfiUpper := 1 / 2
      commitmentPoint := χ 0
      selectSurvivors := fun q' ↦
        Finset.univ.filter fun i ↦ q' i ≤ Finset.univ.inf' Finset.univ_nonempty q'
      isMVEE_full := hmvee
      conjunctive_le := fun i ↦ espfConjunctiveUpdate_le_prior prior q i
      unnormalizedPost_pos := fun i ↦ espfConjunctiveUpdate_pos prior.val_pos q i
      vfi_bounds := hasVFISpectralBounds_scalar (by norm_num) (by norm_num) (by norm_num)
      commitment_mem_support := ⟨0, rfl⟩
      postDist_eq_normalized := fun _ i ↦ by
        rw [espfNormalizedDist_apply, espfNormalizedUpdate_def, espfMaxConjunctive_def]
      selectSurvivors_nonempty := fun q' ↦ by
        obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty q'
        exact ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hmin.ge⟩⟩
      selectSurvivors_order_closed := fun q' _ _ hij hj ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.trans (Finset.mem_filter.mp hj).2⟩ }
  refine ⟨F, ?_, ?_, ⟨1, ?_⟩, ⟨1, ?_⟩⟩
  · intro i j hij
    have h0 := congrFun hij 0; have h1 := congrFun hij 1
    fin_cases i <;> fin_cases j <;>
      first | rfl | (norm_num [F, χ] at h0; done) | norm_num [F, χ] at h1
  · norm_num [F, Matrix.det_smul, Matrix.det_one]
  · exact espfNormalizedUpdate_lt_one_of_lt hq (i₁ := 0) (i₂ := 1) (by norm_num [q])
  · refine (espfConjunctiveUpdate_le_compatibility prior q 1).trans_lt ?_
    rw [show F.priorDist 1 = 1 from uniformFinitePossibilityDist_apply 6 1,
      ← espfCompatibility_zero, espfCompatibility_lt_iff]
    norm_num [q]

/-- Sugeno aggregate epistemic surprisal
$\bar{S}_k = \sup_i \min(\frac{1}{2} q^{(i)}_k, \pi^{(i)}_{k|k-1})$. -/
def espfAggregateSurprisal {M : ℕ} [NeZero M] (p : Fin M → ℝ) (q : Fin M → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ min ((1 / 2 : ℝ) * q i) (p i)

/-- Definitional unfolding of `espfAggregateSurprisal`. -/
theorem espfAggregateSurprisal_def {M : ℕ} [NeZero M] (p : Fin M → ℝ) (q : Fin M → ℝ) :
    espfAggregateSurprisal p q =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ min ((1 / 2 : ℝ) * q i) (p i) := by
  rw [espfAggregateSurprisal]

/-- Attainability of the supremum in `espfAggregateSurprisal`. -/
theorem exists_min_eq_espfAggregateSurprisal {M : ℕ} [NeZero M]
    (p : Fin M → ℝ) (q : Fin M → ℝ) :
    ∃ iStar : Fin M, min ((1 / 2 : ℝ) * q iStar) (p iStar) = espfAggregateSurprisal p q := by
  obtain ⟨iStar, _, hiStar⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ min ((1 / 2 : ℝ) * q i) (p i)
  exact ⟨iStar, by rw [espfAggregateSurprisal_def, ← hiStar]⟩

/-- Pointwise bound $\min(\frac{1}{2} q^{(i)}_k, \pi^{(i)}_{k|k-1}) \le \bar{S}_k$. -/
theorem min_le_espfAggregateSurprisal {M : ℕ} [NeZero M] (p : Fin M → ℝ) (q : Fin M → ℝ)
    (i : Fin M) :
    min ((1 / 2 : ℝ) * q i) (p i) ≤ espfAggregateSurprisal p q := by
  rw [espfAggregateSurprisal_def]
  exact Finset.le_sup' (fun j ↦ min ((1 / 2 : ℝ) * q j) (p j)) (Finset.mem_univ i)

/-- Supremum representation of `espfAggregateSurprisal` matching the Dubois--Prade Sugeno
integral $\sup_i \min(\frac{1}{2} q^{(i)}, \pi^{(i)})$. -/
theorem espfAggregateSurprisal_eq_sSup {M : ℕ} [NeZero M] (p : Fin M → ℝ) (q : Fin M → ℝ) :
    espfAggregateSurprisal p q =
      sSup (Set.range fun i : Fin M ↦ min ((1 / 2 : ℝ) * q i) (p i)) := by
  apply le_antisymm
  · rw [espfAggregateSurprisal_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
  · refine csSup_le ⟨_, ⟨⟨0, NeZero.pos M⟩, rfl⟩⟩ ?_
    rintro _ ⟨i, rfl⟩
    exact min_le_espfAggregateSurprisal p q i

/-- For nonnegative innovations and a normalized possibility distribution, $\bar{S}_k \in [0, 1]$.
-/
theorem espfAggregateSurprisal_mem_Icc {M : ℕ} [NeZero M] (p : FinitePossibilityDist M)
    {q : Fin M → ℝ} (hq : ∀ i, 0 ≤ q i) :
    espfAggregateSurprisal p q ∈ Icc (0 : ℝ) 1 := by
  rw [espfAggregateSurprisal_def, mem_Icc]
  have i₀ : Fin M := ⟨0, NeZero.pos M⟩
  refine ⟨(le_min (mul_nonneg (by norm_num) (hq i₀)) (p.nonneg i₀)).trans
    (Finset.le_sup' (fun j ↦ min ((1 / 2 : ℝ) * q j) (p j)) (Finset.mem_univ i₀)),
    Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ (min_le_right _ _).trans (p.val_le_one i)⟩

/-- $\bar{S}_k = 0$ if and only if $q^{(i)}_k = 0$ for all $i$. -/
theorem espfAggregateSurprisal_eq_zero_iff {M : ℕ} [NeZero M] (p : FinitePossibilityDist M)
    {q : Fin M → ℝ} (hq : ∀ i, 0 ≤ q i) :
    espfAggregateSurprisal p q = 0 ↔ ∀ i : Fin M, q i = 0 := by
  constructor
  · intro h0 i
    rcases min_le_iff.mp (h0 ▸ min_le_espfAggregateSurprisal p q i) with hq0 | hp0
    · linarith [hq i]
    · exact absurd ((p.val_pos i).trans_le hp0) (lt_irrefl 0)
  · intro hq0
    refine le_antisymm ?_ (espfAggregateSurprisal_mem_Icc p hq).1
    rw [espfAggregateSurprisal_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    rw [hq0 i, mul_zero]; exact min_le_left 0 (p i)

/-- Level characterization of `espfAggregateSurprisal`. -/
theorem exists_credible_and_surprised_iff_le_aggregateSurprisal {M : ℕ} [NeZero M]
    (p : Fin M → ℝ) (q : Fin M → ℝ) (t : ℝ) :
    (∃ i : Fin M, t ≤ (1 / 2 : ℝ) * q i ∧ t ≤ p i) ↔ t ≤ espfAggregateSurprisal p q := by
  rw [espfAggregateSurprisal_def, Finset.le_sup'_iff]
  simp only [Finset.mem_univ, true_and, le_min_iff]

/-- Canonical Choquet integral of the half-innovation surprisal $f(i) = \frac{1}{2} q^{(i)}$
with respect to the induced possibility measure `p.toPossibilityMeasure`. -/
def espfChoquetSurprisal {M : ℕ} (p : FinitePossibilityDist M) (q : Fin M → ℝ) : ℝ :=
  MeasureTheory.choquetIntegral p.toPossibilityMeasure (fun i ↦ (1 / 2 : ℝ) * q i)

/-- Definitional unfolding of `espfChoquetSurprisal`. -/
theorem espfChoquetSurprisal_def {M : ℕ} (p : FinitePossibilityDist M) (q : Fin M → ℝ) :
    espfChoquetSurprisal p q =
      MeasureTheory.choquetIntegral p.toPossibilityMeasure (fun i ↦ (1 / 2 : ℝ) * q i) := by
  rw [espfChoquetSurprisal]

/-- Nonnegativity of `espfChoquetSurprisal` for nonnegative innovations. -/
theorem espfChoquetSurprisal_nonneg {M : ℕ} (p : FinitePossibilityDist M) {q : Fin M → ℝ}
    (hq : ∀ i, 0 ≤ q i) :
    0 ≤ espfChoquetSurprisal p q := by
  rw [espfChoquetSurprisal_def]
  let _ : MeasurableSpace (Fin M) := ⊤
  exact MeasureTheory.choquetIntegral_nonneg p.toPossibilityMeasure_isMonotoneCapacity
    (fun _ _ ↦ trivial) (fun i ↦ mul_nonneg (by norm_num) (hq i))

/-- For the uniform distribution and nonnegative innovations, the Choquet surprisal equals
the finite maximum $\max_i \frac{1}{2} q^{(i)}$. -/
theorem espfChoquetSurprisal_uniformFinitePossibilityDist_eq_sup' {M : ℕ} [NeZero M]
    {q : Fin M → ℝ} (hq : ∀ i, 0 ≤ q i) :
    espfChoquetSurprisal (uniformFinitePossibilityDist M) q =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (1 / 2 : ℝ) * q i) := by
  rw [espfChoquetSurprisal_def]
  let _ : MeasurableSpace (Fin M) := ⊤
  let p := uniformFinitePossibilityDist M
  let f : Fin M → ℝ := fun i ↦ (1 / 2 : ℝ) * q i
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty f
  have hB_nonneg : 0 ≤ B :=
    (mul_nonneg (by norm_num) (hq ⟨0, NeZero.pos M⟩)).trans
      (Finset.le_sup' f (Finset.mem_univ ⟨0, NeZero.pos M⟩))
  have hfa : ∀ i : Fin M, (0 : ℝ) ≤ f i := fun i ↦ mul_nonneg (by norm_num) (hq i)
  have hfb : ∀ i : Fin M, f i ≤ B := fun i ↦ Finset.le_sup' f (Finset.mem_univ i)
  rw [MeasureTheory.choquetIntegral_eq_add_intervalIntegral
    p.toPossibilityMeasure_isMonotoneCapacity (fun _ _ ↦ trivial) hB_nonneg hfa hfb]
  obtain ⟨iStar, _, hiStar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  have hcongr :
      ∫ t in (0 : ℝ)..B, p.toPossibilityMeasure {i | t ≤ f i} =
        ∫ _ in (0 : ℝ)..B, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [uIoc_of_le hB_nonneg] at ht
    have hmem : iStar ∈ {i | t ≤ f i} := ht.2.trans_eq hiStar
    have himg : (p : Fin M → ℝ) '' {i | t ≤ f i} = {1} := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, _, rfl⟩
        exact uniformFinitePossibilityDist_apply M i
      · rintro rfl
        exact ⟨iStar, hmem, uniformFinitePossibilityDist_apply M iStar⟩
    rw [FinitePossibilityDist.toPossibilityMeasure_apply, himg, csSup_singleton]
  rw [zero_mul, zero_add, hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-- Explicit 2-point witness separating canonical Choquet surprisal (`2`) from Sugeno aggregate
surprisal (`1`) on $\pi = (1, 1/2)$ and $q = (4, 0)$. -/
theorem exists_choquetSurprisal_ne_aggregateSurprisal :
    ∃ (p : FinitePossibilityDist 2) (q : Fin 2 → ℝ),
      (∀ i, 0 ≤ q i) ∧
      espfChoquetSurprisal p q = 2 ∧
      espfAggregateSurprisal p q = 1 ∧
      espfChoquetSurprisal p q ≠ espfAggregateSurprisal p q := by
  let p : FinitePossibilityDist 2 :=
    { val := ![(1 : ℝ), 1 / 2]
      val_pos := fun i ↦ by fin_cases i <;> norm_num
      val_le_one := fun i ↦ by fin_cases i <;> norm_num
      exists_val_eq_one := ⟨0, by norm_num⟩ }
  let q : Fin 2 → ℝ := ![(4 : ℝ), 0]
  have hq : ∀ i : Fin 2, 0 ≤ q i := fun i ↦ by fin_cases i <;> norm_num [q]
  have hchoq : espfChoquetSurprisal p q = 2 := by
    rw [espfChoquetSurprisal_def]
    let _ : MeasurableSpace (Fin 2) := ⊤
    let f : Fin 2 → ℝ := fun i ↦ (1 / 2 : ℝ) * q i
    have hfa : ∀ i : Fin 2, (0 : ℝ) ≤ f i := fun i ↦ by fin_cases i <;> norm_num [f, q]
    have hfb : ∀ i : Fin 2, f i ≤ (2 : ℝ) := fun i ↦ by fin_cases i <;> norm_num [f, q]
    rw [MeasureTheory.choquetIntegral_eq_add_intervalIntegral
      p.toPossibilityMeasure_isMonotoneCapacity (fun _ _ ↦ trivial) (by norm_num) hfa hfb]
    have hcongr :
        ∫ t in (0 : ℝ)..2, p.toPossibilityMeasure {i | t ≤ f i} =
          ∫ _ in (0 : ℝ)..2, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
      rw [uIoc_of_le (by norm_num)] at ht
      have hset : {i : Fin 2 | t ≤ f i} = {(0 : Fin 2)} := by
        ext i
        fin_cases i
        · simp [f, q]; linarith [ht.2]
        · simp [f, q]; linarith [ht.1]
      rw [hset, p.toPossibilityMeasure_singleton]
      norm_num [p]
    rw [zero_mul, zero_add, hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_one]
  have hsug : espfAggregateSurprisal p q = 1 := by
    rw [espfAggregateSurprisal_def]
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_; fin_cases i <;> norm_num [p, q]
    · have h0 := Finset.le_sup' (f := fun i : Fin 2 ↦ min ((1 / 2 : ℝ) * q i) (p i))
        (Finset.mem_univ (0 : Fin 2))
      norm_num [p, q] at h0; exact h0
  exact ⟨p, q, hq, hchoq, hsug, by rw [hchoq, hsug]; norm_num⟩

/-- Possibilistic information content $I_k = 1 - e^{-\bar{S}_k}$ based on Sugeno surprisal. -/
def espfInfoContent {M : ℕ} [NeZero M] (p : Fin M → ℝ) (q : Fin M → ℝ) : ℝ :=
  1 - Real.exp (-espfAggregateSurprisal p q)

/-- Definitional unfolding of `espfInfoContent`. -/
theorem espfInfoContent_def {M : ℕ} [NeZero M] (p : Fin M → ℝ) (q : Fin M → ℝ) :
    espfInfoContent p q = 1 - Real.exp (-espfAggregateSurprisal p q) := by rw [espfInfoContent]

/-- Complementary identity $1 - I_k = e^{-\bar{S}_k}$. -/
@[simp]
theorem one_sub_espfInfoContent {M : ℕ} [NeZero M] (p : Fin M → ℝ) (q : Fin M → ℝ) :
    1 - espfInfoContent p q = Real.exp (-espfAggregateSurprisal p q) := by
  rw [espfInfoContent_def]; ring

/-- Strict positivity $1 - I_k > 0$. -/
theorem one_sub_espfInfoContent_pos {M : ℕ} [NeZero M] (p : Fin M → ℝ) (q : Fin M → ℝ) :
    0 < 1 - espfInfoContent p q := by rw [one_sub_espfInfoContent]; exact Real.exp_pos _

/-- Log-complement identity $\log(1 - I_k) = -\bar{S}_k$. -/
theorem log_one_sub_espfInfoContent {M : ℕ} [NeZero M] (p : Fin M → ℝ) (q : Fin M → ℝ) :
    Real.log (1 - espfInfoContent p q) = -espfAggregateSurprisal p q := by
  rw [one_sub_espfInfoContent, Real.log_exp]

/-- For nonnegative innovations, $I_k \in [0, 1)$. -/
theorem espfInfoContent_mem_Ico {M : ℕ} [NeZero M] (p : FinitePossibilityDist M)
    {q : Fin M → ℝ} (hq : ∀ i, 0 ≤ q i) :
    espfInfoContent p q ∈ Ico (0 : ℝ) 1 := by
  have hS := (espfAggregateSurprisal_mem_Icc p hq).1
  rw [espfInfoContent_def, mem_Ico]
  exact ⟨by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hS)],
    by linarith [Real.exp_pos (-espfAggregateSurprisal p q)]⟩

/-- Nonnegativity $0 \le I_k$ for nonnegative innovations. -/
theorem espfInfoContent_nonneg {M : ℕ} [NeZero M] (p : FinitePossibilityDist M)
    {q : Fin M → ℝ} (hq : ∀ i, 0 ≤ q i) :
    0 ≤ espfInfoContent p q := (espfInfoContent_mem_Ico p hq).1

/-- Strict upper bound $I_k < 1$. -/
theorem espfInfoContent_lt_one {M : ℕ} [NeZero M] (p : Fin M → ℝ) (q : Fin M → ℝ) :
    espfInfoContent p q < 1 := by
  rw [espfInfoContent_def]; linarith [Real.exp_pos (-espfAggregateSurprisal p q)]

/-- $I_k = 0$ if and only if $q^{(i)}_k = 0$ for all $i$. -/
theorem espfInfoContent_eq_zero_iff {M : ℕ} [NeZero M] (p : FinitePossibilityDist M)
    {q : Fin M → ℝ} (hq : ∀ i, 0 ≤ q i) :
    espfInfoContent p q = 0 ↔ ∀ i : Fin M, q i = 0 := by
  rw [espfInfoContent_def, sub_eq_zero, eq_comm, Real.exp_eq_one_iff, neg_eq_zero,
    espfAggregateSurprisal_eq_zero_iff p hq]

/-- Information content $I^{\mathrm{Ch}}_k = 1 - e^{-\overline{\Pi}(\frac{1}{2} q_k)}$ based on
the canonical possibility Choquet integral `espfChoquetSurprisal`. -/
def espfChoquetInfoContent {M : ℕ} (p : FinitePossibilityDist M) (q : Fin M → ℝ) : ℝ :=
  1 - Real.exp (-espfChoquetSurprisal p q)

/-- Definitional unfolding of `espfChoquetInfoContent`. -/
theorem espfChoquetInfoContent_def {M : ℕ} (p : FinitePossibilityDist M) (q : Fin M → ℝ) :
    espfChoquetInfoContent p q = 1 - Real.exp (-espfChoquetSurprisal p q) := by
  rw [espfChoquetInfoContent]

/-- Complementary identity $1 - I^{\mathrm{Ch}}_k = e^{-\overline{\Pi}(\frac{1}{2} q_k)}$. -/
@[simp]
theorem one_sub_espfChoquetInfoContent {M : ℕ} (p : FinitePossibilityDist M) (q : Fin M → ℝ) :
    1 - espfChoquetInfoContent p q = Real.exp (-espfChoquetSurprisal p q) := by
  rw [espfChoquetInfoContent_def]; ring

/-- Strict positivity $1 - I^{\mathrm{Ch}}_k > 0$. -/
theorem one_sub_espfChoquetInfoContent_pos {M : ℕ} (p : FinitePossibilityDist M)
    (q : Fin M → ℝ) :
    0 < 1 - espfChoquetInfoContent p q := by
  rw [one_sub_espfChoquetInfoContent]; exact Real.exp_pos _

/-- Log-complement identity $\log(1 - I^{\mathrm{Ch}}_k) = -\overline{\Pi}(\frac{1}{2} q_k)$. -/
theorem log_one_sub_espfChoquetInfoContent {M : ℕ} (p : FinitePossibilityDist M) (q : Fin M → ℝ) :
    Real.log (1 - espfChoquetInfoContent p q) = -espfChoquetSurprisal p q := by
  rw [one_sub_espfChoquetInfoContent, Real.log_exp]

/-- For nonnegative innovations, $I^{\mathrm{Ch}}_k \in [0, 1)$. -/
theorem espfChoquetInfoContent_mem_Ico {M : ℕ} (p : FinitePossibilityDist M) {q : Fin M → ℝ}
    (hq : ∀ i, 0 ≤ q i) :
    espfChoquetInfoContent p q ∈ Ico (0 : ℝ) 1 := by
  have hS := espfChoquetSurprisal_nonneg p hq
  rw [espfChoquetInfoContent_def, mem_Ico]
  exact ⟨by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hS)],
    by linarith [Real.exp_pos (-espfChoquetSurprisal p q)]⟩

end AdmissibleFiltersAndChoquet

end Papers.arxiv_2603_10065
